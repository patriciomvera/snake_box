import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s21372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6641602571436743295004) (lf 57349) (lf 57349)) (node (lf 128105521225897) (lf 1704016) (lf 128105521225897) (lf 128105521225897)) (lf 7449862223) (lf 141304358985967)) (node (node (lf 1171471) (lf 9297996781644673400884) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 8781713116566119088160) (lf 3288719401) (lf 3288719401)) (lf 139653010940118) (lf 3293467)) (node (node (lf 51131384569869) (lf 8560280116893024223240) (lf 51131384569869) (lf 51131384569869)) (lf 35738222026805) (lf 1071984270166999206) (lf 3539313)) (node (node (lf 1008911880453079196) (lf 87970459942926) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115691421873) (lf 8657707057) (lf 105565196386356))) (node (node (node (lf 89070240841860) (lf 9297996768450533867548) (lf 89070240841860) (lf 89070240841860)) (node (lf 7315267629) (lf 122060555403356) (lf 7315267629) (lf 7315267629)) (lf 16376307922) (lf 70927023808577)) (node (node (lf 5838725143) (lf 1144037464077221984) (lf 5838725143) (lf 5838725143)) (node (lf 1387172460931514421) (lf 127555160834096) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 8657838173) (lf 3309873)) (node (node (lf 86441664369572614550798358) (lf 108861046964236) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33538661785629) (lf 136904835915977) (lf 15033172035)) (node (node (lf 99517413499043) (lf 122055320911886) (lf 99517413499043) (lf 99517413499043)) (lf 9445602264933595545776) (lf 8121131061) (lf 139650862661696))) (node (node (node (lf 10134560903) (lf 9150620974244193681436) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511141) (lf 8560136011600552755226) (lf 103915728511141) (lf 103915728511141)) (lf 8120885273) (lf 141304358969537)) (node (node (lf 88520954929289) (lf 76974940848136) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 127556637229126) (lf 1368215) (lf 1368215)) (lf 1153045214564942032) (lf 3547567)) (node (node (lf 122608365592719) (lf 8191075021639542636556) (lf 122608365592719) (lf 122608365592719)) (lf 139101174472861) (lf 68726792429613) (lf 105563585773596)) (node (node (lf 6912548903) (lf 96767761055776) (lf 6912548903) (lf 6912548903)) (lf 117661167575174) (lf 141303956185273) (lf 138553498501216))) (node (node (node (lf 110511187370119) (lf 8486529186987256873000) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449468943) (lf 108862389141536) (lf 7449468943) (lf 7449468943)) (lf 12839492374438441861148) (lf 3227913)) (node (node (lf 102815008776339) (lf 129751499767816) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 140752387571806) (lf 12416524441) (lf 12416524441)) (lf 130307766132901) (lf 3178845)) (node (node (lf 10625756967207516225564) (lf 129751768203276) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953575583) (lf 8657952877) (lf 123156577386536)) (node (node (lf 31338833158153) (lf 140748495257636) (lf 31338833158153) (lf 31338833158153)) (lf 876611) (lf 114852675792889672658419772) (lf 1026930676404617240)))) (node (node (node (node (lf 155655) (lf 7822194192156302082076) (lf 155655) (lf 155655)) (node (lf 8560081976655523119240) (lf 1933420) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6510223439) (lf 140204578824415)) (node (node (lf 95668115988614) (lf 9298023806540972556346) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362477609) (lf 108862657576996) (lf 4362477609) (lf 4362477609)) (lf 139652943757470) (lf 3244321)) (node (node (lf 103914386186381) (lf 78074720927756) (lf 103914386186381) (lf 103914386186381)) (lf 33539064504365) (lf 1908841) (lf 3424633)) (node (node (lf 11208532131) (lf 127552879132686) (lf 11208532131) (lf 11208532131)) (lf 141300197744801) (lf 1666398940121808978) (lf 105565599039546))) (node (node (node (lf 2483134469) (lf 954873082634993692) (lf 2483134469) (lf 2483134469)) (node (lf 4094009357) (lf 129757271130206) (lf 4094009357) (lf 4094009357)) (lf 6376054855) (lf 8658067577)) (node (node (lf 14429659287) (lf 1135043458961997944) (lf 14429659287) (lf 14429659287)) (node (lf 134702859460773) (lf 8191345257408394657840) (lf 134702859460773) (lf 134702859460773)) (lf 70925010313249) (lf 3522869)) (node (node (lf 122606352326811) (lf 129751768203276) (lf 122606352326811) (lf 122606352326811)) (lf 95509714830349899919622172) (lf 1049465172316979368) (lf 85772107743256)) (node (node (lf 125906229469349) (lf 140747018862606) (lf 125906229469349) (lf 125906229469349)) (lf 9445602263833815416992) (lf 16980582645) (lf 15302459492))) (node (node (node (lf 11208351879) (lf 9150539910550412492830) (lf 11208351879) (lf 11208351879)) (node (lf 130304812916909) (lf 127553684439066) (lf 130304812916909) (lf 130304812916909)) (lf 8120967193) (lf 1157564759124410592)) (node (node (lf 101165808427158) (lf 6936606350433440595976) (lf 101165808427158) (lf 101165808427158)) (node (lf 3825639449) (lf 120960238452816) (lf 3825639449) (lf 3825639449)) (lf 1153045214430625952) (lf 3260743)) (node (node (lf 8191210140627843104910) (lf 8117306059743079727116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9298023808194401697964) (lf 16980484269) (lf 123155772080156)) (node (node (lf 11342766215) (lf 120957017227296) (lf 11342766215) (lf 11342766215)) (lf 114912455614601) (lf 136905574121656) (lf 138555109113976))) (node (node (node (lf 756688309476966532) (lf 7084360466799689891884) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015240155279) (lf 127554087092256) (lf 105015240155279) (lf 105015240155279)) (lf 139103322218709) (lf 3244301)) (node (node (lf 102265051635858) (lf 90169080578056) (lf 102265051635858) (lf 102265051635858)) (node (lf 1531963) (lf 130857722298476) (lf 1531963) (lf 1531963)) (lf 1062977070778040484) (lf 3162463)) (node (node (lf 106113677910173) (lf 8191291194421656813580) (lf 106113677910173) (lf 106113677910173)) (lf 17114325179) (lf 7449944145) (lf 95669054717996)) (node (node (lf 97318121824421) (lf 120958090969136) (lf 97318121824421) (lf 97318121824421)) (lf 1941713) (lf 141304224768237) (lf 9150539907251877609496)))) (node (node (node (node (lf 548899) (lf 6862999529118679597084) (lf 548899) (lf 548899)) (node (lf 1342104577880981538) (lf 120959567364166) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 14430150867) (lf 1153061709118423230)) (node (node (lf 95668115988614) (lf 9298167925027583557696) (lf 95668115988614) (lf 95668115988614)) (node (lf 864788446912544936) (lf 130852890460196) (lf 864788446912544936) (lf 864788446912544936)) (lf 70925010329693) (lf 3309861)) (node (node (lf 8117414157133615939724) (lf 8707502790911056789516) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860077) (lf 8121032807) (lf 3375485)) (node (node (lf 29140078370853) (lf 6936696425724523053070) (lf 29140078370853) (lf 29140078370853)) (lf 106115557105825) (lf 2056419) (lf 136351925076026))) (node (node (node (lf 90169349832837) (lf 1135017067730141212) (lf 90169349832837) (lf 90169349832837)) (node (lf 26941055082509) (lf 140753327095916) (lf 26941055082509) (lf 26941055082509)) (lf 122060220809366) (lf 8658067521)) (node (node (lf 14429708439) (lf 9150593983432754987092) (lf 14429708439) (lf 14429708439)) (node (lf 134153036538020) (lf 120958896275516) (lf 134153036538020) (lf 134153036538020)) (lf 70925010214945) (lf 3522871)) (node (node (lf 122606352326799) (lf 6936669403027247153164) (lf 122606352326799) (lf 122606352326799)) (lf 139101174472891) (lf 893035) (lf 117657945423896)) (node (node (lf 125906229436549) (lf 87971265249306) (lf 125906229436549) (lf 125906229436549)) (lf 12027664488512300269574) (lf 16443547861) (lf 123159530176596))) (node (node (node (lf 1122313) (lf 1026930677478359080) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025420) (lf 8560280126788628873242) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1810525) (lf 1157563659344150720)) (node (node (lf 32437673631771) (lf 9445363544462503018504) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639529) (lf 122060555403356) (lf 8120639529) (lf 8120639529)) (lf 15504007331) (lf 3244363)) (node (node (lf 18144022470681) (lf 8781442889593360089100) (lf 18144022470681) (lf 18144022470681)) (lf 4362592303) (lf 69826438291503) (lf 138548935098396)) (node (node (lf 11745419399) (lf 140748226822176) (lf 11745419399) (lf 11745419399)) (lf 114362699792520) (lf 17114833147) (lf 7822176175558769311768))) (node (node (node (lf 900812294652502150) (lf 9298023798844391161900) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131404458745999) (lf 8191345248612301635616) (lf 131404458745999) (lf 131404458745999)) (lf 53332690001951) (lf 3162383)) (node (node (lf 33537319477275) (lf 103363220307976) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001528627387) (lf 9445732879214366670928) (lf 138001528627387) (lf 138001528627387)) (lf 1892455) (lf 3391845)) (node (node (lf 123708011454623) (lf 8707854071681992327180) (lf 123708011454623) (lf 123708011454623)) (lf 1581121) (lf 7315726417) (lf 13423181868)) (node (node (lf 128104984289447) (lf 1540156) (lf 128104984289447) (lf 128104984289447)) (lf 1941645) (lf 141304224653501) (lf 6346436651858344083484)))) (node (node (node (node (lf 1335429) (lf 9297969746852769595420) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 122059750096976) (lf 1417261) (lf 1417261)) (lf 6241820755) (lf 8658083965)) (node (node (lf 115459056910483) (lf 1135024767264325718) (lf 115459056910483) (lf 115459056910483)) (node (lf 105564995961000) (lf 108863462883376) (lf 105564995961000) (lf 105564995961000)) (lf 6510338081) (lf 3309867)) (node (node (lf 18144022454287) (lf 90169349013516) (lf 18144022454287) (lf 18144022454287)) (lf 68723839311925) (lf 7047258153) (lf 3539325)) (node (node (lf 88255274414894044026257412) (lf 8117360104038119899150) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 141300197695665) (lf 2007157) (lf 117660629778496))) (node (node (node (lf 2617319431) (lf 9298167905236374257692) (lf 2617319431) (lf 2617319431)) (node (lf 33538124849165) (lf 90170288537626) (lf 33538124849165) (lf 33538124849165)) (lf 8120885333) (lf 141304359002361)) (node (node (lf 18143619768329) (lf 9298276029010826690656) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515687) (lf 8560280145480326545468) (lf 1515687) (lf 1515687)) (lf 123710025113761) (lf 3195197)) (node (node (lf 105014032031887) (lf 6493974566855176880140) (lf 105014032031887) (lf 105014032031887)) (lf 139100906021021) (lf 1941613) (lf 92369446043676)) (node (node (lf 8412526037914533249156) (lf 114359544709146) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 127008023060679) (lf 8658034793) (lf 123159664394326))) (node (node (node (lf 9740061028098481635332) (lf 9150539916047970631720) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449485359) (lf 103364830920736) (lf 7449485359) (lf 7449485359)) (lf 68725987057693) (lf 3547567)) (node (node (lf 10404369013426366930962) (lf 1114120) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622837) (lf 140752253354076) (lf 16711622837) (lf 16711622837)) (lf 13134604257418583777378) (lf 3178833)) (node (node (lf 35736342732825) (lf 108861046964236) (lf 35736342732825) (lf 35736342732825)) (lf 4228341791) (lf 17047609518) (lf 94569274638376)) (node (node (lf 1384489) (lf 108862657576996) (lf 1384489) (lf 1384489)) (lf 127557309112456) (lf 2072701) (lf 7822194189957278826520))) (node (node (node (lf 147337511018500) (lf 9298113870836938735660) (lf 147337511018500) (lf 147337511018500)) (node (lf 1450033) (lf 9445732852826087604256) (lf 1450033) (lf 1450033)) (lf 140202833862871) (lf 3326223)) (node (node (lf 51131384569883) (lf 127552476479496) (lf 51131384569883) (lf 51131384569883)) (node (lf 137451705696443) (lf 8781713149551467921500) (lf 137451705696443) (lf 137451705696443)) (lf 131407277777095) (lf 3195245)) (node (node (lf 123708011454617) (lf 8707908114877520871436) (lf 123708011454617) (lf 123708011454617)) (lf 96716463925156082222497824) (lf 7315529777) (lf 136350985551916)) (node (node (lf 101716168319113) (lf 127555966140476) (lf 101716168319113) (lf 101716168319113)) (lf 5436465167) (lf 9445872513899808129212) (lf 8264898035527627112476))))) (node (node (node (node (node (lf 155653) (lf 6862963500321660567580) (lf 155653) (lf 155653)) (node (lf 128104984289417) (lf 1802332) (lf 128104984289417) (lf 128104984289417)) (lf 6375989263) (lf 141304358887647)) (node (node (lf 1216014782356905990) (lf 9298023803242437673012) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4362477615) (lf 96768029491236) (lf 4362477615) (lf 4362477615)) (lf 123160269340830) (lf 3326235)) (node (node (lf 88521223397517) (lf 78074720927756) (lf 88521223397517) (lf 88521223397517)) (lf 35738222026797) (lf 1044962122311188646) (lf 3359091)) (node (node (lf 1008911880453079192) (lf 103363622961166) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115691421857) (lf 13577380159482921549872) (lf 13423247412))) (node (node (node (lf 1089541) (lf 900825489059872796) (lf 1089541) (lf 1089541)) (node (lf 4094009381) (lf 127558113624156) (lf 4094009381) (lf 4094009381)) (lf 134155184283858) (lf 8658083937)) (node (node (lf 10268893331) (lf 1035953272043389028) (lf 10268893331) (lf 10268893331)) (node (lf 1387172460663054372) (lf 129754184122416) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 6510321697) (lf 3375413)) (node (node (lf 88521357615255) (lf 114358605185036) (lf 88521357615255) (lf 88521357615255)) (lf 68723570810925) (lf 136904835899561) (lf 16643981379)) (node (node (lf 125906229436579) (lf 127552879132686) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933595545760) (lf 8389566549) (lf 14228717652))) (node (node (node (lf 11208302727) (lf 9298275991627431346204) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 108861986488346) (lf 97318390243469) (lf 97318390243469)) (lf 8120967253) (lf 141304358772929)) (node (node (lf 101715631349897) (lf 5682227753418909384712) (lf 101715631349897) (lf 101715631349897)) (node (lf 104465954029718) (lf 129755660517446) (lf 104465954029718) (lf 104465954029718)) (lf 1013431976714698912) (lf 3162439)) (node (node (lf 7010483411371519295630) (lf 8560009903114404757516) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139100905971869) (lf 13429788191944845590572) (lf 13423050780)) (node (node (lf 6912598055) (lf 103364830920736) (lf 6912598055) (lf 6912598055)) (lf 126457260597382) (lf 140754200461544) (lf 139653010145376))) (node (node (node (lf 92919001325701) (lf 9150611973642008690728) (lf 92919001325701) (lf 92919001325701)) (node (lf 91277957943850287122137102) (lf 114359947362336) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 12839492372788973043740) (lf 3326217)) (node (node (lf 837756402579759250) (lf 130851011411976) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622825) (lf 129757942218856) (lf 16711622825) (lf 16711622825)) (lf 134705812644005) (lf 3195229)) (node (node (lf 10625756967207516225560) (lf 130851279847436) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 17114341567) (lf 7449976913) (lf 125355600674856)) (node (node (lf 57727112224777) (lf 103365904662576) (lf 57727112224777) (lf 57727112224777)) (lf 876635) (lf 114852675792889672658288700) (lf 1135017067461705752)))) (node (node (node (node (lf 286727) (lf 8264916049926136627228) (lf 286727) (lf 286727)) (node (lf 8560118005452542083208) (lf 1949806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 184724396580942) (lf 140204578824383)) (node (node (lf 10604372102) (lf 9150539925943575281722) (lf 10604372102) (lf 10604372102)) (node (lf 11215908654132681343016) (lf 120957285662756) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1843297) (lf 3277089)) (node (node (lf 121508719730843) (lf 8117206980551277395980) (lf 121508719730843) (lf 121508719730843)) (lf 33539064504349) (lf 7047274597) (lf 3449251)) (node (node (lf 15235063971) (lf 129751902421006) (lf 15235063971) (lf 15235063971)) (lf 106115557171377) (lf 2056437) (lf 13423296570))) (node (node (node (lf 9463472261) (lf 1008916278163537948) (lf 9463472261) (lf 9463472261)) (node (lf 7315365933) (lf 140752387571806) (lf 7315365933) (lf 7315365933)) (lf 122609976631495) (lf 70926889590881)) (node (node (lf 10671546515) (lf 8265105231896812109908) (lf 10671546515) (lf 10671546515)) (node (lf 103366442524836) (lf 8560280138883256778800) (lf 103366442524836) (lf 103366442524836)) (lf 8657838161) (lf 3359031)) (node (node (lf 88521357582479) (lf 130851279847436) (lf 88521357582479) (lf 88521357582479)) (lf 95509714830349899516968988) (lf 1117020816129196200) (lf 94568200896536)) (node (node (lf 125905424130181) (lf 8560280120191559106574) (lf 125905424130181) (lf 125905424130181)) (lf 581699) (lf 16712114405) (lf 16644636792))) (node (node (node (lf 13355835527) (lf 8412724190796216795166) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 129752707727386) (lf 103915460010125) (lf 103915460010125)) (lf 6376104027) (lf 1157564759124410560)) (node (node (lf 101165338640520) (lf 76974940848136) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120639541) (lf 127557308317776) (lf 8120639541) (lf 8120639541)) (lf 6913040483) (lf 3342663)) (node (node (lf 8191210140627843072142) (lf 8781388846397831544844) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9298023808194401632412) (lf 138554371768492) (lf 125354795368476)) (node (node (lf 15503532199) (lf 122056528871456) (lf 15503532199) (lf 15503532199)) (lf 128106595147913) (lf 140754200363192) (lf 139654620758136))) (node (node (node (lf 900803497552822404) (lf 9297969755648862617644) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458762415) (lf 129753110380576) (lf 131404458762415) (lf 131404458762415)) (lf 15101304989) (lf 3260685)) (node (node (lf 102265185853586) (lf 96766150443016) (lf 102265185853586) (lf 102265185853586)) (node (lf 4094124059) (lf 140753461313646) (lf 4094124059) (lf 4094124059)) (lf 1099005867797004452) (lf 3277151)) (node (node (lf 123705863954589) (lf 9445669791436188024844) (lf 123705863954589) (lf 123705863954589)) (lf 12819226783) (lf 8657952849) (lf 98967589650476)) (node (node (lf 92919941079177) (lf 127555160834096) (lf 92919941079177) (lf 92919941079177)) (lf 1712269) (lf 139105067180221) (lf 8265105198911463276568)))) (node (node (node (node (lf 9518817198302440767492) (lf 7084360458003596869660) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342130966160048162) (lf 127556637229126) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14295916691) (lf 1153061708313116862)) (node (node (lf 10403111059) (lf 9371954901322555981888) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544936) (lf 140748495257636) (lf 864788446912544936) (lf 864788446912544936)) (lf 53332690051105) (lf 3375401)) (node (node (lf 990895282651873420) (lf 9445372553860781031436) (lf 990895282651873420) (lf 990895282651873420)) (lf 68723570860061) (lf 7047274537) (lf 3391869)) (node (node (lf 55528894341157) (lf 87970459942926) (lf 55528894341157) (lf 55528894341157)) (lf 141300197728433) (lf 2056403) (lf 138550948364346))) (node (node (node (lf 1105927) (lf 8265096193911231774748) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 6936696432321592819738) (lf 59926672416805) (lf 59926672416805)) (lf 118211594469526) (lf 8658034785)) (node (node (lf 14429642887) (lf 9150611997831264501844) (lf 14429642887) (lf 14429642887)) (node (lf 516153) (lf 127555966140476) (lf 516153) (lf 516153)) (lf 141302345490653) (lf 3359035)) (node (node (lf 122608365609119) (lf 84671790792716) (lf 122608365609119) (lf 122608365609119)) (lf 139100906021045) (lf 909419) (lf 123155503644696)) (node (node (lf 6641602578041397330052) (lf 90170288537626) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12027736546106338197510) (lf 16443547829) (lf 125358553464916))) (node (node (node (lf 9740061028098481635332) (lf 1117002670025932840) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877763625100) (lf 90170691190816) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 53332555816989) (lf 3162371)) (node (node (lf 50031738724379) (lf 78074452492296) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 127558113624156) (lf 12953526453) (lf 12953526453)) (lf 126459139874978) (lf 3260747)) (node (node (lf 53328528793629) (lf 103363488743436) (lf 53328528793629) (lf 53328528793629)) (lf 4362592287) (lf 140203773452463) (lf 139648446742556)) (node (node (lf 15503581351) (lf 96768029491236) (lf 15503581351) (lf 15503581351)) (lf 1044949476249747592) (lf 16980598971) (lf 7895963151853741735960))) (node (node (node (lf 900812294652502148) (lf 1008916279237279788) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 855780697969049742) (lf 8560280130087163756576) (lf 855780697969049742) (lf 855780697969049742)) (lf 105785658228184424664186958) (lf 3211535)) (node (node (lf 51129505521691) (lf 108860778528776) (lf 51129505521691) (lf 51129505521691)) (node (lf 138001394393243) (lf 9445777915210640457808) (lf 138001394393243) (lf 138001394393243)) (lf 61029942616135) (lf 3457381)) (node (node (lf 106113677893785) (lf 8781641047976964751372) (lf 106113677893785) (lf 106113677893785)) (lf 35738221944865) (lf 7315726385) (lf 116559775957036)) (node (node (lf 101716705222821) (lf 114361826410556) (lf 101716705222821) (lf 101716705222821)) (lf 5436465223) (lf 141304224522429) (lf 6420223628153316507676)))) (node (node (node (node (lf 1204359) (lf 7084387479601361141788) (lf 1204359) (lf 1204359)) (node (lf 3288703013) (lf 127557308317776) (lf 3288703013) (lf 3288703013)) (lf 7852499029) (lf 70927023841345)) (node (node (lf 1677910035) (lf 1026943873765376096) (lf 1677910035) (lf 1677910035)) (node (lf 105564995944616) (lf 114361021104176) (lf 105564995944616) (lf 105564995944616)) (lf 70925010329681) (lf 3326251)) (node (node (lf 52229017165851) (lf 96766418878476) (lf 52229017165851) (lf 52229017165851)) (lf 35738221912093) (lf 66527500738601) (lf 3383707)) (node (node (lf 95119098552483) (lf 103363622961166) (lf 95119098552483) (lf 95119098552483)) (lf 141300197695649) (lf 8389599349) (lf 123158187999296))) (node (node (node (lf 4764803079) (lf 9371954881531346681884) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723173) (lf 96767358402586) (lf 59927477723173) (lf 59927477723173)) (lf 5839167513) (lf 141304359002337)) (node (node (lf 1677910025) (lf 9372063005305799114848) (lf 1677910025) (lf 1677910025)) (node (lf 1515671) (lf 8707908141265799938108) (lf 1515671) (lf 1515671)) (lf 141302345490593) (lf 3350935)) (node (node (lf 122606218076303) (lf 6936696424625011425292) (lf 122606218076303) (lf 122606218076303)) (lf 106115557138605) (lf 8389501035) (lf 94568469331996)) (node (node (lf 8412526040113556504708) (lf 120956614574106) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 127007083520135) (lf 13872528070710125199416) (lf 125359358771296))) (node (node (node (lf 1188972293469052934) (lf 8265105207707556298792) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 61026184060943) (lf 8117414157129253093408) (lf 61026184060943) (lf 61026184060943)) (lf 68725718556701) (lf 3383707)) (node (node (lf 87421711769747) (lf 108860778528776) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526441) (lf 127558247841886) (lf 12953526441) (lf 12953526441)) (lf 107598678076773038304280612) (lf 3211601)) (node (node (lf 53328528777241) (lf 120955675049996) (lf 53328528777241) (lf 53328528777241)) (lf 4228243487) (lf 139654017630382) (lf 95668786282536)) (node (node (lf 22542605918217) (lf 120957285662756) (lf 22542605918217) (lf 22542605918217)) (lf 745551) (lf 70926889492573) (lf 8264916047727113371672))) (node (node (node (lf 147337511141389) (lf 9150593961442522431532) (lf 147337511141389) (lf 147337511141389)) (node (lf 26941189365801) (lf 8707908125872637149216) (lf 26941189365801) (lf 26941189365801)) (lf 123710025162911) (lf 3162395)) (node (node (lf 33537319477261) (lf 129751499767816) (lf 33537319477261) (lf 33537319477261)) (lf 137451571470490) (lf 131407277777063) (lf 3285391)) (node (node (lf 864779649745649816) (lf 8781695091172493295628) (lf 864779649745649816) (lf 864779649745649816)) (lf 96718788228421268288241696) (lf 8657903697) (lf 138550008840236)) (node (node (lf 128105521160357) (lf 129754989428796) (lf 128105521160357) (lf 128105521160357)) (lf 6375989319) (lf 9335178535360133824700) (lf 8412471988117571960860))))) (node (node (node (node (node (lf 286725) (lf 7084324429206577840156) (lf 286725) (lf 286725)) (node (lf 6789194545579406164104) (lf 1818718) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7449731087) (lf 141304358887615)) (node (node (lf 1216014783430647814) (lf 954873084245606452) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3288703017) (lf 8117360116132747804708) (lf 3288703017) (lf 3288703017)) (lf 139653010940062) (lf 3440927)) (node (node (lf 103914654638235) (lf 6051171644292049518604) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026781) (lf 1071984270166769830) (lf 3252619)) (node (node (lf 1008911880453062808) (lf 1163278) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115691323553) (lf 13577380159482652917808) (lf 123157382692916))) (node (node (node (lf 872488965) (lf 8265006121918684200988) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 129757136912476) (lf 3020201997) (lf 3020201997)) (lf 16376365269) (lf 8658083905)) (node (node (lf 10671562903) (lf 1117018065336205412) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447589) (lf 130853695766576) (lf 103916265447589) (lf 103916265447589)) (lf 70925010313297) (lf 3391797)) (node (node (lf 88521357615247) (lf 120955675049996) (lf 88521357615247) (lf 88521357615247)) (lf 68723570810909) (lf 136904835670185) (lf 16912449603)) (node (node (lf 99517413531813) (lf 129751902421006) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933595480224) (lf 8389566517) (lf 14362935382))) (node (node (node (lf 13355786375) (lf 7822176178857304195102) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 120956614574106) (lf 130304007577765) (lf 130304007577765)) (lf 6510256153) (lf 141304224751841)) (node (node (lf 828750302635278472) (lf 6051162634893771505672) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515577) (lf 130855172161606) (lf 1515577) (lf 1515577)) (lf 1153045214564941984) (lf 3211591)) (node (node (lf 8191075032088930599054) (lf 6493992581253686394892) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905906333) (lf 16980484325) (lf 116558702215196)) (node (node (lf 11342766243) (lf 1310752) (lf 11342766243) (lf 11342766243)) (lf 126458200121478) (lf 1153058410180968632) (lf 126459138850916))) (node (node (node (lf 110511187370117) (lf 9150620980841263448104) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318524477583) (lf 120957017227296) (lf 97318524477583) (lf 97318524477583)) (lf 12839492374438441811996) (lf 3178765)) (node (node (lf 86871888846994) (lf 84671522357256) (lf 86871888846994) (lf 86871888846994)) (node (lf 16711622809) (lf 130857453863016) (lf 16711622809) (lf 16711622809)) (lf 134706081079461) (lf 3277149)) (node (node (lf 10625756967207516209176) (lf 140746884644876) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 12819325103) (lf 7449976881) (lf 126455112319016)) (node (node (lf 57727649128457) (lf 1441840) (lf 57727649128457) (lf 57727649128457)) (lf 1486246157188972610) (lf 114852675792889672121417788) (lf 7896161310237346398232)))) (node (node (node (node (lf 286739) (lf 9297933718055750565916) (lf 286739) (lf 286739)) (node (lf 8560118009301034123400) (lf 2097280) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15101206729) (lf 140203773386943)) (node (node (lf 11678113926) (lf 8265105220901695832128) (lf 11678113926) (lf 11678113926)) (node (lf 106114751783081) (lf 122056797306916) (lf 106114751783081) (lf 106114751783081)) (lf 6510338141) (lf 3326241)) (node (node (lf 103914654638221) (lf 8190993956846249820172) (lf 103914654638221) (lf 103914654638221)) (lf 68723570860085) (lf 66527500755045) (lf 3187075)) (node (node (lf 124255955353763) (lf 6936669404126758780942) (lf 124255955353763) (lf 124255955353763)) (lf 106115557171361) (lf 2007267) (lf 116560715481146))) (node (node (node (lf 11074084997) (lf 1026930676673052700) (lf 11074084997) (lf 11074084997)) (node (lf 7315234829) (lf 140753058660456) (lf 7315234829) (lf 7315234829)) (lf 118211661586583) (lf 70926889590849)) (node (node (lf 14429642899) (lf 8412679184486756958292) (lf 14429642899) (lf 14429642899)) (node (lf 134153036562613) (lf 8707854091473201627184) (lf 134153036562613) (lf 134153036562613)) (lf 6510223393) (lf 3408183)) (node (node (lf 122606352326807) (lf 140746884644876) (lf 122606352326807) (lf 122606352326807)) (lf 106115557187765) (lf 1117020815994978472) (lf 13423018008)) (node (node (lf 99517413499013) (lf 8707854072781503954958) (lf 99517413499013) (lf 99517413499013)) (lf 1630279) (lf 16712114357) (lf 16913072252))) (node (node (node (lf 13355901063) (lf 7822257249148155150376) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884133) (lf 130852219371546) (lf 130304812884133) (lf 130304812884133)) (lf 6241869851) (lf 1157564759124213952)) (node (node (lf 828750302635278472) (lf 8190984947447971807240) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543129) (lf 129756331606096) (lf 4362543129) (lf 4362543129)) (lf 7181492323) (lf 3162443)) (node (node (lf 8191210140077751713934) (lf 96766418878476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9298010295745849426076) (lf 1957999) (lf 126454307012636)) (node (node (lf 11745419427) (lf 127554087092256) (lf 11745419427) (lf 11745419427)) (lf 128107132035209) (lf 8523849851) (lf 139654889193596))) (node (node (node (lf 900812293645844612) (lf 7084387488397454164012) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403519221903) (lf 130852622024736) (lf 131403519221903) (lf 131403519221903)) (lf 139103322218653) (lf 3293453)) (node (node (lf 1286173) (lf 8117360100739585015816) (lf 1286173) (lf 1286173)) (node (lf 11585104751533025091610) (lf 8191345275000580702288) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1099008066820260004) (lf 3318163)) (node (node (lf 106113677910169) (lf 8191345237617185357836) (lf 106113677910169) (lf 106113677910169)) (lf 17114325167) (lf 7449747505) (lf 102266124582956)) (node (node (lf 128104447402149) (lf 129754184122416) (lf 128104447402149) (lf 128104447402149)) (lf 1941725) (lf 141304224719085) (lf 9150548914451132366872)))) (node (node (node (node (lf 1106053) (lf 900818891990007836) (lf 1106053) (lf 1106053)) (node (lf 1342130966965370924) (lf 129755660517446) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 14430134419) (lf 1148555359906676926)) (node (node (lf 14161207443) (lf 9298276011418640646208) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409704) (lf 8707854084876131860516) (lf 97318457409704) (lf 97318457409704)) (lf 6510338129) (lf 3162411)) (node (node (lf 990895282853224588) (lf 84671790792716) (lf 990895282853224588) (lf 990895282853224588)) (lf 35738221977645) (lf 66527500754985) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 90169483231246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197728417) (lf 1859795) (lf 13423345728))) (node (node (node (lf 1006706695) (lf 8265105201110486532124) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350157) (lf 8117288053041151606810) (lf 33538393350157) (lf 33538393350157)) (lf 122060220711062) (lf 8658034753)) (node (node (lf 7895918115861830975622) (lf 9150593984532266614870) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1396149973103722518) (lf 129754989428796) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 123710025212065) (lf 3522875)) (node (node (lf 87421577519247) (lf 8117261023746805940236) (lf 87421577519247) (lf 87421577519247)) (lf 103916399599773) (lf 876643) (lf 136349643374616)) (node (node (lf 8412526040113757855906) (lf 103364428267546) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 12027736550504384708614) (lf 16443416757) (lf 136353669906516))) (node (node (node (lf 1188963496369373188) (lf 7896161319033439420456) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1433647) (lf 96767761055776) (lf 1433647) (lf 1433647)) (lf 68725987057749) (lf 3318163)) (node (node (lf 10404368998033204142098) (lf 78074452492296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416622761) (lf 129757136912476) (lf 12416622761) (lf 12416622761)) (lf 1876069) (lf 3293515)) (node (node (lf 53328528793625) (lf 8117414146134136815628) (lf 53328528793625) (lf 53328528793625)) (lf 8523358271) (lf 17047609574) (lf 13423067166)) (node (node (lf 15503515783) (lf 103365099356196) (lf 15503515783) (lf 15503515783)) (lf 127556839325832) (lf 17114816699) (lf 8264898033328603856920))) (node (node (node (lf 1155085) (lf 8265096202707324796972) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 9445723845626832846880) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 105784551419033653416149022) (lf 3244303)) (node (node (lf 33537051025421) (lf 120955406614536) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528610971) (lf 8560289170271767347292) (lf 138001528610971) (lf 138001528610971)) (lf 13208364209916567371814) (lf 3408231)) (node (node (lf 123705863938201) (lf 9445723834631716569100) (lf 123705863938201) (lf 123705863938201)) (lf 70922862567457) (lf 8657936465) (lf 123156845821996)) (node (node (lf 97318121808009) (lf 120958896275516) (lf 97318121808009) (lf 97318121808009)) (lf 6376005711) (lf 139104664527037) (lf 7084306414808068325404)))) (node (node (node (node (lf 1335431) (lf 900822190524940316) (lf 1335431) (lf 1335431)) (node (lf 4094042157) (lf 129756331606096) (lf 4094042157) (lf 4094042157)) (lf 134155184283858) (lf 8658083961)) (node (node (lf 2080579607) (lf 1117015866312949856) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 120958090969136) (lf 1482805) (lf 1482805)) (lf 53332689952801) (lf 3440943)) (node (node (lf 52229017165839) (lf 103363488743436) (lf 52229017165839) (lf 52229017165839)) (lf 68723839311917) (lf 8121032745) (lf 11543273516)) (node (node (lf 99517145063587) (lf 108861181181966) (lf 99517145063587) (lf 99517145063587)) (lf 141300197630113) (lf 8121131109) (lf 136352327729216))) (node (node (node (lf 4764852231) (lf 8486529180390187106332) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 103364428267546) (lf 59926403915789) (lf 59926403915789)) (lf 8120967255) (lf 141304359002305)) (node (node (lf 31338296188937) (lf 9150621013826612281444) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564839) (lf 120959567364166) (lf 1564839) (lf 1564839)) (lf 141302345474209) (lf 3375425)) (node (node (lf 122608365592731) (lf 87970325725196) (lf 122608365592731) (lf 122608365592731)) (lf 106115557138589) (lf 8389501029) (lf 98966515908636)) (node (node (lf 8412526040113757855876) (lf 130852219371546) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 127008023044231) (lf 141303956283625) (lf 126458870415456))) (node (node (node (lf 1188972293469052932) (lf 9150548923247225389096) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3154436111) (lf 8191201133424225517600) (lf 3154436111) (lf 3154436111)) (lf 12839492374438441861204) (lf 3178761)) (node (node (lf 102815008792731) (lf 114358336749576) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 129757271130206) (lf 12953526425) (lf 12953526425)) (lf 128108474425509) (lf 3244369)) (node (node (lf 53330676293657) (lf 122055186694156) (lf 53330676293657) (lf 53330676293657)) (lf 12953575611) (lf 139654017630382) (lf 105564391079976)) (node (node (lf 26940786647049) (lf 127554355527716) (lf 26940786647049) (lf 26940786647049)) (lf 876623) (lf 70926889361469) (lf 9150359763266782461976))) (node (node (node (lf 1206988891270258692) (lf 9298167914032467279916) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 35737416622125) (lf 8781695102167609573408) (lf 35737416622125) (lf 35737416622125)) (lf 140202833862815) (lf 3195163)) (node (node (lf 51129505521677) (lf 130851011411976) (lf 51129505521677) (lf 51129505521677)) (lf 137451705688218) (lf 131407143526599) (lf 3375473)) (node (node (lf 1008894837821505688) (lf 8781713105571002810380) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 96718788228421268288176160) (lf 8657903665) (lf 123156980039726)) (node (node (lf 128104447385737) (lf 140750105870396) (lf 128104447385737) (lf 128104447385737)) (lf 7449731143) (lf 9445872510601273245884) (lf 8486258964412544385052))))) (node (node (node (node (node (lf 548869) (lf 900814493943431196) (lf 548869) (lf 548869)) (node (lf 8560118009301034123428) (lf 1900648) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1712209) (lf 141304358756543)) (node (node (lf 9961593105864873598982) (lf 1008916279774150708) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362477613) (lf 103365099356196) (lf 4362477613) (lf 4362477613)) (lf 1144037465621446814) (lf 3211553)) (node (node (lf 121506840682651) (lf 6936615359831718608908) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311931) (lf 1071983720075411622) (lf 3408249)) (node (node (lf 303139) (lf 120955809267726) (lf 303139) (lf 303139)) (lf 141300197744817) (lf 1007733) (lf 138550545711156))) (node (node (node (lf 2483101701) (lf 9298023790048298139676) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 140752253354076) (lf 7315234853) (lf 7315234853)) (lf 1761367) (lf 70927023611969)) (node (node (lf 10268893319) (lf 1117019164847833190) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025317) (lf 8117504237917893689392) (lf 134702591025317) (lf 134702591025317)) (lf 53332555735073) (lf 3473717)) (node (node (lf 105014166282395) (lf 127552744914956) (lf 105014166282395) (lf 105014166282395)) (lf 68723570745373) (lf 1117020816129425576) (lf 864785690951942188)) (node (node (lf 95119098552453) (lf 130851414065166) (lf 95119098552453) (lf 95119098552453)) (lf 9445602264933327044768) (lf 7852564533) (lf 15034024032))) (node (node (node (lf 10134610055) (lf 8264898036627138740254) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511117) (lf 122056126218266) (lf 103915728511117) (lf 103915728511117)) (lf 8120868889) (lf 141304224555201)) (node (node (lf 87971199107208) (lf 6493884492663606050824) (lf 87971199107208) (lf 87971199107208)) (node (lf 4362543157) (lf 140750776959046) (lf 4362543157) (lf 4362543157)) (lf 9445746397716005126304) (lf 3227975)) (node (node (lf 8191210140627843104918) (lf 90169349013516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 15906676909) (lf 117658213859356)) (node (node (lf 11745435815) (lf 114359947362336) (lf 11745435815) (lf 11745435815)) (lf 128107132035271) (lf 140754200461496) (lf 136354743648356))) (node (node (node (lf 110512261243017) (lf 6862999537914772619308) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221927) (lf 122056528871456) (lf 131403519221927) (lf 131403519221927)) (lf 15101305045) (lf 3195149)) (node (node (lf 102265185861787) (lf 87970057289736) (lf 102265185861787) (lf 102265185861787)) (node (lf 9150449853405299277976) (lf 140753058660456) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1099008067021611234) (lf 3342685)) (node (node (lf 88521357631641) (lf 8117504218126684389388) (lf 88521357631641) (lf 88521357631641)) (lf 12819325087) (lf 8657952873) (lf 136350717116456)) (node (node (lf 89464347826477860678582308) (lf 114361021104176) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1810641) (lf 114852675792886373586534460) (lf 8265096191712208519192)))) (node (node (node (node (lf 548883) (lf 7084333436405832597532) (lf 548883) (lf 548883)) (node (lf 8560118009301034107016) (lf 114362497499206) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15034097864) (lf 1153061709118554302)) (node (node (lf 11678236815) (lf 9150593972437638709312) (lf 11678236815) (lf 11678236815)) (node (lf 106114751766697) (lf 129753378816036) (lf 106114751766697) (lf 106114751766697)) (lf 53332690051153) (lf 3227941)) (node (node (lf 990879889489084556) (lf 8559928838321111941132) (lf 990879889489084556) (lf 990879889489084556)) (lf 33539064438813) (lf 57731273498665) (lf 3219847)) (node (node (lf 1351717) (lf 84671925010446) (lf 1351717) (lf 1351717)) (lf 141300197728441) (lf 2007251) (lf 123157785346106))) (node (node (node (lf 11074117765) (lf 1117002669220626460) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 130857722298476) (lf 33538393350181) (lf 33538393350181)) (lf 122609976533143) (lf 8658067553)) (node (node (lf 10671546503) (lf 9150548947436481200212) (lf 10671546503) (lf 10671546503)) (node (lf 134152768102564) (lf 108864268189756) (lf 134152768102564) (lf 134152768102564)) (lf 8657838113) (lf 3424567)) (node (node (lf 105014166282383) (lf 5903651734897633214476) (lf 105014166282383) (lf 105014166282383)) (lf 106115557187741) (lf 7449976939) (lf 116558433779736)) (node (node (lf 125906229502117) (lf 9445723835731228196878) (lf 125906229502117) (lf 125906229502117)) (lf 12027736550504854511682) (lf 16980549813) (lf 17047289982))) (node (node (node (lf 13356032135) (lf 1008916278968844328) (lf 13356032135) (lf 13356032135)) (node (lf 1062946280693858444) (lf 140747824168986) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6376087579) (lf 1157564758855778496)) (node (node (lf 101165808427144) (lf 8781280757807751200776) (lf 101165808427144) (lf 101165808427144)) (node (lf 3825541145) (lf 130855843250256) (lf 3825541145) (lf 3825541145)) (lf 15504023779) (lf 3195211)) (node (node (lf 1318945) (lf 8117360102938608271372) (lf 1318945) (lf 1318945)) (lf 9298023808193998979228) (lf 7449927727) (lf 136349911810076)) (node (node (lf 15503515811) (lf 129753110380576) (lf 15503515811) (lf 15503515811)) (lf 127557309112518) (lf 8389615675) (lf 8264843990133075312664))) (node (node (node (lf 7379454317793297612932) (lf 9297996777246626889772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 140748226822176) (lf 131403384938639) (lf 131403384938639)) (lf 1135030266232471708) (lf 3326221)) (node (node (lf 18143888236557) (lf 8191147077034557440008) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 9445723872015111913552) (lf 105016045559963) (lf 105016045559963)) (lf 1099008067021611172) (lf 3375461)) (node (node (lf 123705863954585) (lf 8560280119092047478796) (lf 123705863954585) (lf 123705863954585)) (lf 17114325151) (lf 8657936489) (lf 105564659515436)) (node (node (lf 97318121824393) (lf 140749300564016) (lf 97318121824393) (lf 97318121824393)) (lf 1810573) (lf 141304224719037) (lf 9150593950447406153752)))) (node (node (node (node (lf 1204357) (lf 8264952078723155656732) (lf 1204357) (lf 1204357)) (node (lf 1342130966965354530) (lf 120960238452816) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 117661972979858) (lf 2105473)) (node (node (lf 14161240211) (lf 9372062987713613070400) (lf 14161240211) (lf 14161240211)) (node (lf 105564995961004) (lf 103365904662576) (lf 105564995961004) (lf 105564995961004)) (lf 8657838175) (lf 3195179)) (node (node (lf 1302559) (lf 87970325725196) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 8121032805) (lf 3441021)) (node (node (lf 88255274378863047984037892) (lf 96766553096206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115288670369) (lf 137455329886418) (lf 116561118134336))) (node (node (node (lf 1543577607) (lf 9150593952646429409308) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 8560009910810986151962) (lf 59926672416781) (lf 59926672416781)) (lf 6510272597) (lf 8657838145)) (node (node (lf 1253401) (lf 9150611998930776129622) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 130854501072956) (lf 1564857) (lf 1564857)) (lf 141302345490641) (lf 3178813)) (node (node (lf 122606218076311) (lf 8559982881516640485388) (lf 122606218076311) (lf 122606218076311)) (lf 139100906021037) (lf 1007723) (lf 86871887822876)) (node (node (lf 8412490009117514285188) (lf 1261594) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 98531217821735768159698950) (lf 9298276040562678857908) (lf 138552693194836))) (node (node (node (lf 1188972292462395396) (lf 8265096200508301541416) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288719375) (lf 8560081971703559094304) (lf 3288719375) (lf 3288719375)) (lf 53332555767837) (lf 3416479)) (node (node (lf 10404369013426501156891) (lf 90169080578056) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416622745) (lf 130856648556636) (lf 12416622745) (lf 12416622745)) (lf 59930430971941) (lf 3342667)) (node (node (lf 53330676293663) (lf 8560136003903971360780) (lf 53330676293663) (lf 53330676293663)) (lf 4228341807) (lf 16040902830) (lf 136350046027806)) (node (node (lf 8486285992611741450374) (lf 1343524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1044949476249747592) (lf 139654890217658) (lf 900814493674995736))) (node (node (node (lf 147336437276676) (lf 9150539918246993887276) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071961176664227982) (lf 8560289137286418513952) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 105785658228184424395685918) (lf 3260687)) (node (node (lf 51129237069837) (lf 122054918258696) (lf 51129237069837) (lf 51129237069837)) (node (lf 104466222637210) (lf 9445732885811436437596) (lf 104466222637210) (lf 104466222637210)) (lf 131407277777123) (lf 3539303)) (node (node (lf 123708011454621) (lf 8560289126291302236172) (lf 123708011454621) (lf 123708011454621)) (lf 70922862469153) (lf 8657936433) (lf 125355869110316)) (node (node (lf 128104984289445) (lf 122058407919676) (lf 128104984289445) (lf 128104984289445)) (lf 7449747535) (lf 9445872513900345000124) (lf 900812294920142876)))) (node (node (node (node (lf 1335443) (lf 8264979100320919928860) (lf 1335443) (lf 1335443)) (node (lf 3288702989) (lf 140751448047696) (lf 3288702989) (lf 3288702989)) (lf 14765695186) (lf 70927023808609)) (node (node (lf 5838675991) (lf 1135030264822464608) (lf 5838675991) (lf 5838675991)) (node (lf 11363716799950966136868) (lf 122057602613296) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6510321745) (lf 3211569)) (node (node (lf 52228882915343) (lf 1146892) (lf 52228882915343) (lf 52228882915343)) (lf 68723839311901) (lf 128108608659657) (lf 14362001475)) (node (node (lf 125905424130211) (lf 120955809267726) (lf 125905424130211) (lf 125905424130211)) (lf 7121298999747529801888) (lf 8121131093) (lf 138551351017536))) (node (node (node (lf 9597689991) (lf 9150611967044938924060) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723149) (lf 8117414153830718210074) (lf 59927477723149) (lf 59927477723149)) (lf 6510272537) (lf 141304358969569)) (node (node (lf 2214797321) (lf 5239505895649074839560) (lf 2214797321) (lf 2214797321)) (node (lf 1564823) (lf 122059079008326) (lf 1564823) (lf 1564823)) (lf 141302345375905) (lf 3522881)) (node (node (lf 122606218043535) (lf 8117288045344570212364) (lf 122606218043535) (lf 122606218043535)) (lf 139101174472885) (lf 8389500973) (lf 102265050841116)) (node (node (lf 3154452519) (lf 140747824168986) (lf 3154452519) (lf 3154452519)) (lf 126458200129735) (lf 136905641238713) (lf 136354475212896))) (node (node (node (lf 92919001325703) (lf 9150593959243499175976) (lf 92919001325703) (lf 92919001325703)) (node (lf 4228243471) (lf 8560136014899087638560) (lf 4228243471) (lf 4228243471)) (lf 12839366271999406669852) (lf 3211529)) (node (node (lf 102814874558611) (lf 127552476479496) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 130856782774366) (lf 16711688377) (lf 16711688377)) (lf 130307497681061) (lf 3342673)) (node (node (lf 10625756950164884652056) (lf 127552744914956) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 12953575599) (lf 7449976937) (lf 13423149096)) (node (node (lf 57727649128485) (lf 129753378816036) (lf 57727649128485) (lf 57727649128485)) (lf 745539) (lf 68726792364093) (lf 900818891721572376))) (node (node (node (lf 94568470126724) (lf 7084387492795500675124) (lf 94568470126724) (lf 94568470126724)) (node (lf 3288719405) (lf 9445777888822361391136) (lf 3288719405) (lf 3288719405)) (lf 140202699579551) (lf 3277083)) (node (node (lf 51131384602653) (lf 140746616209416) (lf 51131384602653) (lf 51131384602653)) (lf 1548349) (lf 131407143297191) (lf 3482023)) (node (node (lf 8265006124671624773784) (lf 84671925010446) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 96718788228420168508112928) (lf 7047094321) (lf 102266661453876)) (node (node (lf 101716705222793) (lf 1622086) (lf 101716705222793) (lf 101716705222793)) (lf 5302181903) (lf 2089087) (lf 9150341751067296202780))))))
set_option maxRecDepth 524288 in
private def p21372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3608f8b610012020a0ffc4f9078507be0f781ff05851c2e01e83b08e0b012c04546ff806a199458b80848de7021400582128de300945f646c181fe2f4235dc4490fc90ede1d583b6875f0eac1d743b587560ed21d9c3ab07650ec61d583b08d6b1b0435a42b58e160ad234dc6bb0d351a0e35d86828cf31aec33c46cd8e1e1b32374c6ff0de51b5638a87128da71c5437846c78e0a1b1a329c70d0ca5004e38680128da31c3437443e58da60f92367c6d107c91b3636783e48d5f1b541f246538d9a0f9215ac6af0569004e3298012963f040c07246fb87fe2c7a291c4151701134629184d08dd71bec3754bfb88520f941d886cf0e1e1b125fcc26503ad022609280e50302006c0498385072e02245fbc26505852fd6136855697e70e5c5f7409f807a0eac32f86730d8a015402b8083010a0ec404f835b037e2fb25f7c04117dd2fc61c2826b05312fbe02182c297db2e3c02a8beb859e079a5f4c43b00a9198e35d866280e7080c038c071002a01ca5f3c3db17cb177c2304be380762e3a5f0c0bf094605920dec03b126906d60fd82c2803306f400c81b497bf0124137808c97bb04d416146b1856a1b04358467d8e1e19f25edc52d0a56133c2834bd3805a07f40de4a3f82762f4a498ca3f127624c40798954947f2f6c07780fd147d2f6e52d80f714652f6632f86678e1e199a5ebc37713f925fe4c380f912fd2f56222846297a7039451ac01b011519ee012867a927f199c387865f126b02fc02a492f925e03ec07880ff126924be49f810101f224ba49fc93f01ea28d230fc7a10f36187c3ce4bd187b617745e7c4a908c12f364918101142d2f2e0c0817d05ba0e825e4c64d0bf616a43274bc78976180c3264bc585ba01a25e1c5c10585035e17583db01ad2f0612a84f10ab51ade06c800d042d1ab635682b4865300740db40d78652035c58986b6977f02fc02d4bbd82362eee24c8bb9817e057a5dbc6e30db52ed616e8661873e0afc065405d8e0a198402dc05d0002016a5d9c0b703052ec615f839e975f19ac3458164975b071c13a4bab85ca0b0a5d4c03f01191a3635d868c974f00cc02a4ba582622e2e25d8b8a974718342424ba1805a030c0fc8072973f180c2ac4b9d8ba60be235cc70f0d712e6e16e839e97330954109466f8d7619ba345c6fb0d151b8e38786e2972f180c2598484972b00fc0454b93804a01e25c8c4f90aad19ee03b86650cce1c34387867b0cbe03540048056971f009402b467f8df619fa5c6c49f095a29925c5c60309092e261208290970f0e241cd82c295e3127c2568a7095df127c4cf46ed89562b62350c6ed0d412bb63018648892f125c5768495093e2bda576c49715de12345784497892e12ac2508aec970b04ac09782c297070b840664b81815a10c25a2c36916892dfe171820c96fb0b5c1564b7b830e1a3a5bcc0550ce319c4386865c829b0aec15b814c96ef00d45bac0790cce1c3c32f80548daf1b5c1f24b7380f2102c5b8c66f0d761b7a5b7c36705ed2db61b183a096d71c1433046f98e1e1be25b4c0d105d92d9e15d82b702852d960528143056e03225b1c2e30b892d86227811f01a92d7e15f83a68e372c4c33246758d8e1c1433a46bf8d7e1b0438c46b38e361aca5aec36b04e52d6e07b89b693f30d7c4fc46a5938a247c07789b68caf195c35282a0964b0b8c5a149f9838e0a34139469386da155a0f3c1e7056a2c9434946a9820227e232cc6590d512d6619f82d316af16bc1564b55823e26c2384c70b0e112d4e16982ac82932d1c3834145828a0afc0a44b5182be2d3e333870f0d0d2d364da80f713e92d2e2d785f68e07196435f465b8b5a0b642e245898cb61c0c2c44b49899e140a5a3c7150d492d162ea86108d57196c35582b4968716a42e24b4181fa26c235ec5b3055d0de635e8378967f03dc07789c8961717542cb485f8baa2c2a3eec0a301951f663ee84430fb117f605480ca83af06240eb45f9824e048c16144ef8bfa162c2fc42fb8ba60bea274c411086113462d587e88753073c2688500819f13a42c684ee818f033c15d80c6874b0ea415b83a490bb0d8c308438787320e1c16147ef85b6083434ec2bd0741172e16f85ca84c7098c15a869d0e161aba3f6c2e30b95109616d82e10305107e20f858f0849083e0558b0c8413082415c820e8fd30b8c2e447e78fce1fa43f684370fdd216617285ca8fd70b942e4443d887a217442f843710b110f621e885b0872215a21ec43d088621523f3c7e50fd610e43f347e5887a110c3f24b3d8b56170a59dc0b108fe0dbc59cc4310b26184234fc6670e1e1a7a34ac70d0d292cde33586e58df61b9234cc02703c6015a32ac6550d311a4637686908d2f1c3c34b4b35807a2cce12d808496232c4434b468f80521a3c03c4b3183ba2cbe01d8056965b14cc12c82129657007400c8b29840601b2593c2dd074d1b0e38686c2964b1c6c3554b2383ea01b2590c6950e1a199258fc03d01092c760fe806c961f0dbc2e88b0e96370f741094b198cca2c5e3868670962b03041614b138e1a19ea588c70f0ce51a3e0cb86690e0a1a3a587c47d0c761842586c1cb05852c2e1b482fc9613067c0d58020960f0b740b980c8960b074c28348658a1614644324b0383961402580c50b0996136a57fc0a908612bf610081f105852bee0cd81a70041) (ReplayFast.packedGroup 6 0x359e15f82b7019935963a7874508721d1a6b1c03507f234466888054993f005464f4b75806a00945ba4d618e9e110c3a44c9181d232440724d5f87e63576256840a9ab7007c0dc4d59893a102a6abc3ff0e1535561fc840a80bb01743344d53847201f26a8c4310d75353e18d8321061e21fa433c8670616200418088048617219c182830b10d1353601a8c2f00ad2aee11682291575352e1fa8495081521b627c855704e6012c21883c490cf200c433831710d921be6a5887110d60c044374d4b9a9621b418688689a970c1c18c88669a93029c051802099a70fe40424b79806a2de404248b58a3a1d8a386cb13162e100c38648b1815a00822dac5b5055d021e01e83ff010d22be2d08cd28cb3196438c48ab8d661c42429c03500ad1f9e02683c28d771f9c35d8853087e10ec4584853915e111445a46bb888e1aec22088aa8a3f147c5a4485190a2146428e88a490a3214c28b88509a8f045c241445f966e117a6a2c6db1a7d350e22583f50d99350601e83b29a7f127c2054d3d85c2082a69dc391052d041e08380e49a7304a424146f1824a022a13dc125172906fe012803516c2020c5c7805506b6027413d81bf0de134de29882169a6b00ec1d845258a4a1fa2699c021039a0b0a698c015003a06ea697c2711a5b04bc0474d2b879601140ff4d298c9e19342d487e886f7012c04643558c360d541bd4d2786862df2692c5d10c21348e014823d00f133fe1d58cfe9a43180c2ad4d1f81fa33e46804d1d86de1852044c1070111346e02383869a3312cc61a4b719a2e2dc46804d17804a345607e80769a1300946844d1387e606f625681bd1a2333f42054c2f985e1972069c6970cce14c411686cd00f601e40698005042d343e098808a9a1b04c40c04d0b822e2e5a684c0791a0f199c68386db08152c6658c8c4a9a0f00ec6834bb397660152683c6650cd21b0c5b58055087e0ec2682c39d0535340e33c86de9a03129c2054cff89e614bc3674cfd8cc61b7a67dc3f319f52dee1128b7a98fb2e7407541978cda199434886c30766144c28581968cbf0fcc0128c7d0cbd1b1e36386dc99f32dc403b465f8076197c3628cf899f700ec03b86650cd21b0c5b58cf98766144c5f14cf7889a1b3267ac13117a133ce098848499e3002c66c4cef85ae0322676cb1719c133ae33c86d699d310a423a4ce78a621b5c341869b19a90d5e1ab826299cb076414a4c7187fa31c209fc13f0115335666a80d499c714c43294ce1807a0ffc04146cf8d8e1b3a66fc6791925337629886cc99b7180c2aa4cd98a6208841094cd78a62084a645c0e91916039266ac00d04252cce2028b3288cb176c254846499a70b2c2dd4cd184c21bea667c5d506d2183a666c13b1729332e33c86e69993305458886fa998f10dc1d84cc5816210d2661c4010ca52fde0458bf7011933061378271058532fe01f8c06997b10ec0af4cbb827e05041614bf786d62fda65cc02d007e2c8a65bc415086531162498c44996b32cc0de4c25837a00ec1fd8429184932ce32f8667180932c62158416995f02dc0af4cad83460082655c2b7028d32a608d844f01a9329e2998212994b011c02482c289e70ff42794bdd82722f72651c71301d5328638984888cef113408c867701a9327e00e81b8993b2f640de4c9b885a105a64cc02d00d5325e02782c29927100c6494c95818e1ca2649c11d010532461b382f8991f00f41ff811901de32360418b1900ed322e1b38b9c9913078c5974c8785ae0332642c23100f131b62d68c6c987300b461c4c838b5a0ab2640c131172931fe5ef8b85172931f6333807898f706cc0db84e5055931e61d98c7784aa13c42ab4c75844a3052639c429076130562998187182919be33786d698e314cc3664c6f8b2a10c2636c2d90b8d31ae104875e98d3007c0db4c5f8462077462f8be298cf0b641564c65876619d437d4c638462077437acb9317b22e3a369cbd104da2f7c097812b170a2bf41cb829889b71bd436984da98c30d945ce4c5f97b22e4a62ec665162e31323d2c4290f49316e2f685968de719b43328655162e1bca5f6c24517d931666268c578ce6199c03d4c558cca01f2629c55709e20eca628c6510c9e313e2e88614989b095c37d4b1b96362d822fbc6390bed312e202826116c12c8659082129893022c02382c2988f16d45be4bed805a07d414a8bf10536099c58a8bec988b112c22f4b1581862c52621c42f016931063378076987f11d437586c8987b1b0c32e4c3b805e090c03f4c3983fa01a261bc655042530d6301848098670b0c618c0ab015e0082617cb17010519de33f8677010530b658882129857061c1094c298b2a13b21dfc4f9077d309e12b8c270ce60212613c6970a62095c36680110425309632e86c307613086610821298472fbc0344c218d361b5a60fc6150c9513760c584dc983b0e740bd4c1b873a060a60cc5930865305e1018298982b09841094c1383120082608c39d0531303e1f18460981b13fc0eb4c0b9626113406a800f0ca513ce27983b2980f00b46034c09806a0152603c1f500d130160128076980709b40464c0195fa0a625ffc4290e152ff609682c297e700d40414bed97e601a227bc2371725137626e84f709a52f46136808e96c300d404247e58096024238ac07900020212389c5d506d20be2387c25b0df5)) (q (ReplayFast.packedGroup 6 0x2f3e2ed8bce97d300ec5f4449981de33e223ac49908e932f621b8cbc9aff03bc0af4c7f807e394463f433186ba0cc45ce4ca981de35fc654437786ee0592734c1d30a0932a60778ca89ccf0e3c3274e6585a60b0a731c22d00f12c760168b1c849700bc1254e618016335a72fc4b5174539762a985269cb7045c3824e598b26369e21984888497092c6d34e5782622e5a72ac5df01f21182729cc47055a16bc2374e51805a030c7014e4f86be0e82726c25519ad392e29783fd0ca5392629783fd0d99391e12a8e269c8b13fc1e24e439962165a720c655185538fe30485d69c7b154c1e244db803e06ea265c4cb09b613d271dc189037138e606480689c6f107c35d4e358b2a139a259c6030966193a719c69719ad38c604980209b2b000c6ca4e2f85820ae40644e2d83f207ac1614475885211d2715c0a5058538a632a8e278a62089c615467f889a03e433f4e2586ca09d2711c01f036528d609d8a3501d506d60f681b49c43024c07541d789f6075a23ac11b089e11d270fc0f10cfd387601f804b07a92d06134808f06c20a5a59fcb3f168226ea656c1b11959386e00c8b59053531a600b8c68960b2c141e385008f8b1f1428887c6966f2cdc03e413f808e04fa70cc44d01ee118270bc091003603aa70ac391069d2fde0248bf69c2709a40474a79824a039a4e4c24514f1270e4e4810113851076208841c825f09a4097809094f329e41328269189238461cb8201053529e6046808f052a011c0978afc894b123c2528a78994f061c6534c4581fa3112707c3fd1a6938361368b9e9c17113c3294cc3889614cc6614e09807613ca703c1f31bfd37766ee846095ef12742588af69c0b04ec0454e0383f201a2700c131011d37fe15280189bfb0d2408282fc9bf7162c2c884ea98932e1462440af84da2fd46018559052a0a5c04780af06de0b6c5864dd181620b0a6dfc34901ba0d3a6d1c4f917e9082e14a829705b6082a6a7c3970535304e1fe8c1286ab186c1aa467781e619da38ac3f90e291c6e07b871a987f0fec61f4cdf87fe337a185cd4f061533ee1f98d009653009467d42cb879a2ca20a4c2cb0291310e25d8dbe87c318a46e8401180220f825ffc3ff17fd01360268c4296570f345954d41805a368a693c3ff1a812e2e0948b8a8b6b0b5c2da47cd8b5e349a3d0c7cb0f4218b43e64df987220a6a6fbc04507922c8a6fac6db1be712b46aa4df183fa01c26f7c44b08e91a4e34985549b4300b46d043e3879a01cc10183e3081d37b61f983b29bd70414177812701c52cd6094810501c919d601e83ff0cea2cd2591c02d164537a617285c69bcf1b6c6f14de59b520b0a6f1c3f91a7d33c636c8b170db61a5c12b8cf11ad92fa65f483b09bc30fd4247840a9ab30fd46ac4ddf801624d2356c6ad0cd137761ed840a9bb71ccc22087b89a130fcc6844dd984aa3392381c03b0e05351601d86650d861c0a67fcc0518e7199c6a2455187f234021f2c40301050ede214803d075614bc202844b091a1b5c1f286cd0cf21bac3628473076e15440424c13807a33fa52ec03f18051686118807c866f0cdc630446788ce107a0a4c5a1029222ba519c04f18251c0e1fd8c728847139c1f684228b9b02a406443558b9a1c0c1aa49319466047c52e45e38b9e178a497c92f1261375e2ce851b1bab0b442dd4dd38c6a27ba6e8c59b0a3a16ea150c5a505411c0e35f85e08b43168414f47018e061c026d0c1f5036d0f8e0bc829a842b18c41bf421186ca156206cc6951626085410883e3001a036238dc44d1b421c6c03d4dcf858209da659c025006a32cc02b4dcd85aa16cc0d482ae83ff0f1c0ff4dcb8b5a372a58dc665162e19b432a8b1a9b970b642e44c7987fe31e258ccb19180937262c884e69b8f00a46e2c22516e5370e116807c98b3087c62c4b6d85be19045b6466185ba05cc3304dc1824a28d458f4dbf8c0e04cc24246758cea13ca6dec7ab10b21fb40384ce9889633a26ddc0fd00f536e60158da69b6f040403d4c858052321201cc037007136d615281fb03651ab65b58bbe85570b5c15546578d5a169c32b4db3808a01b26d8c03d09e536be5618ae91b5b09b41bd4dab8b5a2df2617cc2f00a92ad64b0822915690ca600a83289913009c6444c3d87922cbe02283c284c70d44131468180762cbc61e84f287c30f7c00783e11b560bac3408655042d0436086824700fd36ae17580f901b136a6049812301c9369e086807e9b4b012c0ff4da383d606240d94da181ee03526cfcb3700f5367627284df0b2d366e0b587049b330b5c065470b87fe1c2a6cbc4ad017e358a63cc03d162e1b0c63c80848d5f06dc00c818b0552165a33fc53104560bac1f286af0cfe195406c800d1a6d337e5ff803d19be1b2a61fc03b085230fc1d84d95889a03cc06a4d9381fe124c2258be48e171b0c58b803d0e16020c6a3c4271a8d0ece01d83b29b2308dc03c4d8f843e01e26c6c02501fa32d26c5c08b0306011c0248b869b1316342114d8789c2152a6c2c1250e09360e07e8c4188c231043734d818856025c20b4d7f8e3601da6bec38b052535ee2f8854a9af30e2c6bbc1f3053535d607e845f88be01ea1abc357042d35ce09887049ae304ec3824c97809a325a6b7c0a5090500e601c86aa90f721ec22388749adb095c0424d6b80960f026b4c2dd0745) (q (ReplayFast.packedGroup 6 0x225a449c6350c66187444940a7814a029c04547c3892e1ee43df84390f61187e30f87c2903f0c24190881e9c6738cc3394ee98aea27f2511c08d06d6022a4e6c9cd144603f449344a9805a06dc16a8e2d17de38c20adc0f700ed0556012815b043205521bbc4a906ed1d7620a80ad01310f9601a83e48d6f1d74141875a8d37087c6dd46838d061a6c35b40d38cce398c00380d29d87012c1e14b2d800a2cb25b0c3f916c13a6e12281f709c2006272dc5c70a4d394e6818cd0943b28740424765844a1bd238ac5110a3a1d92148c2770521018e36d86d90cce2c5c38a405f80c6017c0104bd3817e1cca5dbcbb71a01271e12684e117a51e063c08789061a1e7a0adc3f9004a05444e3840b02b63012704c02502a914ee37183f9094e03cc22686cd0a7611826ecc6d91be533b61fc811917e619cc3718035094e03cc226867708c2003c29d86cc995333b43324a63804a365a50ecb170db234fa4e3c02507f219943348b1716d637620dec3f3037900260128ca901de002474d4827904e0c3440d49bd8e7e1cf41808740927f172435d4923822e2ee246ec6510c9a170430382c289c719ac3458e5b02bd0a9e15384e300310ac615883f1137a2822158cec30562248a331c2d71ca50ac6761812f11ba009401d82b11d86298c50d8e090cc61b2a158cec3025e23744e3802500760ac47618ec9143a08b449f8078938f3b0c4e34ee78276120a761c91f025e3b0c46c83fd037b00940de4ec39d86158c4e74ec38ad20ac47648a689c2f061c7138d3704aa0ba470b42b193ae0ac4500891f1d863b966838ec69aa704ec0724cbf86e20a6a340c0270d0132e622680f3179d29762b08ae08d03078c34049438756112c1e7c6cf0e050ac646c812f94ba0f3c1588cbf007e04bc65c8b14879f250c20382b10ac60f3c50449439aa60ac44a18ee38abe28226a9ca07056200b401f82cb14010ac61588a5d94ba282a637c0291aa5307e1f88a0887530ea40c68c6f07890ac61588c1f1dc30fa45044c2f985e01e2158c2b114023b6e2b48a069daf089c1168946983f0ac459cc55f140d0ac615883f114120ac401f802b059626f2158c2b1183e2ce44dec563140112f611f823d150d0ac660f8a09123e2ce4500803f1d7a357452e8c81025e3b0c1018ba904aa099458a827b097a0ac44de44bd807e04bc1328b1504aa35747618a5d170a12f44dec9bd13e135761148225150d307e48f8ec31aba307c5004c2f8cce30ba761c91f1ad300a44eb4d5d87ee27146ae86db0cce01e411289d6997307d465f82651db53076123829485630e741584af795ee04540724943983a2e521e7cec9048a32e41e7837b04ca09a47618d6881e3255c07889429d2f0d3c653cdbf021d307e1e68ed6983b32fc0fa8245014a3b4414d49e1824a3a5a4dec9bd183e01f4336865513c112f660e8c1b097a044a4dec0d9137927862b58ca713c1307e07a89bf0ad626f2158c5c105ce0ac42c585af183d2d365a680f5020226ea761cec31dc232fa6b4c1f51d8632fc1328d689dc30f3c38280a51af20b0a6b4c3cf0e0a02946b44edf814a051a76ec0eb01ca041417c4edb807e02440b682989db316542804ed7975209941f48b95197229741018071081e02947568bdb09da35ac2c78ed588f610c257bc0eb01ca0cbc19a829a904b129c57b461b904a20e430d883a9da70c644064ed185ba0322767c0eb02251d4e3a086250ea53b360f981e9058537262c58dc89d9701141e483c09d9309147614d339a6607441614ec7844a01e2762c0fd13e93b0e0fb84e11c36361a75fc2b91d7d0cce00c8c6906653b0605f89ce9d7f0adc13b45f98bf2039275ec203049237e275dc1370585341e1f98d069d731eac223872c9d6f09246bd4eb586ba0a62759c255185530be36d8d5c8cc7198c49a415b82a6056c6174dd990a637645b04eb1806a214c1fc8dd901093abe08e8ce09d5b0b940644d69852a0a6c1af83871ad116ae63685c70b5606e2755c3630ab13a8e1338ea29beb199c6fa4ea9896e103a753cdbf1d4b0bf41a44db3879236ca751c26b0585153e37d854f1a4d3a8607480970b2d3a7e57e82949d3b0e2c14c4e9b927e01da5fcc04b03d213fc5fc4ddd894e177c6ee4ddf9bbe084a0aac0790cce1b6c3328b1707f22ddc5f981551aa93a6670786c30cc9075e02481d68c4f0e4c149415187f21b6c36c86dd0cce2c5c5b58c0517e6054460446218ce6199c731461f8bfe187c31086270f7d305e1ce8c169d2f04140bd47e998a234a43f4858b0c292bce2b18af29c0f09047034b39879a2e54039816f081d1f9e27c83bf0fce15543498b389d2b100c3294e9384aa1bca748c4790aa93a3e08b80e695e7157c2b08af29d1b16cc5be4e8b80360f02744cc97085e0f12354c6a9144530be01a8c2e9d0f0114034445d889611720dfcb1716d606fa199c33301d13a160808a269d072c5c625432b86e20caa73cc4b91cf13a0625c840e9cd70e447354e7f845a2e4a73dce7b030930361338c0c9cfb302c3324e7b814a060273cc12d030602a42414e7786321daa73ac3cd1cdd39ce6d48afc9ce30984379c6f300f139be25f840e9cc301e433686650caa2c5c73080849cdb0f2c6d94c23962a308a735c2410535315627185af003113b6296852b099e13b206cc2eb01ea036462a4cf981fa) (ReplayFast.packedGroup 6 0x311c28883a502f205cc3a28c6d1ac11d1e221874e8a230b5c5c380c88a17142c288451385ae14b42894663892a2bc2289c0ed1cca0d844308513018a17cc6238b590b3e039c0768663055620e40f483f107d600bc03f81a1011e008401988a48b3f03b43a3859e914b12144f489bb142e28844c38a25089e0fe461348a388861f22430c35f1cc92106045827281b308a406c483985ae2182414c2d70a5920260278e448e2b18a441c40c585ae032c38a82d7055a163c04c85b3018a0aac032806101920e1445181a100411c5616b871501911f1609789a28e2b17cc0b6817301cd181e49b895701f225ba296c179019114ae0c481b683d32d34452891c83a303b407341af908227c2078c0f502022942071c4050a5e39c2062c2ab16fa16b40f480c5035e2c1c61d80e302f2181a071cb7d0b5a0b5c0d780c503d21f141c28ecd01c62a5406540e3988e17cc0f48b7d0b5e16b406281af0f8a05b41c28e65073a2c1c2c580b701c60744591852b114e03c2295c60f04ce14b20e8c5f316fa16cc2d785ad160e311c0f480c5035e1f140b680e3070a3994766839d081e163405b804303a21c5419482450a5a14aa3e2cb071876181e4e6874281e320ec51640c583d217cc16b81af160e198c61d8179018a04bc0fa8a950f8a039407887428a5b30ec2898ecd0c0e0a5410c852d15a624dc4ab80f9105114ae0d7855b187614ac55d8e650c0e14b640488f88a5725e4579897a835f07dc296852b035e22bc14a48b593f63ba44f940f1916a03c449b48b5916a290407d8a36916b03d40778a5e907720e43178619107520e64218633107120a6414883108aa20aa453ca4915a603e455941e98a12372c0f447c586c2229a38ac1d51cca140c1c280451acd144e1b18e6483d31c541558513052a07a40d788b50f891c563e285130e2a22be1af81d31cc9229e07481428f8b07a45be85b30f8d144e15581f5190e0aac0d481e905ae0e1458687c483d30aac28981e9114e0e141bf48a78a2622bc155450b8a16145c45348af83ea321a289c51319dd219611589528a2713542f9838502da05cc073851310c922965a6891501f22492289c2ab05ae06840d685131cca0754430802090cb135443282aa91470b5c0658b1503123682432c38505ae39940c48da101952186156858f013121060808a02903f3a144964511914a1444451450f9082143c3ff451390c2219428988bc90132dd44d1474788b611643d847298092022a303c04904ca02422f9c2d706ba0ab42c582f88b77167c3a484550e89167e3a887b708ae1f0229dc573140d13ae2758aa50ac62a6a275c5790aca2b3a0e4c80b101a115440441c5839207120a8c02502a1133e0148b72894311345ea8e1888d312842ed8e18883b00f41ff8c648777345c07e8bae85a30fe408c86770106003c29d867283971d3c0e586070e9507160e2802083971d3c0e5873905a2207c28e87510e7a16ec2d7859f0e8a0eec2da841c87770eec16b872908921d24234841e87771ce40d7873b050a2d6414d89ef0b5e0ab42f9841e83971d3c6e6873d115e142428887430e9a072c5a484cf07720eec3a38d65088216c439484eb05c2019c3ee8b08883b1ca422484410e921d1c234841c8c0f167428b85ba88db181c1b58484886b1c14045804708690d06236834109dd014e0138052915722ac55581dd120122ae0ef81e311d91be61758a488a871b8c37c8542910314c4438c3fb1285218e2ca8d888a27144c43148618a3a144428b886090d724c44c846e785ee0d9475a46838d061b9a434c0251849179e01d8d10863f09c40484317862e0c7c193832111050c7e18b8871064a21a218bc31b063e0c5c43545e591560bb22c3c5e50b0e179a1bfc2d505850df61b68c4e85670dfc159837c86230c44184832306422082188c31110220c9c440431186220c3c40c487f86460c4443f4d0386060c7418a8880992735646818c929663009c59841d783da075a252c4a7094931c61208d78960b074c58244df875631c2269c4df09a50a9e0fd82a6996f04cc72f43e1848a361a168c2d107c102b60568cb6813f0ffc04f4c278442309a22fc4a308bd341e0128d0718093bee3898486994304a40818ca101cd3be601e860318cb15642aa825509e23192363c3f90d8d3bde1e3840e9deb2f7c6978c489c970eac7254c0b81ee101408c8c0b0cca345400080030ced379e3338de69d3f095460b4b1d808a2c7227ec0251a0d134e0c584fd09a52d06601804704da2d0474f4ef3804e365a68dcc0317be346a688c3f31a213bc6349827296ef00941168b769ce308b473847778ef614f43bb4eef8e161992776c4330b2a140a775c3eb123d351e2ff8472810f021c6a38d5696b72d6c5014a95802e006c0364895846208dc54a47a1944609d2312c35f06d6060a30ec7a10c3a189430c889495ff165457f4e61847a08dc54146c7892a102c3638bfe982309b46084e25846e095c730454f8ce61b142a74d919c0a04ec51a80491c4a023a083c129020d327609d8484981f248c3f24a97804a32746c848bb81ee301244bc3f71a7d224e012807c90cf04646704543981e150a40fc51d115d206e40d823504622a1a40dca9704722a0a185c8670616206c40883031025206e18a83091035205e40f88168c6f224c31b888f0c4a22ea31bc6230c6e)))) (q (q (ReplayFast.packedGroup 6 0x29441e4647863a21fa23ac3fb08e9144617285fc86830b7c288426f8c8e0d020ebc26f03ad027e012809e956b0ffc77c4aad844e385a2d8c2bb1d1114fe203849688f70eac72444238b62108a0a3c47b028d0de629f8378954b0cd43894a8593e226dc07a891e94bf28244f28579140128de2b78a0c9443089c5414a1986be3aaa50bc56114151b5e34686d693d315dc50449cd9dae28224e1c9c30ade15d456549c395c615ec5664865956a08b443249bb8a2628224c8cb5b123d206e54e8257133d1a7615c869c8b7316e4506429f858e0a7a117c81b12a625341178946930f00945c98667013d25e659b846092af0ffc1094955889a392a4a4c02516f1250e18089fc927731e436c493998f237620d0c1a1035a0082413c2bb16bd2086413830106322082400c8011da6201249bc41f082d24c6082891d8252039a48ac8bd192123b63058558917b025c6ce48b382463882458c02d11b122be2708926915b124450c47d98af627ba35fc7d90d7e03ec07f8924914f3ae43d147698eb20a043b448a58dfe278a451c26b173d21de201844b184d2136170884c8d6f0dc414486b68fb3270c48b44498fb21114224887690c3088449c46bf8d7e3b1443089548d7f270c49d46ab808238c22c3c2dd06be1acc16180a909110d861b0835f011d14fe04e83530d550e860588ed4842b14fc14382150d7e161a02fc2e11a92017c065428f85b60a3c1d0489585b60a3c1cf41938a2e064c0a441918a3a06440a4488b992e0f1243ecca501210a8616482a086770b4c19d83a090f3074c16148758aaa074c2ac486181fe247211bc029047201e2109c23704ae389429880050002084c5888d6c861b0c34400484d838e1aca425c24d0a9521261fc8b72908f0e545e3484580f2199c36d8d4a82970aec15b814a90870b4c16d81b8857b0af415b820c907b0d840a54839804e344a41ac261044e3322209c52f07f208b413086f3000a00042098cd690533b3414c47fd808a0f2c03747f788560f123dbc2870e811ece51181468787013c27f83c28f27127c5b9478d9a9203223abc23d17251d1e0a3874586de156238cc21f165a363a38bc3d91ad51c562f585968e13130c5cf84c88dff1ce436ac2890e8118e631c8d248d7b0b7c2e246b586d630ca359c36b1c550a7e2d28319053d16b62d68c6685b303745b742af8b5a0b6415740b3816622c2315c2031cd917ce1ce8bc68bcb14bc43845e38a2e1eaa2ddc8ad088222ca2dac52f080a1b5a2d9c1f70031168e130859f80520894379459b9c5219b22cccb170db237822a0c3cd1d01072601a81c88a5b31d45888c4a8a57095428dc6ff1725124e2498dee88df0d140c2442186020522209cb1119a5072658b8cd2818b095466940658f0e0c043c940619b3220a403280c5067a0cfc16b8cef07061af46e681b10392104c030852a882711bc2d98421082632b20e4c41f018a0cf4677882907220cfc0e4851b062627a221ec833106a10e441b41c985ae0314196833d19de05b41c180650d7a068c0d881c9105214b46e6843c8a5b2fbc01080e70eb9146e062833b1052072428d452b97de01b228dc2850a351456417851d0fed144e110822d12990aae1558715106d0aae155862f1085086e10d821f044a2a12288c3630c820e9a22dc0d1123d116659f835986b22492032cd99018a0cec03285b505ae115c28880c888af00b428a4443805e01fa1acc91701e62452119c02b00fd034650180fd1389019641481c9018a0cec28d80c5067a0cfc18981c900ca031419f87a70f5a03442a084430f8d034628980d1144907262d680c505ae0722032c0c505ae01942d681c98b32171a032c065018a0cec19e833f05ae08cc29681c884670194119851301a2031419d833f06b21ddc55640659b3208cc41484570a260344062833b067a019403f8359155a08b44a7435985ae0d62221c4430f65115e062833d067e0c4a119c2d70466032a0e4c1c908b2115c43e445988b6116443a4233818a33bc1c1833b00ce0194119852b1cc908ce062833b19de36e40bc851301a20cf419f851b062622541194599872a0322119c9710466252222bc45710f1146e3ba877908861dca289c8291b32031419e833f08de16d419d802d0a2614560f5852a8a270314677851187062c521acc0c507220322189c59f0b750bb651380f712590aae31587508437253c10d894881a3031419f833b0a95031616b8511018a0aac0f580ca818b2d6416b8c8301a20bb42f9879105ae031428882bd073e05e42f984430f1d0bb606882d7018a144415e839f02f2144c1d0861702da0bb422d85a30626173c28d87170e221c2435982ad0b660d6428a8443108e375c4254515818a0b5c28882bd073e05b43ab435986b22da2176c2d7018a144415e839f02f21f0445180d1988e1edc16b80c50a220af41cf8179188e1ec428982d7018a144415e83a10c2e0e7c0b685f3188e116428a884911160d6406883130b9e0bb435a8719055a166428d45158a26116416b80c50a220af41d08617073e05b42f98c470b36145428e861708b2166c6ea87070daa1e3428dc3130bc51456422884d06b2034418985cf0bca178a289cdab018a144416b82bd073e05cc0bc8c470a261d22287c5150a1e20fa28ac5150ff614343fe45158a2a146c41e45138e8e1d12288c513018a) (q (ReplayFast.packedGroup 6 0x27b234ac3ef14060fc441a89c5136e11341f98d010d2a1b6a41ac9b70bce0fc41d583f31072092c41a8a0890730fcc1d589d71412158c05088d90056043441ac67f13e10286505814f0ae2281c36980a113091b7e55a8a928d730254716469587563374504468d8afe279227ac4f51bc116ce4d5812f1201150e7598e0089ab15c44d243758afe265a195c57f15450b46306813309110ac66408ad0853b15b45174259825e240a07fc28513c9016e02b805b123e1a3415889c5183e09645038243094e0b4407f822b1bc6177c0fb86db0db21ae42a18b1709aa1bec2d98255053a0cac14942d19bc60b440fb8243005e1b6458b86fb19c2095408b829313e2042407380e5065a388a168ccfb03ee090c01e82d10db22c5c37d8255147a189c1ba468d8562271460f825907e633ec67889e484b30ac44e285e707e6096468086d90d86268c601826d0066314a12cc2591309179e60f85298af22792158c9c512722b4c60f8c87133e09661218b4080b7070402d805707e6271412c82b112de25ec625890e85630ac44be897116222442158c3f3138a3b241588d010db22c5c4818cd1189a2542158c9730ada253a12cc259138a0fc45178cfb0db22c5c668898a84b327141f88af9188e26b202dc05b04b2101c4b182b1184911d61268d7a84b3271412c8c1f075633ec36c84751986281223accfb0db60fcc1d58c9115bd0f461f88ae884b311d405cc56315ad016e02b891f00b602e412c8407056204bc4714259880e13aa05cc05b138a0f4467d86db0d2e02e46898005141609644f240b9880e02e21e8c3f3138a101c2568d1308162b5c00286db05621a5c12c8a9c80b7281c4e284ad07e6016c1f88475081623ec36f8ccd172a00fc3468a4b022e30e40798cae80b7271405f8a0900a2101c1e884e1140633ec36c86dd0d862dac6f6805b09e20764294447587e22b5202bc057123d0dd62ba8a4e86af323447d4321982a279211dc3ed13bd07062b18a0a80af0fbc02b40bd97ae27bc1ba89e281730ac4505405780ae1a545f580570642309c11d80b9106a24aa05cc5631295015e613823b1212309c11d8057064204bc2bc894c80af2714613823b00ae22fc41c890480af271434a8321184e08ec1f983ab00ae15e445a826d0172231468086db0db21a5c36881c1017a230a0e0c6e301e6113423a8bcf119a2e7c46840bd817a324446640bd82762ab205cccfb0db21b0c6f684f117e9015e2538407118e09e415888cf129600ec67d80270db61b6436e85e70d2e1b0c5b580bd017237b402b81c106ad231e2bc88b5918e20e44a24695984e08ec4ad4321984e08ec4b0426f9d5a2f6a11dca090d2a313c4e2826f13ba0c8452488b5134615e45508233156608ec6328adb0aea158c5738ae50c0614c46334321916a0c844d148b5825e15e4550426f9412271434a8c4f175215e44eb826f144222d42ba856318ca281411d85311416320c5064a21821208cc51081871bc61b6c36c8697162e34dc67082e91d1d22d65d48407106a089c2988ab718ae27dc64188b484df27145d4803d05a228ec5db8a3d047620d42988a4d0aea293c6418c57148d01fe03f87750ef609bc14d4bb78406271401e82d1048e0a6c2ba8393149d2ea61f98579199230746658ba9132e08cc4cd8bb71b252ea622583f3075604bc51081870a62308412a8ba89997332460e8985025e333454f4c1d99960fcc1d58997131e080c2268187044e14c470f8c211336095460e4ccb87e60eac097803f147603cc226808b022e2ea412a8a2119cd33264ca8ca5825e2a0a648c44b19b908ce1238109046532364d2812f15451a564e28c8d144a276c2ba8563044e14c456b869519be2b4234acad90c061a546ec4c8d989e2b544cf812f190f15e454e4c4f938a313c46c4c838c06319e6f186950db131967578ccb1b25315e1f983ab089633ac757425984b23362627c83913ad312e7298d00988f394c6af4c2787e2247a1d7c44b085211cc1d785ff09e21552612c56d12992f5e1b98bd6982b16045064c0987e61e4a0cbc02907e6061c112819700f12fee24a8b7297df0fcc03c8b730cca122c3854beb9276378a267c49f099d182e30585d697cb180c2614bd5894a29d25e0c22518552ec61268d86975f02546ce471980f6199c36d8bae8def199c34b87188d63095406c42238446305234ac6950d8630ac5e08d268d0b313458b86d91bc513d638686d8899b112c24784608023004433f435b84023a72050c0a1175d0ad60138ee48243089432f40a1804e00ec1f983ab0db61b6436e8b170d862dac37d8ce11bda34d402b81c306b602840f082b50d621a1437b84f5099a1b346a1844d024121f665d887c975f0fcc69f4b798e06299a5b4c0250f250d5e0c382270a620d5c7134b5f804a24f25a6ccfd1bc12d260808be4813b00d41fc86d90dba2c5c5b580850106214c604825f04ba02745f546778b921942192c5c90c910c8601e82d0823f047c20180f71919000e01e83ff0cee000c64741d5864a0c843bd41cf839e07540104b3786da34ca596c3ab08962fea433c0ef18ae219a593c0fb047e01ea591c1c70aad2c467298de28cb30aec5d8429f8b4a0a7c32c85e0923724a4110891a95e727e42ac45f78ba216a42fb4af1825207a2567c179164d2aee15d82c1041921fe1b28840907b) (ReplayFast.packedGroup 6 0x19942ba83d31419171e22981b70402062c4f88df5164d141e1d989a0836f08040c581b708a6015c12081f5045a14c428382550c4e15d4506450784020fcc37986fb000a30b2259c571140d114e22981b688bb379c03b41cf839e141a0dbc529031728241d6805708ba15340c5845d0ada27920c5cedb048a04bc0fa802d09c23a6c1f081b708ae31545ac818b0526141c13b8527056e16b475b85c688bb11745048a0b07da12ca25ac57b135112ce229805717da280c4e2893b0aa111c63d0808c88bb28241f6845c80c7095c031445d9412279450584b508ba12cc2c0847115b112ce10084b318b216ce08089f08967015c27081fd040209344e38bb106860ccc5ad8c5888bb12cc10083f31406117468044b3938a015c2598a0a896b1a3450344b398fe261222ec6db0cce279434d8a0287af09b40eb81f717120e2c1c0887c876732dc1ce8d19172e12cc09685c11d46374427d8d2084b3123c22e4197889a3952090c0171ab5015e02b81211035015e02b81971912197458b83d70df609541f986c3076613c42ab825887af065c02b83f3191219743618d35084e0ecc2788b6b0dba048402d82590e0634fc2bd83d717ea24344858d1912250f5e02b819700a20eb4203850907ae078c635425980ae065c34084b4832f0fcc0cb849f08161b642d98c7904b116ce02b819707e6127c20586d90d8609646d884b580b60484495425984b204842f342598242015c02d8909025e08ee2bf894c832f048402d88cb032e09641f6812100ae016c11d89730af625d455a86c712d909660cb84b500b6048412c44b58242015c02d857f07da253a1e9c4bb0e15065e0cb805b024224a211dc56900ad065e2b880568243275c02b81210476065a1abcd291a09065e02b83570af60f4c0cb83ed11ea2b64097899f08e31b1c55a8ad088a704bc4c241978ad223f40978197134d0f4e02b83570afe114a1abc0570afe00a42b88ec707e6199433386c30db6102c1ab848b17fe0f4a229c3ed15390f4e3858adc856b087c5414197807a065a02bc0570403016c48f409f88a6102a044c667013d015e4eb80890402089402b8029056a302445a8bef15e90ad66048d090b650ac61248d3a8477089411d420180ae0f4c15a8029044a0ac446189c483e307c4100887c87a7022401480570d0a27141e982b500520fcc238812f044a1b7a238c029133e235424f8ebd16e608e44cd43d3919e00a413c83f306ae0f4c11e812f15de2dca1e9c8d511f6158c4634089844a02243c989c4811312d4462802900ae08941f9807916e619942458b170d8611c420383ad13461f1404483d311f21dc401d86f50492076455986e70df21e2a25ac8c500ae00a42038ae3047a348c2b1866515ca270c58b86c315ce11c44d187c51806304447c8033096911c61f98b7319c22fbc6ab847115b5231602b88c5056a00a411288c387e601e45b98665162e1b0c37d8ce11aae095423888c3182e12ac5f78ae091870fcc5b980790cca2c5c67086c31aae11c446148c587da015c46282b51199233e02d89cd1a112336369812f11c204bc2b188e2918f1b4c47e48c580ae0ad446a820304f200a464688c5047a15d45f888b5135226841ce8c171a3212cc5cb82670b823742462c9a70ac626923c9c02905611a1611282b187e630ba02bc9e50ada015c505423b8052302202bc3f300ae0ac411d8a8300521e4c54e83ed1546398434288b516e62a7c2568c8113891e4e54183af80520eba342c02907e608f468488b516e615d447784ad13de395c4e243af893e371211dc2b10476265a158c05707e623141d7802904620ac434288b50af22dcc25689c519020fb456e468587da15e434242b180ae0ebc1188c5f005223141f986df116a2dcc24f82b117191b7e1f9879311e90ebe02b88c5075e0fb446343af87e62a2c24f840b0db61b6433386c30da21b7c1d78a8d19021a6c4e248c78af22a3a36fca8b093e0fcc36f88e8918b015c11d83f3132a00a4118857916e6269424f83ed133d22d61f98bfa80af08ec02d80571212251c4a688b5118a256a45ac05b07e6127c20586d90dba1b445b58b31119632045ca895d022e33a241ac4271a8d1b7e012821f16e51a165478c5f11f512d60ec86f484771a1446388b504760fb4551423b896a27146f986db0cce321411d44b5906a12d438585810cca321436f48358d8e20d454648b5918e398436388b515062a7c0148bee916b22d4463c68500b62534462c57907da2582461cbef11ed206e02d89188d0b2fac342803d01020fcc54e8a8b190a199458b881b010922d61f98212907336dc543468580b6253402d868512b520d662e8c848d2b379c69145e79182016e1f7805a865714a45044107820e12d409480e7015a3bea14ec4c70f4d07060818c3a80b7307c2f3805b00ea0eb40e08c3b02061a52119c09701d5028638980e680b7280c05083f3046609e44eb805b053a271468086dd16d632241f8857106ad0a76050829d0d2908ce02d85710465016e050869500ea0eb402d829d9b822612050c0a1183d08ce1f8832a814301d41d680a1038315c402d40a1983e070414e89d701422fac34a810311ea08cc363841d15a21c4c48e40a194061534050429d93ca15e441a883907e20a7241cc3f113da1a541f8858118f21b645128a311bc22e2c514483587e2))) (q (ReplayFast.packedGroup 6 0x133e41a83c4847703141188dad047511761ee8c36818b08c4062827a8837180c25d839d1a52213a062c90907f200d420d895d018a257c5c8841d84aa2872062c0350d3215ec32e8965162e03145cf441b806a0fe40cc895f172209542cc808484f7018c46042318462022450842318836117420e827b093e018c2678089153232143368655046207740148b730dea16041ee800b157e2b1c5cc8b9e84f709ec22e441d8052171c2f3826d0ab22fd404485290da613ec4e284a71a2a19ac3728abf1c1a183456381f110fa1894557841d0bba38645214625849235f22f3c5c701122afc706857b158d171e01483f5091e2dcc10c80ae8a53022450944cf8112236a20dc0890836248224cc0350ec9106e04485c68833123c6e2427b891e0fd46e34201806a1a620cccb4d0d31018e500819900c632941008d2b0afe2772100c08913b206661f8891f0a52018c07a827b005234ac29c8499190a08c433386db0afe29240778d59095a2b6c1f68ad3089a16041008c4115ce106c20c8199173d1266695812f154200a4097849907da15ec4f78b9f04aa133a24cca9f147612646a5454f8f66022a294c0f51a56018c097854f190214a22a7c0f50bce153c2bf8d2b07da2b4a2a7c91f00c600a4097854f153d179e48f80f500c6178464286670db615fc6958de115b5178609789e4833309540cc445d8112248213dc27b00c60fb4097808908ba04ec047825513fe34ac50384cf8afe2a744a680fd0052089403b8d1f0cda0f74720445d84f6018c1f6812f08ba34ac2f0895f15b6133c56945e187da15fc54f8a9d099e253222ec3ed0112256455f84cf157909ee031827b1389018e0318a00823b19ac372868b0cca1b4407e811d08061174622452994d215fc52a406387e2018a249c57f1539018e1f68493133e124c07a8d2b1346018c2f08529092626540148d151a3e19b41ee86550af626a45cf825517811786249890880c7124c03189928a53124c0318909132626544cf89a1099f00a41fa8d1e8927124c1fc84cf12b62a2c01484ad1b89133e249891f07f235a468f449380c6294c5328063127a0ebe1fc83ae88bb32f4249406387e2018a0f7c57d141903d604489fe80c728041f685e101ea018c0f78d2b0cbd07be0f785e084cf2024161422f888e1ec2031c91f01ea178469581ef0c4e018c11282b480c7133c54180631bc507be6958249056237e429b8267162a07bc2f382491bf20e4429487ed0982060c20f80b10f8503d62f0891f045e2614695862515162ac45228ad3005208dc07a86650e1a2b4422e86b1173d18961fc8d5d093e35545b986db0052199c41c445f8afe1f62117c91f0bc234ac22f822f0c4a197e4cb857f1345189669586250c4f2a742bf8ad28c4b379c03c807b00520404543445f9a56117c4c28d69140e117622e857b15b111762d9845c88bf2e2c22f8219130a35a403c86670db6378c6a58ad08bcf16c4096842f0aa6122222fc5371a5634140f781230126117c6fd8edc8a53092429b8df91af6373429445e187da1782267c3f9099d17860448a0f12422a242e3c029044a01e433386db133a378c55e45898052153e11288448a6f09ac1c282968a6b091405741d389762e7c301855503a6189413942598db61b8c12c45298722092475b85f11bf613f66fe8e1489b30e5426042078be2211a0e2c1c5040d12861268dfe88bf31f42a54453845203aa20ec26d02760286050855887a704745aa43ad81ee12821bbcabb17050a860998ba2833303f4642866b0d1619b432a8691030e00a410f8c2b01b214d429b85890d461bbc38884d90bc206641508376864312444b542358052323a050c115014108a63898558840303f422f41bd8c7634920c5c5ff083905567788556820f1fec28b87fe81731d8c28b8766813f180c25b84848113280402bc057040213f40c540578402062c73f8a0907da015a02dc24103ee0a5202bc20100ae063c02d818b013e022456a85790379022604f805b0316080402b818f020e09e40448ad70ad22b4c4c383e1045215ac55885f115b1022602b8107048a09e404f805b031608040c780b915a602244c381f707c21384602822901da2ac41998b5a8173016c0c5809f00ae041c1008155138a0914594865f01da08a455883910af62b6475b85f116b638546d482a503523a8c149409f813e02e20dec22d0cbe261a05cc3210402062c2d981b6813f09e4100805b031606dc1f9802500ae063c05c8a0b0ad2153c04e809f09bd02e65f5805b8402041c0c5805b133e06f411a8ad5075a02e45e8812516b50eb65948ad30ac61b4c56b4235837a016c4cf810700ae09144e480af15a615a456b41bd8402062c0de89c480b726141008107031606dc11a83f316e22714012803b00b60eb436e8b6b1a12015405b8865072227845ad43ad81ee03b42058de1091616cc1c88d0d030204945234235930a015c0838245015e08d42b48a0a846b0804083818b00ae0fcc5b889c51392281a083c10704020c841d68a9d156223d411a8d08875b080419085b3036e0c84083820111d623d447882350e310c86294805714122794126857f140e13846bd8320836f341c100418b91b2041e1d685c7138a114c0db820100b61b1c502818b01da2a142d981071405062e100818b08a6171c4e286c7140a06dc4f8823f00f6) (q (ReplayFast.packedGroup 6 0xdd64fe857b156507260f481130b5a16bc5a98b5703e6041c1498255124e072447c4153904618d44174143814207a40898063048a152c17d811117da134c69880191d9a050c6928559051a0c2c3a989fc828717b42f4811b8b2e10b403c4107820e147428c883e8223028412b8063048a134c0a582f7023613940a18111005a01140fa841f02a631ec0d98b671d1a2d4c64c8293195a1d7471e814482a7007c2a28e3f1c8504460508111125e10620a1c063023602840a58245028616b4746866308f9050e17b8111125e198c261880b102e27c208dc2570296028403182450236050c0a981f31d9a10bc2d884890aa6180c1d1829682a7018c1228e1b0a9505162aa83b90911050e03182450a96052c5b3814316ae0b0400c837503ea0f6208dc063048a152c088892f028a054c0f98b570e6e124c4fb886b07a6046c4c64153822224bc00c85ad0b5e2df433181528297018c12283e48143018c122814b01422e2c094845309ca151425a8093117a16b45a986090c3a15542eb848913fa037c1dc881f0b1112d609480e501d61c4c105848505ea05dc243c5350535114e27d8557096902860a58063022a114c2728545122a18242eb80a1012603842d68b53090a192c26440a180c60454229849d00c6052c050811508a62454304887501ca04dc16185350a8a1afc122829b070e0b7c2434499805a3a1a243c4930ea21d3c31489fc88a7091424c849f012504f6243886f0c8e220c1848888814309ac09e80a08297018c0a58453099f155c26745c791be22bc0e4cc05134607243324599930614a46aa45899062201c18e88228aaf091415b836316ae06a42a544cf893a12d6122854b16b2133c14d44538296018c049845300c6052c27d8093096a14d60f98c97161112d6031814b09f613942a28093096a2fb412285351a0a0a6c0bb83d9092e221c4398323113d14d64fb8d05053627f435e817709360f6444f8629113914a636d86d90cce2c5c6698001006a01dc46444fb812609142a58019099e114e135812708a5133e7668b9d1165024e1228017003e024c04b81b3037636740f98ecd1d4623b225ac14b00c6091424c89151b5203a438982f510ea0b0c7668d4e8297018c08a814b093a127e122854b09322d5c0f98c68893b091427281a916a60a6a24ccc8b0a95052e08a86bf0296124e03182450e760f9439e832306121d445ce873e86c709ac1b1448786e2340c437445f8f0a1dd419183090f822e743c743af8ee21e0c19183090f5a2e743c5414b84ae018c12289f7075e117c478804503ea04540a585ad08fa3a3416b8c6904b111f608a86bf02a7107c2618833106e111c3e7414b80c600b40fa824509a6350400c81b309ca007c07480e5122a052c1b385930586374421180a502a50d8e2ac83630525117e028841b8d7e045420cc3d90e850f96135855906c60a5a1eec0ed07ea045c20586db0db2199c58b8c0507ca241a1d7c49d091e296a1bac2c904d61d12164cdd1056b325c1e04259995a2d5c2a542578a6a018a11dc82517a908e612b80350806214c3388084846309646f0421b8afe278a105c71304220be2102c1330c1a121a0cac04f02a9054e261893e8137055416084311011018e1f8806280270bfc01a8027030e08945c9866d0cca19a458d869100262dac12a825f04ba33941128187004e2dec0ca80530592026c32b406380c628020a8c66916d6214a062c2251725018e1f680628113165c215807987b20f02031c06300f2235c03c89db00f2246403c808913b20314012807902a20fd424782b516e505460a889dd0afe274a0a8c4f915062a342aa86030b022a4a062c0791b5a009424f899507f2378c5b986d90dba086458b8b6b1d6101e6031807911ea03142c480c500f200a41188063040a0fe401a81510a12078c34c8cb31a9a1bd42bd865d16d603b408b821904722c5c36e8b611aaa095424581530aae13fc5688b9f08be29d44fe839108f90546568803518c62a740a88ad309f2155430186ec82a30fe40148d5516e61b6436e8151043208e458b8b6b16c2214c12a81d917220a4c53983911571081603c82310416081403c8492840b018c11880c500f2082c4cf8ad106f6095410d8b930cda1a84102848b0dda00a43018555193a13e452888ab155603641458ab906e217c432642058416081411d8999135613e42aa86030b0226ba102c20515e9082e6d6899e80f303141d7820b00f2018c469420b80f203141ee81e3041612641ba420b818a00a410583f50831082e1ee81e30a120314014823100c6106c01a88530dea197410c8b1716c209542ab84ff041511f60bf8d3d0525106e1ee80c500f2127c23e81e300c614244d083d9083612d223ec98108bb078c01486ad1a290f7624f823100f20314102898900520fe46e24205840a2e4213dc6290f7d08ee102837a80f30314118849f06f60954112802900f219b432a8c2b07ba2dca104c0f7089a19ea102c25503bb00a40c3822517262dcc22e866c818b24940ee844b091e0fd411d8231018a012c6f086d90da2249c27c84cf0aa9077624f8231018a08ec13d806309f607746b9895c83bb08140ee894c840b018c3828bdf009608143af876107b2130c27c847d0aa908160318209040a0b8427c8555078a11fc4a084c317a513ee1368da30ab21f944bb847f0e2d) (ReplayFast.packedGroup 6 0x2f1c0bf817d07b2006c29183c082ff194473d84ff0a2220220bec16f01ca069a0a4c6bf022a1d2c5da83770e721bfc28c89ea81ff0284031817d0bda17a407f802d008a01a403581eb083e052463f8155077207e45ab802d09a615240dd8597003e105a0a4c17d0bd2018c07f802d008a01a40fc8b57041617b4035852501421afc08a81490c7a0b641cf41498c2e063c3a587410e9e1cf439f8517084103fe0be86170142018c0c7817f01fe0af412b81d302260c040c181250a92050c15c82e305aa055469881b9041e0ebc3d581490f050c0615e863b1b360c3212bc63d0736086e43a820c83a703fc0bf817d030a18ec322887503a5083e2f187a883a7028415e8abb06fe17a430b806309a6082c24c81e90a920c2c24e40ff82fa028407f41b9877201e207fc54907b21d7c07f8770834f07a420c417f82fa17a430b80a100c6063c35f81150e9605fc15e814305c60b5416d874f0e7a1d0428b81490602082c39f417f8e961ce428c89eb050a152439d417d8142018c2a58219034e00b4022806900d607e40f58afb033606940dc8c7f02aa083c0e9818302fa0e240bf86ab0225074e03181f903d6055410781d30916086c0bd80ed0226037c03284528437190c579420f8392083a0dcc063034a066c01681eb03f21afc08a81b9043614942c5820b04ae225432082d986be156212bc61700c6063c29c8256843719443248605112906e638484c30d6a180c0a241a780c6152c050841b06d6086c0d281a715760af416c811303722dfc2ab42d982fe061210dc3d90a2a044c1b580a10836018c1e185570b5a327c10d816907121904188421b8142106c1b581130786155c2d6818305b2086a2abc6510c9205a43898e21170d14561b5841b030a05f41c4839b07b20b261e182c886d70284031854b07b20f0c28a819b034a069c1068b7f1086192c389821b86d6019410d89f28a2b028420d83d9078612ec031854b04321454076816b02ee366c0aa82f70aae16b431f8c9f00ca21fc2ac455787b22144325855315421adc3ca451587b210640f4849f1b5221445c3863f02f615640e4812504e513fe32686510c0a2eaa26dc01709b513ee0318549099f31a407544b58a920062119c4d30b2e082c119449f8d52249a24ec3d9102a201c4168193105d12662f685e904163a82249ce2d07822e8c291447d9466117e07587130416156417a8272863300b46d48229024238b40e4831901cd08a607280e914662d7411442839b5203940bf81208503117c14182810fe9117e3f98289101d0bde245845284231c4c10882f688a727cc4fb83f508161b6c333807b12a50f4e1e988b90c6a22421e9c6310c5e18a444743a3910e221422287de870b20844088819060e204a1bac7910f920c1c3ce421d93de08744fe436f809a130218fc139063d0dae0328ab286430724075831985ea082a188c8410ab106860d0854a83730ae40c48143037102e605c851d0a321f1a186c87504e61562032c78100ca0c1c18c877e858f19443008c5a81e3181c0788a4101ee2ae2151c2c307b20f0a0a1cabb0286083214fc3891c9e3aaa12bc73d0e7e1d443a088210b9e0a7a0e5c1c90c1a05120e4c36f06d615620bfc28f07362e1c0a1cb0d1645041e4f1858113f902be39e874b0e82169c16382a30d4e2d1c374870716021d3427f8b7f0e9e18d40e540a1815e018c0a180a1099e044a050c0a113e62f3405785ad00c6050c5f68107035205fc50d41078b5a09142a5849f16ae07a40f98107159504460b4829a815f050c05089f300c60914057826b070a15641b787130616044c04980ea815f018c0a18245014227cc05781110226024c29a84b5053634140bb849708bd044603189f3022215140e441118a8a091412b830d022207a212bc71305ee038443a85351a9e17e20e4c257039207a212bc245061a0bdc0e4c09301c902be031814317da091405780a113e6152c2298d3100322e740898ecd06160e744fc8559074634920a1c1150285054e4b3832112d1050e0a18063048a0f4c24e854a829b07d424c41438d7e028424989f28223024c07440a18142044c0888063028609ac1c285570ab21c4c0a64143814207a4031814309ca04445f68257048a054c0d485ad16a60a4c12a85c702ff0f6428a41538142018c17b81e9028604440a6839d062105360a680a103d2018c0a184e502222fb412b824506162acc0bf81f3039217140a9417f80c62fb4122829304aa1664245857b13fa17cc61a85e9085636720a6c0a103d2018c0a184e502222fb412b824506ea06a45a98b7d055a0a4c0a6825502fe122c1ec8599103a201c181882286eb018c08880a104ae09140f4837504d60e142ac871309f50dd6050814303d2018c17b847d062309142a28375061b0c44406830d100513ee18589f7130627d427a89b488fb028403182f7022209141ce830b13ee04441ce814300c62fb40508257048a11f40f9819f03563b3464b80b300f111f60f4829304aa166424789f4828702840898063048a152c0a183d38b5e2d4c6bb8b5685f7180c25d864e8287050c0508063048a152c17d811117da34c400c81f303d207245a18153070a3b341d1c42f00f1054e18589fd07b2054a0e4c8a309760e7473d8ecc8287028403182450a960bec0888bed04ae044c0e4814304d60e142ac830b0c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f458a85471a8104f60318045005a01a40cf8e2d0d56044c0f4841f0166359207fc0a300c61394057802d020e028407f813c820f1fac02284d100d103fe0228063005a139463f8e51055a05a406081070226059c0ba854701fe019c2498b08820f05a40608063005a01140b6819f00ce0f0402f8415020e02620b6c16900c613940228e51055a151c6a08017162a0c840f482110dfe0c2c4f1416980c60114728802d00d207ac0cf816902261aac5848545058622f406f860a82d300b40bd81c9186238b209ec063015e00b405180a10d7e045409e81a703f2067c3c6413d822a1afc0228063005a01a420f8b09020e1d746b24107833e095a07fc01708f901be022802d00de0f040cf80b31c5903c6016839f1736380a05ec65117ca192a057c0630146139405080af017a03c450c811502262d4c0a48169002e1c1407f80ea816b10b405a40f1817a02bc03180a30142044c2a280f1020e16b409e80df117a175c300837502da087431486350f3d05b60b68a0c827b028c0838063036202840578113022a32b4025813d025211f209ec0a100c6028c0838cad0096139415682b7057216b407880af0226151408a80ff01d605ac2ab849702f9041e07880a3014202bc0898545017a04f406e80df0e0a0c8407fc713061903c605180a1015e151408a8107178e27dc07889e313e60454076848b1b360bdc2cc83d904fa1e52078c9f307b212543d340af8146151403180bd014613940578b530142052407880ff03aa1e1c193876a81ff1cf439d83230ea103c64f989e3034a038200bc0171c45038639d82850e7102be0518545014603fc7468063036206a42d680a1017a05cc057817f0d7e05ec0f480f101c208a20b9c0a301fe018c0d485ad014202f40b980af80c6041c057864b0c02245207fc0a1017a028c2a280ff13e6278c0bc81a58afe127a0bcc7b70e7505ce0b9817906360c3c3c441798eda0c143b741738e7e1cec1818740815f27cc4f180af0dfd052615e82db028503fe18b81b90e820c5439e40f189ca049453c85451b5203943898233002e007c07885ad03522d4c30e864b13de03fc10e87f105122012078c1b305c60b6c30e864b01fe087440089fc817b151c05140af8afe03c2051c0af008a018c01680a3014202f42d6817916ae0ab42a5858b034a05241058069017204540ba8173145a0f4c083863306e905e601681f905ae01a20a4c5ad008a00b40d2806901722df424f8a2d0b5e27940a482ab02f21bfa05ec0af00c600b405180a1017a152c0dd801f035a04540898c7f03a611f20d6c0630032152c5928c8b03d2084439d874b0e7a1d3c39f851706122aca05ec063015e00b405180a1017a07e40cd8283035a044c2a486ab020e08cc0324283874a0a7c14741ad850607a41088741035a18d431887530e9e17dc3a8428380c6066c12bc1f9005a1aac71682330392039a0d6c9fd103e26f205ec063015e00b402280a3014201a442c81ac815f02f405082bd02860ae405780a304ae045408981d30e0a0a0c21242d38e561de42238772850709cc2ac81bd0ba211e476e83d91d15095e05e80a1057a02bc5ce80bd01420af40a182d501461fb43f7825703d21d043a7873d0e7e18d44a14257817a028403182bd02860b54057854909b6322a0dcc76f1cee1dea0bfc7410ea20c7439d40af80c602f405082bd02860b5417182b901461fbc0c78539020e019438985590c3a09cc40f804b01162dbc06e80ae820f041c4f9417d8f1e1e6c18387c082db1dbc316877a81ff207c4fe40bd8146028405e80ff02fa19840b6817905ba0a7c5e5417d81fe018c0bf81b902f906b605c8a2d041e27aa0bec0ff0142028c05e817f02ce1c1408980630a960f640be82d7035a1f7423e42338416175417a8875058505fe07f80a10146216405c849f0dfe1d046e9874e81ff028405180bd00c603fc0bf811302d208cc19884fa84671a742a5823306760b4c14f42338242327c075820b0baa0d74188417f81fe028c2e580b9093e106207fc0a1014602f403180ff022605fc0e984b5169615242e984ce841f160456541d3839204a40928d2510ea2d742ac417f81fe044c05080a3017a018c1ec817d0b5a2144516861d0e261e2c55987ad060e1e520bec3c30242327c1e0817d0e0a117a0bec12516ba2cec2ac40ff8142028c05e817b030a13045788418817b0e9435f81150dfe1ce43a587410a3202f452b40a380c603fc051804502fa0b840f58067078202a42e68b87014603fc031817d05c2019c02283c10b9a02a4597817f0bda17a43f582fb0416148c58681c91d9e018c269849903d21d0a0bfc54b178e148c57d417d8146018c01680ff01420524060817d170e018471d417d814203fc031814902fa044c0ba816702fe17b42f4823282fb018c05180a101fe0524269817d093207a40d3c6ff13c905f60228bc702fa16b40d0864b0a4618144048b1482fb31fc18c81e904221bfc1c289e282931afc08a89e50dfe196476840a381fe028405182e1057a050a051c0a101fe05240be816d07120e6c3828c97014618f418640a380c605241c4816d0cc2069c0d080a300c1069e031854b0506069a0bec063014203fc0a4817d022605d40b3817f03731f3425a417f8ca219342d686050c02048476e417d82fa018c2698499034d05f605080ff0292) (ReplayFast.packedGroup 6 0x8340ab40898172018c050824d054a34c405784d30a9617d42f580888173005c057854501c2286409b8111017104de0508017071a0e3c26440e18a8a005c05780e1022202e40e4860d0911044603184790856052c2ac8d9d06ca38fa070c545012602bc03180a1049a0adc15281110c0603846df87050619038603180a1049a0a942a280e1069e0fc4087411181c2132400b40e181421514031824d054a0d3c1a484e5002e02bc2698207020a05d40b58b3d07b20b9c20f80e109120f04585801b082d038623c875d0aaa0ef4584407985b6128200bc3f10126044403180a1049a005c23a8149015e134c2a585f50bd6165c21588090906072403c8143058604dc0704079815e018c0508017049a152c2fa84d30bd6165c2158078829710bc15141498cb61fb400c411180c6028400b80af049a134c2a585f50bd6165c21588090906081409682c300f30a946988078802f018c050809307e202bc12685450222052c50c814902f62024241848102e6182400b89371b39038622c810f01c105ee03180a10126052450c80af049a10bc21583d91b3a0f0c71f82c3065e0bcc16f845901c1052e049854500c60284057824d029620242418481039218247538173854a068c0d88c328297018c21583d91b3a38fc2ea864d167a18dc4f78795050e1dc2088c0630142024c05780b30c1a18246ce842b1012120c09682c3071a028403180af012602cc30686091b3a10ac4048483025a0b0c1528d390a8a093475240b390ea12142ac8cf316b9024e03180af07e202cc050824d09a6024c23a854b1c0e17d42f585970856132416880b987b20ad2049c3f1016602842a2811101260e4c264409380c6093414d80b903520d3c049810e8223018c12683d90222156414a81a902e504461c8824d053631c40d5819f02f502ce03180a1015e052c12684d30166152c70385f50bd6325c04440b380c60284057814b049a134c27280b3071604440be86090b2e22f421585351116154c14a417d90ea3aec242411180c602bc050811108b2043c20c40b380c6052c126829b017206ac0cf8ecd015602cc2414111849a134c088854b1c0e17d42f5859708562024241820517f9044612684d309ca15140888931166a0bcc45e4111822221d42428481039231c46e8411187221834304817305fa165c0d4834b08560444241417983ca281a08dc4590e9103c62bf8a2c81bb05f425884a5093629c205cc063049a052c24340af80c6028412680af0bd615142f880b9067e217400c88750ab20b6c146820c8173018c050824d015e17d42a285f102360374692836d02f20af407880b9154105f64568ac882f3018c050824d015e17c406e83e51a49037605780a10be2130406e415798d2119c20b411b8cb62d8c00c40dd814202bc03183f101ba17c42a2824d02362d0c10d801906860ccc24b81538c3e27bc09e87f9050a202a08dc0a1015e018c2f8854509422c9424b861f141903fe443889d032621ca06ec0af0ab221d405085450bd617d403184d31c0e09ac64b811b058502d66f58de4815f0fc403180a1049a134c2a584e5016a0a940d481a303620374196833d1432325c010815702f205a442e86bd0b26108c26080ae81e303fc3b440af8626289c078817d0b02286c0a9821f015d05f6554849b154d05e650c8c97072621742c98b8100f1055e43a85d7175e0b0a06ec063014209342a580b50362068c15280dd02ae05a630086051b3a325c0108095082a099a0abc0b50cb61304506849707a5037606e8dcb0c95037632d80dc827b0bb44df40b582d202d415e814305c60b841ec841f114d0376325817e816b018c0b480a1049a152c2698017027a037450c815702f20e3c3008d9d07b202d2070c0e10e9e1ce428e89ea816b325c1e182c90586031c05a41798682131c1d3882710ba0b742c984231aa1055e06e813d00c60284126854b09ca055c261838f049a152c272832482af131c35e8179141903761f88169027a018c050824d002e152c27282ff069e0d2408782ef01ba0bcc3828d9d061a2d140ab84c30ced055e38282b902aa130c1628617083e105c1dc87a70eaa1eb43ca87a30ee2055c22a8214827b018c050824d002e0fc40b4854b09ca0bfc09e8383071a0e542e28191168a0d340bb8a0d01e214fc50d80af02fa2a6a0c8c875058606440b88acf06dd06461ec819082f305e40784191992e0f0420f84970bfa0e8c42788a110e6227444f8619032104f61ec80a100c609341a781050692152c27282ff0a7204f442f814f0c96172416287ad0f5e1e543c185a506a904f61e180a100c609341a48169168a04f42ac417f8c3a283209ec24d06920d941a7813d1b3609ca09ec24d027a152a0bec21f02a505a603180a1049a152c1f8816903e605f40a585351d9a325c04980950156043c6ce808b069a0d3c2ea8af282fb018c0b481f3014209342a5819f035605cc2ac83d902f505ce1c8834906d217540b9417b84d63a8c64b80b3078105e631986230f9505ce1c884fc82d30f6403180a1049a005c1b183f102d20a6c261838b07260b2424b816d01ca1164415416d821e0cbc07541699cd6018a09ec497167a0f4c50640ff850a09fc3ad40f184f61f02057c7790a3a1d62050c3f10141028e11d8a1e8143028c03184e5015e00b40838045014203fc5a98a1901e2)) (q (ReplayFast.packedGroup 6 0x8f4006871a81c307f43fe40dd87f60f3a060c001166502f602b89fe80df01bc38740b9882a03a205ac057124102ce6628434815f04046cf8b48815300d443b40a3804a360a050cd4509ed0036006868e8137100c109409587f2084a049c3cb1639022653389a11c1223da03cc197198e118a037c6790b69019e375847680cb0ac4134826518e23122031c0171415018622480b2809b015c54c402385822fda00fc17500e100660988da6802f03d40318017003213e42aa85d10d261384269801f0b62180c0da852718da16a464f87f70b2d007e27c86930aaa13845c884d31a4a06f431c863d1cba0b1c0fd81b5085a222a00cc01700c613841f684f90aaa2ec438983e10d260fc400c85b10c0606d42938c6d16da048464f83c5167603ac03281e90226229200cc01700c613841f68d8704322e4427c855517621c4c1f0869304aa0fc469584d30032180400f8155057207b402788090a4e148c5b6863f1466068401180650bfa27cc4fb89e307ea12545b9804d0d7e045437f404d93ee0fd42058183030a03b41ee8529117d007e27c804b03ae0f142918afb0a4e17042de82c3085a165a00cc4f90d2618442c9858b013613e4349804b03ae0f14436852305762bec72d401787da018c0508017005a018423a801f009a019c03c801903ea022200cc24d003231a45ac832d083e38fc65886ae80cf018c23a84c909a6019c30680b500de165c215848080df093415485f506920d9c242406780c611d4264806703f2093422b84d30586152c2fa85eb01e2165a033c063005a011425080b8809b018c050806108ea007c03784c7002e013404982bf012a1efc05480671bb610c420880a28153018c050806108ea007c037829c812b024c15b82bf003e005c0228063005a38e2049c04d00c602840308475003e01bc2638017049a115c26985390a9a024c0fa8e2d012a152c2fa85eb01c2165a04ac045005a063c05480b100d60ee442087bd0f7e1eec3be81c30a1a1674265409380c602840308475003e01bc2638017005a093422b80450942006463482c307e201a4052854b0686039408d404d80c60284126806108ea052200fc063002e0284126806108ae11d4269801f083e05240578093017a2c54161812d009a025408840bd8c1a04cc05a85970856122205ac5eb05e238fa00fc01f00c6005c03080a1049a0e0c23a85cb00c6115c58a841f092e1304051c7bf045e1cca00fc0630142018423a84c1003d024e15485f50b6d007e03180a1002e0184049801f08ea125c051401f849a041400f819d09520bbc09380e6803f0414016824d03760d1c00f82ef01ca048c71640a38146024c0318017005a011405a819d00421d741e080671c6d02d603180a100c211d41268017016a2fb40518093005a31fc22b82ff083e030403380bc818301140c1806b16ba1aec1dc8b3b0ab902f607f889a816b028c3cd86350f7d028e03180930142018423a87ec8127018c00b802d008a0284126806108ae028c1c18092816721ec3ed40a380c60184050824d18d2128400b84570146041405a40a380c6005c03080a1083e11d424b84c1049a006432d82a918d22fb46dc84d3014602cc2f583430b2e1a4c0a9841707720db44288aa10502083c09e40b380c6018442580a08147005c03180a1049a01840228063005a115c049cb1500d1022650c83a680df0374051406180c6139400b80a10a8a022404980610e12132430188750166172405e8a190726161c037814519762d72059c089002e024c03180a10a8a00b403084c909ca0e3c08380bc80c31394022802d049a134c0598a1900c205c40358069028a2c247168609175d02ce022802d016606a45848349069e05d40b5806b028a072c35c8b0a81670114016806d00d2072c0b78b15028a11e440440af83f20a941c680c305cd024e00b80890a8a018c27280a1012602cc2e480af1432030457683a68183028400b808900c6024c05981f5018103c621780e1812a24da057c0630a8a0fc4272824d09a603040d480ae8183011401680b980d203242178d6e8167018c05080170112024c01680450a8a0fc4272824d09a607e41528bc5015f0d3c1a4841f1d2e043c2428d811615024e1038bed054202cc59e86091b3a10ac4048483162a05cc0968e2d05860e3417340898142022404984d90985024e03184e5015e005c2e48089143200b42a2809301820e9c32481690c0202e2060c0630142005c05780890726125c097809309ca172401683f1083e030441e878d0192007c054816d01ca116421e40c180c6053400b409380c6028400b808917da024a030c0c100c2350458a4093872a024a057c08901420e2c1c78093940e024c2be89e48113018c00b802d0a8a139404485c9015e130432581690c02181405cc41f003e06246ce8c9b058502be03180a1002e01142a283f1049a02bc05c81a916120d241a780df021d02e603184e5011217242a28651092e0f4c04980630142093414d40af80c6139404480170b921514328849707a62fb4049c9ef01e2287a044c017008a018c0448e510985022603180170a8a00b42728089020e1942044c063002e0224050824d0a8a0a941a482b707e22d141868c7f1d2e1c12044c0a118e2018a00bc08900c6134c050824d0172024c057801701c204462a585f50e290386126842b1012) (q (ReplayFast.packedGroup 6 0x5c5044039802600e45028985006a324c4e24039802600e4032c1c113ad00e601b8039147a28e44c78a470bbe08ac1218c3b089614c438e80ed1d2a1b8426640538022266a01cc03907ea014c008c22b0021014e4ea899b187603b427a403993ee268411583f9002100de12589d68027236420380130072271402b8037027a2b140298bd104da2f7c1138571022e04ec0a08cbb1582290c0f880f306b60a6455783710bbe035c008403780ae101c09e8ac500a62f44601826d0ae2011c2ba8ac1158e2d0468d8247053200dc09c8afc807300e467a8a0a807337040098407027a00e40298a0b002e2f445258add022e11342478c3e80a72b1400b8dae807304f46e08a0b18060054086803707560fcc3698571149219fc5594037957e290c557822707ea0042009c057006e0fc412180571b5e004c5a08a0a8027015c08f8dad0209002648f8009002600e447888e9020231bc336865500ca23f4029822311a9014e014806511fa0fdc02b805311e501960808c6f0cd61b943368655080e005c47d85df099a23dc2ba805711fe23cc713857104aa23e427c8d20807300e4009800907ee35745b4403980260024203803900ca024400b89a7156e379c11b409180ca02444fd8169046d0246691866b0cce1b9436d8d3f07f2266c2d9815280cb101c5488017151e12f40b64039802600242038065012204dc68b86670db6051429c8017156e052469f8d170cd61b94345866916d603f425380250d8202fc5df893517c2057c0f0858306a600e437e414988ba04da0a2cd170cd61a2c336865501fa129c032805702f609b40a2817d04da345c33586e501fa129c02b814b02922aba0a5cd170cce1b6c33586e501fa129c02587e509f2156c1e28b711ab211fc5f389f6828b345c33386db0cd61b9407e8057029637745618ae30fca078c08b8d590412053209bc40714b229b40808237002e19ac3338a6b0dca1b6c0aa409180ae0094203814f012236b400b86d31586047e2b88ac080cb015c01bca911b5a2a22009c009002623a401b88d500ca23f4062c0291d8e19b432a8c7480cb23a420380170d2a23ea01bc02900ae23cc01b88fd07ee014e0298d1f11cd014e6c2870511ca045c07b815b0a6639f201bc057023d004e00480370026014c44b86db0cce0312029c995112e3a0c36c4013806e002420380131416005c68b86670db6015c02985511339014e0298d170cce1b6c4e6816d02ae13e468b86670db619b432a85751c4e09540c7405380ca04da009c03700ae002420380131512267456280170d2a2b0a009c0370012101c0a280170492269c5488a6d072200d41fc82ff002608940c3872717262c6c1a886650cd2095412e8b1716d60a4c04181d900a60b341bc4145939a2e4c33386db028a055c0b68b930cce1b6c33686550aea389c12a817f09f2063e69f818987f20fd44d48d21134105fe5c986670db6378c4d3416d9726199c36d8de3132905165c986670db619a45b5814502da26941008ae282db15c46f189a2828b2a3c02dc57113b900de0048037028a016c01b414580ae0514124816d138a2a2402b8533044a2e4c38e866d0cca330c32a8543157d05b61fb8c7311762e4c1128a531b0a28e20a2c3f7139a2da201bc40702da051400b8a911a2e19ac345866916d603f42538081004a2efc49a8be1006e07720a2c16d1a2e19ac345866d0caa03f4253805702f609b40a2817d981e2b0a0a2c16d0102015c0a28a891a2e19ac345866916d619b432a80fd004a389c5df893517c200de0f081db006e098a0a2c26d02da345c335868b01fa05120bdc4a700ae2b145488ae91246391c3f2416d82da27120b8c57114d105b602b8a0b180636b467a86d300662a2455f8199158105ae12a8d2082d3199c36d81579bc626920aacd3f02a710245f3414d949604ec56e414b93f615c4559414997ce2dc2048cac514da2adc0258d85011a1ac45264009923e002404888d90b66301433386db1bc62612048c00911b202441fb85b319fd024646c80910b66015c68b866b0d16282c13689ff028b129c607409180ae282c048811f9b5a23ca048c5b300ae301433386db1bc236b44e28cf5157d019668b86670db6101c00b8065004a365c4d140658ae215444d2405b87ee2dc2004c91f00b600241fb8b7111b10026004898514c62362004c057001227fc505804b17f209b4048831f17ba04d4766838b171100262038a0b11b226dc00b8009141228141eb84b280b7247c032805b023e050e2b18a08823f015c08f89ff027b36b4505411f80ca2824505898511b226dc298822d006a0fe4012811f0de615d45028255173e283202dc06500ae016c09e89c51b0a27fa09eca090826261202dc9c500ae04f4032805a827b36140928bd11589016e09e8a09130a2364298822d00b60fe40128e92827b12cc504413795d204162b88ae480cb01940318137020a3b6c12083e109c207dc199406588a226440318065026f15ac2b48a6f14d217c41f0406580ca261458c88d880c7101c031413399c619946e1412d892a2b7a093c39513c5048e1c68383058501e62ef83ab089a33dc32986c50dc201e2090c129023704140c0406f875601ba088c11701e1041e01485a081ff27945008a5f01eb005c2b68a0a8183096c2028533043e1bdc3798673018103c6654807a801b) (ReplayFast.packedGroup 6 0x236403989ff14123bdc2b084bf141901ce438852f1411007e1e683e31cea080c0398a951ad2103c10c801f02de122c0728b5b00fa19ac37281270896118450485db1419049e52e8adc811304841f484b90a823bdc09389d713fe15041f480890a5a23ec084c56111fd022625c8ef70a820fa4202839d188639e457e80890532086412a81090a36021c47288fb089a11ea093ca8b11ea2af456a8eef0ead04861f48ee3140d047e327837d0ca1021e33986c5010d042609481211a7212140568ca2820b10141d586cf1b6101562ef83ad00a9005e1f48016820707dc0168df716560f341658df1081e010c25b8bdb0b5616fc6f4410195fe2c0a020c043008209ba003c00713e503b6003858481c3001c56640d3800e26e205ec007141d02d6501809587ce018a041c03d09e61b2c33c8cd080c7001c500405b800e2b2a02bc55f12c101364f3800781062794003812f130a016c03180b50182001c04a80bd00ae024c02640b580b60fc40038095017a024c05a40bd80ae15a42b68aa080af025405e800700b63b6c0fa824509c231a41948e9b07c2015c0a7802d0102101c00b8b59052603a475f80c904b215ac0708eb7158d02f64e2805b080e001c07f8095048a07d4682856b141902ee05b8c06812b101c02d8017012a282a010c18d0041025605d8094806f00dc52940bb87f200dc4eb4095984e016e504857900b5020e203827901fd016e02d85e1000d016e4c28101012a2794080805b045a14c425683f91be62dcc36d86d9000a0004333869701a62c5c10b808300f626dc174811703a1016e02d80bd0176282c4e2800703ea2fc407640bb8826040202dc407000e016c05e80bb1a5613aa05dc5711541016e05e81010176041402d810300520fe45b980071a56158c096410380ae158c081405b820202ec08283f900b600a42b88bfb15b502ee0808105017612b46b48848817702f40038101017634ac084857500ae0fe4003841302062bac2988e9f0b3d04262098a6c817704040b880bb0aea15c457380d708262b9205dc10100ea15d42b88ae70176158c5724105820201d44e64103800e2a246958a908203040419540f5825203d40568b1e8203247c2598007005618ac05e40f58056043465040f383ea00b403480c9048207d409782b9056e0e2c14840ed808a00b40fa8e51181a308a074c2bf1b9d02ee12980ba81af0e442f982fb01ae17bc3f540e7823235fa06bc0bb072217cc25d846e81770e7430184bb06ad02466dd86f3000a2c82003c0070af20242057c3b9186902465048007080e03d2044cafd1a090216018802080ff049c5e3406584d234b2003c00713c9014e063872a800f001c46c40279c660212005c0bf1389001e005800707de280a008c02713ad002e05e80911b5a247c02b8025080e024400b801100a6002c032899c80a726946cb8a6a801700440038091123e02bc005807f0ae2268a005c02509f2014c4c984ad045a398c5b9866d0cd219545b589350aea002c726818880a708b402983f9004a2dcc24a808880a72e4c70486650aea2c5c537816b16c100460038091123e02bc02b8407002e00444ce8ac3023e0fe4203801700ae2b0c012850901762afc6a584950db21b740298b728177101c00b8ac3076615d45634011800e024448f80af080e005c00880bb09aa268a05dc407002e26940128e630cce1b6c2ba8d4b0a0e26a2008c091123e101c00b8a090176035c11683f9004a0044012857116e612ac57340d7845a2e4c33386db1a96281205dc0250c422d8412a8b90815f00944cf83f9080e005c56a822d0aea2dcc56c849500222b4203fc571015e00d41fc802500fd02be1fc80251a4608f43328e0916e62c5c2ba849517e629fc6858a768123001c0488a0a813b19545b58dde8123280c1f6814280ff08b437a8b750a621bcc12f825d059e02ec0f340659b2e2712009cb350025014e11e81be800f001c4f2404f817e270201cc6670cfa365468a40378a66168a017c04b06f61c1413281350751006667b86c4802704c4045801b027e28d476e87130b260062008c531045a1bcc12a8b9e801308fc05740078012001c2b18c1e800f2364505802f001200dc0038013130a12cc027803907f227c400889b6809f00d41fc8391048e107414b40398072013c29883f9004e27c42ef8a05091e112c6f182311ac61b6c2ba84470d9a283439187210c8a1c92027c1030252039407380390e2612242aa84f9015900e60818391048e0a6c29b8e72806f27140048013000e3bcc4c24007800e282c017c4070121001e0048013006e015c01c8a0b000e27fc4eb804f138a12cc0fb84a7048600bc29c89f10bbe08ac03f404f848600bc08484b303ee13e426e8b91009e1a4c2aa83c50b6218242158ea3054e165a003c98500ca014c28483f9136214c46f186db013a001c67b406582e2014e67689b6809f006c00e804f0652039407481b306ce05ca01bc40701ae00e40098101006e03cc121824b0382110c02980ed07f206dc5578011148500de032805307f200dc0828a3900222a1a082c243020a07dc27c8e1117222fc42d88ea2820b04142b88a48820b0fe400889f080a711444ca898f04961134298899b00a625fc175822b08121a0c5f341019522269c12581c107f22adc0088a4c81e7015c54440398072101c06bc3d10123)))) (q (q (ReplayFast.packedGroup 6 0xe1c57e858f0b26170414d864b09da09042fd40298896137a013c5c90a1d007e22780dc801b128c68b80bf09c500262518bb8800f380468782690036004a001c335146a043a000c0011416005c03183eb1412247c00480630006001c01589fe800f02040224003923e007c0048003001a27940378a068007009c48f801f0012001c014851300062e2c016866b0dca19a45b58b75006a28ec03f83ac806b009401a800317162dd40378a49075a01542ec8847156500b6012815b09ee28ea014c8f90ae623aa013c063123e00240408027012a01140144027923e007c00489bb004e19a45b588d9006a2e3c0bc89e4801328240018063000e12e400f891f001200b401c822d004d00e64ff86650d86199c0438c771a4d009e5c988d88013000c0318007001212e4207839d0106035c01c8040803f28240318003000e150400f80268057255c4f2402980562a72003c00700c60f9c0148add15aa2b0c201844b091a10a401e83b10d921bac0c584728053001c031805b140a00a44ff4007923e018c0018095005a0244003808911f22b8c56d8ad301522a82044c0070122022400380910125022647d8add01122a8a049c8d900de2792003c0070013024c50340078136000c13c814f0002185c1ce800715c62b6c569844b091a00243cd82b30e0203b2003c09101362824003805b091a2812003c8d9000e016c50289d7089600244f8822d04821dd204dca07000612fc049ca37141102461e48a07081e000c25f85b91b7902260f280250471020e1ce8cdb0a420bea03fc5d90bbe01fa03cc58f1851007e73a801e805b0f1c0168e6f0fcd01be01284f703ca0542014c531005101ae23489b08007000c4e2404589f206540ff4029807a04b2001c029002e000c014404187ce180c25b8c35090a2f240588c18807312dc2078603096e02bc2aa402d878e13e41df8e91081d000e01b802d00c6000c504891f07ce280c2518577141a12dc4ab89ff0072031c5e988d8807334ac29d402d8006282448f809b140900ae4ab8abc804f28dc503401f8c0612dc242840f10ea30d41e4855501623bb2001c06307d6000a006c8ff0ade23e2001c91f1412018c016802b008a27941f3800d03ea37dc00180411579000e08c80ef0946000c226803900121a1c5578161048232fa006c11901de01d4040806b001a007c00189fe803f2a2c11a8abc801b04641e4840f0916007c05b80711406275c0ec8a0709ae003200fc11901de007c013823d151501ae1e6820300e2043c5b28736808b00b44db4041845a219a016c06307ce280c031802b00ea114425180fd005a27940fa8df713fe08b429883ff01e236ec04881170cd60954345829915ee0dc400d80bb02c900b64f28063005600a46b48d15023a114407e84a313ae281411e802d019e281c26b87bb096e28da016c075079a34ac10189ff152a044457b402b91b202fc5bb40298002282a013cb5100f5007e08c80390d0e039a003c75717b20802000c06307d6022400088d900ae010405f8405024d001605f84a3077500060288029000e02042a680631bee000400f8005005a2b8a00fc1f5048a0a5414d801f01d20e0401580f2800b020c561400180ae101413080e3045a001400080268053015c035809500c601bc02b8041000e02042a6809301fa128c03c8203079a01c405b80bd00523454335868b02ca0dc402240bd812601e405e83e9151d02f61e6820300e202dc54a80570082001c2978c0b017901e603c805681272a2c04983e915a902f625180fd00ea35a468a866b0d16057c08b8af71365024e02b802901c501e606289dc80df0314474406b80863b8a020c0071389007e1af8ebf003d00b66fb81f5005a0f3416580411be1015e7758062808b0a6475f80e90191001e003804387d2018a015c04304ed007e0fa8245005a00ac63d4007806e28240378007008a015a003c06b003e01140318007080a07dc735806f017a030403c8a5d0896123400480928183001c47b8109097e0edc77b88f2817b01bc031801f00d607dc022840511b201e41f3856115b1024e2b089fc80f30e746828299043214aa037c06300d614bc0228007016a2574465887112b20f1c737856112c9015e02b80c111d501ae022891f00ae157c47c405b87ce280a02bc02501c5011601b8a0900f202d400f8007008a024c502844b13ca01bc4ff4045803e00b403180070a9a015c1e480451d9630f46d9810100d5015e05a8079000e015c05e844b0206016a02bc05712bd01e605a801f00c6001c2a68df700f22ce456e8ac315c6112c299810480f307d46fb802d1cea0f341658b2b00f102f62028213153d01e65d080430b562f6a02dcaa118262a62003c007006f0fac031402b839a09da003c91f0252001c0a783eb006d001e0a78037016a00ac20280ff021a0fc400380e10a5e016c31580f5017a034c01e80f900f1016e0a7803707e203842af805a802735c400940dd8756037209bcec111c1008e15c8022825b0fec596412980c63b84297840511b200947384037806e048613c80ff0aca3b82081c27901fe15941f48ae30cea2b0a01bc03702421534031810313c904860908062824f09844a44037803e101401b801f122d022604489e4803f007c044c0c1123d007e4f28063012a247c090808914060fa400f4073897e306a00fc01f140a) (q (ReplayFast.packedGroup 6 0xb0c1c38705022e361414d840d0002086402a83e7025e23641f58bc90c9a31c42ec801111b2116c48f807d0cd61a2c0148a6700122b42014c02917762992014c48d0896024a00ec001009e0054011838707d2011400983c706f60f9c04f84310b26015420687e91792193414d8345066e02e2009c00107ce008c6b58ec30862004c76c400b87d6000400d83e7008a04bc46c800b12b225744b187030d8a00a44ad400b8002005400d8045009e002c097801d029e03341cc809f05ca31442458b830536086405983e707d223640198abf006a053c55e802f089635d438f84390e4500ce000801d07ce011409788d910d23634568401d8002006c00a83e7008a013c1f4809f004600743788125097e0e740478033010100d6000812f11b221a4562402f90d210040378abd0a5e112c3378d16803b29b45338a61000204bc46c803b00de2994297812c8017000400a802f025e2364005801c80672f0c08f402f80020494039401d8002011400a83e7025e00741ea80b3009e027c011841f0e622f0c01a401d9cde1cb4000812f0016236200dc001002a0f9c022804f07d2027c011812f11b2300c6d6826d006602cc0478117024a0e1c01e82c318020074067808107aa076469e82e30916107c00880910ab213c42ff8b0f005e006c02c853d1429016602f87e08037107c00d80590cba1b0c01a83b480b3016405f89ca80370fec381842900ce1b2200ac001008a006c136808f024a02146d6804f07d2027c01182c316822bf41ad83e707d6131400a8252810b000460183e7098a0202017c7e31152110444c401b8002011404f8613005e006c515812f11b202141f38d85158e1c0c3628ad900522baa042c001005e04bc063401b80020114027812f07ce006c26280cd05ca0b7431b401b80021bc4092801b01ca032c583817505ca18da017c02f1dc101be5358add158621a44b0402f942e00bc03783e7010a0f1c1f58ac7000204bc46c809715b229bc6c68964812f00040928397081a060a042c001008a28ac20784c5024a361421a87a5158d01be000809f009e008c161404f8002011c09a808a805f0f9c000804f005e008c3828505013e01143098001008a022c04084c5011e006c04f840d01d6039476e806f02ee162c04d404f800200bc0458081003601141f4809f07ce13146e48edc805f0f9c000802f07d6049409a809f008a184c1f48023058631c427781150d7e013c262883b0b96186c25789c48103000470e840e805f00040408125026a0f9c01740838106159c2b78a80810729f42b08a7a805f000409780c7008a13141f5840f1c3a0f54046802f012e148c1e28b050b1a170c6a840818002049409a8045004604bc2748084809f000409788d913fa020c040804e810b00041f384c510c6103c28083d51c3a0f12017c001025e00bc042409f800209a409c808e812700944bc401d800209b414c40158002008c1368c0301220a6400a801d081e147c421409197ea000203cc3eb00b5017621b87d280b7247c00389c500ea001c5018017021e017402d88d880bb001c03a8017021e280c000812f01fa128c3a183cd13ca281c3a484b703dd016e07e800700a202fc64a4053850e0a2402e8892809f00040978c94802f000c0228d910001000e022801700c60fac4dd800100c60fac1f38017008a001c0278251000628fa027c001000e333402d804f00a602fc46c405b9ae20002027c001000e011400b809f00ea024c05480ad1aa6018c1f38115012204ec0758335199a031c037805b009e0f5409f8e05198210cc00a801d1b6a01e43958777026d013e06388d90fae013c09b857713a102a6000807500c6005c022813b000e3b9c244840d146a28fc55280910ee1027e031800707d624f2049c0010276023a048c9cf045a2182037c33918c10116031800101260244023801b0276001c03783eb008a2bf457b4045800204ec047826d0122006c0758047009638747548ccf1cb200040488047009604ec047826d008a10cc2ca8e1d07d2163c273801b1aa603ac03782f9065e0ce4734860f0137170c285861d15cd0116000813b1dce122425b80448127000451a8a3f01be00046a9810b027603ac389846b090902467028000810f0f2446c405f8b76111c21d88b68057049408d4013881e36b43828d6b00560e842c98054800f0004031813f097235cc0038013026212142418c190089001e03184bb1c0211b425d8131027e362c7008d0f002a006c69982e5010e343c00e801b002a017c09f8d73000e004c64084330b2a073c1f48e6f07aa01e42934007826212ec03183e71a1e1ca409f8e01003600545c3818119e6310c59b8091084a0fac73580070225024670081310e52004c13a40899d3213da043c4bb0262120a009c0631c0212e4687801b1a5e004c09883eb04aa2e9400b8047009200cc67a8c8111b226ec48f8025010e293c5c980d90cd227f45b581231765021e4f489e48107274407d892c810302fc4e8407f80961c146b58a230162051a037c1411c25016e09d809e808b183c0a0804480ab347430a804586da023a020c58f1c6900f61368c03011e346c02381391051003e00783df01a90006000898480731e5c3ce84390f3100d601a87b508821cba01ac43b08721cd2004cd170cd61a2c004402b8096288c3828023078e35ac05884311ba2) (ReplayFast.packedGroup 6 0x4404a82af0002053c1b8801f001600fc1b9872b00be0564322873b194e27c2008ce2f0021006e000814f0036020400a88b10062007c0048023004a02540a7845a8047025404e804f006a00cc02a8001029e0dc408a80db005e00fc14480230eb100be02388b1006a0d1457d806900da103427f4009806a015400480651c5e01a2012c03f006a01541b886ff004702140474015812a22c401a8033021e11640358073003e1cea006c091125900060488a0d012a015c03a89c500c600fc003837107d212fc0008035006600940b3801f083e00340ec806900e222c4043807f00ee281c01181df0f622a2c2468a8c801b025401a805d0226107c0198167097e001c00a800d008a0b8c03083450ca100560388015010e01da012c095138a018c00080350066017401884bf00ae01d41b88185132200944268738804b02544e28001006a017402b807506e2264436a803e800302544e28063097e015c1b88051005e00040c181af0049014603183e9141202545018095138a018c01f805700ea0dc425f8991004a060c08b808b0a76025403a8991180a19a45b58e6f078e2f8c1048a42804b271402b8c050cd22dac01280b700a2059c5d3803280a3016404f873905c2014204fc03f06e21b5204ec0911419026e0488a6e812f0254532409380c60fa400f409180c60fa45048577007d022e144803e80bf1dd4395815d0edd012e02f839b0095019e458808b007b0214034401f803e0fac01e822101c1007e033822d00ce087c00f4073857602ac0528c3100d2066c039408f809e011c161408d85ba1bfc01f40819162020403f806c806300d4018405180a2032a036c06d11b101a603488d880e301c446c408b81862362042c1f911b1020e0f588d8810307f446c407f879a236201ac03511b101e603c8bbe80db00d40364069806a01a203cc1e5007d012608b801280570f1c024400180560002004c00908e2000203bc0b3000100b6004802c80e700240e2406f9dea0002035c54f0001019e004891a80cb00245d6405f86c2000202ec6f10001016e773800080b3029c000405594460002026c13f0001012e624800080933694000404797be0002022cb85000100fe00489e4807b0024026403b84e2000201ac03f000100ce045800080630234000402f824a0002014c12b000100860258000803f00244f64015802a007c01088568047008c21b843b0e65008e3dc84450e61008621d885a802b00543ea401f888a10fc42a401580ba1f42008c2e50d6500360008049038e0232005c24f0013018c1f480631412002c0048011001a005400f802108960f9c52240218002002c526852f002a008c017800718920b941cb812f11b2037452187050ac205bc6288a4e803f000450480090022003400a8023005e001c62482e5072e04bc46c8a0b0a5e007c4ff87050ac205bc6288a0c802b001c502400d8012001c50280010012008c0178057189204bc46c80250016003470883e704322d6c03e8665004227fc1e380150e85008600086c3025e1c0c46c400d87ce00040048023005e001c008805718920e5c15d8075001604bc014800d030a00cc3f48d0518e202041a280310c9a008402a40339412015c004800b16b600440198a0d0002112c02b812f11b212442ed822d012500ce56c856115ad00360008a0900ae00240058b5b002204bc46c8025097e00cc6cd8dc3000204bc46c86650d860032019c40d00ae002c5ad87428053000402b800900162d6c011802f18920e5c03a8113030a10343a1400d8e06003200ac0011b363bda006cac70ac22b12004c00107ce015c504812f11b200940058b3f001229940228dad06f601dc56b82550cda19a4297822d01390026000800b00ae0f9c59f8a09025e236401280091362113400683ab002a023c136803514d9005600080090066002c01d8a6d0052383400a403b8002002409788d91412002c02b83e7167e26c4226800d0756009401ac3fd02650036000800b1362298401d837b0e0a14bc12a811700690026000800b00ae00cc1f38b3f025e236401e800d000204bc46c80571a2e19ac34580230016290c2268bbd001200142518abf022e0dc4051813f011612dc2ec88dd010100f6000812f11b2363402b40338002015c504800b025e23641f38b3f0066011401e8ac71b1a29ba022c0010016015c59f812f11b200945328cb5157900f60008057025e23640128dc3000204bc46c8057004a002c33286690cd61b0c5b586e5007a33e465c846507b62fa4521403d80ae002c03540338002002c02b83e7167e36b43828033022e00f40418a6e807b000402b812f11b2009403b866b0d1602fc004815f095e2b6201dc00114c236b453640298002008c1368011011e32ec014400f9626003c7054035800204bc46c8057004a08b46e1866d0cca19545898cd4805f019400040218b26164404c8020802300046018d2f0da636b40038023012200bc281859100221842017c02f000100ce000800b078e01fc77b401d812a0072017c26d0ab100a6000800b04da300c04780470e8d007601b805b00c5006e1f38078802b0aec65540138e0a0002005c00b00c5004625f80808017000400583e9009e011400a801b00260f1c04f8023070e004420687e88023000400a801b00160dec1f4804f008a004c025801d078a2c142c88023013e))) (q (ReplayFast.packedGroup 5 0x2d401b80430006003a006c04f0015000e005800300b9002e0058007013a0004021800d006e015c009807f0122029476f807103b202046b486a5007e2734028807c802700dc0518063002a275c0068057007e166c083400f939a271402b800f0946004c03d4015808600dc0008017003a005200bc0050016000401b80070086281c458802900ce01146998879010601a404c80a302ce163c020802680272d3c043400f822e001a006c2550009002e0018054800f000c0194005800200c2001c0350003027400e8001001a00fc03180130ae613dc5608d4515b500060078047000a00dc006800b000601dc000891712b2257400d804b091a10a40394001801a003c002800300ee018c01f84f70cca1b0c003804700de012c04585c10001001e0068b7914c1000e0238037000e000c00f8603173e013448b8b5f1362095401d82c301b217047338a58800b00740058005002700dc0068063001625744408958801f003c01b8013001a018c005895d12b217944b14013801a00fc03180130aca2b12009c03f00c613dc33286c30e06159456f400f800e00dc00f800f00b6004c006803f00c613dc33280070016001453689b112aa2982009c00d00c6002c48b893312b202544b1844d07560ff4047852f0dad003e213800f001a018c0058049002e25644b189330756383c1fe852f0031003e003800d007e018c536891701122982006c03f004a003c015800d024229b2006c00f006e008c00380910019003e503857300c5003601580250042018c0058039013601740098059001a00b402981170a5e100433280f7001d009603180250d0e199c27b868916d6017c01b807912bd017e03180250d0e199c27b802b006e15944b14049800a002a012c00b094602fc024805e8017002c012803f00c615cc030802b0aca01aa005c063007e02840328007006e025c54b800a814300fc03180370142002a028c69f00a1018e0218a08805f00bc03140818102018a03fc07f00c5025604a8358812339bc0314039812228aa000c001007100ae0158062800b000400240a59d52018a051c0951321027e04a80d0811f00045f0408b812a107a043c00102c101d6000876e80e70004446406d812a0452035c09515ad019604a8ad080c30254569405f8002058a02cc09115d5014e0488a4e80a300041454025812a2af2011c3c700c5007e25b8062803712fc03140018002018a008c03500aa023c004400b812a256a000c0950002053c0058037007e02fc02b845b00a5002e01b83e9003e006c01a803300620044426800b01161d62008c0950022107c00d800b05a5004600d8035006600c404e8001029e) (q (ReplayFast.packedGroup 1 0x1c001809d001a000402b800f1162024c008803d010a0b74004809f011a01b406d802f00e90046002800b0002000c008400f801e000c04f8056801f) (ReplayFast.packedGroup 0 0x280370016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21372 : (runProg 6 (evenMask 217) (s21372,get4 s21372 0) p21372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h56 h72 h74 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6193 u10 10) u34 34) u74 74) u98 98)
  have u89 := (R (R (R (R Z6194 u10 10) u34 34) u74 74) u98 98)
  have u59 := (R (R (R (R Z6195 u10 10) u34 34) u74 74) u98 98)
  have u123 := (R (R (R (R Z6196 u10 10) u34 34) u74 74) u98 98)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s21372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5089,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1033,(R (R (R (R Z7249 u10 10) u34 34) u74 74) u98 98),Z1033,Z1033⟩,(R u37 Z1972 37),Z3239⟩,⟨⟨Z300,Z5596,Z300,Z300⟩,⟨(R u56 Z1208 56),Z7486,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R (R Z2429 u103 103) u109 109),Z3447⟩,⟨⟨Z691,Z6870,Z691,Z691⟩,Z1501,(R Z2642 u123 123),Z3832⟩,⟨⟨(R Z827 u72 72),(R (R Z7038 u10 10) u74 74),(R Z827 u72 72),(R Z827 u72 72)⟩,Z1634,(R u56 Z2879 56),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5136,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1099 21),(R (R Z7278 u10 10) u74 74),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3271⟩,⟨⟨(R u27 Z531 27),(R Z5773 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z7648 u34 34) u98 98),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,(R u44 Z2447 44),Z3550⟩,⟨⟨Z747,(R (R Z6908 u10 10) u74 74),Z747,Z747⟩,Z1517,Z2681,(R (R Z4023 u8 8) u72 72)⟩,⟨⟨Z914,(R (R Z7132 u34 34) u98 98),Z914,Z914⟩,Z1654,(R u57 Z2950 57),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5184,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,Z7349,Z1132,Z1132⟩,(R u44 Z2233 44),Z3297⟩,⟨⟨Z596,(R (R Z6714 u10 10) u74 74),Z596,Z596⟩,⟨(R u91 Z1390 91),(R (R Z7737 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2482 u108 108),Z3620⟩,⟨⟨Z770,Z6941,Z770,Z770⟩,Z1542,Z2771,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R (R Z7190 u10 10) u74 74),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z1813 u97 97) u103 103),Z3096,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5403,Z176,Z176⟩,⟨(R u21 Z1164 21),(R (R Z7444 u34 34) u98 98),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R Z2353 u38 38),Z3353⟩,⟨⟨Z656,(R (R Z6761 u10 10) u74 74),Z656,Z656⟩,⟨(R u91 Z1428 91),(R (R Z7762 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2580,Z3742⟩,⟨⟨(R Z801 u8 8),(R (R Z6998 u34 34) u98 98),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u91 Z1585 91),(R u56 Z2861 56),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z1003,(R (R Z7214 u10 10) u74 74),Z1003,Z1003⟩,(R u37 Z1883 37),Z3180,(R Z5015 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5093,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1038,(R (R (R (R Z7254 u10 10) u34 34) u74 74) u98 98),Z1038,Z1038⟩,(R u56 Z2019 56),Z3251⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5661,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u56 Z1219 56),(R (R Z7522 u34 34) u98 98),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R (R Z2434 u103 103) u109 109),Z3471⟩,⟨⟨Z705,(R (R Z6891 u34 34) u98 98),Z705,Z705⟩,Z1505,Z2647,Z3860⟩,⟨⟨(R u65 Z859 65),(R (R Z7049 u10 10) u74 74),(R u65 Z859 65),(R u65 Z859 65)⟩,Z1642,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5148 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1103 21),(R (R Z7284 u10 10) u74 74),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u44 Z2175 44),(R u56 Z3275 56)⟩,⟨⟨(R u91 Z548 91),(R Z5786 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1351,Z7673,Z1351,Z1351⟩,Z2451,Z3570⟩,⟨⟨Z754,(R (R Z6914 u10 10) u74 74),Z754,Z754⟩,Z1524,(R Z2696 u120 120),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z924,(R (R Z7136 u34 34) u98 98),Z924,Z924⟩,Z1658,(R u121 Z2973 121),(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5282,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1136,(R (R Z7358 u34 34) u98 98),Z1136,Z1136⟩,(R u44 Z2242 44),(R Z3311 u120 120)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6720,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1397 27),(R (R Z7742 u34 34) u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2487 u108 108),Z3647⟩,⟨⟨Z774,Z6953,Z774,Z774⟩,Z1548,(R u102 Z2799 102),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R (R Z7196 u10 10) u74 74),(R u91 Z970 91),(R u91 Z970 91)⟩,Z1851,(R (R Z3102 u108 108) u123 123),(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5432,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1182,(R (R Z7449 u34 34) u98 98),Z1182,Z1182⟩,Z2367,Z3375⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6796 u34 34) u98 98),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1447,(R (R Z7766 u34 34) u98 98),Z1447,Z1447⟩,(R Z2590 u98 98),Z3750⟩,⟨⟨Z806,Z7011,Z806,Z806⟩,(R u91 Z1592 91),(R u56 Z2865 56),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z1016,(R (R Z7232 u10 10) u74 74),Z1016,Z1016⟩,(R u102 (R u101 Z1934 101) 102),Z3186,Z5026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5115,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z7259 u10 10) u74 74),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u121 Z2093 121),(R Z3260 u123 123)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5736,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1248 u72 72),(R (R Z7529 u34 34) u98 98),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2438,Z3495⟩,⟨⟨Z721,Z6898,Z721,Z721⟩,Z1509,(R u56 Z2652 56),Z3873⟩,⟨⟨Z894,Z7071,Z894,Z894⟩,Z1646,(R u121 Z2939 121),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z5155 u36 36),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1107,(R (R Z7291 u10 10) u74 74),Z1107,Z1107⟩,(R (R Z2219 u108 108) u123 123),(R u56 Z3279 56)⟩,⟨⟨(R u91 Z557 91),Z5799,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z7691 u34 34) u98 98),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2455,Z3579⟩,⟨⟨Z759,Z6921,Z759,Z759⟩,Z1530,(R u37 (R u21 Z2710 21) 37),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨Z929,(R (R Z7173 u10 10) u74 74),Z929,Z929⟩,(R Z1787 u36 36),(R u121 Z2980 121),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5376 u36 36),Z141,Z141⟩,⟨(R Z1145 u85 85),Z7384,(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2329,(R Z3316 u120 120)⟩,⟨⟨Z621,Z6730,Z621,Z621⟩,⟨(R u27 Z1403 27),(R (R Z7754 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2529 121),Z3665⟩,⟨⟨Z778,Z6980,Z778,Z778⟩,(R u27 Z1558 27),Z2824,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R (R Z7201 u10 10) u74 74),(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R Z1866 u98 98) u108 108),(R u121 Z3132 121),Z4943⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5462,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1194,Z7474,Z1194,Z1194⟩,Z2389,Z3382⟩,⟨⟨Z674,(R (R Z6829 u34 34) u98 98),Z674,Z674⟩,⟨Z1477,Z7811,Z1477,Z1477⟩,Z2594,Z3776⟩,⟨⟨Z813,Z7024,Z813,Z813⟩,Z1606,(R u56 Z2871 56),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩,⟨⟨Z1022,(R (R (R (R Z7238 u10 10) u34 34) u74 74) u98 98),Z1022,Z1022⟩,(R u102 (R u101 Z1941 101) 102),Z3199,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5125,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R (R Z7267 u10 10) u74 74),Z1095,Z1095⟩,(R u44 Z2118 44),(R u56 Z3266 56)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5766 u36 36),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z7643 u34 34) u98 98),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u44 Z2442 44),Z3524⟩,⟨⟨Z726,(R (R Z6903 u10 10) u74 74),Z726,Z726⟩,Z1513,(R u56 Z2660 56),Z3879⟩,⟨⟨Z908,Z7112,Z908,Z908⟩,Z1650,Z2946,(R (R Z4851 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5176,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1112,(R (R Z7310 u34 34) u98 98),Z1112,Z1112⟩,(R u44 Z2226 44),Z3291⟩,⟨⟨Z570,Z5850,Z570,Z570⟩,⟨(R u91 Z1380 91),Z7719,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2470,Z3599⟩,⟨⟨Z764,Z6934,Z764,Z764⟩,Z1536,Z2753,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z933,(R (R Z7180 u10 10) u74 74),Z933,Z933⟩,Z1799,(R u44 Z3069 44),(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5387,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u21 Z1152 21),(R (R Z7434 u34 34) u98 98),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2345,Z3339⟩,⟨⟨(R Z643 u5 5),(R (R (R (R Z6754 u10 10) u34 34) u74 74) u98 98),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1424 91),(R (R Z7758 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2562 u34 34),Z3689⟩,⟨⟨Z789,(R (R Z6992 u34 34) u98 98),Z789,Z789⟩,(R u27 Z1565 27),(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z989,(R (R Z7206 u10 10) u74 74),Z989,Z989⟩,(R (R Z1870 u98 98) u108 108),Z3158,Z4957⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5479,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1201,Z7482,Z1201,Z1201⟩,Z2414,Z3390⟩,⟨⟨Z681,(R (R Z6844 u34 34) u98 98),Z681,Z681⟩,⟨(R (R Z1495 u85 85) u89 89),Z7840,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2626,Z3811⟩,⟨⟨Z822,Z7031,Z822,Z822⟩,Z1627,(R u56 Z2875 56),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z1029,(R (R Z7244 u10 10) u74 74),Z1029,Z1029⟩,(R u37 Z1962 37),Z3208,Z5081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5090,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1034,(R (R (R (R Z7251 u10 10) u34 34) u74 74) u98 98),Z1034,Z1034⟩,(R u37 Z1973 37),Z3245⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5606,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u56 Z1210 56),(R (R Z7502 u34 34) u98 98),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R (R Z2430 u103 103) u109 109),Z3449⟩,⟨⟨Z699,(R (R Z6884 u10 10) u74 74),Z699,Z699⟩,Z1502,(R Z2644 u123 123),Z3833⟩,⟨⟨(R Z828 u72 72),(R (R Z7042 u10 10) u74 74),(R Z828 u72 72),(R Z828 u72 72)⟩,Z1635,(R u56 Z2881 56),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z35,(R Z5138 u36 36),Z35,Z35⟩,⟨(R u21 Z1100 21),(R (R Z7279 u10 10) u74 74),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R (R Z2168 u74 74) u98 98),(R u56 Z3272 56)⟩,⟨⟨(R u91 Z541 91),(R Z5774 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z7649 u34 34) u98 98),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,(R u44 Z2448 44),Z3563⟩,⟨⟨Z751,(R (R Z6909 u10 10) u74 74),Z751,Z751⟩,Z1518,Z2688,(R (R Z4039 u8 8) u72 72)⟩,⟨⟨Z918,(R (R Z7133 u34 34) u98 98),Z918,Z918⟩,Z1655,(R u57 Z2952 57),(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5190,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,(R (R Z7353 u34 34) u98 98),Z1133,Z1133⟩,(R u44 Z2235 44),Z3300⟩,⟨⟨Z608,Z6715,Z608,Z608⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7738 u34 34) u98 98),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2483 u108 108),Z3642⟩,⟨⟨Z771,Z6942,Z771,Z771⟩,Z1545,(R Z2778 u38 38),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R Z7191 u10 10) u74 74),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z1814 u97 97) u103 103),(R (R Z3099 u108 108) u123 123),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5405,Z181,Z181⟩,⟨Z1173,(R (R Z7445 u34 34) u98 98),Z1173,Z1173⟩,(R Z2354 u38 38),Z3359⟩,⟨⟨(R Z665 u69 69),(R (R Z6762 u10 10) u74 74),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1429 91),(R (R Z7763 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2582,Z3743⟩,⟨⟨(R Z802 u8 8),(R (R Z6999 u34 34) u98 98),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u91 Z1586 91),(R u56 Z2862 56),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z1005,(R (R Z7227 u10 10) u74 74),Z1005,Z1005⟩,(R u37 Z1885 37),Z3181,(R Z5019 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5095,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1039,(R (R (R (R Z7255 u10 10) u34 34) u74 74) u98 98),Z1039,Z1039⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3252⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5677,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R Z1222 u8 8),(R (R Z7525 u34 34) u98 98),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2435,Z3472⟩,⟨⟨Z707,Z6895,Z707,Z707⟩,Z1506,(R u56 Z2648 56),Z3861⟩,⟨⟨(R u65 Z866 65),(R (R Z7050 u10 10) u74 74),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1643,(R u121 Z2931 121),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5150 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1104 21),(R (R Z7286 u10 10) u74 74),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2207,Z3276⟩,⟨⟨(R u91 Z550 91),Z5789,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1354 u74 74) u89 89),Z7674,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u44 Z2452 44),Z3572⟩,⟨⟨Z755,(R (R Z6915 u10 10) u74 74),Z755,Z755⟩,Z1526,(R Z2698 u120 120),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z925,Z7159,Z925,Z925⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2974 121),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5292,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,(R (R Z7359 u34 34) u98 98),Z1138,Z1138⟩,(R u37 Z2278 37),(R Z3312 u120 120)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z6721 u34 34) u98 98),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),(R (R Z7744 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u57 Z2490 57),Z3651⟩,⟨⟨Z775,Z6957,Z775,Z775⟩,Z1550,(R (R Z2801 u117 117) u120 120),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R (R Z7197 u10 10) u74 74),(R u91 Z971 91),(R u91 Z971 91)⟩,Z1854,(R (R Z3103 u108 108) u123 123),(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5441,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1183,(R (R Z7450 u34 34) u98 98),Z1183,Z1183⟩,(R u102 Z2370 102),Z3376⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6819 u34 34) u98 98),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u21 Z1455 21),(R (R Z7768 u34 34) u98 98),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R Z2591 u98 98),Z3754⟩,⟨⟨Z807,Z7015,Z807,Z807⟩,(R u91 Z1596 91),(R u56 Z2867 56),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z1018,(R (R Z7234 u10 10) u74 74),Z1018,Z1018⟩,(R u102 (R u101 Z1935 101) 102),Z3193,Z5029⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5116,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7261 u10 10) u74 74),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u121 Z2100 121),(R Z3262 u123 123)⟩,⟨⟨(R u65 Z443 65),Z5737,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1249 u120 120),(R (R Z7530 u34 34) u98 98),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2439,Z3508⟩,⟨⟨(R Z722 u74 74),Z6900,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1510,(R u56 Z2654 56),Z3874⟩,⟨⟨Z901,(R (R Z7072 u34 34) u98 98),Z901,Z901⟩,Z1647,(R u121 Z2940 121),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5158,Z88,Z88⟩,⟨Z1108,Z7296,Z1108,Z1108⟩,(R (R Z2220 u108 108) u123 123),(R u56 Z3281 56)⟩,⟨⟨(R u91 Z558 91),Z5804,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1363 27),(R (R Z7693 u34 34) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2464,Z3589⟩,⟨⟨Z760,(R (R Z6922 u34 34) u98 98),Z760,Z760⟩,Z1533,(R u37 (R u21 Z2716 21) 37),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z930,(R (R Z7174 u10 10) u74 74),Z930,Z930⟩,(R Z1788 u36 36),(R u121 Z2981 121),(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5379 u36 36),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1146 u85 85),(R (R Z7401 u34 34) u98 98),(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2333,Z3317⟩,⟨⟨Z628,(R (R Z6731 u10 10) u74 74),Z628,Z628⟩,⟨(R u91 Z1421 91),(R (R Z7755 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2537 u97 97) u117 117),Z3666⟩,⟨⟨Z781,(R (R Z6982 u34 34) u98 98),Z781,Z781⟩,(R u27 Z1559 27),Z2850,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z7203 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z1867 u98 98),(R u121 Z3138 121),Z4944⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5466 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1195 u85 85),Z7475,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2403,Z3384⟩,⟨⟨Z675,(R (R Z6839 u34 34) u98 98),Z675,Z675⟩,⟨Z1483,Z7814,Z1483,Z1483⟩,Z2600,Z3780⟩,⟨⟨Z815,Z7025,Z815,Z815⟩,Z1620,(R u56 Z2872 56),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z1026,(R (R Z7240 u10 10) u74 74),Z1026,Z1026⟩,(R u37 Z1959 37),Z3200,Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5127,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1096 21),(R (R Z7268 u10 10) u74 74),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u44 Z2129 44),Z3268⟩,⟨⟨(R u27 Z515 27),(R Z5768 u36 36),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7644 u34 34) u98 98),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2443,Z3525⟩,⟨⟨Z728,(R (R Z6905 u10 10) u74 74),Z728,Z728⟩,Z1514,Z2662,Z3881⟩,⟨⟨Z910,(R (R Z7118 u34 34) u98 98),Z910,Z910⟩,Z1651,(R u57 Z2947 57),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5177,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1113,(R (R Z7333 u34 34) u98 98),Z1113,Z1113⟩,(R u44 Z2227 44),Z3293⟩,⟨⟨(R u44 Z574 44),Z5851,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1381 91),Z7727,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2471,Z3613⟩,⟨⟨Z765,Z6935,Z765,Z765⟩,Z1537,(R u56 Z2755 56),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z934,(R (R Z7182 u10 10) u74 74),Z934,Z934⟩,Z1801,(R Z3074 u59 59),(R (R Z4883 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5390,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1158,Z7438,Z1158,Z1158⟩,Z2348,Z3341⟩,⟨⟨Z645,(R (R Z6755 u10 10) u74 74),Z645,Z645⟩,⟨(R u91 Z1425 91),(R (R Z7759 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2563,Z3690⟩,⟨⟨Z790,(R (R Z6995 u34 34) u98 98),Z790,Z790⟩,(R u27 Z1570 27),(R (R Z2857 u103 103) u120 120),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z992,(R (R Z7209 u10 10) u74 74),Z992,Z992⟩,(R u37 Z1879 37),Z3172,Z4959⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5491,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1202,Z7483,Z1202,Z1202⟩,Z2415,Z3441⟩,⟨⟨Z685,(R (R Z6845 u34 34) u98 98),Z685,Z685⟩,(R (R Z1498 u85 85) u89 89),Z2627,Z3823⟩,⟨⟨(R Z824 u72 72),Z7032,(R Z824 u72 72),(R Z824 u72 72)⟩,Z1629,(R u56 Z2876 56),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z1030,(R (R Z7245 u10 10) u74 74),Z1030,Z1030⟩,(R u37 Z1969 37),Z3209,Z5082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5091,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1036,(R (R (R (R Z7252 u10 10) u34 34) u74 74) u98 98),Z1036,Z1036⟩,(R u37 Z1974 37),Z3246⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z5608 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u56 Z1214 56),Z7506,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R (R Z2432 u103 103) u109 109),Z3463⟩,⟨⟨Z700,Z6887,Z700,Z700⟩,Z1503,(R Z2645 u123 123),Z3854⟩,⟨⟨(R Z829 u72 72),(R (R (R (R Z7043 u10 10) u34 34) u74 74) u98 98),(R Z829 u72 72),(R Z829 u72 72)⟩,Z1640,(R u56 Z2884 56),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5141,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1101 21),(R (R Z7280 u10 10) u74 74),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),(R u56 Z3273 56)⟩,⟨⟨(R u91 Z544 91),(R Z5776 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1344,(R (R Z7650 u34 34) u98 98),Z1344,Z1344⟩,Z2449,Z3564⟩,⟨⟨Z752,(R (R Z6911 u10 10) u74 74),Z752,Z752⟩,Z1519,Z2693,(R (R Z4043 u8 8) u72 72)⟩,⟨⟨Z920,(R (R Z7134 u34 34) u98 98),Z920,Z920⟩,Z1656,(R u57 Z2953 57),(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5199,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,(R (R Z7356 u34 34) u98 98),Z1134,Z1134⟩,(R u44 Z2236 44),Z3302⟩,⟨⟨(R Z612 u74 74),Z6717,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1394,(R (R Z7739 u34 34) u98 98),Z1394,Z1394⟩,(R Z2484 u108 108),Z3644⟩,⟨⟨Z772,Z6947,Z772,Z772⟩,Z1546,(R u102 Z2796 102),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R (R (R (R Z7192 u10 10) u34 34) u74 74) u98 98),(R u91 Z964 91),(R u91 Z964 91)⟩,(R (R Z1817 u97 97) u103 103),(R Z3100 u123 123),(R (R Z4889 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z5409,Z182,Z182⟩,⟨Z1180,(R (R Z7447 u34 34) u98 98),Z1180,Z1180⟩,(R Z2355 u38 38),Z3372⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6769 u34 34) u98 98),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1430 91),(R (R Z7764 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2585,Z3746⟩,⟨⟨(R Z803 u8 8),(R (R Z7000 u34 34) u98 98),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u91 Z1590 91),(R u56 Z2863 56),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z1008,(R (R (R (R Z7228 u10 10) u34 34) u74 74) u98 98),Z1008,Z1008⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3182,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5100,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1040,(R (R (R (R Z7256 u10 10) u34 34) u74 74) u98 98),Z1040,Z1040⟩,(R u102 Z2048 102),Z3257⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5725,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1232,(R (R Z7526 u34 34) u98 98),Z1232,Z1232⟩,(R u44 Z2436 44),Z3475⟩,⟨⟨Z711,Z6896,Z711,Z711⟩,Z1507,Z2649,Z3866⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z7057,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,Z1644,(R u121 Z2932 121),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5151 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1105 21),(R (R Z7289 u10 10) u74 74),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2211,Z3277⟩,⟨⟨(R u91 Z554 91),Z5790,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1356 u74 74) u89 89),Z7675,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u44 Z2453 44),Z3574⟩,⟨⟨Z757,(R (R Z6916 u10 10) u74 74),Z757,Z757⟩,Z1527,(R Z2699 u120 120),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z926,Z7160,Z926,Z926⟩,Z1765,(R u121 Z2976 121),(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5354,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1139,(R (R Z7360 u34 34) u98 98),Z1139,Z1139⟩,(R u37 Z2285 37),(R Z3314 u120 120)⟩,⟨⟨(R Z616 u108 108),Z6726,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1400 27),(R (R Z7745 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u57 Z2499 57),Z3661⟩,⟨⟨Z776,(R (R Z6972 u34 34) u98 98),Z776,Z776⟩,Z1551,Z2806,(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R (R Z7198 u10 10) u74 74),(R u91 Z973 91),(R u91 Z973 91)⟩,Z1863,(R u57 Z3106 57),(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5443,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1184,(R (R Z7451 u34 34) u98 98),Z1184,Z1184⟩,Z2371,Z3378⟩,⟨⟨Z671,Z6823,Z671,Z671⟩,⟨(R Z1470 u25 25),Z7803,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R Z2592 u98 98),Z3756⟩,⟨⟨Z809,Z7022,Z809,Z809⟩,(R u91 Z1597 91),(R u56 Z2869 56),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨Z1019,(R (R Z7235 u10 10) u74 74),Z1019,Z1019⟩,(R u102 (R u101 Z1939 101) 102),Z3195,Z5033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5117 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7262 u10 10) u74 74),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u121 Z2106 121),(R Z3263 u123 123)⟩,⟨⟨(R u65 Z447 65),Z5750,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z7554,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u44 Z2440 44),Z3517⟩,⟨⟨(R Z723 u74 74),(R (R Z6901 u10 10) u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1511,Z2656,Z3875⟩,⟨⟨Z904,(R (R Z7085 u34 34) u98 98),Z904,Z904⟩,Z1648,(R u121 Z2942 121),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5165,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1109,Z7301,Z1109,Z1109⟩,(R (R Z2221 u108 108) u123 123),(R u56 Z3282 56)⟩,⟨⟨Z560,Z5820,Z560,Z560⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7694 u34 34) u98 98),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2465,Z3596⟩,⟨⟨Z761,Z6926,Z761,Z761⟩,Z1534,(R u37 (R u21 Z2719 21) 37),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z931,(R (R Z7177 u10 10) u74 74),Z931,Z931⟩,(R Z1789 u36 36),(R u121 Z2982 121),(R (R Z4873 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5382,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1148,(R (R Z7424 u34 34) u98 98),Z1148,Z1148⟩,Z2341,Z3326⟩,⟨⟨(R Z640 u5 5),(R (R Z6738 u34 34) u98 98),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1422 91),(R (R Z7756 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2541,Z3668⟩,⟨⟨Z784,Z6986,Z784,Z784⟩,(R u27 Z1560 27),(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z982 91),(R (R Z7204 u10 10) u74 74),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R Z1868 u98 98) u108 108),(R u121 Z3144 121),Z4945⟩⟩,⟨⟨⟨Z247,Z5474,Z247,Z247⟩,⟨(R Z1196 u85 85),Z7478,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2404,Z3385⟩,⟨⟨Z679,(R (R Z6842 u34 34) u98 98),Z679,Z679⟩,⟨Z1489,Z7833,Z1489,Z1489⟩,(R Z2616 u59 59),Z3786⟩,⟨⟨Z816,Z7026,Z816,Z816⟩,Z1622,(R u56 Z2873 56),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z1027,(R (R Z7242 u10 10) u74 74),Z1027,Z1027⟩,(R u37 Z1960 37),Z3202,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5128 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1097 21),(R (R Z7269 u10 10) u74 74),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R (R Z2164 u98 98) u108 108),(R u56 Z3269 56)⟩,⟨⟨(R u27 Z518 27),(R Z5771 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,(R (R Z7646 u34 34) u98 98),Z1307,Z1307⟩,Z2444,Z3539⟩,⟨⟨Z733,(R (R Z6906 u10 10) u74 74),Z733,Z733⟩,Z1515,(R u56 Z2665 56),(R (R Z3991 u8 8) u72 72)⟩,⟨⟨Z911,(R (R Z7128 u34 34) u98 98),Z911,Z911⟩,Z1652,(R u57 Z2948 57),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5178,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R (R Z7343 u34 34) u98 98),Z1114,Z1114⟩,(R u44 Z2229 44),Z3294⟩,⟨⟨Z582,Z5854,Z582,Z582⟩,⟨(R u91 Z1387 91),(R (R Z7735 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2477,Z3614⟩,⟨⟨Z766,(R (R Z6936 u34 34) u98 98),Z766,Z766⟩,Z1538,(R u56 Z2764 56),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z935,(R (R Z7186 u10 10) u74 74),Z935,Z935⟩,Z1811,Z3089,(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5394,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1160 21),Z7439,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R Z2350 u38 38),Z3351⟩,⟨⟨Z647,(R (R Z6756 u10 10) u74 74),Z647,Z647⟩,⟨(R u91 Z1426 91),(R (R Z7760 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2571,Z3691⟩,⟨⟨Z796,(R (R Z6996 u34 34) u98 98),Z796,Z796⟩,(R u91 Z1580 91),(R (R Z2858 u103 103) u117 117),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z1001,(R (R Z7211 u10 10) u74 74),Z1001,Z1001⟩,(R u37 Z1880 37),Z3174,Z4963⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5492,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1203,Z7484,Z1203,Z1203⟩,Z2418,Z3443⟩,⟨⟨Z686,(R (R Z6846 u34 34) u98 98),Z686,Z686⟩,(R (R Z1499 u85 85) u89 89),Z2632,Z3826⟩,⟨⟨(R Z825 u72 72),Z7034,(R Z825 u72 72),(R Z825 u72 72)⟩,Z1630,(R u56 Z2877 56),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z1031,(R (R Z7247 u10 10) u74 74),Z1031,Z1031⟩,(R u37 Z1970 37),Z3210,Z5083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5092 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1037,(R (R (R (R Z7253 u10 10) u34 34) u74 74) u98 98),Z1037,Z1037⟩,Z2011,Z3247⟩,⟨⟨(R Z326 u5 5),(R Z5610 u36 36),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u56 Z1216 56),(R (R Z7512 u34 34) u98 98),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R Z2433 u103 103),Z3470⟩,⟨⟨Z701,Z6890,Z701,Z701⟩,Z1504,(R Z2646 u123 123),Z3859⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7047 u10 10) u74 74),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1641,(R u57 Z2915 57),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5146,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1102 21),(R (R Z7282 u10 10) u74 74),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2170,Z3274⟩,⟨⟨(R u91 Z546 91),(R Z5780 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1348,Z7661,Z1348,Z1348⟩,Z2450,Z3568⟩,⟨⟨Z753,(R (R Z6913 u10 10) u74 74),Z753,Z753⟩,Z1520,(R Z2695 u120 120),Z4327⟩,⟨⟨Z921,(R (R Z7135 u34 34) u98 98),Z921,Z921⟩,Z1657,(R u57 Z2955 57),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5201,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1135,(R (R Z7357 u34 34) u98 98),Z1135,Z1135⟩,(R u44 Z2239 44),Z3306⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6719,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1395 27),(R (R Z7740 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2485,Z3645⟩,⟨⟨Z773,(R (R Z6949 u34 34) u98 98),Z773,Z773⟩,Z1547,(R u102 Z2798 102),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R Z7194 u10 10) u74 74),(R u91 Z967 91),(R u91 Z967 91)⟩,Z1850,(R (R Z3101 u108 108) u123 123),(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5431,Z187,Z187⟩,⟨Z1181,(R (R Z7448 u34 34) u98 98),Z1181,Z1181⟩,(R u102 Z2366 102),Z3373⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6783 u34 34) u98 98),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1446,(R (R Z7765 u34 34) u98 98),Z1446,Z1446⟩,(R Z2588 u98 98),Z3749⟩,⟨⟨Z804,Z7010,Z804,Z804⟩,(R u91 Z1591 91),(R u56 Z2864 56),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z1011,(R (R Z7230 u10 10) u74 74),Z1011,Z1011⟩,(R u102 (R u101 Z1933 101) 102),Z3184,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5104,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1041,(R (R Z7257 u10 10) u74 74),Z1041,Z1041⟩,(R (R (R Z2062 u72 72) u103 103) u120 120),(R Z3259 u123 123)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5735,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1238,(R (R Z7528 u34 34) u98 98),Z1238,Z1238⟩,Z2437,Z3491⟩,⟨⟨(R Z719 u74 74),Z6897,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1508,Z2651,Z3868⟩,⟨⟨Z883,(R (R Z7058 u34 34) u98 98),Z883,Z883⟩,Z1645,(R u121 Z2933 121),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5154 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R (R Z7290 u10 10) u74 74),Z1106,Z1106⟩,Z2214,(R u56 Z3278 56)⟩,⟨⟨(R u91 Z555 91),Z5793,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7688 u34 34) u98 98),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u44 Z2454 44),Z3575⟩,⟨⟨Z758,Z6917,Z758,Z758⟩,Z1529,(R u37 Z2703 37),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z927,Z7162,Z927,Z927⟩,(R Z1786 u36 36),(R u121 Z2979 121),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5375 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u85 85),(R (R Z7361 u34 34) u98 98),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u37 Z2291 37),(R Z3315 u120 120)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z6729,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1402 27),(R (R Z7746 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2516 121),Z3663⟩,⟨⟨Z777,Z6976,Z777,Z777⟩,Z1552,(R u56 Z2813 56),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R (R Z7199 u10 10) u74 74),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R Z1865 u98 98) u108 108),(R u57 Z3112 57),Z4914⟩⟩,⟨⟨⟨Z191,Z5452,Z191,Z191⟩,⟨Z1193,(R (R Z7452 u34 34) u98 98),Z1193,Z1193⟩,(R Z2378 u109 109),Z3380⟩,⟨⟨Z673,Z6824,Z673,Z673⟩,⟨Z1476,Z7807,Z1476,Z1476⟩,(R Z2593 u98 98),Z3775⟩,⟨⟨Z810,Z7023,Z810,Z810⟩,(R u91 Z1598 91),(R u56 Z2870 56),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R Z7237 u10 10) u74 74),Z1021,Z1021⟩,(R u102 (R u101 Z1940 101) 102),Z3197,Z5039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5120,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7266 u10 10) u74 74),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R (R Z2112 u97 97) u109 109),Z3264⟩,⟨⟨(R u65 Z450 65),Z5751,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7633 u34 34) u98 98),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u44 Z2441 44),Z3519⟩,⟨⟨Z724,(R (R Z6902 u10 10) u74 74),Z724,Z724⟩,Z1512,(R u56 Z2658 56),Z3876⟩,⟨⟨Z906,(R (R Z7108 u34 34) u98 98),Z906,Z906⟩,Z1649,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5175,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,Z7303,Z1111,Z1111⟩,(R u44 Z2224 44),(R u56 Z3284 56)⟩,⟨⟨Z565,Z5825,Z565,Z565⟩,⟨(R u91 Z1379 91),(R (R Z7695 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2469,Z3598⟩,⟨⟨Z763,Z6928,Z763,Z763⟩,Z1535,(R u37 (R u21 Z2720 21) 37),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z932,(R (R (R (R Z7178 u10 10) u34 34) u74 74) u98 98),Z932,Z932⟩,Z1791,Z2998,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5383,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 Z1151 21),Z7430,(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2342,Z3331⟩,⟨⟨(R Z642 u5 5),(R (R Z6750 u10 10) u74 74),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1423 91),(R (R Z7757 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2554,Z3670⟩,⟨⟨Z787,Z6988,Z787,Z787⟩,(R u27 Z1564 27),(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z985,(R (R (R (R Z7205 u10 10) u34 34) u74 74) u98 98),Z985,Z985⟩,(R Z1869 u108 108),(R (R Z3155 u109 109) u117 117),(R Z4956 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5478,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1200 u85 85),Z7479,(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2407,Z3386⟩,⟨⟨Z680,(R (R Z6843 u34 34) u98 98),Z680,Z680⟩,⟨(R (R Z1494 u85 85) u89 89),Z7836,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2621,Z3792⟩,⟨⟨Z819,Z7027,Z819,Z819⟩,Z1626,(R u56 Z2874 56),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z1028,(R (R Z7243 u10 10) u74 74),Z1028,Z1028⟩,(R u37 Z1961 37),Z3207,(R Z5078 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5131,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1098 21),(R (R Z7271 u10 10) u74 74),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3270⟩,⟨⟨(R u27 Z522 27),(R Z5772 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1329 u25 25),(R (R Z7647 u34 34) u98 98),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u44 Z2446 44),Z3546⟩,⟨⟨Z739,(R (R (R (R Z6907 u10 10) u34 34) u74 74) u98 98),Z739,Z739⟩,Z1516,Z2676,(R (R Z4019 u8 8) u72 72)⟩,⟨⟨Z913,(R (R Z7131 u34 34) u98 98),Z913,Z913⟩,Z1653,(R u57 Z2949 57),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5180,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1115,Z7347,Z1115,Z1115⟩,(R u44 Z2230 44),Z3296⟩,⟨⟨(R u44 Z583 44),Z6713,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1388 91),(R (R Z7736 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2481,Z3619⟩,⟨⟨Z768,Z6940,Z768,Z768⟩,Z1539,(R u56 Z2768 56),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),(R (R Z7187 u10 10) u74 74),(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z1812 u97 97) u103 103),Z3093,(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5400,Z175,Z175⟩,⟨(R u21 Z1162 21),Z7440,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R Z2351 u38 38),Z3352⟩,⟨⟨Z650,(R (R Z6760 u10 10) u74 74),Z650,Z650⟩,⟨(R u91 Z1427 91),(R (R Z7761 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2574,Z3696⟩,⟨⟨(R Z799 u8 8),(R (R Z6997 u34 34) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u91 Z1584 91),(R u56 Z2860 56),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨Z1002,(R (R Z7212 u10 10) u74 74),Z1002,Z1002⟩,(R u37 Z1882 37),Z3178,(R Z4981 u36 36)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5587,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u56 Z1205 56),Z7485,(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2427,Z3446⟩,⟨⟨Z687,(R (R Z6847 u34 34) u98 98),Z687,Z687⟩,Z1500,Z2639,Z3830⟩,⟨⟨Z826,(R (R Z7037 u10 10) u74 74),Z826,Z826⟩,Z1632,(R u56 Z2878 56),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z1032,(R (R (R (R Z7248 u10 10) u34 34) u74 74) u98 98),Z1032,Z1032⟩,(R u37 Z1971 37),Z3211,Z5085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21372 ok21372)
