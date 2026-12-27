import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913530458210348) (lf 57349) (lf 57349)) (node (lf 128105521160357) (lf 1135017069340753972) (lf 128105521160357) (lf 128105521160357)) (node (lf 121510330785989) (lf 114362363281476) (lf 121510330785989) (lf 121510330785989)) (lf 2007267)) (node (node (lf 147336437276676) (lf 105563585773596) (lf 147336437276676) (lf 147336437276676)) (node (lf 33538930286629) (lf 8117306057544056471560) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103053717661) (lf 8191291202118238208026) (lf 139103053717661) (lf 139103053717661)) (lf 140204511707326)) (node (node (lf 51131384569869) (lf 16913072252) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187765) (lf 7231817308207136849932) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 8707745998485074772004) (lf 15504007331) (lf 15504007331)) (lf 3326265)) (node (node (lf 1008911880453079196) (lf 8264979100320919928860) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 8781713105571002810380) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 8191345257408394657840) (lf 128108474212521) (lf 128108474212521)) (lf 13087752250))) (node (node (node (lf 1335443) (lf 1008911878976176192) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 8265105231896812109908) (lf 33538393350157) (lf 33538393350157)) (node (lf 122060220809366) (lf 130855843250256) (lf 122060220809366) (lf 122060220809366)) (lf 16980549813)) (node (node (lf 14161207443) (lf 139648580960286) (lf 14161207443) (lf 14161207443)) (node (lf 1564823) (lf 8117360100739585015816) (lf 1564823) (lf 1564823)) (node (lf 140202833862875) (lf 103364830920736) (lf 140202833862875) (lf 140202833862875)) (lf 8389402689)) (node (node (lf 990895282651873420) (lf 139654889193596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808193998979228) (lf 7674584201973245181964) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132933) (lf 130853695766576) (lf 130307766132933) (lf 130307766132933)) (lf 3244363)) (node (node (lf 125906229436579) (lf 9298167905236374257692) (lf 125906229436579) (lf 125906229436579)) (node (lf 128106595147913) (lf 103364830920736) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742821) (lf 8781541995173441486908) (lf 7315742821) (lf 7315742821)) (lf 17047249022))) (node (node (node (lf 13221798021) (lf 1135023667417153620) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580074636) (lf 7305541231908302716936) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376104027) (lf 7231862351899992031258) (lf 6376104027) (lf 6376104027)) (lf 17114816747)) (node (node (lf 1677910025) (lf 116559775957036) (lf 1677910025) (lf 1677910025)) (node (lf 16711622825) (lf 8781532959386884407304) (lf 16711622825) (lf 16711622825)) (node (lf 6510338129) (lf 8191237162221244547104) (lf 6510338129) (lf 6510338129)) (lf 3260685)) (node (node (lf 122606352326807) (lf 8265006119719660945432) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362575921) (lf 7305703363693911605260) (lf 4362575921) (lf 4362575921)) (node (lf 61029942616135) (lf 122059079008326) (lf 61029942616135) (lf 61029942616135)) (lf 3211615)) (node (node (lf 1368103) (lf 9150539916047970631720) (lf 1368103) (lf 1368103)) (node (lf 1925339) (lf 122056797306916) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 8560289157077627813956) (lf 1957999) (lf 1957999)) (lf 878304192388087836))) (node (node (node (lf 1188972293469052934) (lf 94568200896536) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288719405) (lf 127552476479496) (lf 3288719405) (lf 3288719405)) (node (lf 68725987057749) (lf 8560081968405024210970) (lf 68725987057749) (lf 68725987057749)) (lf 139104664527069)) (node (node (lf 120407194820755) (lf 123157785346106) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064504365) (lf 87970325725196) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212113) (lf 122056797306916) (lf 123710025212113) (lf 123710025212113)) (lf 3277089)) (node (node (lf 53330676293657) (lf 7822176177757792567324) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 8781532961585907662860) (lf 581699) (lf 581699)) (node (lf 7047274597) (lf 7231970450385677025328) (lf 7047274597) (lf 7047274597)) (lf 3506547)) (node (node (lf 57727649128485) (lf 9150539918246993887276) (lf 57727649128485) (lf 57727649128485)) (node (lf 15034097864) (lf 108863462883376) (lf 15034097864) (lf 15034097864)) (node (lf 7449944113) (lf 8781641085360360095824) (lf 7449944113) (lf 7449944113)) (lf 109961767116830)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144021519279570988) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104984289417) (lf 9150539929242110165056) (lf 128104984289417) (lf 128104984289417)) (node (lf 134155184283858) (lf 129755526299716) (lf 134155184283858) (lf 134155184283858)) (lf 1859795)) (node (node (lf 774704907278172292) (lf 123155772080156) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103916265447589) (lf 103363220307976) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135028616763703452) (lf 8781641055673546145818) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1040509)) (node (node (lf 121506840682651) (lf 138552693194836) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557138605) (lf 8559982881516640485388) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930430971973) (lf 8191345250811324891172) (lf 59930430971973) (lf 59930430971973)) (lf 3195205)) (node (node (lf 15235063971) (lf 9298023790048298139676) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520135) (lf 96767358402586) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020816129196200) (lf 8560289146082511536176) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 1638595))) (node (node (node (lf 1089541) (lf 1116999922857476160) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 9372062998708729348180) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510272597) (lf 130856648556636) (lf 6510272597) (lf 6510272597)) (lf 9298276040562678857908)) (node (node (lf 5838675991) (lf 13423149096) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 8781442887394336833544) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612319) (lf 127554087092256) (lf 140202699612319) (lf 140202699612319)) (lf 794689)) (node (node (lf 52229017165851) (lf 8264843990133075312664) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575599) (lf 8781388846397831544844) (lf 12953575599) (lf 12953575599)) (node (lf 128108474179749) (lf 127555966140476) (lf 128108474179749) (lf 128108474179749)) (lf 3211601)) (node (node (lf 125906229469349) (lf 9372062967922403770396) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035209) (lf 120957017227296) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389500973) (lf 7674737355146901635140) (lf 8389500973) (lf 8389500973)) (lf 864774700667502616))) (node (node (node (lf 4764803079) (lf 1144037459983581280) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 8781280757807751200776) (lf 1433647) (lf 1433647)) (node (lf 14967087323) (lf 103364428267546) (lf 14967087323) (lf 14967087323)) (lf 16846119099)) (node (node (lf 101715631349897) (lf 139649520484396) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001528627387) (lf 8707754990291166740488) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332689952801) (lf 8707755003485306273824) (lf 53332689952801) (lf 53332689952801)) (lf 3244303)) (node (node (lf 999903581619609754) (lf 8265096191712208519192) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115691323553) (lf 8560081960708442816524) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777123) (lf 122059750096976) (lf 131407277777123) (lf 131407277777123)) (lf 3342687)) (node (node (lf 11745435815) (lf 8486529186987256873000) (lf 11745435815) (lf 11745435815)) (node (lf 5436465223) (lf 1441840) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 8781713136357328388164) (lf 140203773452463) (lf 140203773452463)) (lf 954848892238331932))) (node (node (node (lf 92919001325701) (lf 13423018008) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362477613) (lf 6493947543058389352456) (lf 4362477613) (lf 4362477613)) (node (lf 12839492374438441861204) (lf 8117414153830718210074) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1139548161054703836)) (node (node (lf 8043618171440365453450) (lf 13423345728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 103363488743436) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709958095056) (lf 7231916400593078714404) (lf 123709958095056) (lf 123709958095056)) (lf 3440943)) (node (node (lf 106113677910173) (lf 6862963500321660567580) (lf 106113677910173) (lf 106113677910173)) (node (lf 1859779) (lf 8781541968785162420236) (lf 1859779) (lf 1859779)) (node (lf 66527500754985) (lf 8191237171017337569328) (lf 66527500754985) (lf 66527500754985)) (lf 3219847)) (node (node (lf 89464347826477860678582308) (lf 9150611975841031946284) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15034097864) (lf 127555160834096) (lf 15034097864) (lf 15034097864)) (node (lf 893033) (lf 8560289170271767347292) (lf 893033) (lf 893033)) (lf 1144021518340046878)))) (node (node (node (node (lf 1335429) (lf 1026927929504596020) (lf 1335429) (lf 1335429)) (node (lf 8560081976655523119240) (lf 9298276011418640646208) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1761367) (lf 122059079008326) (lf 1761367) (lf 1761367)) (lf 7852564565)) (node (node (lf 774704907278172292) (lf 139648446742556) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134153036562613) (lf 120955406614536) (lf 134153036562613) (lf 134153036562613)) (node (lf 53332690001951) (lf 90170691190816) (lf 53332690001951) (lf 53332690001951)) (lf 8523817025)) (node (node (lf 103914654638221) (lf 136354475212896) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472877) (lf 7231844329804901122060) (lf 139101174472877) (lf 139101174472877)) (node (lf 107598678076773038304280612) (lf 103365904662576) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342661)) (node (node (lf 29140078370853) (lf 1117002669220626460) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035937878814244998) (lf 114359544709146) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742819) (lf 8781695110963702595632) (lf 7315742819) (lf 7315742819)) (lf 15033524320))) (node (node (node (lf 2483134469) (lf 123158725222496) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 9372081019704308629600) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510272537) (lf 129757942218856) (lf 6510272537) (lf 6510272537)) (lf 136905574121656)) (node (node (lf 14429659287) (lf 136350717116456) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 8191201120230085984264) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479582) (lf 8191147090228696973344) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178761)) (node (node (lf 4228112411) (lf 8264852997332330070040) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 108861046964236) (lf 12819325087) (lf 12819325087)) (node (lf 134705543946405) (lf 114362363281476) (lf 134705543946405) (lf 134705543946405)) (lf 3277145)) (node (node (lf 125905692565637) (lf 9371954882630858309662) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044945627757707400) (lf 130852622024736) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307900350637) (lf 8781541999571487998020) (lf 130307900350637) (lf 130307900350637)) (lf 1008889888743620632))) (node (node (node (lf 13355786375) (lf 1135033563021803622) (lf 13355786375) (lf 13355786375)) (node (lf 131404458762415) (lf 1114120) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967070931) (lf 122056126218266) (lf 14967070931) (lf 14967070931)) (lf 8389501021)) (node (node (lf 101165338640520) (lf 138550143057966) (lf 101165338640520) (lf 101165338640520)) (node (lf 137451705696443) (lf 8781641045777941495816) (lf 137451705696443) (lf 137451705696443)) (node (lf 6510321697) (lf 8707863089876363362336) (lf 6510321697) (lf 6510321697)) (lf 3162395)) (node (node (lf 18144022470681) (lf 8412724187497681911832) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115288670369) (lf 8117414146134136815628) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 127558113624156) (lf 131407143526599) (lf 131407143526599)) (lf 3359079)) (node (node (lf 15503515811) (lf 7084360466799689891884) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 1704016) (lf 6375989319) (lf 6375989319)) (node (lf 139654017630382) (lf 8560280150977884684358) (lf 139654017630382) (lf 139654017630382)) (lf 1008892087766876188))) (node (node (node (lf 900803497552822404) (lf 136349643374616) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751783081) (lf 8191047997842755108872) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441811996) (lf 8191237158922709663770) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9335178535360133824700)) (node (node (lf 33537319477275) (lf 136352327729216) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311925) (lf 120955675049996) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709957996704) (lf 8707655926492527198244) (lf 123709957996704) (lf 123709957996704)) (lf 3375413)) (node (node (lf 123708011454623) (lf 9297933718055750565916) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459221259480481796) (lf 8781587004781436207116) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121032745) (lf 7674737344151785357360) (lf 8121032745) (lf 8121032745)) (lf 10470121500)) (node (node (lf 128104447402149) (lf 8265096203806836424750) (lf 128104447402149) (lf 128104447402149)) (node (lf 14698602707) (lf 108864268189756) (lf 14698602707) (lf 14698602707)) (node (lf 892977) (lf 8707908159957497610334) (lf 892977) (lf 892977)) (lf 1026927928699289640)))) (node (node (node (node (lf 1335431) (lf 1144016569262653498) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1117015866312949856) (lf 1417261) (lf 1417261)) (node (lf 122609976631447) (lf 120960238452816) (lf 122609976631447) (lf 122609976631447)) (lf 16712114389)) (node (node (lf 148439304618014) (lf 117658348077086) (lf 148439304618014) (lf 148439304618014)) (node (lf 1564857) (lf 130851011411976) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664186958) (lf 8117306070738196004896) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1024121)) (node (node (lf 846764701413228684) (lf 136354743648356) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7084401006900703232156) (lf 8560009903114404757516) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497681093) (lf 120958090969136) (lf 130307497681093) (lf 130307497681093)) (lf 3260743)) (node (node (lf 95119098552483) (lf 9150539909450900865052) (lf 95119098552483) (lf 95119098552483)) (node (lf 128106595147973) (lf 130852219371546) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943843) (lf 8781532987974186729532) (lf 16040943843) (lf 16040943843)) (lf 16644595832))) (node (node (node (lf 11074084997) (lf 139651400097918) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 76974940848136) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120868889) (lf 7674566195271317061658) (lf 8120868889) (lf 8120868889)) (lf 17114833147)) (node (node (lf 14429708439) (lf 98967589650476) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 7674728314962298044424) (lf 12953526441) (lf 12953526441)) (node (lf 6510338141) (lf 8117414157129253093408) (lf 6510338141) (lf 6510338141)) (lf 3326217)) (node (node (lf 86441664369572614550798358) (lf 8264916047727113371672) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 127552744914956) (lf 17114325151) (lf 17114325151)) (node (lf 9003056068993060733092) (lf 129755526299716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244381)) (node (node (lf 8412490009117514285188) (lf 1117002670025932840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876635) (lf 107763145932836) (lf 876635) (lf 876635)) (node (lf 130307833233580) (lf 8781587035567761784900) (lf 130307833233580) (lf 130307833233580)) (lf 774704907143184412))) (node (node (node (lf 9740061028098481635332) (lf 1144050654123114616) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176731410598) (lf 108860778528776) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16846119067) (lf 7231916395095520575514) (lf 16846119067) (lf 16846119067)) (lf 68726792364093)) (node (node (lf 32437673631771) (lf 123157382692916) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026805) (lf 8707908112678497615880) (lf 35738222026805) (lf 35738222026805)) (node (lf 794705) (lf 107763145932836) (lf 794705) (lf 794705)) (lf 3440927)) (node (node (lf 53328528793625) (lf 8264852999531353325596) (lf 53328528793625) (lf 53328528793625)) (node (lf 869299194305052832) (lf 8117450174931155845132) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1044962122311188646) (lf 129757271130206) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3244397)) (node (node (lf 8486285992611741450374) (lf 9371810775139363586092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 778319) (lf 1933420) (lf 778319) (lf 778319)) (node (lf 7449976913) (lf 8781695123058330501190) (lf 7449976913) (lf 7449976913)) (lf 1134992877333479452))) (node (node (node (lf 900812294652502148) (lf 92369446043676) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 97318457409704) (lf 90169080578056) (lf 97318457409704) (lf 97318457409704)) (node (lf 139103053766869) (lf 8117459189826991996954) (lf 139103053766869) (lf 139103053766869)) (lf 140204578824415)) (node (node (lf 51131384569883) (lf 15034024032) (lf 51131384569883) (lf 51131384569883)) (node (lf 33538661785629) (lf 130851279847436) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023779) (lf 8560136017098110894116) (lf 15504023779) (lf 15504023779)) (lf 3408183)) (node (node (lf 123708011454617) (lf 8264952078723155656732) (lf 123708011454617) (lf 123708011454617)) (node (lf 954873085387358340) (lf 8560289126291302236172) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835915977) (lf 8781541988576371720240) (lf 136904835915977) (lf 136904835915977)) (lf 11275427880)) (node (node (lf 101716705222821) (lf 9297996781644673400884) (lf 101716705222821) (lf 101716705222821)) (node (lf 1744981) (lf 127555966140476) (lf 1744981) (lf 1744981)) (lf 7047094321) (lf 837764098019508268))))) (node (node (node (node (node (lf 155653) (lf 1026927928967725100) (lf 155653) (lf 155653)) (node (lf 128104447385737) (lf 1135017069743407162) (lf 128104447385737) (lf 128104447385737)) (node (lf 134705007206597) (lf 120959433146436) (lf 134705007206597) (lf 134705007206597)) (lf 2007251)) (node (node (lf 147337511018500) (lf 13423050780) (lf 147337511018500) (lf 147337511018500)) (node (lf 11363716799950966136868) (lf 8707601867903835865096) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1135030266232520916) (lf 8560226083593100328986) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 140204511576254)) (node (node (lf 10478164998020038606860) (lf 17047289982) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139101174472891) (lf 7674539165976971395084) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772442787) (lf 8781532974780047196196) (lf 15772442787) (lf 15772442787)) (lf 3350935)) (node (node (lf 1008911880453079192) (lf 9297996768450533867548) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12027664488512300269574) (lf 87971265249306) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835670185) (lf 8560280138883256778800) (lf 136904835670185) (lf 136904835670185)) (lf 12886040640))) (node (node (node (lf 1597587) (lf 1026927930309902400) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 9150548947436481200212) (lf 59926672416781) (lf 59926672416781)) (node (lf 118211594469526) (lf 122060555403356) (lf 118211594469526) (lf 118211594469526)) (lf 16443547861)) (node (node (lf 14161240211) (lf 94569274638376) (lf 14161240211) (lf 14161240211)) (node (lf 1368215) (lf 8191147077034557440008) (lf 1368215) (lf 1368215)) (node (lf 140202833862871) (lf 107762877497376) (lf 140202833862871) (lf 140202833862871)) (lf 991329)) (node (node (lf 990895282853224588) (lf 5829873772398985314328) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341791) (lf 8117306059743079727116) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132901) (lf 107764756545596) (lf 130307766132901) (lf 130307766132901)) (lf 3260747)) (node (node (lf 99517413531813) (lf 9371954881531346681884) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035269) (lf 107762877497376) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389501035) (lf 8560280145480326545468) (lf 8389501035) (lf 8389501035)) (lf 702645114081869848))) (node (node (node (lf 882795696314450053) (lf 1144030862913814612) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1062952877965025444) (lf 7674476113383164837896) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241869851) (lf 7674584209669826576410) (lf 6241869851) (lf 6241869851)) (lf 17114816731)) (node (node (lf 2214797321) (lf 123156845821996) (lf 2214797321) (lf 2214797321)) (node (lf 16711622809) (lf 8117459179931387346952) (lf 16711622809) (lf 16711622809)) (node (lf 794719) (lf 8560172043696106668064) (lf 794719) (lf 794719)) (lf 3326221)) (node (node (lf 122608365609119) (lf 1008916277895102488) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362575905) (lf 7674638245168773726220) (lf 4362575905) (lf 4362575905)) (node (lf 61029808365639) (lf 127556637229126) (lf 61029808365639) (lf 61029808365639)) (lf 3244383)) (node (node (lf 3154452519) (lf 8265105207707556298792) (lf 3154452519) (lf 3154452519)) (node (lf 1794187) (lf 127554355527716) (lf 1794187) (lf 1794187)) (node (lf 8523735143) (lf 8707863109667572662340) (lf 8523735143) (lf 8523735143)) (lf 864776899690758172))) (node (node (node (lf 1188972293469052932) (lf 98966247473176) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3288719401) (lf 129751499767816) (lf 3288719401) (lf 3288719401)) (node (lf 53332555767837) (lf 8707655920994969059354) (lf 53332555767837) (lf 53332555767837)) (lf 139104664527037)) (node (node (lf 6862900449933387776138) (lf 136351925076026) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504349) (lf 90169349013516) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212065) (lf 127554355527716) (lf 123710025212065) (lf 123710025212065)) (lf 3326241)) (node (node (lf 10625756950164884652056) (lf 8412471988117571960860) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1614019) (lf 7674737324360576057356) (lf 1614019) (lf 1614019)) (node (lf 57731273498665) (lf 7305793455477668479024) (lf 57731273498665) (lf 57731273498665)) (lf 3252619)) (node (node (lf 31338833158153) (lf 8412724198492798189612) (lf 31338833158153) (lf 31338833158153)) (node (lf 15034097864) (lf 114361021104176) (lf 15034097864) (lf 15034097864)) (node (lf 909393) (lf 8560289163674697580624) (lf 909393) (lf 909393)) (lf 954870333990141982)))) (node (node (node (node (lf 1106053) (lf 954858787842981934) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 9150593972437638709312) (lf 128105521160329) (lf 128105521160329)) (node (lf 134154714497220) (lf 130855037943876) (lf 134154714497220) (lf 134154714497220)) (lf 137455329886418)) (node (node (lf 85771370446980) (lf 125354795368476) (lf 85771370446980) (lf 85771370446980)) (node (lf 134702591025317) (lf 107761266884616) (lf 134702591025317) (lf 134702591025317)) (node (lf 1135030266232471708) (lf 8560289133987883630618) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8523849793)) (node (node (lf 103914386186381) (lf 123159664394326) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138589) (lf 6051252709085342334988) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930430971941) (lf 8707854084876131860516) (lf 59930430971941) (lf 59930430971941)) (lf 3227973)) (node (node (lf 124255955353763) (lf 9371810766343270563868) (lf 124255955353763) (lf 124255955353763)) (node (lf 127008023044231) (lf 103364428267546) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020815994978472) (lf 8707863098672456384560) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 14228217940))) (node (node (node (lf 872488965) (lf 1135012668542779456) (lf 872488965) (lf 872488965)) (node (lf 59927477723149) (lf 9150593984532266614870) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120885333) (lf 127558247841886) (lf 8120885333) (lf 8120885333)) (lf 991337)) (node (node (lf 5838725143) (lf 123156577386536) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 7231970428395444469768) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 129753110380576) (lf 140202699579551) (lf 140202699579551)) (lf 3162371)) (node (node (lf 2214846487) (lf 900806797093486616) (lf 2214846487) (lf 2214846487)) (node (lf 12953575583) (lf 96766418878476) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 129754989428796) (lf 134706081079493) (lf 134706081079493)) (lf 3244369)) (node (node (lf 125905424130181) (lf 9371720695450234617886) (lf 125905424130181) (lf 125905424130181)) (node (lf 1044949476249747652) (lf 122056528871456) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792429613) (lf 8117459212916736180292) (lf 68726792429613) (lf 68726792429613)) (lf 109961364463640))) (node (node (node (lf 581639) (lf 1144037463741677664) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 84671522357256) (lf 7449485359) (lf 7449485359)) (node (lf 14832853203) (lf 107762474844186) (lf 14832853203) (lf 14832853203)) (lf 9372081034554964132026)) (node (node (lf 828750302635278472) (lf 105564793733166) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001394393243) (lf 8117504215927661133832) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338081) (lf 8117504229121800667168) (lf 6510338081) (lf 6510338081)) (lf 3260687)) (node (node (lf 999903581619609750) (lf 9150539907251877609496) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557171377) (lf 8707655913298387664908) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643271) (lf 127557308317776) (lf 128108608643271) (lf 128108608643271)) (lf 3514795)) (node (node (lf 11342766215) (lf 9150611973642008690728) (lf 11342766215) (lf 11342766215)) (node (lf 6376005711) (lf 1540156) (lf 6376005711) (lf 6376005711)) (node (lf 139654017663206) (lf 8117504250012521594950) (lf 139654017663206) (lf 139654017663206)) (lf 954870333855924252))) (node (node (node (lf 110511187370117) (lf 116558433779736) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477609) (lf 6936669400828223897608) (lf 4362477609) (lf 4362477609)) (node (lf 12839366271999406669852) (lf 8560136011600552755226) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1139548161054703804)) (node (node (lf 8043618172539877081226) (lf 116561118134336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860061) (lf 107761535320076) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714698912) (lf 7674638258362913259556) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457327)) (node (node (lf 123705863954589) (lf 7084324429206577840156) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 8117504218126684389388) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 8560172052492199690288) (lf 8121032805) (lf 8121032805)) (lf 3416479)) (node (node (lf 89464347790445215167578120) (lf 9372062976718496792620) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 14430150867) (lf 129754184122416) (lf 14430150867) (lf 14430150867)) (node (lf 7315726417) (lf 8707863122861712195676) (lf 7315726417) (lf 7315726417)) (lf 878296496611885096)))) (node (node (node (node (lf 1597573) (lf 1135014320561684532) (lf 1597573) (lf 1597573)) (node (lf 8560118005452542083208) (lf 9372062987713613070400) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5839151175) (lf 127556637229126) (lf 5839151175) (lf 5839151175)) (lf 7852433461)) (node (node (lf 148437157003270) (lf 92369580261406) (lf 148437157003270) (lf 148437157003270)) (node (lf 134152768102564) (lf 122054918258696) (lf 134152768102564) (lf 134152768102564)) (node (lf 69825498701855) (lf 6493992592248802672672) (lf 69825498701855) (lf 69825498701855)) (lf 1040481)) (node (node (lf 121506840682637) (lf 138553498501216) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472861) (lf 7674566187574735667212) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307766132963) (lf 107763951239216) (lf 130307766132963) (lf 130307766132963)) (lf 3162439)) (node (node (lf 55528357437477) (lf 1135017067730141212) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 120956614574106) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 7305793462074738245692) (lf 16040960235) (lf 16040960235)) (lf 15033983072))) (node (node (node (lf 4630618117) (lf 123158725681248) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 9150621013826612281444) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120885273) (lf 130857453863016) (lf 8120885273) (lf 8120885273)) (lf 16712106168)) (node (node (lf 10671546515) (lf 138549740404776) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 8560136001704948105224) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621446814) (lf 8560081971703559094304) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3211529)) (node (node (lf 6375596059) (lf 9150296712871999160344) (lf 6375596059) (lf 6375596059)) (node (lf 17114325179) (lf 114358605185036) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 120959433146436) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490139)) (node (node (lf 125906229436549) (lf 9372080983420424912926) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476249747592) (lf 1343524) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127639725) (lf 8117504248913009967172) (lf 139104127639725) (lf 139104127639725)) (lf 711654512359882780))) (node (node (node (lf 13355901063) (lf 1144040762276560998) (lf 13355901063) (lf 13355901063)) (node (lf 104465417232550) (lf 96766150443016) (lf 104465417232550) (lf 104465417232550)) (node (lf 16846151899) (lf 127553684439066) (lf 16846151899) (lf 16846151899)) (lf 8389500989)) (node (node (lf 828750302635278472) (lf 102266661453876) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 137451571470490) (lf 8560289124092278980616) (lf 137451571470490) (lf 137451571470490)) (node (lf 6510321745) (lf 8707908125872637149216) (lf 6510321745) (lf 6510321745)) (lf 3195163)) (node (node (lf 35736342749213) (lf 9150593950447406153752) (lf 35736342749213) (lf 35736342749213)) (node (lf 7121298999747529801888) (lf 8560136003903971360780) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143297191) (lf 129757136912476) (lf 131407143297191) (lf 131407143297191)) (lf 3408231)) (node (node (lf 11745419399) (lf 9297969755648862617644) (lf 11745419399) (lf 11745419399)) (node (lf 7449731143) (lf 1802332) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983726) (lf 8707854103567829532742) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1008913529384468508))) (node (node (node (lf 900812293645844612) (lf 138548666662936) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751766697) (lf 8559982879317617229832) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709890978005) (lf 8560172040397571784730) (lf 123709890978005) (lf 123709890978005)) (lf 1139544861982818492)) (node (node (lf 51129505521691) (lf 138551351017536) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221912093) (lf 122055186694156) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709823778976) (lf 8781442902787499622436) (lf 123709823778976) (lf 123709823778976)) (lf 3391797)) (node (node (lf 106113677893785) (lf 6862999529118679597084) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953940565910645915652) (lf 8560280119092047478796) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835916005) (lf 8191246178216592326704) (lf 136904835916005) (lf 136904835916005)) (lf 13087506460)) (node (node (lf 97318121824393) (lf 9371900848231422787630) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430134419) (lf 114361826410556) (lf 14430134419) (lf 14430134419)) (node (lf 7315529777) (lf 8781713150650979549278) (lf 7315529777) (lf 7315529777)) (lf 1135014319756378152)))) (node (node (node (node (lf 1597575) (lf 1144021520219095098) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 1135030264822464608) (lf 33538393350181) (lf 33538393350181)) (node (lf 118211661586583) (lf 122059750096976) (lf 118211661586583) (lf 118211661586583)) (lf 16712114357)) (node (node (lf 1216014783430770694) (lf 123155906297886) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1515687) (lf 7231916385199915925512) (lf 1515687) (lf 1515687)) (node (lf 105784551419033653416149022) (lf 8191093047033168429088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8389599297)) (node (node (lf 990879889489084556) (lf 136354877866086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298023808194401697964) (lf 90169349013516) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497681061) (lf 122057602613296) (lf 130307497681061) (lf 130307497681061)) (lf 3342663)) (node (node (lf 125905424130211) (lf 8265105201110486532124) (lf 125905424130211) (lf 125905424130211)) (node (lf 110514274869385) (lf 90170691190816) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 8117459208518689669180) (lf 16846282987) (lf 16846282987)) (lf 16912572540))) (node (node (node (lf 13221568645) (lf 1008922877850550356) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 6493884492663606050824) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967193) (lf 8117288053041151606810) (lf 8120967193) (lf 8120967193)) (lf 16980599019)) (node (node (lf 14429642887) (lf 102266124582956) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 8117450172732132589576) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051153) (lf 8191201133424225517600) (lf 53332690051153) (lf 53332690051153)) (lf 3178765)) (node (node (lf 88521357615255) (lf 9150359763266782461976) (lf 88521357615255) (lf 88521357615255)) (node (lf 9371810785588751483038) (lf 129751768203276) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9003074083391570215076) (lf 130855037943876) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277149)) (node (node (lf 8412526037914533249156) (lf 1144024267790204968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1486246157188972610) (lf 108862657576996) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 138554371817644) (lf 8560280149878373056580) (lf 138554371817644) (lf 138554371817644)) (lf 878296495806578716))) (node (node (node (lf 1188963496369373188) (lf 1144052853146370172) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130854635823270) (lf 114358336749576) (lf 130854635823270) (lf 130854635823270)) (node (lf 9224371956933029675162) (lf 7305703371390492999706) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180253)) (node (node (lf 10404368998033204142098) (lf 138550545711156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026797) (lf 8781695088973470040072) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510223393) (lf 108862657576996) (lf 6510223393) (lf 6510223393)) (lf 3490079)) (node (node (lf 53330676293663) (lf 9371657643955939688476) (lf 53330676293663) (lf 53330676293663)) (node (lf 869299194036617376) (lf 8191237151226128269324) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1071984270166769830) (lf 129757942218856) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3309933)) (node (node (lf 1384489) (lf 1008916279237279788) (lf 1384489) (lf 1384489)) (node (lf 909391) (lf 1949806) (lf 909391) (lf 909391)) (node (lf 7449976881) (lf 8781713137456840015942) (lf 7449976881) (lf 7449976881)) (lf 1144000076588236828))) (node (node (node (lf 1155211) (lf 94568469331996) (lf 1155211) (lf 1155211)) (node (lf 105564995961004) (lf 6493992579054663139336) (lf 105564995961004) (lf 105564995961004)) (node (lf 139103322218709) (lf 8191246166121964421146) (lf 139103322218709) (lf 139103322218709)) (lf 140204578824383)) (node (node (lf 33537319477261) (lf 15302459492) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810925) (lf 5903651734897633214476) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772459235) (lf 7674728330355460833316) (lf 15772459235) (lf 15772459235)) (lf 3424567)) (node (node (lf 864779649745649816) (lf 9297969746852769595420) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1026930679425286276) (lf 8707863078881247084556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608430249) (lf 8117504237917893689392) (lf 128108608430249) (lf 128108608430249)) (lf 11543863340)) (node (node (lf 97318121808009) (lf 9298023803242437673012) (lf 97318121808009) (lf 97318121808009)) (node (lf 5704933445) (lf 129754989428796) (lf 5704933445) (lf 5704933445)) (lf 663601) (lf 878304193461829676))))) (node (node (node (node (node (lf 155655) (lf 1135001673426501676) (lf 155655) (lf 155655)) (node (lf 101716705222793) (lf 1008916280579457088) (lf 101716705222793) (lf 101716705222793)) (node (lf 1098999269653364932) (lf 122058944790596) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2056419)) (node (node (lf 147337511141389) (lf 116558702215196) (lf 147337511141389) (lf 147337511141389)) (node (lf 1387172460931514421) (lf 8781388844198808289288) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1008927827197329564) (lf 8781587012478017601562) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 140203706269886)) (node (node (lf 88521223397517) (lf 123159530176596) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399599773) (lf 8117261023746805940236) (lf 103916399599773) (lf 103916399599773)) (node (lf 8634112179769926238370) (lf 8117504231320823922724) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567)) (node (node (lf 1008911880453062808) (lf 900825489059872796) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12027736546106338197510) (lf 90170288537626) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020816129425576) (lf 8707854091473201627184) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 13087801408))) (node (node (node (lf 1597603) (lf 1035935129564659776) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 9150593983432754987092) (lf 33538124849165) (lf 33538124849165)) (node (lf 122060220711062) (lf 127558113624156) (lf 122060220711062) (lf 122060220711062)) (lf 16443547829)) (node (node (lf 115459056910483) (lf 95668786282536) (lf 115459056910483) (lf 115459056910483)) (node (lf 104465954029718) (lf 8560081958509419560968) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202833862815) (lf 114359947362336) (lf 140202833862815) (lf 140202833862815)) (lf 991297)) (node (node (lf 1302559) (lf 7084252369413516525592) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 8560027917512914272268) (lf 4228243487) (lf 4228243487)) (node (lf 134705812644037) (lf 108864268189756) (lf 134705812644037) (lf 134705812644037)) (lf 3342667)) (node (node (lf 95119098552453) (lf 9150611967044938924060) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455598217) (lf 108862389141536) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501029) (lf 8781641074365243818044) (lf 8389501029) (lf 8389501029)) (lf 878287699444989976))) (node (node (node (lf 1105927) (lf 1144031966183538774) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 8117197971152999383048) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376087579) (lf 8191093043734633545754) (lf 6376087579) (lf 6376087579)) (lf 17114816699)) (node (node (lf 3825410057) (lf 136350985551916) (lf 3825410057) (lf 3825410057)) (node (lf 9150449853405299277976) (lf 8191246156226359771144) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338081) (lf 8707745996286051516448) (lf 6510338081) (lf 6510338081)) (lf 3162383)) (node (node (lf 855771900802187414) (lf 1135017067461705752) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362477601) (lf 8117360102938608271372) (lf 4362477601) (lf 4362477601)) (node (lf 13208364209916567371814) (lf 129755660517446) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3277151)) (node (node (lf 6912548903) (lf 9150548923247225389096) (lf 6912548903) (lf 6912548903)) (node (lf 1925259) (lf 129753378816036) (lf 1925259) (lf 1925259)) (node (lf 7449927727) (lf 8781650085962545086532) (lf 7449927727) (lf 7449927727)) (lf 109961632899100))) (node (node (node (lf 92919001325703) (lf 102264782405656) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362477615) (lf 130851011411976) (lf 4362477615) (lf 4362477615)) (node (lf 68725987057693) (lf 8781442897289941483546) (lf 68725987057693) (lf 68725987057693)) (lf 139104664395965)) (node (node (lf 8043492070650799079562) (lf 138550948364346) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860085) (lf 1146892) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025113761) (lf 129753378816036) (lf 123710025113761) (lf 123710025113761)) (lf 3375401)) (node (node (lf 10625756967207516225564) (lf 9150341751067296202780) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630403) (lf 8560181039900245147660) (lf 1630403) (lf 1630403)) (node (lf 8121032807) (lf 7674728336952530599984) (lf 8121032807) (lf 8121032807)) (lf 3449251)) (node (node (lf 57727112224777) (lf 9150593961442522431532) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712328) (lf 120958090969136) (lf 1712328) (lf 1712328)) (node (lf 909361) (lf 8781650092559614853200) (lf 909361) (lf 909361)) (lf 1008893187278503966)))) (node (node (node (node (lf 1138821) (lf 878307492533633076) (lf 1138821) (lf 1138821)) (node (lf 6789194545579406164104) (lf 9298167925027583557696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1098999269653364932) (lf 114362497499206) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007157)) (node (node (lf 94567463469188) (lf 136349911810076) (lf 94567463469188) (lf 94567463469188)) (node (lf 103366442524836) (lf 108860778528776) (lf 103366442524836) (lf 103366442524836)) (node (lf 1826911) (lf 8707863086577828479002) (lf 1826911) (lf 1826911)) (lf 1040505)) (node (node (lf 121506572230797) (lf 136353804124246) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472885) (lf 87970325725196) (lf 139101174472885) (lf 139101174472885)) (node (lf 57731139018789) (lf 8781641061171104284708) (lf 57731139018789) (lf 57731139018789)) (lf 3260741)) (node (node (lf 1351717) (lf 954873082634993692) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 107762474844186) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925227) (lf 8781650074967428808752) (lf 1925227) (lf 1925227)) (lf 14228676692))) (node (node (node (lf 2483101701) (lf 1135014321366990912) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 9298276029010826690656) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167513) (lf 129757271130206) (lf 5839167513) (lf 5839167513)) (lf 136905641238713)) (node (node (lf 10268893331) (lf 125355600674856) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 7305757404690416893960) (lf 3825541145) (lf 3825541145)) (node (lf 1144037465621479638) (lf 7231916398394055458848) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3195139)) (node (node (lf 4228128799) (lf 7822131139562495524888) (lf 4228128799) (lf 4228128799)) (node (lf 17114341567) (lf 103363488743436) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 130854501072956) (lf 134706081079461) (lf 134706081079461)) (lf 3260753)) (node (node (lf 99517413499013) (lf 9371783745845017919518) (lf 99517413499013) (lf 99517413499013)) (node (lf 936859236700815496) (lf 127554087092256) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429788191944845590572) (lf 8560181070686570725444) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 109961363873816))) (node (node (node (lf 10134560903) (lf 1135032463510175844) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567662002214) (lf 87970057289736) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16846135515) (lf 108861986488346) (lf 16846135515) (lf 16846135515)) (lf 2072701)) (node (node (lf 87971199107208) (lf 13423198254) (lf 87971199107208) (lf 87971199107208)) (node (lf 138001528610971) (lf 8191345235418162102280) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510321745) (lf 8191345248612301635616) (lf 6510321745) (lf 6510321745)) (lf 3326223)) (node (node (lf 999903581552459926) (lf 8265105198911463276568) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557171361) (lf 8781442889593360089100) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407277777095) (lf 130855843250256) (lf 131407277777095) (lf 131407277777095)) (lf 3391845)) (node (node (lf 15503532199) (lf 9150620980841263448104) (lf 15503532199) (lf 15503532199)) (node (lf 7449747535) (lf 1605700) (lf 7449747535) (lf 7449747535)) (node (lf 131407344877742) (lf 8191291226307494019142) (lf 131407344877742) (lf 131407344877742)) (lf 963856091493089308))) (node (node (node (lf 110512261243017) (lf 123155503644696) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524526761) (lf 7305604282303086018568) (lf 97318524526761) (lf 97318524526761)) (node (lf 12839492374438441861148) (lf 7305793443383040573466) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1139548161054572732)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 108861046964236) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709958095008) (lf 8117360116132747804708) (lf 123709958095008) (lf 123709958095008)) (lf 3506479)) (node (node (lf 106113677910169) (lf 900814493943431196) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459221260487139394) (lf 8191291194421656813580) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047258153) (lf 8707746005082144538672) (lf 7047258153) (lf 7047258153)) (lf 3383707)) (node (node (lf 97318121824421) (lf 7822284274044454305838) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698586323) (lf 130853695766576) (lf 14698586323) (lf 14698586323)) (node (lf 7315726385) (lf 8781650099156684619868) (lf 7315726385) (lf 7315726385)) (lf 878300894658461736)))) (node (node (node (node (lf 1138823) (lf 1144021519816441908) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123400) (lf 1026937276695609428) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6376054855) (lf 129755660517446) (lf 6376054855) (lf 6376054855)) (lf 16980582645)) (node (node (lf 148439304486918) (lf 13423067166) (lf 148439304486918) (lf 148439304486918)) (node (lf 134153036538020) (lf 127552476479496) (lf 134153036538020) (lf 134153036538020)) (node (lf 52232909938719) (lf 6936714450018637217824) (lf 52232909938719) (lf 52232909938719)) (lf 1040449)) (node (node (lf 121508719763613) (lf 139653010145376) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905971869) (lf 8117288045344570212364) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108474425541) (lf 108863462883376) (lf 128108474425541) (lf 128108474425541)) (lf 3211591)) (node (node (lf 55528894308389) (lf 8265096193911231774748) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 122056126218266) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726115) (lf 8117450201319434911804) (lf 15906726115) (lf 15906726115)) (lf 15436177510))) (node (node (node (lf 4630814725) (lf 136352864755832) (lf 4630814725) (lf 4630814725)) (node (lf 130304812916909) (lf 76974940848136) (lf 130304812916909) (lf 130304812916909)) (node (lf 8120967253) (lf 130857722298476) (lf 8120967253) (lf 8120967253)) (lf 136905574121656)) (node (node (lf 14429642899) (lf 139649252048936) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 8781496930589865377800) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530088606) (lf 8781442900588476366880) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3227913)) (node (node (lf 6375596055) (lf 7084306412609045069848) (lf 6375596055) (lf 6375596055)) (node (lf 12819226783) (lf 120955675049996) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229092) (lf 122058944790596) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178845)) (node (node (lf 6641602578041397330052) (lf 1008916278968844328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044949476249731208) (lf 96768029491236) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590573) (lf 8191291225207982391364) (lf 139104127590573) (lf 139104127590573)) (lf 878288799225069596))) (node (node (node (lf 13356032135) (lf 1135043454868357240) (lf 13356032135) (lf 13356032135)) (node (lf 130853696299174) (lf 103363220307976) (lf 130853696299174) (lf 130853696299174)) (node (lf 14967070875) (lf 129752707727386) (lf 14967070875) (lf 14967070875)) (lf 8389369917)) (node (node (lf 101165808427144) (lf 105565196386356) (lf 101165808427144) (lf 101165808427144)) (node (lf 137451705688218) (lf 8707863076682223829000) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332555735073) (lf 96768029491236) (lf 53332555735073) (lf 53332555735073)) (lf 3277083)) (node (node (lf 53328528793629) (lf 7084261378811794538524) (lf 53328528793629) (lf 53328528793629)) (node (lf 869299194305118384) (lf 8781496932788888633356) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071984270166999238) (lf 130856648556636) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539303)) (node (node (lf 15503581351) (lf 7084387488397454164012) (lf 15503581351) (lf 15503581351)) (node (lf 647239) (lf 1818718) (lf 647239) (lf 647239)) (node (lf 7449976937) (lf 8560289158177139441734) (lf 7449976937) (lf 7449976937)) (lf 1116978478823964700))) (node (node (node (lf 7379454317793297612932) (lf 139648178307096) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 864788446912544936) (lf 6936696422425988169736) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103322218715) (lf 8707745992987516633114) (lf 139103322218715) (lf 139103322218715)) (lf 2089087)) (node (node (lf 33537051025421) (lf 139650862661696) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311917) (lf 127552744914956) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 7231970443788607258660) (lf 6913040483) (lf 6913040483)) (lf 3473717)) (node (node (lf 123705863938201) (lf 7084360458003596869660) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377215173) (lf 8707854071681992327180) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659657) (lf 8560181059691454447664) (lf 128108608659657) (lf 128108608659657)) (lf 10604339230)) (node (node (lf 128104984289447) (lf 7084387492795500675124) (lf 128104984289447) (lf 128104984289447)) (node (lf 14698569875) (lf 120958896275516) (lf 14698569875) (lf 14698569875)) (lf 860241) (lf 1144021519011135528)))) (node (node (node (node (lf 1204363) (lf 109964250579008) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1144037464077221984) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976533143) (lf 127557308317776) (lf 122609976533143) (lf 122609976533143)) (lf 16980549861)) (node (node (lf 1234031379621265427) (lf 125354929586206) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 1515671) (lf 7305703361494888349704) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664121374) (lf 8560027928508030550048) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1024097)) (node (node (lf 990895282853224602) (lf 138555109113976) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808194401697948) (lf 6493992581253686394892) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 125909316706469) (lf 127555160834096) (lf 125909316706469) (lf 125909316706469)) (lf 3162443)) (node (node (lf 99517413499043) (lf 9371909845535072895004) (lf 99517413499043) (lf 99517413499043)) (node (lf 128107132035271) (lf 1310752) (lf 128107132035271) (lf 128107132035271)) (node (lf 1126030764565946594) (lf 8191246184813662093372) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 16913031292))) (node (node (node (lf 11074117765) (lf 1117009265149542484) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 6936606350433440595976) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549304248956256280) (lf 8560009910810986151962) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 105564659515436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 8560172030501967134728) (lf 16711688377) (lf 16711688377)) (node (lf 6510338141) (lf 8560136014899087638560) (lf 6510338141) (lf 6510338141)) (lf 3195149)) (node (node (lf 105014166282395) (lf 900818891721572376) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 130851279847436) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 114362497499206) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342685)) (node (node (lf 8412526040113556504708) (lf 7896161319033439420456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794243) (lf 114360215797796) (lf 1794243) (lf 1794243)) (node (lf 1135037413930598572) (lf 8707854102468317904964) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 878300893853155356))) (node (node (node (lf 1188972292462395396) (lf 85772107743256) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1450033) (lf 120955406614536) (lf 1450033) (lf 1450033)) (node (lf 1810525) (lf 7674638252865355120666) (lf 1810525) (lf 1810525)) (lf 139105067180221)) (node (node (lf 120407060603027) (lf 105565599039546) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738222026781) (lf 8781713103371979554824) (lf 35738222026781) (lf 35738222026781)) (node (lf 794657) (lf 114360215797796) (lf 794657) (lf 794657)) (lf 3178785)) (node (node (lf 35736342732825) (lf 7084306414808068325404) (lf 35736342732825) (lf 35736342732825)) (node (lf 869298094524989600) (lf 8560172032700990390284) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1071983720075411622) (lf 130857453863016) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3285391)) (node (node (lf 22542605918217) (lf 8265096202707324796972) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 103365904662576) (lf 1712209) (lf 1712209)) (node (lf 909417) (lf 8191345275000580702288) (lf 909417) (lf 909417)) (lf 878300893987373086))) (node (node (node (lf 1269899) (lf 98966515908636) (lf 1269899) (lf 1269899)) (node (lf 105564995961000) (lf 6936714436824497684488) (lf 105564995961000) (lf 105564995961000)) (node (lf 123709890928797) (lf 8560181047596826542106) (lf 123709890928797) (lf 123709890928797)) (lf 140203773386943)) (node (node (lf 51129505521677) (lf 15436677222) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570810909) (lf 84671790792716) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789603) (lf 8117450188125295378468) (lf 15369789603) (lf 15369789603)) (lf 3473719)) (node (node (lf 1008894837821505688) (lf 7084387479601361141788) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8412670170696942895236) (lf 8707908114877520871436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 8191291214212866113584) (lf 136904835899593) (lf 136904835899593)) (lf 12080734260)) (node (node (lf 128104984289445) (lf 9371810779537410097204) (lf 128104984289445) (lf 128104984289445)) (node (lf 51132995625029) (lf 130854501072956) (lf 51132995625029) (lf 51132995625029)) (lf 1666398940121808978) (lf 109962706640940))))) (node (node (node (node (node (lf 548883) (lf 1144008872681259052) (lf 548883) (lf 548883)) (node (lf 128105521225897) (lf 1135017070146060352) (lf 128105521225897) (lf 128105521225897)) (node (lf 120960574963908) (lf 127556503011396) (lf 120960574963908) (lf 120960574963908)) (lf 2056403)) (node (node (lf 1206988891270258692) (lf 117658213859356) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1387172460663054372) (lf 96766150443016) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1135030266232520860) (lf 8560280126788628873242) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8523849849)) (node (node (lf 103914654638235) (lf 125358553464916) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100906021037) (lf 8191048000041778364428) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 8191291207615796346916) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 11208532131) (lf 8265006121918684200988) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1261594) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 8781641067768174051376) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 1638539))) (node (node (node (lf 7158066364012550996100) (lf 1116998270033264704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 9298185950421209350228) (lf 59927477723173) (lf 59927477723173)) (node (lf 999917328870719638) (lf 129757136912476) (lf 999917328870719638) (lf 999917328870719638)) (lf 16443416757)) (node (node (lf 2080579607) (lf 105564391079976) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 8707655911099364409352) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612375) (lf 120957017227296) (lf 140202699612375) (lf 140202699612375)) (lf 8120967233)) (node (node (lf 2214846491) (lf 900805697581842456) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 8707601870102859120652) (lf 12953575611) (lf 12953575611)) (node (lf 134705812644005) (lf 120958896275516) (lf 134705812644005) (lf 134705812644005)) (lf 3178833)) (node (node (lf 125905692598437) (lf 9298275991627431346204) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595131529) (lf 114359947362336) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693613) (lf 8781695117560772362300) (lf 7315693613) (lf 7315693613)) (lf 711652313336627224))) (node (node (node (lf 73735) (lf 1117015862219309152) (lf 73735) (lf 73735)) (node (lf 1062952877763625100) (lf 8559919828922833928200) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 104576584825608357357961242) (lf 8707601877799440515098) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846250171)) (node (node (lf 88520954929289) (lf 138550008840236) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559963) (lf 8560181037701221892104) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338129) (lf 8781532972581023940640) (lf 6510338129) (lf 6510338129)) (lf 3211535)) (node (node (lf 999887088878043286) (lf 7896161310237346398232) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115691421857) (lf 8191147079233580695564) (lf 106115691421857) (lf 106115691421857)) (node (lf 13208364209916567142438) (lf 120960238452816) (lf 13208364209916567142438) (lf 13208364209916567142438)) (lf 3318163)) (node (node (lf 6912598055) (lf 9150593959243499175976) (lf 6912598055) (lf 6912598055)) (node (lf 128657491771530) (lf 130852890460196) (lf 128657491771530) (lf 128657491771530)) (node (lf 140203773485231) (lf 8781695121958818873412) (lf 140203773485231) (lf 140203773485231)) (lf 109964250284060))) (node (node (node (lf 110511187370119) (lf 105563317338136) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703017) (lf 84671522357256) (lf 3288703017) (lf 3288703017)) (node (lf 68725718556701) (lf 7231970438291049119770) (lf 68725718556701) (lf 68725718556701)) (lf 139104127525053)) (node (node (lf 8043618172539944263818) (lf 139650460008506) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064438813) (lf 96766418878476) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890896033) (lf 130852890460196) (lf 123709890896033) (lf 123709890896033)) (lf 3408169)) (node (node (lf 10625756967207516209176) (lf 6641602571436743295004) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1728707) (lf 8707754992490189996044) (lf 1728707) (lf 1728707)) (node (lf 7047274537) (lf 8117450194722365145136) (lf 7047274537) (lf 7047274537)) (lf 3187075)) (node (node (lf 57727649128457) (lf 9371954890327439704108) (lf 57727649128457) (lf 57727649128457)) (node (lf 1835217) (lf 122057602613296) (lf 1835217) (lf 1835217)) (node (lf 7449747505) (lf 8781695128555888640080) (lf 7449747505) (lf 7449747505)) (lf 1144001176099864606)))) (node (node (node (node (lf 1204357) (lf 954870335466537012) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 9371954901322555981888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 134155184283844) (lf 120959567364166) (lf 134155184283844) (lf 134155184283844)) (lf 8389566517)) (node (node (lf 94568470126730) (lf 138548935098396) (lf 94568470126730) (lf 94568470126730)) (node (lf 1098981675520925860) (lf 114358336749576) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 69825498701911) (lf 8781650062872800903194) (lf 69825498701911) (lf 69825498701911)) (lf 8523817057)) (node (node (lf 121508719730843) (lf 139652339056726) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557073053) (lf 6936696424625011425292) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162274341) (lf 8707863092075386617892) (lf 59930162274341) (lf 59930162274341)) (lf 3293509)) (node (node (lf 55528088969251) (lf 1008916278163537948) (lf 55528088969251) (lf 55528088969251)) (node (lf 963880284776317062) (lf 108861986488346) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976939) (lf 8707908134668730171440) (lf 7449976939) (lf 7449976939)) (lf 14362894422))) (node (node (node (lf 4630585349) (lf 1144019867797536832) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 9372063005305799114848) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120967255) (lf 130856782774366) (lf 8120967255) (lf 8120967255)) (lf 16712106216)) (node (node (lf 10268893319) (lf 126455112319016) (lf 10268893319) (lf 10268893319)) (node (lf 94300641436780481642561560) (lf 8117414143935113560072) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1008928926708973726) (lf 8117360113933724549152) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3252619)) (node (node (lf 6375612447) (lf 7895918115857467949080) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 107761535320076) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 108864805060676) (lf 130307497435301) (lf 130307497435301)) (lf 3342673)) (node (node (lf 125906229502117) (lf 8265006123018195828766) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560226109437932765320) (lf 129753110380576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127639781) (lf 8707755023276515573828) (lf 139104127639781) (lf 139104127639781)) (lf 954870333587488792))) (node (node (node (lf 11208302727) (lf 1144039662764933220) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221927) (lf 90169080578056) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832853147) (lf 114359544709146) (lf 14832853147) (lf 14832853147)) (lf 68727732019261)) (node (node (lf 101165808427158) (lf 116559910174766) (lf 101165808427158) (lf 101165808427158)) (node (lf 104466222637210) (lf 8560280116893024223240) (lf 104466222637210) (lf 104466222637210)) (node (lf 794717) (lf 8560280130087163756576) (lf 794717) (lf 794717)) (lf 3391763)) (node (node (lf 1318945) (lf 9150548914451132366872) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 7231970430594467725324) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 122060555403356) (lf 131407277777063) (lf 131407277777063)) (lf 3457381)) (node (node (lf 11745419427) (lf 6862999537914772619308) (lf 11745419427) (lf 11745419427)) (node (lf 663631) (lf 1622086) (lf 663631) (lf 663631)) (node (lf 139654017663150) (lf 8191345269503022563398) (lf 139654017663150) (lf 139654017663150)) (lf 963877533110681628))) (node (node (node (lf 756688309476966532) (lf 125354526933016) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783085) (lf 8117261021547782684680) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492372788973043740) (lf 7674728324857902694426) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1139548160517701820)) (node (node (lf 18143888236557) (lf 123158187999296) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221977629) (lf 114358605185036) (lf 35738221977629) (lf 35738221977629)) (node (lf 1013431976714698912) (lf 8191147092427720228900) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522863)) (node (node (lf 123705863954585) (lf 8264916049926136627228) (lf 123705863954585) (lf 123705863954585)) (node (lf 1459212463387459588) (lf 8560226075896518934540) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500738601) (lf 8781532981377116962864) (lf 66527500738601) (lf 66527500738601)) (lf 13087473688)) (node (node (lf 92919941079177) (lf 954873083842953262) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295916691) (lf 107764756545596) (lf 14295916691) (lf 14295916691)) (node (lf 893009) (lf 8781695135152958406748) (lf 893009) (lf 893009)) (lf 878307491728326696)))) (node (node (node (node (lf 1204359) (lf 1135009370007896122) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034107016) (lf 1035945575461994582) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122609976631495) (lf 130855172161606) (lf 122609976631495) (lf 122609976631495)) (lf 16712114405)) (node (node (lf 148439304617990) (lf 116558836432926) (lf 148439304617990) (lf 148439304617990)) (node (lf 1396149973103722518) (lf 129751499767816) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 69825364418591) (lf 7231862355198526914592) (lf 69825364418591) (lf 69825364418591)) (lf 8523620417)) (node (node (lf 121508719730829) (lf 126459138850916) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905906333) (lf 8191075021639542636556) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108474425509) (lf 114361021104176) (lf 128108474425509) (lf 128108474425509)) (lf 3227975)) (node (node (lf 55528894341157) (lf 8412670146501176623132) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 129752707727386) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 8560172059089269456956) (lf 16846266603) (lf 16846266603)) (lf 16644137080))) (node (node (node (lf 9463472261) (lf 138551888470140) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 6051162634893771505672) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510256153) (lf 6936696432321592819738) (lf 6510256153) (lf 6510256153)) (lf 16712007864)) (node (node (lf 10671546503) (lf 95669054717996) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 7305793433487435923464) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 7231970441589584003104) (lf 1843297) (lf 1843297)) (lf 3260681)) (node (node (lf 6375858207) (lf 7822194189957278826520) (lf 6375858207) (lf 6375858207)) (node (lf 17114325167) (lf 122055186694156) (lf 17114325167) (lf 17114325167)) (node (lf 8707908163813707907236) (lf 127556503011396) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3195229)) (node (node (lf 8412526040113757855906) (lf 1026930677478359080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745551) (lf 103365099356196) (lf 745551) (lf 745551)) (node (lf 138554371817700) (lf 8560226106682844512324) (lf 138554371817700) (lf 138554371817700)) (lf 756690508633669660))) (node (node (node (lf 1122313) (lf 1135043458626453624) (lf 1122313) (lf 1122313)) (node (lf 130854635831471) (lf 107761266884616) (lf 130854635831471) (lf 130854635831471)) (node (lf 14698569883) (lf 130852219371546) (lf 14698569883) (lf 14698569883)) (lf 68727329366077)) (node (node (lf 1269787) (lf 13423247412) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 8781650052977196253192) (lf 1548349) (lf 1548349)) (node (lf 6510321697) (lf 103365099356196) (lf 6510321697) (lf 6510321697)) (lf 3391773)) (node (node (lf 35736342749209) (lf 7895918118056491204636) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194305118368) (lf 7674728317161321299980) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1071984270166999206) (lf 127558247841886) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3195245)) (node (node (lf 15503515783) (lf 9298023798844391161900) (lf 15503515783) (lf 15503515783)) (node (lf 7449862223) (lf 1900648) (lf 7449862223) (lf 7449862223)) (node (lf 909421) (lf 8707863110767084290118) (lf 909421) (lf 909421)) (lf 1116999920441557020))) (node (node (node (lf 900812294652502150) (lf 86871887822876) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 864788446912544936) (lf 8117288043145546956808) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709890977949) (lf 8781532969282489057306) (lf 123709890977949) (lf 123709890977949)) (lf 8523735135)) (node (node (lf 51129237069837) (lf 14228717652) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311901) (lf 129751768203276) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181492323) (lf 8117414159328276348964) (lf 7181492323) (lf 7181492323)) (lf 3359031)) (node (node (lf 123708011454621) (lf 900818891990007836) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276696404162) (lf 8781641047976964751372) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608659625) (lf 8707755012281399296048) (lf 128108608659625) (lf 128108608659625)) (lf 13087522846)) (node (node (lf 128104447402121) (lf 900822192135553076) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043744303020015894674) (lf 122058407919676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 860209) (lf 878300894926897196)))) (node (node (node (node (lf 1335435) (lf 954868683447631936) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 1117018065336205412) (lf 59926672416805) (lf 59926672416805)) (node (lf 122060220809414) (lf 129756331606096) (lf 122060220809414) (lf 122060220809414)) (lf 16980549845)) (node (node (lf 10403111059) (lf 136350046027806) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 7674638242969750470664) (lf 1564839) (lf 1564839)) (node (lf 123710025195735) (lf 8707601881097975398432) (lf 123710025195735) (lf 123710025195735)) (lf 1024065)) (node (node (lf 8117414157133615939724) (lf 139654620758136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298010295745849426076) (lf 7231862344203410636812) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081112293) (lf 129754184122416) (lf 134706081112293) (lf 134706081112293)) (lf 3195211)) (node (node (lf 125905692565667) (lf 9150593952646429409308) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614601) (lf 96767761055776) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 8560181066288524214332) (lf 1941613) (lf 1941613)) (lf 17046790270))) (node (node (node (lf 13221601413) (lf 1135023663659057236) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884109) (lf 7231754255613330292744) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794139) (lf 6493992588950267789338) (lf 1794139) (lf 1794139)) (lf 16980598971)) (node (node (lf 1253401) (lf 13423181868) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 8707745983091911983112) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051105) (lf 8117450185926272122912) (lf 53332690051105) (lf 53332690051105)) (lf 3244301)) (node (node (lf 122606352326811) (lf 900822190256504856) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221944865) (lf 7231916387398939181068) (lf 35738221944865) (lf 35738221944865)) (node (lf 1892455) (lf 120959567364166) (lf 1892455) (lf 1892455)) (lf 3162463)) (node (node (lf 8412526040113757855876) (lf 8265096200508301541416) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925315) (lf 120957285662756) (lf 1925315) (lf 1925315)) (node (lf 138554371768492) (lf 8781641078763290329156) (lf 138554371768492) (lf 138554371768492)) (lf 837755301926486044))) (node (node (node (lf 9740061028098481635332) (lf 86871619387416) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941189365801) (lf 122054918258696) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725718605853) (lf 8191147086930162090010) (lf 68725718605853) (lf 68725718605853)) (lf 139105067049149)) (node (node (lf 102815008776339) (lf 13423296570) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311931) (lf 84671790792716) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510223393) (lf 120957285662756) (lf 6510223393) (lf 6510223393)) (lf 3211553)) (node (node (lf 53328528777241) (lf 900812294920142876) (lf 53328528777241) (lf 53328528777241)) (node (lf 565315) (lf 8707745985290935238668) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 130857722298476) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 26940786647049) (lf 8412670155297269645356) (lf 26940786647049) (lf 26940786647049)) (node (lf 184724396580942) (lf 107763951239216) (lf 184724396580942) (lf 184724396580942)) (node (lf 7449944145) (lf 8560280156475442823248) (lf 7449944145) (lf 7449944145)) (lf 864777999202385950))) (node (node (node (lf 1155085) (lf 102265050841116) (lf 1155085) (lf 1155085)) (node (lf 105564995944616) (lf 7674584199774221926408) (lf 105564995944616) (lf 105564995944616)) (node (lf 139103322218653) (lf 8117504225823265783834) (lf 139103322218653) (lf 139103322218653)) (lf 140204511707358)) (node (node (lf 51131384602653) (lf 16644636792) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570745373) (lf 6936669403027247153164) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772475619) (lf 8191237164420267802660) (lf 15772475619) (lf 15772475619)) (lf 3522871)) (node (node (lf 8265006124671624773784) (lf 900822190524940316) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1026937276495052932) (lf 8781695091172493295628) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835899561) (lf 8781587024572645507120) (lf 136904835899561) (lf 136904835899561)) (lf 12483387450)) (node (node (lf 101716168319113) (lf 1008916279774150708) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241820741) (lf 108864805060676) (lf 6241820741) (lf 6241820741)) (lf 2056437) (lf 1008900883859898412))))))
set_option maxRecDepth 524288 in
private def p26437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af63b486bc9e53069c1084f2786ce0f1a792c36300820dea39dc73b0eba1c32791c44909093c8632186829e3f13941f34c3b8d7a1da43598b058186016a57dcafb01f603c407f8b0495f730ec08080f915f530ee58a80f518753c76577810118313c6e0c0817d05760d5278cc3eb0c153c5e00c81b89e2b00640da46db8e961b6a789c0f116053c460788b909e1f00cc28486ae9e1b13442354f0b88d63c2639b872880c70d4c15080d080c3018c00080609e0f0ffc75c4f0585420d4a780c3631e02120a781c40308023bf2780c40308023bfa767c4491d9d1b8e38186e29dff0f1c77ec59b0b32182a77dc33f02c93be627383e29def19f42584ef5807203240ff80789de718fc1684ef186d2182a777c03701153bb615d83529dd712f423646c38e061b0a370c75d0dc11cde3b487368df71bec14b4ee9889212c2773c61f0cd53b961b1803f0a520dea771c11301153b8601580828c5b18b43054edf8056017236ac75d0da93b7611682749db7133426d8ccc9db315341cc83909daf130c26c84cf1bb9024600e800f01213b5670383909da701cc03882bf019d1d6e0e28df48e8f1d1c3ad485b80820df242ac0b508411db6199876c905f0c1c31f866a85830b0410a482b856a0a42348c8550d2220ac343882e8d231a4434d885a9da3016c362c6c50ece1ac20a6c29d05320532745ce8b0f2d3b3e27184869d9b011c765c0830d7a1da4359805a8e4b1c941dd4ec98e121ca273dc0331043020c1ef87f98d861c0c39746b58ec61ad23f2c5ff0c651efe3f287bf05d21ee23f2c2eb05fe1fe23d8c25303aa172a3abc7690ead1ea61618e1e8f4f1e9c41087e50f611e9e73d87a70f5139ee0b08e7a9d8f0cb41ad4e8786523a1a762c29d05320512761c4450266036a760c2a106b53afe0bb83589d7b3abc04147098ed21c2275dc6d10d753ae61af8eb180663ac40404eb78b06270a75ac3eb08453ace1af80831d630dbc757c6c30e061c42756c7170ec61b22755c73f0ece1c9a3d3c15b0f4d1f960ab81610fc93aa60e482530532083a753c33504a5210e3b888430ee92c5e03e807b162e04cc57d4ea581ee2e323cfc7830f2e1a443cf485986522162751c61d05720c340d4828e9d43144c3054e9f8582201a42cc1c904e2094a423c8590d26211a74ec1c904b53a6e303866c904f0cdc2e64697904e1a9435188208d1f1a3c34b4e7d8d4639f237bc1e9052e1bdc37248498a4e06ea347c68f10913a660808bf89d0b0ccc7424e978c7219fa421c1530f05207e4218691103d3a4603e807b1d2204bc57980ef17293a5618682b11d2718841484e9180fa3a3e5d58e8d82662e0a745c79b0d361e0a744c6990f353a1e1ad829b04a53a1603e8e838c8a0b52740cb0d166a2bf60798afc909320bc35388489cff18743364e7d8d1a212273dc1590fbd1a3e3478691104139c603e8e709cf30ac4148414981de2e2a0a3c1470542052273bc6bd0ed21b7a255c339095539d65c580f717e939ce310866c9ce30c9c16744ab80fa02e42554e6f8c2e206414d86309893186c15b8630903313e42ac46f38ed61bca3b6c6450d051d463b68750900f185431847e781fa2e0a3edc07d0fb61f9c403881901b20b9c6244e6d8c4a0a4a735c3370d0a39a612782a49ccf18e433482350cd9209e41386a9108d399607b80ef175112ae255814c9cc7347c1148b2a90ab215442c868b104d24ee3a8876d0dc9095e31c868084ab095414f8256926f24ec21a893692a324e42d389509cc3061c0ec4e5f87d6102a72ec44f01c919ce09e813b054919be33985ff0cdd396e31f82d29cb302c472bc3eb0841395630b894a8ce3187433886050a6914f630f86708a6f0744280855686bb17fc303840881ab14dc300853c819b035414e80cc86b30d7414c835884270a6414f82129ca7044c01f808a9ca3188c2994e4f865a1a0a046c07b047a00f404647598eb21c2e3b1870a9c9b0ae410a8e4b853e0d52724c2bd0c6d271e01f837a87230d941c849c580f600fc04649c3858218da34bc859108e1a5c41349c185720afc0c1440f88420a843414407880e180c20744058bfe181c202494f845e0232375c75f0dd5085e0e6855a8423084414d821692970b0431a49499292252c4a7842912a526fe1618636937b0b0c31a494d929a27144e38429138125364a689c3085626fa4a6c42f086a26f24a4c947129a10ac4a44947885e10d44a34e4789f2155a722c6170c5d390e21086070d05390603d808c9c7f0d7c284802f06e11abe04186bf0d5e1c2c1b84e3d8d8238ee3ae873a9c730d7c28783709c6f0d7c287803506e138d601681e500b938ce012801f1c63164c1e34e2f88a2182a716c5930b7138ae0258e298496025a713c455078d389601a8e2383be3886024805c9c3f18543194e1d8032004470dc20900e5386615f820e8e271d9c38946f1852e1bc437bc76d0ded385e194825a9c2b092413c4e1383f601ca708c04b012d383e1018072894b0ce431c84a49c1b1aec705c7670d89382606382a48da31d9c36844a5894a1a0a703c1cd054938160cd81ab004d380e15f80b108460344028806d0721380615d8173019d37fe0ea855c9bfb17140e3824c939b15842b689cc9bf707342ab4df98ac213d42884df7816210820fac20703ea0a926fac4f50a8906960cc81a5004d) (q (ReplayFast.packedGroup 6 0x8dc720503586ba1672807c12f097e403a819c45908ae40c628c852b0c1540be71d83baa05b10a41c15011824e251a786c047202114061ff8f0c83a30744280818a841707dc105502b87ae1b3a814cfe3010d058e2168162a04f0fcc2114f9f897e3e7a7b8cf3100920f4420a8f70a04b1acc35e8f46a047105c1fb50218342009a80fc129088a036a7afc3d31ebd407611881b6a0373f841e3493b838a24ec3ad50198ec603aa80bc763096930ee0238c3a8dab110c09386d501b5405600c81baa02713cc2574e3186ca38c2808c12f098a403e80486cb82c61b84365500d8d62382c804500b80aa0a92804c3d9025e0252803c33105a1401602583d5024e03bc801c0951c1a0202800c5931c4f01f47134fff891203a47fec3311de53fee2978fb081a70ad40694ff981863d727fbc0330a123fd67f180809fe700dc0454ff18a9a161a7f7c23d007a02227f6c237011d3fae10e80829f8f186c7e34fe98a423d3a7c1c0391f050e4e04188d7032222a20f9c39303e53f9e019821d0a1a3f960418fe39d5e0dc27f0c5971fbf16543054fdd8c4a0a527edc1b5037214b41484fd9870a092429f85cc9faf19342344fd5882a0e0a7e9c363078d1cc61e987309fa30f643b34fcf83b601727e6c593129d01667b586c500b13eb61ec8fac9f933f243054fcb83123f262a585049f8f0adc3194fc5804206e27d7c52f1e493cd610e81df1f5e3cd27e1c2b705213f061c28ead1c213efe10e81df1e573b847958ede9ea700ac0f28f951ea63b7a7dec5af078d3eee22b860a9f733cac0414fb78ea61c7c2884fb58b6e3c9e330865b1e5e3c9c3054fb3865e3bca7d8c593046216e27d7cf2b1dc13eb609980949f5738347084f8180763e027d4c74d00dd3e9e1cd852f1e9d0e4e2c9805100760e6c7c0837900e60e3c06480c71cb23b5433e82510b9d07ce028836500760e6c7c08f4f06f201cc28c852103e6155c1c9476b84621daa7d2c23713893e8e020852f06fd3a8628f8ea09ed70f6c7b54fa18c4e20aa3b5c03903f609e47a1827f049e38243b54f9f888211aa704c0c91c113e7620e80bc9eef11047bb4f9b8d8602027cccf9706dd1cc628687309f2f1c4c3834f958a1a0dc27c9c19306e11cc61b885410e0e1c4c1c243938e620e4a7c8c49b1f1f1d1438c4f8d8a5616f430f837e9f17187c3364f898e261ac27c3c5210b713e1601e822f01113e0e101806e9f030e6c05bc05100e102ce05980b7004d3dfe70580948dab1b5436580949efb04f40748f7b85a23bcc30385ff081612227bcc54d07193dde25c846a9eeb0de47b9c6230a693dc6358871307053dbe79f806e9edb00fc0454f6b808e38a213ec20904f93da61ff836e9ecf061c0134f658a3a14c43054f63807601441cd80729ec31b4422180db000e1b3a7afc54107093d6e01c8f5a9ebb011c02d4f5b83f601ba7a3c02b01013c3e019836e9c0710543a5494f8a9a17324a3c04701291dae7a3806e8ed3088c7704767808e025a3b2c54f03b11d8e322833305a11d861258e108ebf04cc761875d800a02523a7c54d07211d360f9820505491d2e02583828e7f011c35d8e0b012d1cce20883828def00ac37b473187d6380a391c35f1e1d1abe1af86ae8e0b01ec4a747038876251a1b7c35f06dd0dce1af837286db0d7c1b6437186be0dc21c2c36107090e0e1b083828ddf1c1437746fb8eca1bea157c703055d1b3638186cc8df31da437c40098ed20022223c74b088d1c863af874e813b1dac04e471f8ed61d3236bc76b0dad1c763ae87308e2f1d8c38b46cf8ece1b3a355c7670d551c063b3873e8bfb1d842fe44478e66111a1ddc72307751bf639083ba8df31c7c1dd46cf8e3a0eea157c701055d0a5e37e82968d5b1be414b409d8d9e0272004c6ad00111aae35580089eb301f40a34f57820a022a708c3d51c213d3e01d837a90ab0fcc42a485b86c6216a737c5731cdd397603e8e5c81cf01f407340e380fa038a074c07d01d103ae03e80ea872b0d941ca438d86ca0e32072c07d01c90fde1b383f6811f01ec047408980f602221c9c36507250e3e1b2838e8a0b0da4282437786c60dda1bfc36306fd0df61b1837c86f70d8c1bd408b80f6022a72ac3631e9d15fe2bf8e54938f0d8c4e34f5587f212123a2c75d0e893d4e38486b29ea3152c3054f4f8082100c298837e9e5f11347974f4d882a0eec1c1871f0ed21c527a5c5150a4a182a7a4c36307660dea7a3c3511e7d02a602583610d661b1c38a805b00ba025404b838301520c940e186f68d5f00cc114850f0d5d3d1635986c700b6025405f812502f93cfe0268f3e9e870d24128827c9e8314fc2c34f3f809e0a92771c07b1dc51bde76f805b055a1bda79ec44909c612ba49dc93b03d13bbe03d81131ddd3cee216805a8d731c0c35c4e5380f6394a79cc031176d335e1148cd680f3082403bc077001601e279bc61d0cd53cd60248ede9e67030c26881669e63012458241bf84020a920dbc1bf002206da797c44b0c153c4e01986ae9bff37fc2c24c39823e21ea105c20b05492c4e58980fb1e252c4e58980f518711bfe14b87050dfd1b4e3b486d29997332c07c80ff1871332e66580f118fd3cb62c5858909f215721bcc36306f12bfe6348b0f15fe03cc5a84c699e5a03bc07e8c689e5b32e407b8c3680c3079c0304f2b8d66) (ReplayFast.packedGroup 6 0x464e19782cea13f01f403d811902ea427c09051918cce16ea84fc3c3056a0454148909f0c4e120a37ec70b0df9463e1b2836722451e4e3c98791004d018e15d817300c53ab67568f5e8e931b343a4518d9d6e26fc037518b80720a240ff81b4a31300dc8b15187822e45f28c2c10d01113fae0188feaa3071994305518188921384258517d807a45f28bfc03d047239028bec239011145ee27283e2a2f30ad4146517780a201ca8bac04b1ebd3c26784846ca2e70efc013507fa0fe016a63ac12718e93c5e0058f16a2e3006429b8390a2df0e7c0288390a2db13e42aa4f898c5623fa02fcf8900bd45ae01b8e409c4301247108f891ebd45a60888233011102660868ff28127049c0b286df0dba1b4c705809901260edc00280daa2cf027c09d80e4a2cb0acc1465163822202228b0c1ef030e06d28afc1fb04fd4576296851b0c150f361e683cb1b890df601d837ca2b70c8c37f5159856a03428abc12f22011d2e1ea874aa2ab136c0619084a2a7164c84d8f21078d4546291823d1c593f660258e0b0e263f6404b514f847e023a81fce03009640fc38d514d809210547c88382a297110c07980daa29300bc1b7514789b20f7a8a2c3a71e9d437e1cb83768e971c4c705804b0e96025420890de9ea7011c7a9514380920e128a0c22301053d560768f54a27f13841f1513d86de1cec234513b8a4616fa7cdc39706f13b4e1cf8071071e02c4769473d88da3e6c39e513981460fda89bc61f08111ce639c870b06d93aee75d8080a26b0d2c899c1f904fd436e86d8084a26300ac842500b80a6402a897c75f0d7544b601f837e93bb279421c89dca25700bc7fc505d87be086482e472d8dc21cb41ef512986ca0f1a87cc047079e251c36290f8a24f03bc857512585760d5a891c0b10845221e44688850856221a842c047079e421402d512180164052765c04700563b2a88fc88d086a2222803c0e9200e039288ec3c92237136c1ef5119804206ea88bc4c907bd445680a806ea2270b6c46a511187aa1d2a887c4b7221b0f3c1ef510b844a021a884c113011d441e23d861f0cd1441608b8088a0df10844a449f580820dfa4e7c2f305f20b9c4fa496b939e0b8c4b382d912d53ce679c906f14790b8e4e782dd05c62742377c22b0ddd440e118909ca203011c83f805ca1ff356c1158d28a1fb0f2c4eac4c107bd273e4b489cf05de2752377c22519c902be3778754815b02bc0568026a1f73b241ef50f9805e016a87bc033010543d61e780969da30f3c0238ed1012d43ce2b888aca1e3068c314475f8da2382c1ec875ea1df07840ef8a60a1db144c7974a41808e012c5204ff580663fd2875c0b5004d43a62a88394a1cf189c1494b25964a143c5be50e5808e024a871c2fd05c6280a759c0331d6528ae0168a23808e0172510c053072125264a4870308632884218842d14492886511843714551c0e21c870308662882870c5751031287e2a48f2e936f26dc2b68571143d26de4dc856b136d3dfe0238f7f0d75437e09284aea1bb1d7406d50db9c7a11aa821d0430e51436639490cea1af11041e586f8a1ab1afc35e870b0e520dbc1ef83f9096e122a869c04b0709434637b8ee0a19f13341ef50b78d7a382c85b8080a19b00cc84550cb9c7611c2864c037206d431e33b849ca18b045c119808ea1870d3c13d50c18212397285fc455027e12ba7d4ce091f5142f639d846ea1770e7c1f150b986de1cec2354f7d9efa039237bc02b008e1d9c04a8edf00b60c94053825f03861bda85bc001012942d60248382a16713341ff83df1d920dba858c0f7215f00cc04050ad83aa155a855c6390946393a854c45501cd429e31d863d078d4296005801903791d3e1d080510e9d121608984849e270d7c78950a389ce0f9a207c5ff0c06128c20750a1862a20aa84fc621105542762c985ba9dd718e43414e3988823baa392c133088a1c9404a493b8d7e1af43858e3912760dc284dc449078d3d260208f48a13300c41148082a12f41a4708506181fa418483250958b1a19342dd4705807a1c1249dc0490d661c5402d805d070a0ab449d46e78b2616da288c1e90dce14427ffcfff01c9424e1e085b88e3f042422784848dcf1c7c3735091a0d20f7a840c03f046e1484840508fa11a1fe4832508d8056422e07e8080a0ef00ac83b50898792136c843cf31210b1ab41ef508382263fb2840c08906fe12042df507f9efe1ac283ec3bb1c7611a27efc5bf0b7218ec7ef507b83fa08c413f50798a4238b2817cf77088240ba83bc08320db1af4836872907bd41d624190738b2e165420190718802182a836c0490d761afc38986b520d941be0158ae8a0db016c2188382a0d7049c833c3cf20ce0f7a834c6cd0e5d419e3938e0b128d419626a83de8d5b1ae4397400980120274356501d8a5e40727a4c52f1e91418e38b872aa0c31fe4040505f9e1211c282ec7f90105416e27c8390a0b30ad4067505788aa052a82ac02f1ed1414e2c985ce8e4b1b343925051806a413e1ff85010e760dba826c1db04f1412e35c805ca093114c2289030a08f00d42878372a08b012c1ea8094a0871cdc2805041898a04bc1ec804b082a126c3a4903f8d9a4022786c0c31e193fa61d38fe89ffb03a47fe80e49c530f6c714503d821a022a81dc487090a187c31d860aa07319141998680a06f))) (q (q (ReplayFast.packedGroup 6 0x7f4955825d0b3e428c33785d7127521260fe83a91c3a00e49068e0f1dea013c7968fc7109218ca6cdd2c103fa4aac2cf90a30cde170412e893b8abe491c52a8ee112763c4c35f85a50e16366c1ce89009b3741546cd52478abe194c9238ee112763acc480839d07fe303a923d24714b94b060fe8f430752383c03b804f1c1124ee019893aa57f11243a552bd81060f3c02586bb1cf63acc389902ca57709e41a7824692770f5449d52b98bde2f42955c34f25553f962838fe4a56f0e1c4a44e699e8639a295ac7270e56382c35a86f6a5670bc445c52b19f7603aa957c6c90e2e380a956c3a122ed491e01983ff0202491a955c22d04fd14ee29d861d0b154aa61ff8d468a4f149c31081b68a77162c2c484f90a754396092824921c93d5635e87091ea94a9e227810f090d3cee0248f3aa4d749ac73d41638852058a952c3cb098239ea92dc10924b50c0e19383031de5407e3578bbc9d7703bc75d901ea5470464245501f81de407a950c2b105494a7e1148cd4a53b091445f529b8a0e3c4a707c0391c1d4a6610e8ce4847300f411c4ef789c6112477b529788862e528b1c7091c6e337a11cc23922c5491639491d28417082c92252959d2a06ea949c65901f211b2948c62505214a3e7d082910c42122a946c85507294a2e01c80c924614a261948354a50f0dc43acc7590b594a16369901ea5070cb4342528184921742865d0cb0e1949fe32382d2a10f136c01783c9210d49f62a98394a4f71c2482a5279805e0f2485952778312141293ac3ff14b949ce33c864a9f6f13d47db8544892b125437c52718e124522937c6750ba5000e00186d1229532762878509193949b604f8026a4d70f241e58d72a4d300d48594243822e090a933cec9236149960ff81ef0549498e20a849aa4c300840da525f81e23bea0f8c44301e611aa0dfc1f1037d497604f80ea8e8f1d1c2d6449b8252111424d525b889e039a0b2c34302c9399607d8ba68fcf39943f38b92a04306cc8105259836e3a5413f4fc5801e3f1292ad25501d1052607d8148a4af03ac92ac0a31fc131a62868bbc95f701fc57d8c68922f245c2b28918a4a7089466e52519c7a021a927c44301ee11b2926c0fb24910c861a78320a4970f042dd5249975204045d05247810e3abc1b74d2d9a5a339a538c443088229c2922ce0900ed34b61128d2c840f0d44103827ea48708d4920c6670b7d48be333922f247948fe1d58072a47b08d48c8523b8b6e0f042415239a416445a91bc4450d9d48d60248f5e9903110c2208c809a9f13542648d4ea4670ffc759523183fe01ba7ddc4591f7548be1e08486a45b0f2c859522b8c5610f2914c1d51c3e1612913c31b020e0b52912c5ff0c0a14e2911c11b0631488605c82a4a43f199c08a8ecea43b0d4413f521b87520f920c0c4e90301455e76491d28e4b0f6439246d581e61b528a6c3d1229940fe1ea903e939f0f648ab42e3939e0b8a90cc3c920c91cc601a8730a42f00bc58252058462481270dc3a91c35468672291a09c070f547014703817e1c0a66bc22b19ad46c601a8f94a2c300b47ca4f9d80a63e7270ec3a91c393ece1958fb28ac315848d850d3807245823adc3d521a5158e2b1875aa32b0c2c8ca5215807e0de2873c2b521cd428631090a09243247c47a869b1241484e1a7827ea4230a440db520f889e44a2906c051073e384a905cec906e148261ce83e4a40b082401c8523036e3ec40dc8187031216fc9048019240948261d0855d1f8e1612902d20500e9481e1cf83e4a40b1ea42c5425986520962901c7292403136c88651ff8cce47a28fec44109353aae755849c904f209c2e551a78072469a8d1c3a900f208248d183e8a3f70e7c77c51f989f215dc6fd51f7806647d61e790b2a3e714a442d4f559e1e3d5485751f1807e02228f7c39b1e9d47b61d28f4ea3d70f248a151e9889e043c24451e7820e0b1c09e80e2a3cb04fc22a810701c9478e11f8e40a3c3131420a83d109353ab627083e69c57012c1ea8ead1c55384e01c8e12a3bf00ec1d38e1aa3bb1ca48ec51db848238b28ecc3cf219d475e12189c49da700dc0288ed29e773cec1c14f7787fe3dda7a2c0471e89475623a83c6a3a70f2c25d83dea22f0f2c88b51d1808e40228e7c0fd1e0d473611187229de30d9c778500d808e4034582504b83ce412c71f51cb847a16f28e4c39707c9471e30c862e9dff0d8c20084731dfd47161d191c2a0ef0f2483b504d849241328e1c5291e49470635a872b219d46fe0248cbaa37b0e8c1f051bb874614841bd50d9879e03dc7a386bd21b146e601d839b06f146de38387111c161ae404b826300b946d61e79064a097412c388502b888240aa7eac3a507c93ece0b69124860f0c1c7d94f6786ca01547b34cbb87a23f522e3c5c7078d30de61b8133197546ce03e807b15ff2bec57f51b1838e17146fa51af878a1ec412a51ad971203dc57342858c1e0a128d5c2bd1c3d46a61148cdca34f07ec0dc51a58c2a18ba8c9c07d2325468e0bc827e865f0cbc2e751a1803e00347e389c303753dfe1e78f7f1e8d39f6151825a908f39f442350258056011c812805ca33f0acc31281a9052546762838ff48f4f0cac1ab42b7829e3d643d3428f856e186c1474fd987aa3f628cdc3c5233308c42dd51978d06172a374c6fb0dd209328cac6271cf1) (ReplayFast.packedGroup 6 0x2f421c9d20524520824019821925c6081c13c8507051a09241b887070e221c2c70586c30e560e4a79dd25317e50e4e708839325ce2ef21c9c033044a0e4c1d08bf09a4f0f241ef4aad800a32ea149c29325a22ab475992750066020c35f86b50d761c4c7598f3b24124942556ca5104320a4c96880331a4e141c1b88ff50e221ae451181db24aa2ab4924924d19f303f45fa4aad80661c4435c8a2303b60864556920919f204041ea8c0ea4ab484c5e980fd1739349e95f82190b7238b42df909317a62f6c1ed8d2701da040407e80f717962e745c386632426459c92a82c703e90a4e968829314a200cc04186bf0d6a1aec3898eb31e7648245e7429394a200cc95f92e30a0e0dc438886b904320a4c971852325d90a4e0238293160a2e72971c219248616fc716866125c64bb65e5822517654b465e892d125d700cc04192e98d7a1ca4973c3cf228d4b96544822514f14b8e0fe81b71d2a4b7414852e183fa148c92c913a85270d3c3339243022a44ec84e851f0642467c14992dd84ee4a6e14d929a9d93473c60c4e3fa4863b2471f4d278066349a96dc1011e0d4b5e01991f517a54b465e883cf25a2451a969c5bf24963b2424352d1843200cc393872b1c161ad43578a50a59f030c5d752c5a5a6380a95fc1eb17b137fe2df85b91c5a09fc13c8595235637fa95ec4e1257d4a6e14c825a9e7700cc1ea8f3aa4a33b8435f870b20aa34fa917c4d3098e2b32339c67301c948a610482352425483611a85bf0cc63f7a8cec0330202494471cc6551c7141b61e4906ca24b0f042444f418a0e3d0288dc0332579431e394911aa03f30ec04050058caa11c2791c3d91cd13b26076919c956313847914aad843209fc1a482790492081c0198ec924123c7c802850706e21c1c70587131b3a1d9c5588e03155936761ea83d91b39401671685bf2452096a764c1eb1a5538fe01992430a0e0dc4385872b221a12dc9174e1d9d924432693cff50102409435e81931a4d385638886b91609057e0aa815f1cd133e638387111c161ae435747238cce16f2357ca23209a1d9a2b0c04714460f3c82680968a770f6c2228133218d07ae70e87231c3a38fc80f853b1c2a015c424803300fe097489286af031a07ec9068bf901f6021c35d86bf1c161c4c385837119f24014708875b038e4a6c091887903d61b943a88560a5371c4c88884111c164114092804b2012314c6ab844f09c212ba67cc53b18251abe8928e1d0a76385401986af01f6021c35f870b1c6e2f0a357c6af19f1449629d92d6a03f387429d8e1500664b3c80f8bf301f6021c35f870b258a0dc280fd2cf1c3a4b6a29dce151c7e2124104853b0072407c1d48e1b00ee01348928219259a4a6c2c552cd8586033a892c27904fe0ca4892501f97a2387480f92db25994a0629f9280a59b38fc70e88490e9e00cc0418eb30d761af43898729221a10a45d2501f9c3a00cc96692d09c3b385470e4f139f8e18cc30b81ba99230cb42e744298852444229dcc911c7e14ec1d4901e8a773c4c71f82090b3e0dac29d4e659cca2fca648cf131921491e12792e09e27335c70ace151c7e491c0fd822d25ba3c4a96dc033259b020c901c6bd2405491e70a92471c7e4b3470a859f06d60ea4104853b80ee14ec96d8f12a59b407c70a8c918066020c35e87292402324270ac2191c7e00cc972850906e21c1c70592e3259a07ec9068bcf1c2a38428bbc39f22ed4b9610c8e3f10924b8c9728bd703f600e41d48e1b226a01dc02680ce8a771ea429d52e59c7e08a4971836b19c608642cf83a9041209fc1a592e50b522402972ce1f0a754b8e9678bd10066169c1b8870b0e564802970c251054943368da87f9219944ae70885c50eb538fe71f8a509d9b028c3054e3f9d9a38fc38886b922564b3a96fc3b107c94b7628392590b4a231a96dc5a512013b3696d92cf0066030c7664c918d5e212464852db97ae4b34967822b00664b6c04086bf0d6a44aa96dc219006603b407780fd17962e1c5e9804725b6141c1b887110d72485a96dc44f03fa06dc7e280e9060209fa96cc0c31cd14b5e4248ca8a5ab020c35e87290d76382c1e78ecd128e056488652d38e261aea968c5d910922ec2967c84917394b363578bb2a5970f3c39487270e561af470586b51e8e251c0a88f5ca577136c73d427da57609f2964c10101ea31fa963c45b078d379e2eb85e91bcd4b162848c1ca347143c9434e438a9a3de451085cb104e390a83fc62510550eee1dd8e3b08dd0cee09e833a9fef005c1c748499fee1c8c4244ff784562f2c4248ff723462124019850906e21c4435c87071c160d3c10c907f22be2942961c5411a7d21264248bd6a583402c20e8394a34721248d192479fe23c4a74cce9918493fc62878ff09fef03b47fb51a3845243962f48ce2a0ff011c7ae8edf017e076c0bd90e504e93fc62848bc29cd3011c83f4469888211a2693c6b30d8e1bda424c0331092086411492b92346349c66b834f04fe076c53c80471dbe1acc38485a706e1349e10c91a30456167c0fe92ab04f20924851866f1a4e2a24328905512021c1c1ce8e0b1c22349270ec22b1795212642492b91c3a175c5ed4e1d9b36428c3578e1d0e221b0c7708a4e9c3b293c82a8bbe9b3708241d483e900ee031c06481791cd209f249dc39d1fe1212695c8d9b1092)) (q (ReplayFast.packedGroup 6 0x33544b982ff13f1335617482e712f52cb67318cd48ddf1bbc59653998096402688b90692011388e0168e22a72f00ec1cd805100e929f653e938383be4a7e0f38bc294fb2acc0f08a7c9a2308746884de78bde379a907c223253d44d603e920e8e0708b489a44318e0610c2242c4e30909423628d9382893700cc24d4ef782863bda813c231227502d605a902681530f540544ed5a0163b5281dc3c12075140632083c68007049c26883ff0886140485c80030e69017e016805e987730ec84653958c4610229c9c3cb13ab1c9c4ea5391826611142608d60a71f00ac9c6d06d1e8d12ce3b184b2890b112424244298e2610a29c5c49117ed3f062e785cb049214fc7e0534d879e4d329c4c4c3088a0f4a8eec6bd23b94e1e0288e0e8e770dc439d846ca70b00fc034538383124e062a893309457077c5154f93805e1ad43858f9314454dfe0169154a6fb3b640058068a6f73fcc1d2803b00e205d41f445358c1214d29bcc82704a54dde2a68e3126eb172c4138f20a4f700fc8dd45ad9ed649ec363446f9e9e00ec28383790b5a0fe423753738c12180420453718c562472030c6c500c14dbe1d283e2a6db11f490a536b88420a841685369817203aa9b3c38d1caf288472b53658542094a94cc2232531348e0808d22a6c703dc5c75361888612e40998d60a6bf31640998d68a5f3101c97c935e9d4b3a94601535f81aa2c9450a4017801e005c039535d80320044039535b843a088c6855359a5f22baa508d2e718112486490868d0d2a1a2450853578c1237da9a9c27105724a22592d35316494d56114822319d14d4e284850d164d4cde0a689c09ef73dec36451e1a3de0e6c028905b266d3e3e65d8f8f23c14d460868f6ca69f043411b91f0a69b13041ef90631c053f5e89685b707f23f5a9a5c02f22a94d261f5838ea68f115403e91288127092c26d8092a68b08fc8825343a0e63f4a9a0c051072247e4039533f8d8e1c54895533d874a45ea99dc00b00aa391c1bd50c1827e430270ad055005e011c70a533980f64854781cf0326594aa622492a8a66f47bc7b991b8a66b03dc7a34f91824e41126b0c3d9082a3e448884981857a185c319497d92fa088410e8cf492fb35841128ce892d714bc8f642e392d60b8c4be897305b625d24bec2ed05c225f24bcc98112f1284e99a8a1314161a545174d11844a3442509c6930d52284a99ac6a50d461a3450753339dae242c488842b1209260617082f913014cc62ca8504a65f40c48f74eb18bea3ac2996c36321354cae5d68c2501fa2bd280ac039202a01d2994c4a1078d4c9e297804103714b5607b808082bf00ac0af821925a94c961e4908ea6470fcc05a80a4914f18643194265914e099445253218b2634ea98fc32d064e192a98ec1111fdd4c6e1e78766a63304147f65317846207f429181b6a62b04448a748e18b26426a46cc8e111b20b944895313820a3fca86ac77f0efa0b643c150b791be235c16c88e8915f15942b888ae80d314841cc837a80cb01a40328026a05b00cc7fa808301da43524c3c5210b6d0ede1db90b882b340b41ef415582aa05640a8898682ab25040aa892491ab235446e82e511e511be1dc846e8d5f1ca485b872682bf0f3c01592cb0d5e0f7c0af8f46a62300ac96a475d8466047236ac75d0e4e46d22d1c3cf024e251c3638737008e135407984430daa11b400385a30df11d7670586d10eb94c3e0159154a61b00bc8fa46af80560f3c35d86bf1c161ad4357530b8732431a4c4c98905ca25f2984c8e111b20b644775307847e0222982cfdf0cc216fa633c0ef18cd0d2e1a58632a3870e648e153039cae122227fc4ff0aad4c066918e3d08e14bfe0189060a1db147c8764217842e45b429b81b89ef71ad490b4dff83fa148c6ff4331821a40f4227800f01ca03a41988f7aa5fb3e9452b52fb9f4a309a947c2b5251d48ee283923aa48341b404150c78a420dda7dcc2350a4249021e9c3d3082a46fc33b87190e8a126224ec1290939388601681e51c413d860168f609ebf08cc085808e80bf01240f2805f1ebd3d8679882291f71348e018910a89f713ec2ce85ff0a69200e7b087348e871d0c04147f78fee065440140b181621092556cd23044a33623a1c6bd218d126e0188bb881b71054094849b088a03c43a087430da61c5c55680da988f026462352f987fe2bc2926d0c915c92c665a980f11631338e9268ce29d37180c74d52f7858a0a9273ace7501ea04045c952f58cee2452979c0330e120e4a953c0eb01ca041c16851838cce4a9a32fc65f2305335e6a2822919b51bbe66b86eea5e30aec06752ef829a05ea975c8810d2a224282bd14b1f8939467288609081534ae82b80e88ddf1bbc695522b899e48aa973c3ff184d4b8e5d780fb17f54b861ed8e68a5a304cc616514b83f207b4152475d824e1d748a552a989c23d5270ece1d236149d675983ff184949361128d289d63178c6d3429385262f5a71fc051073e0e3a1c9c3710a0e16fa149c29324360e4c71f835f249a30645d380fd25523ac2926c033249a43345e9524da3ea2ea271fd2bf0526481471f924ca4ab00cc928c0830d7a1ca48a34e3fa5da38fc5e8439385264afc1c9922924a23acc96b92a8a4a708c4970525184324b8479d803324a208948fa8bf4a4a347d45df4393a57e0a4c1c9924da5d6) (ReplayFast.packedGroup 6 0x5cc4428fc7223d1f460bc835889270ad44cd84928f9f130476d44939f423a5423180ed251e2f4a231c0ed0fae118a247c90b0926228424788988f972fdc2638bf289271244249890e8e670ad44cd40d381a61f520ecc05524f9067634c88ae81a71f2421a87d0802f0ad406887cf056a0a4430180a50c4a186c00b884722f2034c7d0806d00d6019c067834903b23824137819d1cc21ccc3e5802710b71f243ea842b0f99211e3e7817302321c148bc47cf856a033c15a82910c3617fc74a80d3142e05e41a4816d02e642a4341891a81a7034c50b82b501da211c42d898d0f9e45e41488fb3133a4cac31283492296263a3e7c0ed0f9d263607687cf10b6034c4c68179134127265848b5301f22dca4d0c0ed251e15524cec2b5251e266e0bc80ce931f038c7e29178922f061c0dc485b922e0ad4948885a922f07f48bc485b908e0ad442d85850c364844147485b922e211e076905902f21f3c9478a1701a609bc82c8179069205b442385559cea1554574484781da3e8492d80e721520f04790917907ce1f3c2e781af13ea266c149899d17dd1f3e7c29178802f1e1c00b47c7918a0b9c471458981ea04046434461a58e365a00bc01722f10ace43d887f05d2223a0d6c1ad11ca0b9c46341ad85fe0bac45d40cb96262fca00bc82b0c36034c06585891c023e1400b81790565005e415861b056a162406580d313420d248a581ad002e03420d6cfa1142e034c41586210c3618940658589134205b41a492a1229638047c2885b0bfe02fc07189c91c2611840d6826f049e16fc48d88470526263a0d6c1871f0a09e40d68231004e1f3c3e38465106d1186340824f08c209e24e4ca1710561894310861b1c023e8406980cb0b1226840b680e306924a848a580bf009e074c78b8461846211824d0ce011f0a0ace99588828197034c50b82b50b1238049478f8502f2032c0fd8017056639744c6888288c33e148a58279043206bc42d89a10f9e2c245a980f908c126861498ecb1579263e5be85d716fd16260fe858b0b1206bc48bc91704f1242e48a890b092e226a4c6c98d16322c224c6c98d18d603ec61e498d81ea03bc65e495798e6365c07a8b5c923722bc34e8689134522be4d386a3134111864c6899308c2263a40bc817197a31ac0798da2902f205c61e80f9199d211e6398dbb01f2365a40bc0ff01e2321a069c55f1892034a402d1b30f891efe7b3855685670cac42341d78f7e201440b82e70fb1034e457917901a609e40eb81af21e60aca457c2b301a622bc48bc32903aa4a82482c5671235211e48281448567075c41586251231034e8bc81fb01a645e40d481d7056a0d24703891683af45e40eb81ed108e0d24159484783ae45e40fd80d283af075c82c45559cea2b7c07c8af083b30ad40688e09030e469a0ebd1790a0e20ec1a492a103aa09e411881ad03ae05b40c389b71f4227d40b98f8502f2211c2af82b507ce0764148928f0c0617fc30086810aaa3d9c1c380a5217e272c4e489570bba17d46f249cb8abe379c5fd49c993364afc4cec1011805266e57c85e315dd211e28391790abe3e8415a8015001a007c1e1909f133606e44fa826f136e20ec1488e950bfe12248d9817906920f9c95081d90d02211a0ecc55303b20eba4cdc7d50ade1eda482cd2b01c520ee4e489cd139628ca232c46708ca20ea3ebc46708ca24123e7cb73257e36ea3e5c7cf0f9610ac3eb495792ae26744cd84971345267624984911339255e4ac8957091e256a9d9c02b1041285e15a8327052217fc168476588c62224230888488c7223c4848463122507660ec87650aa648fa399c387084514262848be88ab700f404545418e6642fa058c3810a8210542ad80b1142d4ec693390fca59700ac96553af872e3e6c23e83e2987700ac61d4d61825e12fc2208d60876f00cc1db53ad806220829d5c03523e90ede07e83b6a49f133c328924ea753129c2e5539b82664e6a791c12f1e454e9e95e86b0a74b209c77552c785262d4a7f1c02f1fc63b827e0c04b07aa3f0294fc62f1c8a18542db52858b260434227823701223ff42dd5263879e1c1c3858e0b0e261cac822911109220f7a8d1c6410cfd0ede1ff83b72165417e019810120513e5e1d183e49f1f135482f906499a7334c676929f1501334e6698d8303be2b3a669c1e103ca2a8264ece031f2e38da06dc3d101b504a6262844502520f449318f8f0e82001494244fd86ca0d8c1d8418b89fa062a304c6090c0a116a212c36b193a1094669473987fe1ce42384cc5806a468a281c025031618243028503258d272e2b389ca993f04bc0938c8a939315c42b2856b139110962128c9f0a1a3312212c5090a16325a1c5c855004e0e2c05d8424841b0a7c14c820ca74304cc880504b805e412a80dc3632092406a36ac3cf0da93ae626a8f092369275e75c86bd13ae4e829d1d04520d2349a9d0c7291a4d050e0a0814324c94e7e2c98fd2a73b173c2e581d50ab1491635e9244a7371304833512781de1d7c35d9126a65b00ac7b8516186560d5275acefd2659398e3a589fb87823f624ebc4290d75274e22c84571e9527461f783ed01d10bde51186b30e124582177c2ef05ee0bfc17c89fa85ef0bbc4eb82fd13a10bbe17982f705de274a66ac3870ab60a8c75a42b385660a924fcc9f905c20bec17c898293f3)))) (q (q (q (ReplayFast.packedGroup 6 0x279622084bd22791cee2638c228b5f18742da85af0a5e27949e984b70356004c00683c7214e10fc336915d08ae13b4909873b26da3a945ae536d93ca00a4326936d0bee2f9239dc1ab0c3a2794009800d214e19b42da93d30b5e13b490983c7087e12dc01493d9279e1cec5ae53d993ca004c00685af0a0e14bc1e3843f096e00a43268ff50e7a300a587d3d9007214bc29183b493c3278458780fb01fe2bc29ecc5af0a4627ac0d588a90ae24a7c47f53d783aa20642e553d5897a1cf29e9c013001a16bc1e390a708a245729e8c45322b9279e9e888a893cb146c30e8f2f001a16bc00983c6916f22dc4f3868d13c94f462b888fe93d7148c5eb48b78d261a8c4f548a39146098c45b4b5d807a14bc2918b5d0bee2cfa9e7c03d0a462dcc2fb8b44a78341241bd52a18a6e391c0dd45338a7208c42994f7987323de2924cec50f4d3ea619e826b04c927869248ae0926f24dc21b843b13c1394614c829b053a3ea267cc6231ca12d460ff803900ee4d7415a81b4961f2c3c67c93c116a12c3e9248b0ea4db01f4026926c9ee7188c9504df9865209c41ad46f5861639e2141c2830dea37e229ed3731ee50afe240853c815b0fbc1f68ffc80cb0afc056806501a145960d19164a79b0ae41398354a797112424353c9a0160e529e3c61916250a161548284a78b119c5c9515b814e456a0eac5cb03aa173a9e1c52f0b714f0607f8ae8a77f08cc8b553bd8062089404153bb8b26172a26bc4d720094ee62218c5ea76f092c69d490b843245ac3ebc7d712162cea4b3c2e512cd1f5e48587d6a76b00ec1bc536d87fe44f29adc4cd079e20820fbc3a703ed416e8dc8401080647bc028839b089a416c305532b9c8a471c1bf52c781061af439490fc8a9741cc4c34505889611347a5837708060f04797854b0a0a00641c84efd9e5e100477e8fd282970a7414c814aa5430dd472f529183c20992483c667120d4126824939ea51f0ac415c81baa4fb077c0168e28a3fb042c11991f09dcf429c77351b7853e0a6410a473b8b7616e432685070e753f960198667232216dc10c8fe4863b0b5418e51b38b264a7a8d3c3cf012a41a48da518f8e221ae43838e0b0ac1425639b86f9212a11b28bdc237011142260169088a2f300bc8b9c04900ba159c8f549fb8e0e27ec82c41f784123d0c0fb51598ca2289a596d2091659447e02883a100e943ce01d9340843f087c5ee494f8612253a875c047079e00bc8db50e787e2129c22d50cb86ba44b282cc7070e161d2c82bc72b096e349a825c3f30729406e20b83949f8711441e34f938ebe1cd2643c51f190e16ea77fc26911013b6e0238f930d9243d275ec0472095154e02a855307213a0632c905507fe432a73ac61f1cdb0fb42044e29808e288c3628e289cc313344104e01815a033a17bc1e505ed37fe2c9923c8ebb27143ae8f6c9bcf08a47704d9788063bfa695c3a306f532f601980f7088642e2643c65d0c1530f672c839496a7027c82b4b2d846237fa58cc87904d62202589c2bd0c612c261968f20862b0c547394afd8c363f0a390c0bb21d51bd639086f48397072c0d244c3a3463a5c2dd42439fde14bc7d190730902472a105c9c504863db20fbc1f7009e013410541f780e201cc0fb8e0887a7130c1e94adf8ad623fa519c55f0525285e32c8738939b382c80849cb824e21da4d3d2a90d6525361d4917a8ecb011c3b2473f8e7e3b82472c4bf23f9233612588cc91830e5c4e348479fe64dbc1d2936c8f1704447b647659c1643d2399c8db05b22392184ced900160e647bc859b06f20dec1f58f4a80d714ac80d40679222244c3438914802f4564399806b002e0c2c18682b520b20d1c736919f03660c243b28067134d1d9624581b3233e189403983750816112c243430980d60ad482c8e6d0366467c00b8309108e2684231c04f00e50c2600b830b20b21ccc1a7830d0eca0c242318be48ecb0ad400b8301061641640b6834700d639b40d081b30eca1ccc3c588c1233e2532460d18f1e7e009c42a90a926450c2600b83090e661d9446049a79e7e01ca3c5d19f003a005403989a10f15230613388c093430dd4203495f932215c44af437380663af41b9440d86ce0d8c243840c833b26840ce899e93431a8c34e89a68c97192c778499d970e03bc5ce499b87520e9406a48b58d0e22d24c7c2291ab5241e8929190918b03cc5cf4899966a346410e8cde8fcf1f9c740406ba2b2005c184806b21ce0ad444c81ef807207ba450cafd15c11f5e596821f163516ae01b8088886b300c07e8ba280d71ccc3b280170612230400b830b061a118c3b2806b002e0c3447c89010fae16ac21a89188faf22843eb8c268ecb186c15a863280d70ad4035861b0c6501ae0358733118a228468c82b50ec910d621a8906918b005c185830d08c501ae15a80d1002e41641a3830900da01ac46289172541231600b830920b246240bc88a10fae0c2c18688c108c6230e9ad8b75043e2c8a460c8c3118a10d4460498d878a45ca487c3c3077a009a450c7331141242e94c8b2c915f0f0c24448a1a2b2005c185830d0916439c1848039114207be0f789169143005c42390589133033c423c3471c111d9600b834f019d118e23187648faf005c184830d0b7d1e2e3c98797086a1e2a249c88f11221a1c44640178926005c7d0835902f2) (ReplayFast.packedGroup 6 0x40b41fc84b724751ebe97987291a4e12dc96947a5847644ea3d0d0931ff91e760fd82310a4641ec13c81ef1c2d1e6657f8c388f1f0f24934478d821a028c7ff47898806149489647858e16415a3c0c9fb1c6d1dde705872723b11dce2668f0b23b11d463af87268df719542698f0922190ef609983bc8de7192416946f187fe133485c45638216158a376c3f522b91b962db86d9a74a4eea308c05d0c211a0611991048c9742045d744f7a2561c9a055d0cf00bb00b402483c906c21ca4393872b1c161c4c35a8e11208a47ac85a805d038e0c9405581e30df61bfc36c87550a8a13dc37c90d7088604e230dc23720f11866393872b0e261ad48b94617865a3baa309c0491c161c4c87a928123d518461e490ce8c1f112c20091388c1b14bc2df45c387964e822d2c6ad23a515de301845a8ac7110c5c1453d8212122228bc1b9036e0624313860a850b0a1412041cd839a15dc40c415b9eea3d3a0aac13307b203dc801415382aa056c0ab8153125114461f883f31c621efa280c6231e3113f65f283ff17bd13d617e82f9118d119e0098f210a021a0a232c36108823d3221dd1ed0a7a095a213c397071e4cec1c6440da70636240f381e519dd0efe7108dc8843f089c10f43bd89764e8a1b4c3c91a4e418c1c24367839217321b2c29d1e090d8e0198ae2864703c45ca42d797e639ec57440d997122f7407c8be4804b332c5f9402382164c1a009c01301b21e1401186a527e61e62011c01310ae1e1200dc6390c2a19b2009c0d90026187c9f682d680271e3401280130036008c16b83230f26036431c836906ce182c30a843a8647036416b90ab0f1e18e41b483670c161854215879885af03643d0868d23561e6215ecd2d16790aae019902885530a741518214854f0d9c7e1428780660dc2142c5171f950a0e30a8b1284af0e949da41e9865a095a0e2c07b0fad02a601580a8832f0a74960400381e6000a0cac3dd1dad06461e0925681b31e7489181c5057a0364143836906ca064498f8357053e0cb41938c911de23f1c40a881b0aba183430b82e510723adc0ca4191838a0af406c828727ca0efc16b878909fa3adc2bc857d1f8e18cc75285b70c1a17fc0ca832d1d8e1a042e6826f257e4f6c57181910fe21fb40cb87ea832b1fd4429884f102a169415381950505071641481e9050a2034307881d09fa3adc2be855f0af21fbc4118825054e06540e285a509ea14442f28fb6850b3f1c41440d98c22170c1de82ab0c3205dc244836301b20a1c3d040d9868e0b5c0bb80230c3205e41de817101ca0af400d93ef017a0a940e08e830f023f1c01183bd01ca0a143ee87bd101e03649e2428580460ef407282a90646119c3d782850fc50c8e5c980d90eed0aa63da87a5050b0c8c15480a70de20a121b1c1770046004c04583bd02e2039425b85550ac50aae2e18287077a0d9c1b2836305420cb4195832705560d1c425881b0fd212c430d8427102a2114172938a86c70d8c2e1840d27ba11941df85bb0c961f5a232c69d100110361b185c3057a0d541de830f090e10341f3869d0fa6119460c85fb17c90d8e1b1801300360d9430993dd0fee09cc0b983e700de0eb44194613850e1bb41a485c3057a184c3f286808c27170c1df83650c2609bc2e68e6f0b6e170c3098273069e3a9412346138dca184a376c69d10951b962e1864b9f8e4faa309c3bf0b760d3c2e182bd050e0ef4011828f0c961d8c309816901d6229c1de86e48c270d3c14383bf0b76170c147864b0ec60ef424386128dcb120c090464b9012205417d86ee8c270ef401180e90c261bbc2aa87ba8c27184c3dd82eb0ff5184e17f82e90f8118460f487848b871a643cc4563a7c605dc3b94301864e0ac41808354850f0a1c4be879c85570efc1de83270c950a1e15586190ac63f1c34488130c2639244c088371d6e15e414345638d122102143c689109a204c3f98851054e06542e185630ea61bcc14342ab83d21a2441641e9867a20a434f81e9106e15f427e41e98d3e213430c88410c2220dc27e8eb70abe15e43f98fc710a20aac13581c5102613d40ca81e90a221d44372461986c60d9c30c46db8db61bb227ecec109f94fce30a93eca7d7009400993eb03794fbe1b3836527dd1d463a885d70ac5186630c840a881b0ef430c840c9d4b009400982bd1e2532461df8811865232423fbc0130115064e7528aea83231fdc0c8819310214fc619c8256a76f4edc6894e4b8536392a9f7c4a3083d4fb631c8ef092fb1a1c3cc421b92fa2d3c59f821b163d4fae2bf81b4a7d318e473f53e780563b8435e80a8a63f0efc1de82bd263e0d5a419c8330d3a20da9f2c3631799215e34a87a09053215c41686991051215e352869f10ad448e3cc86990f39405e7758f430af6209a6fcc411202d1dbe15c8df888770d9c1b28799087610bc3b791230f1d4f8e01280130036008c3c953e18cbe47a2895ce0b0e2644aa9efc52304814f760098e40a7b7004c720830f01154f667ec872693af275c85753d583ce38a2706ce0d1dc14636088808a9d83004c00d918c93130a74760498393120b641788982a7a701f42278e30a00b134c8025007a79e401a06dc4c501b519ee33d9052a79f028c8ae536d85360a44869525d82764972587c421268e108a4f5c52315e916be4f585af07ce2c3a5aec44127a9)) (q (ReplayFast.packedGroup 6 0x38dc6148131a4c61e0461140afa4f208e4057803d026208bc7c28a5103f60dac1ee8381038e48fc00c8f17036a189437a827e838f07ec8af8207069205cc7b741318d5608e2057c3c9077a02bc9348b84815f1764221825d17660f241b08e370bd61c1c70587130d9e4114708875b0b2204c40e38dfd015e15121dec3bd0be62e221dec5d9077a17cc40acbb517da1e045f342af9e2e48fa11cc239055e205211cc815011a2e5c11c8bfb25ce210240ac81517a5056602483c9177e05645f24815a4f22052422d38318c1210622187729073309c8648a5c902b20545c38bd310724eac5e24839a62a3fcc076872527562eda41bc5f91849205640a8a5c8e4b110c37d45a1805e01241b092630e4a16841b848299526104479e41599c4a1acc35886b50e121c4c39581592291208e3f18d6890372f3493c8815879220da1c2c14f070a33645458d1324fa20521c2ca5117922ecc2f3805d1a4e43ac1c24815a3b2017466c477381f21dca409ce031bd51efe25b8f448f1b34643c2c4f723b11d4e3a58cf30c22361a3a5cce71c461ad439591d91aa91bfe0618a508daf0ce4829436988aa404a105c11706d22b94382820b0d5717cc5e4420b841645445ec43b388a6166c1e3436987660da21fdc70517d10ece2ec8bda86d3045c19f8b391676494c59e85e716550cfe0468bd8855f02346a9420b811a356a0c8c02f247104b681f8af2822f2b940c88b9d022e04b4105903f240242243938e0b1f22297c04c8b94841740fc5e0412d8bde01ec3f182af025a302419f8369186104b65ce82af025a01ec3df859b0fc611241e483dd00ae00b469c803f04161a040618f311cd21ac4093874b1b2e4ce41bf83b31e961e345cb4369874e4ce219fc07b0fc6298a096c07b091a04b2157cb9d055e012c8048bd4855f2e74157878109b6421c9d18a4f024e3fcc0868b84855f01ec3f182af021a3fcc8438a62855f136c9d18281824e2e5a04ec07b0fc60272096cce50fc6338208bc191022e17645ce8bc7211229940958099173104ae40d9200822f024c5ec409d89b6421c9d18a83024e311a049c191173a027408b812b0126432452b908114c1024e09680931fd2179c68e4093807e4d14045903d01da2a245438a67067e024a096c5e71a2504ae5ce812b025a00b4411412d978642045dc412b976649f45e44117822e302c40a8a64822f015c5ce83dd019a136c061886910da0eb41d985211eda11f4896409d902602745ce84f72401027604e8103a192299204ec191178e00d45ce804b201211741b08117006e4d141c984db2746349c1b48127025a04ac39487270e5e1e143848e0b0e261b8c1b78e1122220fec0e3842d085637d40b387530eaa1b5c04e86ff02061aac140818f055d20960938b98822f0dac5ce83dd075a2b5c5548117068a0d64474481ba0d23e423c2c035241644721c9c34506862f7208bc1170f0a0e4a409d08717390e4e333823f268a00a41c941178cce045c9e547778eee38420c8c1910b5717bc5ec459da59a3cb226bc233021616aa214c59d078d0e168a48e2308521ac20c8c4d703220e1440990c91671204e4098fe921922cba409d0c9079220921c2c4d703220e144148b9c870b2e74409823707922e741c28839007e14848f8837f0b7e03b41fc881a90732a2c8448bb8870b0f245ce83dd06d648641d68385106f49a452743858e561ad4024802f1f9e0e120c8c4d70322432459a43858e521c9c384871306e23d041c2419189ae2e740c88b23148a00b479886b122562ddc419c5931fb106465ce807b046e0644716883317862b3c0168f71210e37a48248dba906708dc84e8e2d0c3a164c03d8513105a1f3c9ec8d26832330945ce883314ba08dc1e48bbf005a20dc01f85211f0e0dfc2df90930c3e40fc0618f311cd21ac409281270e2644ac64491111bda47f46fc8190906f36fc411c8231e6120ce5ce908714b920b63e0881c904744ac358480d8a5639b226bc80d173a208c26b8829105a3fa459c482d973a203441184d7165d20a657190891471135e26b8bcd1fd22f5a40acfe91865135e5ce84d710272f0c8448a9489af2e7426b88132112294a409cb9d102a294226bcbb5173a0f248328813007e14841bf83f907924194394873709aa07c426b930702162e1226bcbb701fe135a411c8231a663fa46a8482399be346426d83c907be1cac35a8e231521203640688228a931524998480d973a203488e482390462f4a412d26915c5208e1e4882324d22ed2411c3c924d2179c5e3481d9c5e0f1a40dc64d1f1d205690c86ad1c45204e5dc872b0d6a388c545480f8fd23182406c59327b1202607f80f314d5145e01d81fb04623e8c297840120e616f432d8516900308d432e909c8ff70f2473047f9898220823fbc3c90106208435d84b71cc50df61d38209007614a40dc837d037608b47d047f58f82116a3f9c4cd2759004e009926c8fe3004c7de4065802601923f7c0131dcd072e00981ca8fdb004c8ea40b3802602ca390c0130e411fae0098e008717004c1c547e9802640023f2c01326511f8e00988e08fbb004c81045c78026171a3e9c01322a51f0600990a68f7f004c84d47bd8026389a3ddc0131c090f1e00983c6834b004c0d240278026009a254c4a908cd1ebe33387ae8f6b1fe496a47af87921ebc10c8eb31cf6) (ReplayFast.packedGroup 6 0x2cea04ec09d0156071c1058aa1153629ec5528aa720f200c410c935a841702ac1058a9085ef0f2441087f722221244566420b838e02ac8ec8729040f1af47f58a78838f02ac04985fb147502ae055802b038e03b49c641c7815600ac04e85c10792081c1058d851ace360c83c8219038d082e0258f351a1633f45e1907904323cac77082631f55081e8ec932507921ca4393872b00ba1af470586b521a102ae2e0809307920e0408b814f0bf62c740558b4483ef477484c41c79dc24c4441086bd0f7e2e72056c0930be62cfa04ec09d079202b42f98aa114f608a40188821097602be3fb8aa2815b024c51c409d87920e0404e814f0416423c98885f3045233b204ec5c10be60ef45f24093815a024c04e803d038d027604e83bf070201fc24a8485022e3fcc2ef8a650bbe00bc17b8bc6813b0efc056838100fe12542428117015e113c5ce820701263fcc0fb804b201212cc11986810a7e00a404e82f72362416456a44b3870201fc24a8485022e2e741df804b201202bc04980ad1fe607dc1039285013a00d417b8a62877f02b404981f7092a081c1c0848500fe045c057844f1fe612cc2a286c9208a0494072800f22f633641df8abe8a8b1c5c8ba8c0a896712cc1198c090a7f199c84e44b3a50a302224ac0ad021a02ba103c38100fe081c242c093015a07dc05783859dc6003c8628369889e3df20e3c22f230a02ba049c1f706d217ec05680af021a16ac7f7807b00fe0e040e38b9d0eba024a0e3c381015a02bc2d585fb070a2f9c086921f038d0e1605680af089e01ec26383c70b1a349c02583c906c21ca43938e0b0e26025424a911086d317ec05680af021a16ac7f7807b00fe0e040fb8369173a1d7408b4369815a02bc08685ab089e1fa42fd859f07920da436284c71a4d0da602587271c161c4c04a80970eb60494124853f01ce1db42e8433f88f6261a04ec0ad1a1e027468042078bd6045a0fbc0ad26a202ba0e3d0c109c604fc85480b5096504c61038bc8815b04c419f80ac826302b438285eb0d5602b4057807f0702082c0828544825704147b640ad825601fc1c080ad041604c40e381f706d230a4710883886d30e04056807f041604c40fb8be51c5630a20fbc131015e07dc1b487e918450da60958131184d07de05693991739071e5df8131825601fc1c080ad04162e7402580af0792469c83290090bbe1c9c3899111026242240e381f70207040c61a41f787022e7403f820b024a1044098908907ba07dc86487e914bd07de1b48c2c838f0e0403f820b0bbe2f6c1c0807f041617e45f581598fd22f9a098c5df178e2f143f48bc0825701fc1c080ad0bd6082a056c12b015e04140568fed184e04ac0578105015a3fb41e4813124d22f12098c0af020a3db47f68c08825702bc0828f6d038e04ac5d9878f0bb202bc0828f6d181504ae05781051eda2ecc0ac812b03ee04c471b41f7815e04147b69313157504ae3c780af020a3db4095415982b2071e0e38c0282b317043ab40ad979217cc056412ba6262a2a056c0ad025617e42ef8bec825702b40a7812b02b21e343a941598bce1d2a095c0ad015e4c4c54385e7153102b6056812b0bf22fac05787e9176a012c1e4802d1c6a079488086b10c321c4c1ef91110922346a095c0af26262942056c12b015a17ec5f5803f0b8202bc082814f0fd21c940fb8c25178605646c4412b825602b20acc05d23a504ae09581591a6504ae02b881a815b02bc082812b007e4c4c2fd8aa7154a164c39280ac83ef164c056c03f0a42261c1bf861f015a1022095c0af26260e1452e40af970e04ac0578b9d1dde18442cf81f7218a394c528848517aa1686089807b0f0912162d08bcc83ef18440fb84850bb22fb2242c1f7173a02bc03d87ef17be4e445f38f0309091fbe2e080af1dde07dc52981130c22167c03d85a1102a2f9c8c38785890a1fbc76746118bea18423c0c50d24711d765ef8bb5006a177c2868bed24721f8c5f346118c22053c03f8381022e1c14308814f070201fc08b81f7011a2faa3a8c02f05ed184605781f70c222e72362cbe7210630b2308cbc921062f620fbc5f3070207dc03f85f9022e2f64103915117ad07de2f980af1ca602bc08981f70a8b3fbc5ec41f797b207dc103c5e717b507de0578eef00f61f8c0258bcd14a22ecc2a286c51c4902be5e98207015e1d7405782070ea218445ec85d9007e2f6c2f581f717ad18465ec85eb0bb21c140a78bb30c2229423abc14f0bd618423a8c207046e2714057c0af17991c960889306851b0a641464207979217e410380af07921c945ef8b8917d2110c29489f5099a433c1fc87290e6e11ac076917d01b11c9604685f317b1087e3c591d6840f081c10f86f58bf22f22237c75123a508e69688b96843f02bc11c91d90dea1ca439b87570e4a2f7c5da8be91eda1e2c1d3821f01da2f7432c846e8e4b17c437acbd9262a3fcc0768bcb0e4a2e1a2c8cbdf1fd22fa22a2cb871f5a2f5211cc14f047229442ec814f0be60ef61e480ab176908e605782390f0a0f24867805d176508e652b8a6114a6292c53184430a4213348ec85e70e52299439b85931fad02be03f8381015e2e741058239077a2e4c7c886c90bd61ad438b917910710ef611c807f070202bc10585f917c908e60578207973a1b545c340af815e2f4a0e3cbbf0bb2))) (q (q (ReplayFast.packedGroup 6 0xa5431386610911184611f91908bcf04bc74645d18cc2196c7668ffc8b2303d45c845678096159a2bbc579129115ae1d9881c8acf4abc7d64545852636da29fc76320a514960888fec8a2f489428b450388b6140c1fa802680bb01747c58fa28a2f182422d86030a7113de08f8804896718e4336426b8ef209ac3c14491824621e48b2887c890b4de42e643c988ae0a5c89683bfa26e16da1d6c5b7055b1f042bb866c852f01f481983c684bf15c4482424d94fa2f7210bc4d1018625020f7d12d1cea16da0e1c9630ad62592054c8ad0ad622c203cc04917a1016e14f8819104d01261e480790092016c8a3405d8b261212024c3ad009201740c683c90d761afc35e8e0b0e261ad470891431dbe098c2b380a880b70eb4770802b009201740c683c90e4e1cac70586b51c22411476f805b04be070c05383250dee0ab414b85df0dd609320f5c5e31a4101e603c8a5082bf4e3c1d6407983de01740af8079075a05640af81eb179907be0ac85eb17ad057e355815997b20e0402e81590b820efc0f7821707ba12440af85df180d12461d685df052510d683985b8877f05642f38bc8842f0efc7f48bd70bbe05620f7c23103f600e42919317204e06e40f785271d2a062413b855d04b6161414c863282b305645ec805d046207ec21a80391ff60e047f48217203a14bc624883b186510d62488435181612541d64435886a01742c98231232248141d6876b173a03ec2fa8bf8886b01741d6876b086a12562fa829289230eb402e920513ae110e2fa8c0682b3110c5ec8bdb00ba3fa47d1852f00720eb42c98491092a4cac2fd8bdd096603d45c4934d02b112ce2db848108f62fa431584d9133d1256248805d1f460d742c9805d1f4614bc7c585b68923164c02e848584764f0a234c0fd1851110e2218c09088602ac2af85fb0b21110e22180ab075a01741e485fb1a42148c716821924a9110e2fd8bea81571bd405543bf979a4b5c1d643a784761c8a1bec455273d0de672a804106fe49dc83842f78cf23f0213ac4bb08d108a6221929280f3477c1d3801906fa01e2105c1070596039a0e2c4011f45057e28b8f488273003c88c411787e2107a057c24d0db604e202ec5f500b902b692590750b75017602e83ac813b1a3448140938202337a02ec05d0526027202ecbb300ba2f5a041c235218501760568031013a045c02e827d0062057c1bc80ae80bb02745ce8083038a024c02e91d881270864114822514a23fa41048bfb069e082c13a40838106086404990790bc63552049c2291aa5020e5ce8031012641dc04140939fd2024a041c0830d76382c82287130d7a4cfc17b8ad086f308a45488fe91aa5045e056809d079234cc08b815f00ba433a08bc0ad1a6600c408b827da406422a08bc09d015a045c5ce827d155a48a4545427d815a045c114827d157d045e0e28d3280bb13dc02e40ad97ae02b45ce809d022e08a40af8bcd17b23ee47f492e4822f02b408b8b9c815b02b41bc83bf269a355c90f8ce2877f00c41df4379815a263c01883c91042020c35d8e0b208a1c4c8888491225630cc3fb85ef1be102b604e8031015a12147dc837920ee08945e543799fd23ee41bc4485815a0274242907704322ab48c885e32641121601883c9077e0864545820904f2092484b9146877f0f2492840ad815a00c41e480831042024c83b86bb1c161c4c8229111024a1244414427d812608a46044093813a0824018809301061aec7058e11049209f21bcc3c925ca4942056c22917b102762fd80ad0bf62ed404e83bf0bf6446c1128bdd00660f2485987af06f10efe04e80930fae446a1d6c09315c90de60498898813b02745e44117806202be1e48742813b179c057809d181502be2f380af1766027408b8c32838b00c43fd41179e6a29947f485f3186902be04e85e701262be2056c09315cd027604e80ab8bf62fa204ec09d012602b40578117038a17ec6748d6d269a00c42c98d6901561fda106c7e91881071605680af022e4d549a685f319d235a401887f6822f3fa41d3811717d6024c94c929c822f2f241d38fe90126088c94e40af815a02740498b2f01263fa405785fb169502be1d3803b06f210048a285251fd2024c9a685f3168e3ad40e282450ff902b604e83dd070202b42fd8117015e0eb46b68787269a208a057c20d00620efc92080ae877f086483c8d1e841b29ec67893e7043241e208bc11700624264114906d015f4d34057411794f6483c9f340ad813a024c0568b3f0bde2d2c2c99079130e199c12040ad87ba024c04e804b0702045c58f8a3f075a02b4711878716be1ac43f1871319762d6a08bc381022e024c04e83bf146a17cc049804b0792077c711802d22021ac40928e0b0e26025c85a824908223cf42428593130e184c32d8eeb1c9e0834132448599762dea1dfc093163502ae10c9191043502761df8d51077e02ac04e8d331fd212142f78d84890b3fa404988c30be6342c9a680310fee37aa1dfc0ab079217ec1df8bc300624d346c484cd23b2208439482290d7a363c96a880e877f17ec055809d07920efc6748031099a208411485911ad90efe7f48beb03ee2ed21dec1011c71082e1248776838f274c89c8f4a8157027404980ab167e2d247f485ef169502ae0498b35013a024c2f98b390126476439380ab10662d7a055c0931fd2) (ReplayFast.packedGroup 6 0xf3c67f8c41025e1abe88b80ef0d5d1ff69e992030f0300c49de8c670101083605c820502c64f4c3d781490f010546102816302a22cbc3f1839b0f0d054605c820502c64f4c0a38725041a4f4c3fe8151160203c45a7415180a246e41cd905b08020e3c7188df70fc205443d547fda7a61e045808b5b0b222d3a3c0d3d320b638c41cd81190f891c9610280b90e9e17d45d644d5806a20ca235c3cb20c10ede407820482c708143a783cf08d6058c1db872509aa2f0c26d878089ab140c5df43b789aa0edc9d58ae28f030a4c73d821d1b051c96591850316e513de01a878082c7058c3d78d3308d6058c3d784f7079e126c83044f782c608363d78aea82c711ac1e782050172058c10684f71b2a2d6467e82250e490836102816308d602e427b87fd079e418436a803104191ff605c820502c62bac27bc59309ed058e0b1846b079e081405c84eb1a9e1ff44078d95107633f23fec7fd16b1058e102880d08d60f3c0b180fd101e33fc8ec812f0d5d203623583cf25fe058e2358205017213ac26a83cf23b21ca4393872f0e6e1c0437187fd169e2d6c07f812f02c63e7a3fec39b10622032235c2050e9e02e423587fd0bea333a3fed3ab105111ae05c846b19461ebe102874f00a246e48f7839b0a320e3c2a9850110023e0470c8f6288d7081423583cf0172164c3fe87af108232fa3d7c0b9040a1ff42c987af192a325c3ff810123de0e6c08f87c520911ebe3fe803110961ebc65b484b8b26210601d839b268e4f0457d811f0ee11ff62c98b1109ef47bc1cd87ff09ee4122235c0b9040a1d3c23587fd1932333c9d88ccc8ffb11ac05c87fd105347dc58547fda75611ae23580b9040a328c3a78051237247bc1cd8519071e154c1f5850110021ff2235c0b9040a164c4148c991616326c64a84bb020211ac64b9245215d11ae22091b90ffe0fe45c18f9308d520ee0188837844a2082406c593237247bc4068fd29053081405c8829194200d43a793ab199e2c547ca8eaf277920ce8ab8f949053081405c8ca3101f01448dc839b071e39647c047ff852e47ba3fbc03521f63e521bec07d1b9e0df46d5474380f22f82392c0310e85008e01b80228b2303c43af939286df0dbc66d450389b638720b1c16311c90dbe4078b30817302e401b8ff301da1c9477790c900f6164c102874f22521fdc21f8bd1102a140c1b78837006a1bc21b7c03517ba13f41b7870d1c7640145f2450397be17dc60342218a06116c1f881d8843735ec8ce8d7c8317377c8ce8de28173086c0c580b9044234c43ff8aee8443086c5f9820501724f4c3a7818b18022bbc2c88f3b183a0aac5de40b9843608143a78829017220cc5b785f7168502e60c5820501720882419cbbd0e9e30747f38be28f0b08943c2422184362fcc102874f03160884577882910662f0c6ef8225246520ce41992db1a0920ce112850d1fce417c6bd48298316086c600422195de30041498f3b17e631a482f8c1884370814110874f0316086c6ff824f0fe61ffe2c98fe48fe717d4221c5fb1ad5086e102822108860f3c9e9874f0316086c12785f51786344492a421b84362cbc3ff85f5178635ac63989571b8244bc7f54443831608143a78443092a093e2fa8af48443088457282050316093c05c87f2904731846c480f7225e42c23f9c74f23ee1d362fa85fb1b05093e5728221040a1d3c0c580b91066093c66c821d1a25093e3f98cd881731d3c11a808324261e341278e090e9a208c11a9213069e270c2748183080e02e4999422195ca20a41e7849523ee49546888ced044233da414c205031620a2419cd670bf236ea414c74f0885208e2c98197028210742a885c91f3a12d400e924b0cc615aa40dc3710a0e476a3f9c3cf0fe5081603c8bce83173fa40c58205073601448dc838f0aa610040f987fd243e4cbc32d82412139081603c82051a7a3fa440d47ff8fc6138c12084d90ffd206e2fa85fb1ae908160c58079181a00ec7f48aed040a1f8c271879126561a8c3cb42059fd2081440ac5f5178508162c9923d0409203e1128d2483171fdc0c548058aa61ff672c9397041e1fee14e84208fef47bc8dc839b00a20e3c28c87ef86ba14020c5c18b00f230320c5c079031634fa3dac7b523b1062e0c587ef00f2336c1e780311cc201e410e8d148fdf01e4598441987363e047b185531c31062e0c5807903e630320c5c41903151efe59883cf1a4a1efc66d44198fd2164c01d8369002a39443ab82351002020c7c684191c591d5e09085550ee10da62c98fd320920da20c5c07903e61d5c0c584e90faf3b5c3c847bf80621ebe1128e608f1f03e4237475795da2eec102cbf1277a1af439490fd1821062e11a88010106484c716824f040a062c3ab4109a79e04223c6c251069209ea13ac7290e6e09d23c2c10105551dde91383208ebb489402d868327ad1d5e128803b0ead106628c824f04a2164c2b5801d002a491c8188e090282106405e4757a48e40c41dfcf3f0142009a1b4c451077e0dfa084c10906d10aae28682aa8ea71f0473945d1874e042422785d10b6d1d2e00a801f1f0620ac0dd46eb889e042480346db8a7e03aa362c031194a422c6a3461988a218620b2c4cb02c91206227837b06ee003c2408ffc810f1aec87b8087006233ea355c1190ee118ce07c8b028c330ecc7508e2c8c27)) (q (ReplayFast.packedGroup 6 0x4b5452581491515054654984cd0062443439486bd25aa1fa45254149852e16e209ac0a715ca02e4002813502920f3c0a8937d02ab17ec54d4151899a00c41a24149806247d209ac0a715ca02e40028293152a4df454540a78bea02e405383cb097604d47e6824921221d9a09ac0a715ca04d40a480471f7e34720a4c4bb079600c487e88210e4e1cac10c8e0b0d6a4c6c511824903b609dc1a78ce2826b029c25d83cb15ca04d40188821211e0874659413589760f2c0188593052611ac661804702aa2e0c14b905d1c59029e26680a6815f4c6c76d8e0c814f2b94057814f0b820f3c0188151014d02be0578ae501720edc9be8149187604d465643b7815e0edc09a8cb2876f2b94018827c815f133457280af076d0ff620b8ea0815f053c12e85c1014f00c41e78047210a443439487270e561af470586b525aa025404b8a23014e0c940ee80ae876f02e4572829307fa4df41db8ca287fb32a41dbd2cb22190df634c891086e717e4543434582a22a92187d0f51c162752106c1e5005a0f3c8e08a22831f001451a4151843a20820a4d1cf173904de03c8c12817317ec05c4135879e433c3568a2a8197169451540b980f234fc03c8aed006247d4002807915da032c05c8137026a436462d4135a1b2164c636813518f904de2c98ab7153a2b1c09acf87046a1efa065c0b90062032c03c81e526c64092065c0790f6a29b205cc079017212545f040b9817201e41be85f51a5e00c4065935a817301e405c80311b5617d406592c6817301e405c8d2f09760f2c01888210197086483c8d428047011c01140b980f2474c39586b5151a021e0238e34804b04cc25d906680130d7c01680470976474c83387290e5604d409b87090d6a45241b88a2307fa078c0ee818f0011008e2d28e34800b0014012803700464d145f9820d040a4f4c62780f1040a001401193d3041a009403d8c4f1c6210fc01b934500f61f8c8648bf31a92049c1ec86d3098a497c68b4025841a081401193d3000a1d3c05c8025010e03b40658dff0cce05440a487e3179222bc1fc91c70f2e0aac077821d190614341b942ab8c562dba0a4d3d3019637fc0a3814882a3310c0778b2082934f4c3a7814901de31747f38c8282934f4c3a78b6f16062db45a1850d024e078444e8775112638c42bf889f098a226c44a847300da225c21c885e810f00941068205004600143a78087177a1f8c57781491bfe2f243b8821d0ef60c3c1a2878282933cec1558d4a810f0094106820500464f4c002808718862c848938d06810f081401193d3004a0834002874f010e14347fa8aee810f2dbc64191271bc501ae093812f17290096012820d040a008c9e980050172032c6ff806b18de03bc5ab4025804a00146988005004608340a48aee804b001401283b719f50096102802327a600140128dff00d631bc5ab8db51aca1d7c10e808680d71d3c20c4025840a008c9e9800517e60edc6378b571b6a08943af80868047008c0028c188047054401b806b041a001405c8023004a12fc0018c42804b03b49838024897f01ac01a82050b26054403d9129087e413c106402382a24324035820d000a008c3f48bf301fe13dc6758d07025e12fc77d86df0e6e3dda27bc20d000a05440118bf301fe08142c9807b225210fc828806a82a301ac00282050e9e02e40a88d0516d6377c8d887110d861b120a8c06b041a0014102874f02a2473c5b7415180d60834002815109ee3c1c5904151800a054227bc06b0a1a3fd40028aee82a303f4577406b800a08140358151180101ae00284f718021ebc10291b900a20e6c1c783eb23de02e457f811f0a0639643b8806a8a073e0410244f7800a164c10287ff1801058e3c28bf2800b0814002807b006e43243a780b9079e13dc9e993450fc6051c3928163193e140c2c886ae8da71b7c36e86d31c164372357c07b0fc64f4c3a78c8b006e4d145fb84db0e5a497a2c8c7e309920e4c1ac86ae8a074f4c6308d890b222f720b1c725040a13dc9e9800500f61f8c01b934502c6164c894843f219217e428146f1824e04bc62246af89e226ba281c3cf17ba140c62f8cef024e03c48d887071c161b4486e4503a22e1ca43938709236230fc078875e89ef058c102874f09ee2f0c01a91f5184913de2818163000a432427b85f9079e1abc26d87f719d91abe36a91b524ce30fa27bc1630a06001486482050b2601ec894843f00461fa42fc8bdd0d5e360427b8cec8d5f46d407f90428a070f3c0b182050e9e02e42818bc324d2333a281c163040a164c002807b225210fc86480b90a062e0c2fc8caf192600d446286f08a07058c00290c901721fa42fc8caf192613546584163800a4324102874f0fe6054603d803702a20e6c9e041518b2601ec89490c90e9e01448dc839b07da20141c74005840a058c3a780b90b2600140a885f519523f941e78ce32575083605c8b9c82a30014102874f01722c3457a850316350016102816327a61d3c3928151000a052469b820d1bfe1bd2106caad24061e0404280fb19e9052610293d301721f8c3d781490d5500160a88725079e08140b193d30e9e02e40a3820d1786327c01886af1b8231cc75d80ef000a400a357c20527a602e43d7905b029204643d98e30841b08140b181510e4a08341e793d3101a17e43fe8dff1ad231649af86ae901b) (ReplayFast.packedGroup 6 0x42749ba86630a9a154429c8fbb0c1600fc1f6822107124852011c055004601e40028a588047015403c8d3f014e008c012859300f60f1c21f87e900aa01e469285fb03de316a012c59300f60f1c1d98237049d008e02a8079004a008c69f80a700f2164c0658521130e44b432683f91a8209d48e940cb80f2350406580091ac5008e0118d3e804b01e402a83cf005a029c11b8e2d0a0e00946e780d71ba2186c6d5918f06e1035e01681e52202273c0998b9d263231e2012c0a700f2015406b861b0049063e8358c7a81af01e4011cd4300463502012cd2f1a820026012800880ab029c06b8055031e00140e987e9038201ec718843f20922a4489683f91512294c2fc877314e5074e002818f014e035c3f481c100aa09343f4807b1c6210fc54881d327562a6a0e9c5f903de29ca06bc005031e029c06b81c10422015454481d3152a078491784e91155074e5508a690f1e2a8a0e0c07b1c62164c0e940d7814e0da40e080d686d301ec71883458b2615349ba40d780aa063c00285fb01ae2a82187c763065e0b42126c0af1565090607f8a4c81af2a6c55284d515450156053807b00aa035c01f836881af063c06b8055014e01ec718843f000a164c0e98211076a090494f89b90e9a134c34689b50fca26ea120ccd303ca211412681ef81f21bea02ac0a7031e035c120803f0b2601ec71881ef0a564e141878055090a0e247369214861f088432181d50b9e094c14c83290c6a0c162748a12852f0ed41c7424181ae063c053807b1c6200142c9830500160a5c120430580f638c42c9830503a73f342a6829703a61212182c07b1c62164c10885170b6e1f041108055090a0e244548cd303ca2114012840c852f15349dd83950c86439a127c5b91cfe492a120c5170759035e05381c101ad078e151842103b107062c9807b079238c206bc0a70b2601ec7188455031e4ddc06b85f50e9a110c2fa85fb001236220c7c0a700f6164c11b8e3124961f0473f85b882cb0ce477541559f7638c20a8c8b911760b6445e40a7814e2f420a4ceeb20a504de0a486be814f01e409b8bbb026e2b8c053815102ca164c9be813702aa09047f285fb19d105962a693bb0b26209c3e98015072a38b484e865b07fa3baa0aad37d0abe0a4c66c4151826e205207dc12f01f6059209bc005026e01e45468137031e04dc05380050b2605449be854d2776209c3e981c1052e3f940aa41c1a6fa157c1498a8a82a3029c09b800502a2070412781e30fc61e1c54582970cce1f8c00a801d0892164c20c919106ea14ac28c8489076e0c1493942979a2209043bd424f849e0f2c01885930a924642127c3cb00620a5a0f1caa30bf22b4a0e0c59306d613dc2d28aa31fce2b4a0a8c031014e04dc0028dff092a070497292c702a107062c987e308921064235801d002a464c545852b0a320edc32d927282a317d4569413782a201e409b8aec82a304dc053859302a2157c7e6854d2776209c3e980151d0a0e54255824f049200b403c85930b8212143ca87750efe07040e485470ef21d540f1915b1da1093e2a693bb0b26209c3e98015003e3f341248345166e0f2c023830e82a304dc12741498d6a288a09bc0a7029204dc0a880790b26157c26283cb005a123428190790a9308643fc45038d8a358a246c3cb1bfe13042468820898b0f2c01682931fca0a5e68887f882a301e40538149026e054414b448d8432089483c8d92852f164c60887e3001a007c69789870a42198432d837f0a9241c20a8c55f005a164c14986ac826f05240538079026e0a5c2fa8150852f0f2c0168dff06de1fe209bc149014e001403c8137042205440f287790fc617e46b941518d8a35d209bc149005a029c03c8dff06de3b8435f86b502a204da0a4c0a7000a164c9e98149052e12342628fcd26fa15349dd88270fa600541298395039212ac3bc86af0eea077c9af44c58422140c2fa84c50c5a38c2362c0471f7d1316225844d0b2613141e5802d0ff10a5e05381490b260a5c7e6937d0a9a4eec41386af0fa6094c0e4877903be344a357c02d0b261ab67f28d111dc21afc385881a852f029c0a48005042217d414b862d8ef2077c68e42978fc60a5a2d2c7e30b230ed43c344c58432087468884c51ad5140e2c984f7a54a08648c88d10898b40c439142978bf636220a4cdff092a052414b8fcd26fa09245568ee1097f1d9435d42979bfe17d41e5802d19c61fe20a4c1490fc6005400f83451bfe17d414b446b88321f8c00a801d0892164c82985cd0cf215441db86610a56188c1da848309460e3a20cc7e3003e005400e85930b6e198432d9381076f11243058417071e0fdc20083b4868b3f342a682512776065c1ca867903ea491c20b8ea10b0a1524316429788921f8c2c98ce31dc21aec35e8e0b0e520f3c023910d2636025425b8249024a1734257929f070e1a8c41a41499bfe05245fb415183ca288a0a4d2e92779029e0538bb2826b2084393872b0432382c35a8560815f17e45ee40a7800a029c0578a9081730f2c75583de815f2b9405380b90bea011c7df80af026a360c9be8d66826b13641e78031221a2084393872b259608641128e0b0d6a4c6c511824903b63f3413b8ccf069e368a057c2931b063f3412480ae814f04d40538ae5006200140a8883309760f3c2c9803123a6208439482190d7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c1d680250aa9070e3b182cf01be0754126921d0ce50646118924b038606442aa41d384620ff20e1c23124960eb41678191813e03920c7c00501021dac118802317e63fec2df8191214a06dc779812122960b8c42c905303c23baa040c1230102001411881c303a616fa0abcfbb01c902064f08023031e2fca012c09f01d1008e0118121004a001404082510692093c829876304e102060118555000a3fec0ab852d004a1dac118808103522bf473c827704920d140f2c3b512bd02060118005059e02042aa8157004a1dac7fd827106a2402c13a81e484e300141188ffb04e102060118555000a3fec0ab852d004a1dac1188371035239e4415829104ee0534124817f096e0ed4040897f12da0b6c4c24371800a009401182310aaa0dc4128834920a61d8c1b94371804600940ab8555000a1dac1188ffb059e0e341a8900b03ca066c0d5914b26a6414c775919b06e107961188ffb03ca0ff62d78e7f0f820f2600f81b483cb07941d6c9f912e2259c4b4438d8aaa0dce1718bf717ea11bc5c543718e420a5a0abc0230242001411885bf02ae070e3108e7922663a4a0abc1570046001411885bf004a1dac7fd90a5036e07e42aa880703860d2413ad14b03c3107414b41c3876a070a0abc023000a08c42df8e5b004a1dac7fd812103c2055c1a4827185c607962fa846083c315540908afd0c4239e474981f9023e09dc1248af5052609d455e41c3930a1a944c84157804615540908005046216fc2c981b71dd6173c13892ea823f047c0e14145933e1a344d1411f8ae215b44d2402580460014118908d0b262bfc08f80250a5a05140f0803903f607947ed81b51d8a2bf483f8e7902ae15aa0f2c593003e15aa0f0c0050046047c57f8ffb015505160028025004606f41188ffb028a2bf483f87cf03c9055e3d187d50f661edc3e1857102ae32a20a2c2cf023e2bfc3e7840709d626544b7897917de0ffc5fa4025837a008c002823121260784012814503f2452c20e8197096a17241ab827a828b001411892590b7d009600282310b7e06f47fd8ec5028a3a4c15181b7004a07ec1da41e1800a08c42df811f15fe3fec0a381e103f23a4c43b818f0bce2fda0f0c11f15fe06dc57e862110561f3c0f043698faa1f3421987a2837b001411880a680471fa401141918442093c0de4023800a008c0c88205849e08121a2ca6113d609d625f8f4681030204886424f84620a6406b8e93035216fa102c1d3037b08c42df90931d2a06f413f419180460014846809f044214b47dd8205000a008c110809f00fa0644126c1f920161eea0c8c07d000a423401182210a5a3eec3f8809f03221dac1188ffb049a09fc0bb83b51dae27fc4ed82fb143509365fb827f162605dc26383b514361a6450c40818e521c9c35e8e0b21ea000402380811479088604f82310b7e424c0db81bd040b094409e86da837b452c779925c813f08c40078021013e028c0da81bd22ba07e48a592470cf5064601180050b2608c484681910a5a3eec803916701d21d8c16681d5054a452c90e4023800a048c01181d303df08c42df81911d2607e47e241d3846214b40d48e7904fd06463d085be8047048c4f08023031f0014118887b014e21f417d82e1111e3bcc43f40d784a2064202ac3b5117e235c17d82e112023bcc46f402380fa00141188ffb17ee015406b818f00a207ec0e98afd03ca41fc15a8fc50045079609189e103c3101c2758995133e10e449441d3800a07ec03e8593046242340db852d1f7644a20c8d053065a09da0c7ca3d155629d48668aae81af00147fd805713c2048c055c3b51105029e1289053065a09ea02ac4c9097632e2012c02504a21b5a012d22120160e3a011c7dd1d2616fa002cbd100f2009466d8005004a01e452c8023014e009403c80ab00aa01ec3f183cf1a82035c0ef802d220204cc62640d7a736316a055c023014e164c03d844f078d01562c9861100f61f8c8419285173a137c0c785e720cd0096053807b00461f8c7188345014e008c01281e1014e008c002805514c200941b9405580aa029c03d8593004644d401287e301ae17e40f2802d0ea202aa06bc0a700f638c42c980230896113401f903106fe11e42db40aba6be0f3c8804055814e01ec2c98023226a00b43f1805503be314c2e18d5680ab2fa4012c07b1c621f8c2c98237213a3c9c2a89374804701e40118bbb014e009411f807b1c6201540e9834480ab008c5e180a7004a064403d8e31087e08fc292909d00aa035c326800b260e03b40558bbe8383198c2de4025804601e40128bba819719241684025814e032c3f480250382008c5df8023014e032c0128bc300f638c43f4843f0bf22f740f78c3e8197032c0028023149d032e053807b1c620d1406580a7138a029c11b802303c1032e0538023019607865e181918bf22ed2065c07b1c6210fc11b8fed1c5a427407685070a2e193408280ab19fa34240c88c9881573ae45cd40238196029c011823f0156074c03c85f51825035e2c9807b078e08fc84e8663105a15449d490e88197008c05580cb014e08fc06b81d38b2601ec30c83c68197032c05340d7814e164c03d80ab078e0ecc011823f000a4274331881d0aa2172c25383b5071902ae0558204819708fc4e240ab814e008c03d8e31068a02ac02ac07b1c6208fc2c988011c5a) (ReplayFast.packedGroup 6 0x1bc0d3819b02aa00e40bd8181023e02cc9324187800a018c01c801b0a5e008c4f08123030e06740ff81a7033606043f5419d880e2c641384187824627840288005007214bc0378071034e26840c087bb004a4c8c4434025833614b484685931f760092069c40701a5060e0288039004e1bb47184181880e01f42aa87b90f861f2413484fc81c300e41a98eed2461037e0d682b280c7018c002801b0a5a42340aa40858efe1df4172879a80c7164c002801b0a5a14bc0118063010a037c73c808101c216bc3f887c1036a457400c83f1052d03860028063003614b406f8e790b26008c04080e102db05b427a88db05fe22e20b6c87d10f60bec44740e197e62f740ce80e082d3003c93040e190f6099c43c40df8046021400280630b26006c296908d01c20a440d4907f0532037c41681491de64bbc0b440df8036038483f80050366008c04280632496060413a816d13c205ec2aa80df087106060118063030209d2070c023010a0014031801b0a5a42340c380e10fe2052437940e181c22fcc5ee8183033b17e42364187800a008c031801b0a5a42341718bdd029215540c1ceff10f506060c0818305e60b9c46e418391760b7445e418190fe060443d416995fe1e640b4887f03030b6c440416997e62f7458c85f901ed02068db82b901010386177818311020bb443e40638b26001400d852d004642340cf81b1029215540428e3100c63d9c01381d30909018e2c983f5264602948ae81d90542190c102405d81d6497409e9264804b07fc01c801324ca05a408f80e680370094028800500723e9c011859300362bf40318e93052216fc2ff81a300ba0c3c037812302ea05cc21982750d460e32031c03903fe0ad4037405d95fa014401c8219034601bc054882b08da18842218365033a05e458c401b8b2616e4002802500a2008c02e81ff00c6006c0d2812080c706449e6401b80c6155444086a50d3e4bac446801b111d018e002819903fe076c01c8593002649940b4811f215206044f08491110221fc16c827480bb08640028025007201447d3802300de06ec0c389bf06ca382405480c908da0b840c881cb0cfa3b5c25d82d6804b018c2c98023236e020414d80e1004a048c09084a500ba27020e5c24f0d4a1a5448f405d800a094c8298eeb0c721284251805d254e0ed47fb41859e3a2fca012c0630046270c72681850aaa00920c2c0630b26008c8db8081053602143de84670409060e45e92b3118d038607081210046018c4e191b71c9a02142c987bd0305038601180631386393404289210ec603842aa836681c3270c8db8e4d01c242a40c1c467124105b6440888f05ea21ea070c0050b2616f48db8e4d1c62038425481cb05822482055c7cb00cd021603e875680c7008c25580850156018c0b681790576064478d40ab810a008c2c98005211a02ac090807d0dce42840db82190f7a38c43e08fbb00ba18540548be9097617ec5f94169861e191416681d5054902ae04289bf015211b4012c0251101021601184ab000a060c05580ed024205a43738e9522420c0c04240ab8306001472486e7015211b4055877108d5060e01184ab0b26061409086e7094a060c3de84e8897717ec0c544a58b26047c09f8eeb0975061601184ab0b2606140bd86e7094a12ee0ea8ea70b9d12ae1ac89e102462c6443c888b110215b41c98cb2892f2c6422143fd8aaa0cbc58c83fd17b90d964f08123092e2c641b292f0892f101c138c4fd110905461388150891b2b7c47d446b8f8201720d2c07d0b2611ac0d2408580fa1d4c002859300fa1934011908d036e04e410c92b101d61fa43e08615087e4dd402e8297070e26dc76b808504e911be6b38101167d11b674c8af48437086c5a1408583162bd404286c11c7611b43a6446b81ba44a2229d323004d110e20384fd05c2265c4cc856f12c1103626984c70bea37a2175c40d21c627dc1758a00887303940748f671d4e14fa197c763065e0b3a16bcbf317ee0f2c1ef87290d7a021416b8b4e886710cc51686a51419086e10d8d6488671a7c34e869914151066344869d141d10364c9897f05ca25da1fec98312e625ec16f8974875b39343cf438d91c6247416f88f082fb05f48b0818486e7247c44f849712190dc645988b511610d9e446888f0d3622021a2c45324e50ce648088ff0d0e240a0f7c1ef17e50b866c18b49246635aa13acbf30bf62f72138c27105c2444a138c8d305da2372128c6951205093e478868d11e9093608f92b1059a0c3a054c0a90ae215b448c422183aa081612985ce83df2fdc26388f883172dbc0c58db683cb235439982df05e2234a07bc9c90b1231ac07b8da283c3360c5a488231ad5074e1c48882831f063c5f941c3a35e173a040c2a9010208520c8d289065a414a08fc339066a173a040ce0706cd0096352888c80470094002808100460814090402380462fcc78e802515fa0014040876b1ff6047c0d481e51839047e57e82310b7e07bc749855503f2047c6a5418fa59218cc5b5409f8a8a2dba012c08100462fcc0028231211a0094128834920a60ce43b182e30242027c110852d256100960028081004642340c7852d004a0556090814980fa0552012c00504622fcc01281911de6074c171885927d2414a012c231004a3bcc0e982e3229621640a08148804b08c42c9919b2496)) (q (ReplayFast.packedGroup 6 0x1f8c00280d31caa16420d7c7e309c61e443c186a10f3501d600c80650fc6005400e8005211a198403a41a9803201943f18015003a00148468fb1220614b403ac65b076d0196002801900ea019406481498b260d64067c23b232103262c982311bfe3ec4408852d06ae07e40644065819e01d400c93d3000a42342c9806502923c9c0cfcf590eea1e0c1c98e8e8293001400c93d300ca033c03a908d0b2605248e5819f1e5e1bcc72a84f1076a07bc0f286272545067e9e98e311eb21e0c3ba839317062c5c61b80f50d55052600293d3211a14b47978e311eb21dd43cd8783072630dc17882f50efa06bc3bd4065803200148468593074e14bc2968064819f0064002908d0b263ec488181bd0a5a196c79386830c5e1e7a03ac0cf000a01d400c85931f62052432d81879c9e060e4088220829301d437340cf8032033c33080d2819f033c14c80190c6e00140698e55076a060a067c00500ea033c00c93d30b263ec484681490346270c0c383c31e5e3c847938629033e11cc99b41879c621e5c3c1869b0f363bac0e54149800a01d400c80d30cc239541da81490c6e060e47489010d3623fa0a4c603053a0a2c2109121071d034e0028019211a3cbc3178e310f2e1a943c140cf800a00642c983a71f6242342de80531e4e003400f81b9236e3bac1d640c9a11a0ac47978e31001a0f2203ac0050a5a14bc00c908d00cb164c1da87871e5e44a200dc9dd127100660028019003608ec71640198032001401c8fa700364234296814900ca01d472284f3019207ec0ff81d306b60cb419580a70961032611d8593014e44a400f807b036a1f9c0c3830b01a501d603280050032164c064807503f607fc408835a80eb0014032852d01922c4c00c80391f4e164c0c182a105320cb419485d300a2101c0678075070e07820d0c5e71982049c6384183800a006c11d80190a5a0324589806509de3e9c0c1898906b6462c15d801f1c6206848ae83f107da25220d0c607080a41ba0c1c0050036006476b852d01922c4c03284ef211a052486488012206393c18987e702890326002801b04760194277801900a200e406481a9033615fc0d081c1030600743c987830d4e1e5a0e0c65d05920c6a0d0c00503f6066c2c981a10cba3bac0e181828343001411d857f033606a418d876d0d220702064c00500360194277908d003214b401c81490b26391406481a10542081432e915d104e1a5c718851107da0722102c0050282006a0f0c4ef0393033c4a441a1800a42342968149019208ec028859303421974775915d03aa173c15280a105aa45ac13f91af0fba488a0d0c005028308ec84e40c9807208ec14c82890342197416a8319011a046a032c005003214b400d823b019218c403281e1068e07242c980c7014e49948948141003a3e720e4c347039107860028fa70b26029c894801d080e408c8ae865d0cf21a420e9c005030f164c05386972251019600d801900ca00143b58347030d072601c80510476031c03741878476164c0c385ba80cb13a403241c19c6219240c141a1847606d418d801f05aa192471840658036164c002823b0b76197400c8ed70a5a0324318876b231242340a485071f4e1a5c5098e31030619d43b6843f03420c6407681c100c9032672281ff05120d3406482c4818f031c00b90d31c1107062fb85fb1839006600d80190b26001411d85b880330064002852f076a1e1c0538e308363047c33e84b4817302e434f86a5123902e6478869911e50206296823b211a164c04085bb0ad60c342d783c8814f11449e840539892270c0db401989d2029c0298005003608ec2c980190b7a19741868e4f036206da00cc0050036029c029823b211a164c297852d017219742d7830d1c9e02040da85cb0c16006400f8511052d06c615c819e81730014029852d16261f5c7188b091dae019a053c053000a006c8468fb122060d3c2968313050613bc0a48fef0fce2234351888880a713a4029406580ca35949af80b91ad101967fa8ae680a7014c002801b047642342c9807d1c62115c22c8fbb22ba0702029c0a7000a006c11d859300ca16f4331865d034a06c4718845b07e20fb47d183b5071e42940298f17051246dc76a41b1801a007c34781b9236e3baa032c0a7000a006c2c981c9036238c49ba80050b5e14bc11d859323c601944038299030f3bac110406583963bac2e491b7030207840c380648393001429783b5120223e435088e88363468434b40a789d2001400d81b10476440c0538a12836300147d8852d0c5d06b66d984bd1b69029e0538eea834b31244a581b6833f46dc15482151c0e07242e94187830e12f42698d7c804b0094451419d83c217d45f141879b02131c6bd418184ca099c45140238166008a0aac8ef0d2a2452070c34f06360ccc322806281671a8c349891e80cb24442b888aa80c70d3c3bb402584ce0984452402386fa244a00dc005011a001403180510046164c00d881101c24a2c1aa401b803600142968063007201940118025030d01964de80510afe01ba012c0050a5a42340aa80b3018e001401c80510a5e06740d3819b00da06041c7806507e60094052419d81660014296805125160a448468593033a434c0b48e09049a15541978b1905c62f720cec52d211a164c2da814907f902ce0028051007214b4297908d0b26) (ReplayFast.packedGroup 6 0x140129283003a004c042802100b901d678a928a80432c4c070852d0b7e086403a80210092086c2fb818a810b00140129283046216fc2968b1300b901ce0fd81b280bb13a40594025803a004c03980b90462017401240818bba17dc6bf406d8bf617d42f18d90804b03846248005004a40e4033c085075e019a02ecc49046216c429686310532032c012c1e500432fcc024808080330064024809e803b0234009801d004a0144010823125163b5c274835504ea0a84193805d0346236202ec03900de005c46c4021804a00e402880050026007472485bf24964d0494584e9004207ec8fc806d06aa0e54193885500ba0482010c5bf0a5a146c01c80052506004c069806f004205cc7d9815701ed00960028013003a392401282311c9a063c0b680a8831f4a0c011846d092505b60128231003a004c7268e4b000a39249418e4706e2008c249825f08d903de48d818f0bea03da012c5bf0a3600740098005004a39348cd8349035500960028013003a392494181a91c9609640128bdd0046037c180816c835316fc28d852f000a00741a8834920160ed40acc391215a09e200ec159000a05a476b801c833b01f409040cb81960b3c03e83c682d339144e18c49007201440dd85370c5e18dc1ca86030ff5056605c800501c202bc072c6850cfe0a642ff863081c3471c7d140af876a019a039c5bf0a5a18bc05c401d89d210ca009c0e1047616fc296852f000a004c8c88115224a130c1e28fe1238e0eac4908347003a02bc0394013833a0d1c11d931d01c200740729265007216fc0cd80130a5a2c4c00292830b3e008c24981a902b22f42011c177004503960ce834d0476038400e83471e7e16fc01c852f247d00762df852d0a5e0ebc480869f11d22c4c00e40e1a63a08ec2df852d249600140709191022a449426183c51fc2165c24383ef238e24841a6834702e24a9c80582d50fba0c7a070c23b0b7e14b428d800503c20f147f080e104aa06741a68347201605a407241b3818e3dba0cec00503c2468c11d85bf0a5a18bc49041699bf6412c3dd40e183c2165c11d85bf0a5a3f841e2851b000a0d3c07081ab00c63b740d98289215a096c805839507e63d9a072c005250608ec2df852d162614bc9258025004605c40bb819d01ca039c180816883c308ec2dd40e1869e16fc14c863103c209dc8cf80e11241078614c82a1069e39ac49041ab833607e46fd914b03561c849e441a98352303a059c0b3122a1a34488409d813a23fa0ecd27f065d024e112809283af04141c240539c8a014a0e9c69f08310726227853c8163170405841c38a26321a0e0c3990a0906f61ba90f282d705d403b413984c6232a075c25111d103a657e8139036203a4075816b261206e6354869311e906c62aa812125d506be7e38e1f040206da0d4d36315d9067e3d4817a82fb040439e406d86b20ae4036817c832f1804302866c832300e4624880722420b0c037414991fe159447e4143a2424a2a067c3411a4902f648783f6815f00e40ff819b077e4992039c03900e62d4479f408598920eac4e189bf202901d604280af00ea033c1a081430caa23cc489835902ee02f444741438bf2372a067cd71168249ac6b140bd8bf2061203cc039055d001603c8005179d02be20687cb16c637346d4919d1b9502ae1d58338810b2d946e88dd51b5a46746cf40819b3e01d60578bf280cf2404481868b11d1019620f8948803b240434c88fe80332d941498dac800b001400c801d0a9a4eec31c8593104e148c8468065032e06fc2c28fc70c2a448480d860a80cb164c2a686d8803b00642c980050a4616da00cc01900ce1f8c00280752342199c9e9865b0cc20074224908d0c16105c811847b095e0194924869680cb164c033806500a2006403a865b0cc20014846860b082e11243f1801d204611ec0d884af03b200e4704814300dd01d600c80670fc6001488180750f3602148d087830d361e5a03ac019000a019c032805125163bdc90f800522060d540d7406780ea0194028800500320204033866706b24a2c0c8835480cf020403a8067010b00140a4801880cf0014032803900a2006404080750b26019c718801d017a39c49458e4906aa0a84196832b010a1f4475f806f260602ac0d181bc8157075c3ed8bf706e61a1c3cd408580a24a2c1aa832d1c9239c424384830156465404240bd807208ec1d38115068e122424380c702e201bc0388f73017a4992033c08100ea01940288005007200648468593089a112c797915d074e16f472480670fa211cc878806e80cf001400c806501020144226844b22ba392403a8593074e4a2c1aa82a108420cac584848f00ce13646a4408180ea00649e98081019e067c0328051003206a40028081019e4f4c72d807525163a4c86a82748353033c04080050b2606a42de81b9034600148d080750d221d8c0dec08504e906e6002801900ca020406783c30352007c0288039037601bc84f8fa1091106a606780050a5a18bc74540d3a51600e47ed40cf800a00642c9908d1e4e44a4064c44d089645742db4081800a00642c980ce80eb01940028019211a164c3b59103019206f47938eeb09e24a7c347406581a6006403287e30352005400f800d003a0014846859300ea02047388345076e14b494783591dee0d52040c59301020e9a069c01900ca))) (q (q (ReplayFast.packedGroup 6 0x1b40008ec9166502760008c0080db00240008ba680a7468c33f8643078d00062fd8001001200142f18bed000a178c5d880532192178c263812f20ce2992029c0050bc62be2000c001098e002400285e300a6027c65a806d009204bc8938d7920ce319455483a100a2383c67380ab013a2f72055c4f12305027e24a8052813b03ec73b93bc8003178c00485f5000a00041498bec8003331c6b78dbf1b8e012409780fd1b623dfc560820904fa0004014900f017e447a042cc81088a31fa03ac00517d9002604285e5001201d468b408580c601d62f18009000a17ec5f6400997a200245ea80051fda04142f184c70b3e040c833813317310026572800917a1018e0028c20801303242af82931a6a00141e680090046004c26380630bc600c441b8d9880c7178c68140238cce48f408a8235069e0c848d18fc7124100260428b33010a002400980631b6a3774683802324522fcc76b865502020ffc9804023810a004c0318d071bba36d46f1802302c5018e042806300462fcc6a3803300e9018e04280131b6633ec011806317e502160098005010a178c5b08b2927562dda042c013000a008c04285e31b8a47dc6f640858bc6021404e8da51a1a0894952409d806648b2042cdbf1a063664031d3bd1c7a0ef2011c0092452008a012c3db026614ec3a4809a80130024599806314660092040cfe11f91018e6988009804a157c009800500a6018c01a8293001247d45224009966e002459a40638bc60a4c5944053800a178c69d40258046004c0648bf300a6018c0128a8e80eb040432a8b5c80c736cc5ab81ad1b6a1954220809f02f9014e0c58bc3044a2dba012c75119b9008e0128023069e001474b830480470d3c11a8025000a008a012c005004a027411a834f0b7e130c2dd852b1242165c3188c490532018a012c005002601b40028235069e16fc912867f1c8a2482009c08d0025006e49b801a803b3e8c9e1863b1f15004e009805300ea00e40028e97003a199c3308085004a080c2c292ad010216cc05587ed1f6a284c0c492948157080c01c874a804b009404ec00500d9021601280050a4601b203ac075010a080c70f8fc70285021674f819080eb00e429185b50afe201c624807481034db42dc85950ab901b603680811a95014e009801d0cce00940028e9700a60c0c8d580b308fe05c4055925b00ba09d42fd85e501a501760f58be280a701740298013004a001412a8e970396021400b82011c3d021600280131d2e00940e585b30a4600743338743050a17440dc815508fe387c0a6819e80bb014c2918013003a199c01280051d2e039418181af016611fc13a80ab0f8e1a3446482e711cd014e009801d000a3a5c0298fa301c211ec059405380260074012800504aa3a5c02985b3000a3a5c04e805c80a719843338053034a072c74a8e4d036d014e333808500a6027614183b50139014e0e58e9f189206040a88bdc803b004c06f823b1d3608640298523004a00140638e97015e02cc0e58177015606142fd8bdd003a11ba057c2551d2e1854336863f0c7a46ac0d8925d067606fc00b80ae81bf014c06f801281cb06bc0e540df8a46001474b84e9035e02ca02ed29f0395014e01280050026014c11d85b500b9031e89b8fa280bb095474b805d0396185474f866d002e18fc31e80af81d22f72029c00500263a5c02e8e9700a6072a02ac10701cd00960098005004a4c5c02a8e950462148c33381fd0a4e02ba02ac013004a4c5c74a8054813f00ac0198ab880f3281434a8a1c80ab00941188523000a004c74b81af06090096012805500e708c429784351f4501560098231018e0a0c02a80790192027c1da848c80ab004c06382830692009433382310b5e01cc0648bf301be3a8c02a40df813e0ed44f340d396e203d464240c9800a0062063c0130462001474b8023039502be13b929b24210216333865b0dd6396a03cc1fb010a01e2039c34906a201ca02ec4e9050602ca012c013004a001402e40ab911a1a34448406f828a1a8c34989a880bb0a0c74b805c804b004c0028e9704620c14011ce9f25ba201a00cc5f50bc62dfc1498dc68027004c29180190b6e008c8398fa2804700140098523003216dc8d183c12276409c11e82190046019c1fc80250bf617945b88eb31b71009601285e31aca3acc5a140259ade3acc5a6402384aa02e401180170b0603aa011cd170bc635bc5a692a51b19006600980050032261c2748ed723460086489868912290066009913b000a409c11e82190f4a00642fd85e517e62dc46f08db9233a379200ccbdd0436006400ec5e3169a361c8ce8d8c803309549db8d670caa234200bc2651f5204e2009c01d0026044c7f74013803a004c2978fa3080239547f085b68027009400e801700ce4f1c0028013250602aa00bc3c10191004e009802500320014941801d1c9200840118e4b00a200e49458355054202bc037817302f2005c24592a1187902be0d381990b6e263427f928c80470ed419c4021800a16fc2dd80210045019e2418177091100660028025046216fc2968b1300ce0eac8b681490031019e11880250b7e146c1a483512336001403383b5010b0d2402880c71eb5019e80581ab02b1008e01180df1d622fca012c0b9000a03940128e4500cd009600280e502d202ba010c5970a5e042493f401d811a) (ReplayFast.packedGroup 6 0xe6498585210272100c20084810cb60a549828e5b01d604f413990b6802301cc0758815277a1afc35a80471c6a178c619400195ee0004034930b0a4204e400884030802196c04040018bea0f740008b788027354c1e78b350056004c39d91c325da2082009cb35079e004c3e783df2596329a009cb3507ba3b5c01583cf07ba0f7c41087290d7a3d1c0098092827f2ddc2ef8b72827b3d442c341398a964c2a083c4c109b63342049c093020d04c62608c2c825713046f84109898237aa083cda50bbe368a07cc0ff01f22e0a081c0c3173d02260448bc88203382c38080970932092493740898112294207ec24114a902262f1808881970b4432380ca81f70d7420483ed085103de2ef8bac81eb33847d78d5881a7084c74e40c58bbe2f5a060c399261601a4290800b2692483205dd37f01a502563e082bf0ce244b2044cbcd011202ec57c80950bd6030204acaf9008e0f3c0628c351f4614bc11891d90e521c9c39586bd1c161ad499a8f47012a3b7c076812503b640749938fc50c4e06240ab8b98818b03041068bc6818300ac02383cf099a476441091310e4e1cac06080c51c161ad43b380951dbe0c9437b81dd0dd103ae1ee800117ed02ee1ee800501fa02ec07580f500de03dc02391d90e561ad471a8bc481ef0f740028d5a81eb00ac02483cf099a335c41040eb817603f41ee8005009217ac07a8cd701d503d603781f7178501be07d806e817703f407a80bb07ba001402383cf08ba0f7426691d922621ca439380bf0d7a382c99a8f47012a03b4080812517f60d3c0bf8b9701ee13a205dc5eb17ae02ec03c40fd81122b9207dc3991ef2153420e84170612172c413867903ea3d2c2c340f7827e11548f2820b01463d94116845500aa2d4c8f2406f873201ba07ac0890bde03dc07a930f07ba001457b40f5a61e2be205dc3990a9a14a40fe8586811302247d28f6d01da02ec0af8c15186a03d42fa8c30817700fc8b4812b170e13348ec87290e6e08a45e54089811202ec36a80f6817702242d18b9c811302ec0448b9907ba00145cb4089811203de5d883dd000a2eba044c0fb23fa00fc8da872f0dc630d411b808917fa03b407b40fba3fa0f740028bfb01fe46d439786e301ef0d0c79940bb8176012462685eb18ae03d462940bb817601e207ac399138e145490a807b1ef200841d98500817717ac5ed8bd707323de476c921501760fac1848b0e81d7477477040e98cb2143c82380e90e1e0ee43a340e9a17a411a064c13319c1017606480e9000a0172074c5fb019200142f28c2081cb012469f40e18a6219a206fc9bf1f8e270c722911481a701245dd40c981924ae45f540c997b217cc5e840c7871e45c422940b386be0ffc1dd40af805e4032055c40725ce23da04fc3ff1f32380a04eccd90a1634da042c04917fd01e60248bce80df0c24721406d807648549b9815a80cf180c29a4055827a0b1c02a406390320734231403187424e1a010c3990a9a395c7bc401d84621832004d1ef037a46e2000c001000a04c2000c001003a018c2788005010a002426380210bc60f2c2638031210201e40598521035e0af4037403181663a6c32685211fd2131c7e3861523561ea47ef9317043208dc0188bb116aa2ddc5248343042d00860028001010a13c40104063800a178c2fa8c32804714ac2db401d8bc617d40008fa500120f2c2638005009200740118063010a01e40368231130e0f0404e892120e6019a04ec59707820a3c839930b0392019c6d082d303c901e610c8021016601be02491ab00de2da41cc807880df3fa49d98a64804717d400e800900020014011808509d201ba042d1a31d2e261a037c5f5004608c410c84c7004219347d284c715f200c67f4806f156a2b445428441020200c2037c3cb276500760248001000a007427480630a4216fc036c47b00d9018e0028d5c803b000400284c300120f2c263801d00c63e1c024907300db4c2c60b40638002001426180491f4a369c5bf8dd903e62b6c01580b301c220dc5e1401d80923e940118f870a42165c2df8f8b0cda0074985861506de22da011c0491f4a131c6d38b7f1bb237bc32a81f30882040439e802b15b5002600080050bc617d40048fb9186500262fa85e300020014004804918664e1460b4009801213bc0008005046a130c2fa85e3046a131c5d88c330a4216fc011846915f1008e0aa8313235601ba004c5e3000a053c01180051762131c2748008806300c439e4009800a08d4261834f02a9000600080051836178c6174001801200040554009810a01b42658001001200140318bf3068602746108677000a08dc2618bf3013e113c0868f850122184c72e814b0f4e262c4ec82f913f9027e5f980051e22179c0a380c7013d02760028001013a30842ee80ae818f130c4d5895b08fe16ec4d9927f05d226b2057c2931665027e2f38147013e4a0c4d7409f8bce051c4d84063800a132c031867709e208d426186672496490c2418a310c461a640e9834b145d021603684cb0002002400284ef010a2fcc1a1809f06b202bc32a8a0d1d2e283c33b8c20815f37842f28d7a813f01b4000800909de027c11b80050986132c97a8062810b000404280ab80c617945f14085846a01b42658001013a027c031867707ae453c076810b010a30641af909517221d0424e409f813a)) (q (ReplayFast.packedGroup 6 0x4d401681b3021a024472e812525b1017e04d805f0376053c06681b9021106ee8628330837303540dc8d5b152a030c4378ff1179906e61ed85d514c6030c016886f1cd2143463a4109829e033406a8a4f018621bc5e28ff11771017e0ac8109176606e454b80c3182a017c61841b98baa2f5a0dbc13503670554061802d024e39a204dc0370d0205649038847179a06c45e18d5b1a86026c69441b18baa2f620d2c047034906be0208427072e3e6c20b93951e4906b61c8936700163e6a0d5c5dd148d068e02381a31c16474457941a9872e3c9402084271f3614741f584210546155c51041a59ef63daa0caca41032a068e3588a35242e2baa0ccc12f0331067e1d190c68333049c5834195a57a2cc20c8c397227d062e9ab8dfa82ff38fc8b7839f22e244fc1c5409b844e163c1af83db0096327471b8cc50e0e195c3278e0b0e261b3c888875b0826150c2e285fd0136049c22340619ed6030c030407580ea2f4a0b5cff3075208240b583e880eb01d40bf818b241203aa0c5c18b032203aa0c7c18f07d106467568b9f174a05f45d5418b95c203ac0c583e4831f485423e8f6c809b00dc104804d1c35062e75683a90746062c11b808f021a2e0c5d28a4d27122eaa0c5cba50e0a32ac5cd8ba3193a2eaa0c4c3a30412477c026c077009e01342ce418584962caa0bfd0a302b103e607c84ae82fb4abc3b0400180020aaa0bcc0011cc905ce00091a882e300045f9416d8002290a0b4c001183d058e0008d7a82bf00045b6415b80022ae20acc00117a1055e0008d7c82ab00046274151800234c20a6c0011a91052e0008d4a829300046a641438002303209fc001159504f60008a9e827300046754131800229fa095c001177903960008b5680eb04e45d4813900ea03945788c25025604c42f08be4825704ac6078e2b17c9039609c8c2500ea04f42e080c7027204fc0a180e5181d051612a88ce81cb38ac09c8d6701ca17546c2414380ae175441c413f8b82031c96191ed074a45b447e413d95e204e65ce90a300eb03c4075800100da307403a80010bc22f8a09ac00114b501d612e8074818f01ec01b8051073e4c4c0634131a40e2ea4095c5c101a604ac61240d38e0a3fb41f3823702ee09fc069827a8257175461341159182109c01f8f9b02274dcc3f74109807e4ebc7b64075800201d48418be280eb000403a8d4a81f34fc425640e581ca2bc45f2836b21920ec41f280f180023062072cae506d603c407b80e5173d03de0008be281e3432484183b107ca03ae0008ba681cb3bbc1d88ef880eb175460f406d80022bba004c3a500d900062f180010bf601d2000c009092a039400040758b560f7403a40e5a49a16aa064c8131ba502ee71b836d07fe2c8a004c009179901e61508e7c8093089c377400987ba0174000807900120f74002874f00a20e6c70991e0801301245e78009000102b622a83c68127143c527400194a217ec0004085867a09ea00cc019155e29dc0788a6e803303e44048a74802703341da886880032f2400c8093000200bc009915521062e72009c0012696004c00c8093000202ec1178b9d06d6044c05681d7010a08e471b80c9170d02ee8848b9c8027024c00c80bb0026000205dd083218a168200cc00115ca0a4c2af92bf07ba00141b58018810b0f3c83390f9010a251a056c3cf005e1c2c384872b221e3d12049c001261a2f4a044c1ed122d004e0178012810b10dc93886c681033b6418481c1002a44a2000cbc914a201e4000808501122f3401f8093010202b481e8e5307ba00145e28f8501da0f7400292cf175e2e5c1e784db01d502b601f8e5307ba001481e802d259e0f3c7348281175d02160008089015a02140728e53173a00fc34080f7021a3e1405d40f780922e3c5f880f1079e01245c784db01ed02b60008089015a2f3207bc0c301d7049c3659010818300b45dc40ad815a4bec01f8ee301d6033438280f7079e2f649a780c3021203044128e6882134d3c0618109005a177c5e14109879e39a409385df18a5041e0168bc481ef00fc3408ee300f642041cc8ee50f122fec96789c7242a0a542008399127a03dc083894308f611f44a282fd124d03de1cc8449078e3d2c3e08647128a0b9449f40eb807e3b8c0758bb1007e3b8c07b40eb807e3b8c32540c5805a2efa056c03f17a602b4062822f230a17641e792010e4e27345cc40c58bb24554060c02d178d02b601f8ee3173900065e6800100f2024c1ee800517b1024e2f5806f17ad02061ee8005184d00060008bcc80d321549b48420800301e404480010bde2b945e9809300d201cc61a406980560204023844900d2357c90f82bd1dc21afc35a88151c6a30ca034c0691869024e22480c500d22f62040d155176101a6034930b001a4d0a000c00100f1004e8aa8b9c800302240008ae5002617646174013879e00ac87e84c10269004610c904c8003000400883dd00260f3c04984d900560202049c5e31701020641082190101004e11a923d0cce02b48398907022a13c2008c3cf0022004a040c08107bd004e5ba802b1bd6042409a90fc8023030411a83cf032a0f7c040813e8003004c1e7800100222fec049855f026200ac41083df044a4ad2049c02b079e024c41090ff0bbe357a049c12b0bbe13046f940818e561ad43938e0b00561582008c0730022) (ReplayFast.packedGroup 6 0x40128159029e070412a80b309724c5422e8ff300ee03b4028840701ea092c5e683ff1eee27c439a81770e2627b470180ce81eb02cc5ef8f770e6a1c4c7018d1480a300942e0916b1fe602cc22e801d00a103960bb892081a7007452f85c100020954012814f0382056400e80b308ba034c2038c0507fe346c12580e5075227ba072c5e11aad034e2e0916b1fe601467f491ed04ae0e942d885b506ba0fa494f81770cfe2482000c001009f1c145724001804a056400080b3003a053c2e081c11fda3e9406980ed020a482402790550e1a38ec7bb8bd4809f30145ff93611719000601285c1000201443828b2d009e06aa028c0b300a20094000801d029e17040e090c9206e00a406992091526027c52c40d3a192034a028c025029e0394382800700a228fa072c025029e070486492fc800302cc22e8025003a053c2e080e506d60ffc07a806102be05b425c879d0002037c2748407144903d6864813481cb00940a780f5000e039207ac25d2192056a059c0f502b102c62b488a880e3092c68d40518b82013e11881fb22be4aac13c8351069207ec1188039039e3f6a012cbd9004a053c038807f00ea0ffc1af83db0b1e013c028814f00e201fc03a8025003a02c401e855b0e0a45fc7ab80ed17ee2a4c05985ad277102c62ed80b0818f0dac06a845d035d02c600e8d1b004a00742c78071029e01fc03a80b1020a023c10c823317ee19646628bc081630ffc5e09297031d0146012814f00e201fc03a8159003a170401b8ff3262646340768051185a3ddc39a87131c06351403bd21b018d01467f980ed07fe0d7c1ed858f205e2fdc94b80b2806300e4018805080e301c42eb85e517d501c62eb8025257e2bda027c4410972194483e40258bae30242eb8159004a007402780712412298c6168beb1ed61b2438b91bf182901c60e68bea809f175c0e281590f162fec01f8f571eda053c03f807508ba1c1402783a31a5648541f48fdd06ba05dc33782d30caa280450182d9140d013e0e281590bae053c03f807508ba009400e85c1022a298c6a281b3185900960e285d7009e30240ac816b2626053c03f807526f6011403884b917d6092c0128b9680e30074616404f8bae071460485c102b2031c8b58eef003a47b49bd83a50876069c027818d016201da028c39f00a238fc8b79177031601c2059c3db0b1e196405941dd8a1e411c113875883af4e0c452415b82b63e9409e41af8cde06ba0e7c1cf04b507362f08c30838b053c0e1c007179906be7f8915881d305a4074812a82030f64080409580f60252074c22701d106b69678a6281bf00e406f417d872e06b2084c3c126e9030601780c081f70f8400240f987ce001204dc3e5000902262018efc81070f442324079838616e200ecf1f02b1001e0e08ae502b2001c8e285c1003a06a4041896b179201e4615817d1825020e2e082550112020c5e44089874a23345e440838b8247140d4810900f338ac52c802b27a900768e285c1267a007422e81af00f229645438e2b14c1007600e8bd3238a3e8c7d7852f09ca170472a8449038a3f842db865b01f233541bc401da38a13941f08397267a007403cc02b00f238a40f38bd680f3177468e401d950e2964715809a800f056457281c101ea11748e2804107b6170478f81a901f6073429782311f4600749e1808907f20d7432691371f1616341f383ef069e4aac3818083096e076c03c825b01a20cd48f3817b01da40942388a710e6a41f43688361000e2b147618a6c83a7471c72289f4839b47142eb85dd186103ee22e85c1074a47b412b896b1c2614c428e801501f503d68518bd28163351407a80b11ab506be8e281ae839313b41f1418f86be0f6c2c7818e83832e74030c5e500c106f675085b8834b0ea41f140db873e23da030cbc902b2036c57281bd00c2157c78f81a50526482490d8d35151606cc69741a580c2157c1498c0280c3126c78f81c100c207245e681a505260ffc1af850d1ea60a1c38387110d86348c0e68441097240ac89e858d0c9a16ec11a8bca839b30449038a5e839317745e141c19a6606fe2ee8292837b05647cb85dd17ad02d605a9018836711041e941a580961cc4149418f8dfa411a086c02b1cd1036e0ac90a3173902be1498c0680c3018495f8c0680c34afc2ea8c0880bf139c9b7405980ea2b9402f8061031e036c0ac81bb021a053c06681a514a200b40618059018617045ef80af17ce4b8427093cb024a3ba40f4815281b7017c0308159029e033406d81a5036629420d2ca4f176a06945dc41b3818606cc02cc02d008e077c02c41b3971206cc5ef40db829e482475690c5028e036c061806b10bd06e60bf86f110bd036e5258a5514b2036c52f418f812205620bfc0c3149d02461d1818e80c3017c90d815880bf017c048817f0e0a018469b8d1d034a2a52030c17f01221c140dc810d1fde01845e481a50bda298a0dcc70500c206e40d28a5083732e240d9c14f024e294c017810325c101865ef806114ad05fe01e807b0b821c140ac808d02fe06cc0848be8836706cc71585ed182906ce2ea8bea812302441fd82430213176c618409b8bb62b62048c5e10e0a2f2202fc05f17ae17845e4405f80be43240a78237019a17040488ead011e130c1f3847f0b7e391452880c310ea21cc343887081230f6c86482370256)))) (q (q (q (ReplayFast.packedGroup 6 0x21842d385a910de0384439402d809e00b403f40858fca172a03fc5e915e900b6027802d002601d406180cd074601bc1f08aed1eba1ac47ec858d00fe2284043402d805a2b8a03fc3d501861eac1d987ad1eba1acc35886b70df21c4c370871d2222104403f81c706ed01fe06184d107f2441c21e894508be1a6c7994075809e01d45798d6115d901d61cb81c8802701d402c807b0e0a00fc0458e41046604740568013225a48541d184fa80eb000402c803f011603b46178f0d14c901660008af8809f01645f592bf00b2056403f8075240e3f54756804e80eb016403a808514c501d603f805902b2025c0518075157e0ec4061802b1e4644fc6e1407582b201640578075159240fc7568ad480eb00ac7fc86b100ea4af46a2407580563fe4358871301863c8c6eb8c8d1fb2444403e85990822022430793e100e902be0008add1bb6030c0158f231ff24e9c6f940a380b230248e48158812f01fc02c8159012e028c55f8daf00564cb479893a71b85028e1d1913f14c630549968c2c812f016404b806f1811025e0008c34810f046c493407f80b2056403f8fd5181101fe02c8c2700b230ec531405997924afc5e681591faa016403f808514a101fe525899d00fd0216077807f8056407a03bcc05207e2ffa02cc15900b201ce7ea8bcc80b3015c5e68a5102b230ec01580c317a63c8c765822b179601445ea405780022f6a029c0011815014603e810f1e062ac2012c10314a5004e9b9903480031794000400797ba042c5c440019792016402880c3000e00ac02b800107b601dc01280730abe3fe47918e690d66049c009805318964aa4628405380ee0004003805100ae030c01280730abe00ac1ed8e69024a004c7fc86b10e2648d43598f2300a601f422785d517aa13848c08f55095e0f1c6978d39082e1904118915d260901ce061802b052634dc0a88ff91e461ac469a92bd227e0e74697402580ee014406180070056014c1ed80851ff239a435881270e2648d40128155189a0e5c7d785d518a9009601583db1cd20494791807f0b8201f422781590baa021c2709181095e3f4c320802500e63512012c397082e0092043c1a91a8102160298bd700ff47140ac407780a2001c61d8bd280a7001c02880590056030c03f80531e4601dc7fc8ce119b2269c0954077800e01640428053015e3d4c5e6405380fe001c02c8051018600ac02980771ff23c8c3588ce1257a44fc1cb8cda80ef014c03f800700b20144061808500560f6c03b80871c423c8c7348127189a064462840878186314c093810c80ef014c03b807f000e016402880c300560f6c2278f231cd20494043810f1cba039c05182cb012e13848c18bd8812f3564818920c810f113c5ea84e10322460405a84ae80a701dc03f800700b2014406180850056015c00083db02d204ac0a58e21010e3c8c0db81430d6605349a386bd20e647fc0294077800e016402880c300ee2ecc003807f00b2014404285d51bce3d8435d8d431c160e5c8e8913f1aad0216003855f05262f347cb815880ff2f4c02880591876001a03bc1731d9501d69718f0d1859015e02b805982b217745288fd5243602bc003405382e205e4885404f9b5e40fc6e14031872e3e6c089837a800f2b94382800700a2016457280310182013c11b808f01da0f6c06180471ff21ac435b8e0b0dc20f9c04b84b7049202140b3403180b2001c0288053006101c622b845922ba424a02ccae51f4a013a028c0011739013e003805700022b940278705019a0144967805908ba0186508840710d5016602c8dbd080e4b9c4354051800e013c03080511c2a2f32028cae50e0a0142030c58f00022b94027807500c21c140008ba317422e6c1ff8233031e158c04740618e0a19645d18b9b07fe0772029ce1502a1013e572800700ae00040ac8705019a175c9678053009e117438285c1022a2f146188e211829014e02c8d52809f0e8c43440259eca3c92004c12313c22172003c04f00021704003802515ca00245284007800e0094572805114a20ffc0008ed3277e43247f980ed00a613440d88bc3006a3da43868e3b08e2356c32c8d2880a700042128bad07fe00041b687070e2617548ba8cc880a301645e94025800e009409a404d9fe2285a012c06d219200c41ff804d004a135c0b880ff01d100960b484d107fe0f6c2c7802502a9013600080ea80630164078402581e6049c40181f0800f013c012815914a2001c5e64009a40e0022003c45d000217040038ae4804b0004572805901e229742e080071a6500261d4804c800f481c864818900110006059802500a200042d68bc88003014c059805107fe00040198025029e01fc030800708ba00742e0840700e2027c12a8a510b8200c4467824b17c101c60a7800100fe001c059845d080e01441ff8025003a1704038814480a7009402e4051829e000403f81c2804b00940a7800100fe01840ac8b2d037e00040a7807f000e177460340018166053c0128053011a001c0288001165616b4575405380a200040598053179216b45e640538b8200040128159029e070412a805100ae02cc22e801d24f600fc08a82111eae014c5f3844109722e245f081332299014e12581d680a30094028808d003a2bcc059845d029e001c2039359000200742e08255030a202c029867713e501460698a510b82) (ReplayFast.packedGroup 6 0x196c330807500c238b442180779c9e09bc82940618002196c0268119028e16d403085930b0215d406b919680eb0f1c50f810880e7000c0008593002a01340288119028e16dc28f8073115e102c30380610aea210c72785ca80e7164c87683c680df0e7472140158002013400180510232051c06680050b2600541ac8393013603e496f8843078e0424239801f870e004a00ac0010006001496f8001009a000c02891b3019a005432d866100d2003400f80731c9e414c137806f1c5901ce000804d0006014408c8147108501be2c98e4f1cf2414c2e5876f0aa206d429c40698b260f1c3f6810908f2019e95b80fa802b0134000800300a204642c9909d0b6e019c00a88af0c46397c874853280cf00042c991990b6e4894026800300a23f7402181d9023246cc1e3844b0212074403382eb17ee295479c900c80cf0e2401380a5053a0a841ab80598d062482028c0050b2637fc33391910b6e08ec04d80f9008601442c085750b96173408485c717923a1c1354051828e4b7c7949225030e014423b83c704d62f22028c843244a0f1c22581090aa20e240e88539004e189405282a113120c72001c0010b2600140268003074a095c07d913f08fa11cc0a38066800700040028ead000600042c98005009a051c028811900d20d641c98059078e01bc0d287ed213a4f7c2db406f889a164c02985b708ea03e2029c05327ad01a608c81470b2600143a78e3f22de42ec2a891b306b20e4c02c83c70fda3cbc207892080b31f0c74887de80a30004002800300a2486c02c4067878e01863e28e910fc101662c991910476199c3ae85b680a71a0c084829f103101462c991910476001433385b70e9e38fc1cf916f0aa642ec2a885390c06103c210936520a5000e00080050b26013490d9207247a3ab408c91b3028e014403b80030646272c5ca405197ee1184097862b113d01360268056804744dc0118408809f47b412b852b08110136000859300fa0f1c22787e90093000427680f880370e7c05b400b817e0584005401390ce23b421688ea801724c44d7815d12b1002622783c70b320222000cbd90be20002003c223239a49d2001d03f15da449c5c740019792000c003800900023ab40a440098026001c00180010012006c0668049028e013456081a1001501360008f6d01da0134786800b024e323a026c00114c901269a881ba80373fcc04c80ed0292481c4238db1180a04a463b40098012004e003804f00b1001e00180071d5a0562003c073000e00261b5800302b21c140dd8147001203340dc8013172e049c0058a62802700d471b87110d723fe4528400987ce0dac0dd90c50e0a01ec90d8ff3240e45ac076847704320f1c2c68009172e30b40948c148013439471b8cc50e0e194c1af8bf71b3a17a464e923718f9001e0ac8003000e3ab400492071faa02646978c05208211145c640098006001c75680cd001206ec0d0814714ae002e061885e801303341f38ead0e0a024401f8f6d23924cac81e847d028e44b4033841f00d61bfc499892d085624ba003c007009e004c0294007809e2bdc027806d009e002c0668003000e2bac0048397227e051c0cc892a8013013c066800300122bb2005c0c314690026026812d0702138489f83b1257a1ac451a80c31e6200a457a932b09ba18ac4a94007800e006c57680090092018403e844f078e166c1cb83e11b2e3e6c86f800b0082019c1c7936b00d1012689f839715d5006e03e844f009a04b40258381078e166c270913f07623c0c95e8f010d6219ac79b91a51caa0dfc123802900362c140248a36809b0e04096913f07460652003c00715da0024026805100c3068c51f405180fa113c1e38599072e02248f48f9b06ee197c0208066809b043c03e844f078e1664270805115624f2c81d8a3f19f219944e880c3105e13744a8400980de0e7451f913f0345001e1c0812d00a20652001c06117ca01d4027800900c22b9c5f580f7000613447f9921b01da001c8bf8bdd0cb2142439c40079fe603b4026800680eb01840048e1514a501865e9804f00120184039807502d21c141f293bf2436266c6188bfb06d6101c1ff866f178a143432a8a2680eb13440ac87051fe6486c7f880ed0ca21ce2039c04f15c901860308af1019a1c1452e836b080e011c061921710d61acc8b192e680c3018470a800314c61c142688a4b1ebe03f432880930e71018670a8a3480132f24004807302b1014e027806c805b17a460340139faa2baa004c0091aa600240b48009002603340d68061035a033438289c50466298c5fd8f6d01da041c4348f5d07461adc04a86e110e63ccc16f82f110ca218c14680ca802700240278af6801305640048c0302b200240098705019a014c0168a57018603047918c04805b1c1403d83b3005a482406a80750bd22af203ac0c3013a21ba016ca57080e030c060886b1eba1ac45ff87130ca24444439842b0cd21854438401382b200240278a3f01860334203935910d5002600480130e0a00fc066808b1c823e5c1f380ed0466025452e84b7018603144398f5d0d6e1b8434f8166802700240278af080130024382803f019a022c7208f970466025400985e914c1004e061865110e500260278a3500ea013c00980c3019a0024016822d0082030c04b8aed1f360d740434097845a021c2cd82f6810f)) (q (ReplayFast.packedGroup 6 0x660178011000e00ac01880190be2055a00cc0211ef20e6418491f31db20114208854d010200c4000801907b200ec11180390e7e09244a74039827e04c422084b900723faa01dc13d02c604e422084b91bce00e608086ba8067008c615402b8be2001c019802b072e00447c48be88067001c008802f0002006407b81350046052a00cc05d23f60062018c54d02f900be00885f115cd00ae8e38e4521bd0046003802b02b23f548e48bd514a200445e7402b800e01b47cb807e804b084c7a14011808e46fc38a871b0d7a1ae43668ee11dbe00447e8400980fa002438f4007979a2f640ac800715ca0094015802f044645047598ecb0d7610b43899111179d00ae5ec802f1d7a088c8a08fe30d7e141c35a8a2303b624ec5eb402595ca4afc5e44007806229440ac8001009200cc0038025005600fc4a680390076305201cc001129a366c01c403f80564afc01f8bc51fce30c201dc03300760874461809f1a1d00fe01980010072139401f4025800e00040ac91fb073e02aa003c1590092001c90d802b1fe200044248033050e1c1c38687110e2638ec3619141004a139402683d500960e0c20890bf0bd2360c9278c60809b00cc7f882870e221b0c8a08001109217a46ba4025800200cc7f882870e221b0c8a0802510923452003c049000205648fd874f073e03547f88407000e2852024c00102b20134593803500922d9c02990a3129a2dd404f8b7a80a701345938053169617dc5be4053800205646cd8b7d23621c1c389920716ce380c78f8b7a809b00040ac804900a60134272894d21462c9405d87070e26035412e8b311216091459a83d500960e0c4f183ff085e277c8e389e8809b014c0ac804d07520974485929c809b0564000804900560132029c00102b23c7c0ac8001009200ac0298d9b0099014e58e8b41193a2d1a026cb2501761c1c59b87131c062cc2024d1fb0e9e0e7c97c403194a200c4572403f806600046bb8d8507aa012c1ff8f69099e1c1c65e87130a82318a01dd0f70d761c4c91980c8807335dc6c2809f1b1500c65ec80390002056401d83a90e9e080c4a68ef526ba3c4c2c58507050e1c1c38887130d8600c201dc159005600044248033080e001c78787070e1a1c44389871d1c761b0c06d91410062139406f8be107aa012c1c18411217e10c45f2924f24563182018c033228200044248be11c062f9a003c0011092001c27e402ba1460002012c001109200cc38387110e261b0c70191411a35008e015876903ce04da00cc03b006238fa009c07d00e21fc2000c0011739002e2c98e2d062e16da001c59300e605043ae400180ae01340008593000a000c03d83c7002600fc93d80191eda002c08e8015047e44b47cd8073213900662c9807b078e112400a9049225900561f68022802700042c9800300f60f1c026801508920a9c2038013023a08fc8b580cd00f24274716859300f60f1c8d980490b96029c02740138002164c001807b078e00542248407054e0ecc0268ff3019a006401280130c2a19b411f81bc80273fb42c9807b054e0ecc1e3804920a607542e58ea10a9a38b411f818304a60e4c1508423002500962c9807b054e0ecc75085b680333fcc0668fed1fde164c03d83c70892101c10891b3004a01242e5804f1c5a08fc0c18018809f187427c85388093128403240259fe63fb47f78211019a164c03d83c70892427411f835900330e4c0128019102e036406181e71269002e2c9807b00160f1a00ac0030002001400a921b019a164c03d83c70092101c276810900de03ec2bc8117129101262c9800500f60f1c225810900de107c02487ed08f215dc07d40498b2616dc00fc575013500560008593000601ec1e3804d002a101c00f811d047e38b48b5909d09da46cc0848073019a019a00fc015009a00042c9800300f60f1c7f785171c5a16dc11f82ac802b00042c9800300f60f1c005800100060054066859300f646cc00f87ed00d20ec407d401f8b2618447f6839300f60f1c22681871fde04242db84f90a72014c311801f0135009610880cd124a25740bf90ef004900562c9807b078e3fcc005c47701f1000e000804d0006046c3f3800b002a012402780cd236601ac03080f880d7164c01183eb06d20a9a032c4a71291013e0028593009e0e943e282a6802b3e5c002400b809a000c3f3811b0002164c024806b002a033403280751c3e46ac762800b0136210c2bc80848017054c491800b12a901d62c985b70afa026a032c0010006013408d87e700ca0122030c7710b2601841e3406b8002013402491b300061f9c08d80658b2603e40328771078d01962038061893e221a024c003009101463fa83c6802b486c0024003800200147568001002a01940268003019a00142c9814700a20464030835901f247244218fd30fda113402985b680cb00142c9819f067e46f2030c5932366018432d8065001a01ac0398e2d06fe01dc23d82b680e74f5c02d8eea80d700141cb8f9b08f603ea032c5931fa61fb4034844b08f20192030c5930b6e14642958f2f09120dd404d4051809a051c00080050b26199c7cb85b723924f5c02d806b0eea1f4a00ac001000a3ab40018001000a164c026814700a2046400a806f00c20d6404d80f910860f1c3f681090b6e153c87040618002164c026800300a2046400a814700e6) (ReplayFast.packedGroup 5 0xc9eb805b00e600642334013800e46cc004845d000a164c00992070042008c71685b704323bac30b91b7066e02a400b82e0804700840008007000a481c00991b30012117420385930a0e008c84e864d0c723bac0b286170c3a0a8414c8827236e0cdc0688551009e182c2d7817b01da0c540da8e3307e2252425b81810e722f7a011c021000e46cc004845d0b6a02e42da85931c9e2044912846704760062010c013000e164c0c180072366072a008c2a105320042009c0072366001400092070046004c31c86830f1a08c401240138002001c004845d2366008c002920707ca164c82985cb070e0e240098e2d1f6208d4136804303a2008422e8407015211b4443401d94121a545144013800a0f941c385512366101c2da861d009e16bc009801d1cfe04842aa885b0f810076400801c804700149038593213a16dc8819225004a01dc02c4021824201f41e380dd004d00260048bd2803b4aac381878d0336452c305900b0142106c05e401980fa04842aa87d90d321f52004c001000e428c002400797b200040ac8f1f000e0064004800102b21e2c7298f6d1f2e025421d801d225a432c10f825d07ce00048e381770bd224845f480250d0500767b68e530f163e5c04a843b00f6391410f802507ce119c072401980320564003800100420024011921b1e3e0f9c25b8bcd07fe19440148035003a44f4113844117ed00a632883ff176e00a40768e81149d00a6045802913ca2f02011c009003211742038021005a0ffc06340218be2001c0008111011e08cc10c918d0052006422e800909fa19442678bb51a2600762879287077244f200dc0371fe6006c0ba90ba803302cc000401181a205ea004c159000e000401e917f1dc619bc0088f9703a600245e5865926e22f5a004c66f17ea354431580088023001c000917f007a3b8c337840700222f2c32c890907fe2f32008c007000200f47718bd28013194c48e4007800200745ec8009000e3e5c008805c801300bc008800917ce00cc008800900ba2a4c003802f002200640048be70446000401d81d30072355a004c019005e0084004876900461aec38991bf1a8500265eb8007002200bc00c802100ba0f640008009005600ec546804b082a0e0c1038714805700ac5468415009612e422083d91c06020c38c858d0e8a126433a8fc08057088c06f80388013001c008802f0032008402e8001006200ec0048a8115864b147f5400980020024015803b80be10ea018c021000e0044017801900ba088c0e98031152200e602091ed074a018c45f88ff11fa069c05840318002017c004802b951a159c533402180222f22004c4e70011))) (q (q (ReplayFast.packedGroup 4 0x3c7c0849315214603e404d808d213a16dc11b8fdd09f215d429c92250eba145c3018187061e006c0f18f57020a3ca400780e3023e05bc09d92f6803300142c984e5253e15cc08440178c2e060a009c3070eda414a004c7b120a5000e003800500023c7c00380030012026c2c985790afa1b92004c0070136004c00080070006002400e80f902ee000400380090006004c00e80ed0b26117425b801f003238b42db800b04323bac0908827066e01f42bd83c7087e005c27e90db15cd007e2c9801f202e16da00fc5930aea1604084827f078e08d40ce401d800a164c037845d080e007430b8e4f1022181c233841f00fa216c0c983ff107e1a6441e401d800a486c2c98011003a16da008ceeb02ca004200ec593003315d40848827078e3bac7454013800e164c82980131c5a072c13781828027000c003801f2775000e0038593001211748d98013000616dc00c8eeb05320a7c71688270ab2180473381970476083c00583370c2e193410c80f9096e125c010843f003a2ee45ef9291180d00860008055002e46b200cc007001246cc009859308ba000c2db864d1c5a4e740cb82350622414c0ea825304763aa40058219000203e425b8497003210fc00e80a9180d00761ff913d006a0d8a00cc45d080e0f1c02a819307fe207c00e40038b26) (ReplayFast.packedGroup 3 0x164c7e9810909ce0e5c1d18073001e002c0cb939d0ab20a7c775400f8b26001427384e51fa60e5c1d180731c5a004c00a800e80272c241888018801f006c00284e5072e164c1d180731c5a004c1d284e706fe0044007905303aa4e743048ea701c5006e00284e5072e164c1d180731c5a0e942738ffb004a08d47758019832e4e72004c00701f2002474487968013001c2c980050006000427285b7130e47249eb805b08cd000e00385930002000c03d83c701f200242db801900350026002931521463c7c03d85930f823a6c73f830f00a238b47ab8105262608dc007801701c6004408f8008803700142c9807b078e)) (q (ReplayFast.packedGroup 2 0xc000800b237a46ca005c0050b264a7c8dd8987001a003a004c00701f2001c04d8007000a000c0008009001e00348dd84e509ce164c1cb807306fe187c009800b0021004e2598018802300040038593000a002427384e50006003c00691bb072e0e9400d801700e60dfc00893732739003e04d800509ca) (ReplayFast.packedGroup 0 0x15c0038009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26437 : (runProg 6 (evenMask 217) (s26437,get4 s26437 0) p26437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h56 h71 h72 h74 h85 h102 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u7 := (R (R (R (R (R Z7040 u10 10) u21 21) u71 71) u74 74) u85 85)
  have u64 := (R (R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85) u128 128)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s26437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4344,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1030,(R Z5615 u36 36),Z1030,Z1030⟩,⟨Z2148,(R (R Z7249 u10 10) u74 74),Z2148,Z2148⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4757 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1318,Z6800,Z1318,Z1318⟩,⟨Z2374,Z7372,Z2374,Z2374⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z691,(R (R (R Z4866 u8 8) u36 36) u72 72),Z691,Z691⟩,⟨Z1527,Z6922,Z1527,Z1527⟩,⟨(R u121 Z2529 121),Z7528,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3587⟩,⟨⟨(R Z827 u72 72),Z5131,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1765,Z7034,Z1765,Z1765⟩,⟨Z2689,Z7673,Z2689,Z2689⟩,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4526,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1109,Z5789,Z1109,Z1109⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7270 u10 10) u74 74),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4783 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1388 91),Z6823,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2411,(R (R Z7412 u21 21) u85 85),Z2411,Z2411⟩,(R u64 Z3280 64)⟩,⟨⟨(R Z722 u74 74),(R (R Z4903 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1552,Z6951,Z1552,Z1552⟩,⟨Z2579,(R (R Z7576 u21 21) u85 85),Z2579,Z2579⟩,Z3665⟩,⟨⟨Z918,Z5176,Z918,Z918⟩,⟨Z1854,(R (R Z7191 u10 10) u74 74),Z1854,Z1854⟩,⟨(R u56 Z2754 56),Z7703,(R u56 Z2754 56),(R u56 Z2754 56)⟩,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u85 85),Z6722,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z2278 37),Z7310,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u44 Z574 44),(R (R Z4804 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1429 91),Z6846,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2440 44),Z7448,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3376⟩,⟨⟨Z757,Z5005,Z757,Z757⟩,⟨(R u64 Z1621 64),Z6973,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2600,(R (R Z7600 u21 21) u85 85),Z2600,Z2600⟩,Z3752⟩,⟨⟨Z936,Z5387,Z936,Z936⟩,⟨(R u101 Z1901 101),(R (R Z7210 u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,Z7759,Z2806,Z2806⟩,Z4144⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4736 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u56 Z1205 56),(R (R Z6760 u10 10) u74 74),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2341,Z7339,Z2341,Z2341⟩,Z3201⟩,⟨⟨Z657,(R (R Z4842 u8 8) u72 72),Z657,Z657⟩,⟨Z1505,(R (R Z6902 u10 10) u74 74),Z1505,Z1505⟩,⟨Z2463,(R (R Z7496 u21 21) u85 85),Z2463,Z2463⟩,Z3472⟩,⟨⟨Z796,Z5079,Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6999,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2648 56),Z7633,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3840⟩,⟨⟨Z1002,Z5478,Z1002,Z1002⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z7229 u10 10) u74 74),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2866 56),Z7806,(R u56 Z2866 56),(R u56 Z2866 56)⟩,(R Z4214 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4368,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1034,Z5722,Z1034,Z1034⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7254 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z294 u72 72),(R (R Z4761 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1344,(R (R Z6807 u21 21) u85 85),Z1344,Z1344⟩,⟨(R Z2380 u102 102),Z7386,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z701,(R (R Z4874 u8 8) u72 72),Z701,Z701⟩,⟨Z1537,Z6928,Z1537,Z1537⟩,⟨Z2553,Z7552,Z2553,Z2553⟩,Z3633⟩,⟨⟨(R u65 Z866 65),Z5146,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1801,(R (R Z7176 u10 10) u74 74),Z1801,Z1801⟩,⟨(R Z2698 u120 120),Z7678,(R Z2698 u120 120),(R Z2698 u120 120)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z35,Z4544,Z35,Z35⟩,⟨Z1114,Z5815,Z1114,Z1114⟩,⟨(R u44 Z2224 44),(R (R Z7281 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z2998⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),Z6827,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2424,(R (R Z7419 u21 21) u85 85),Z2424,Z2424⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z728,Z4914,Z728,Z728⟩,⟨(R u91 Z1584 91),Z6957,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2583,(R (R Z7584 u21 21) u85 85),Z2583,Z2583⟩,Z3690⟩,⟨⟨Z924,Z5191,Z924,Z924⟩,⟨Z1863,(R (R Z7196 u10 10) u74 74),Z1863,Z1863⟩,⟨(R u56 Z2768 56),Z7733,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4670,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z6729,Z1148,Z1148⟩,⟨(R u101 Z2304 101),(R (R Z7321 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z608,(R (R Z4812 u8 8) u72 72),Z608,Z608⟩,⟨Z1477,Z6853,Z1477,Z1477⟩,⟨Z2444,Z7458,Z2444,Z2444⟩,Z3385⟩,⟨⟨(R Z774 u71 71),Z5022,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1640,Z6978,Z1640,Z1640⟩,⟨Z2621,(R (R Z7607 u21 21) u85 85),Z2621,Z2621⟩,Z3757⟩,⟨⟨(R u91 Z967 91),Z5403,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1959 37),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2850,Z7766,Z2850,Z2850⟩,Z4154⟩⟩,⟨⟨⟨Z181,(R (R (R Z4741 u8 8) u36 36) u72 72),Z181,Z181⟩,⟨(R u56 Z1216 56),Z6767,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2350 u38 38),Z7347,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3205 u128 128)⟩,⟨⟨Z669,(R (R (R Z4849 u8 8) u36 36) u72 72),Z669,Z669⟩,⟨Z1509,(R (R Z6906 u10 10) u74 74),Z1509,Z1509⟩,⟨(R (R Z2482 u108 108) u128 128),Z7502,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3539⟩,⟨⟨Z806,Z5090,Z806,Z806⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7007,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2656,Z7647,Z2656,Z2656⟩,Z3868⟩,⟨⟨Z1011,Z5496,Z1011,Z1011⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R Z7234 u10 10) u74 74),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u64 (R u56 Z2870 56) 64),Z7833,(R u64 (R u56 Z2870 56) 64),(R u64 (R u56 Z2870 56) 64)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4448,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,Z5750,Z1038,Z1038⟩,⟨Z2170,(R (R Z7260 u10 10) u74 74),Z2170,Z2170⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z298 u102 102),(R (R Z4767 u8 8) u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6812 u21 21) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2389,(R (R Z7398 u21 21) u85 85),Z2389,Z2389⟩,(R u64 Z3271 64)⟩,⟨⟨Z711,(R (R Z4886 u8 8) u72 72),Z711,Z711⟩,⟨Z1541,Z6936,Z1541,Z1541⟩,⟨Z2563,(R (R Z7567 u21 21) u85 85),Z2563,Z2563⟩,Z3641⟩,⟨⟨Z894,(R Z5154 u36 36),Z894,Z894⟩,⟨(R Z1814 u103 103),(R (R Z7180 u10 10) u74 74),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u37 Z2706 37),Z7683,(R u37 Z2706 37),(R u37 Z2706 37)⟩,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4562 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,Z5852,Z1134,Z1134⟩,⟨(R u44 Z2230 44),(R (R Z7287 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u91 Z548 91),(R (R Z4796 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),Z6834,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2432 u103 103),Z7429,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3351⟩,⟨⟨(R u7 Z738 7),Z4930,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u91 Z1591 91),(R (R Z6962 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2587,(R (R Z7589 u21 21) u85 85),Z2587,Z2587⟩,Z3729⟩,⟨⟨Z928,Z5297,Z928,Z928⟩,⟨(R Z1868 u108 108),(R (R Z7200 u10 10) u74 74),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2786,Z7739,Z2786,Z2786⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4704,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1183,(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),Z1183,Z1183⟩,⟨(R u101 Z2313 101),(R (R Z7327 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u64 Z3172 64)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4824 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1495 u85 85) u89 89),Z6872,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u44 Z2448 44),Z7480,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3441⟩,⟨⟨Z778,Z5036,Z778,Z778⟩,⟨Z1649,Z6986,Z1649,Z1649⟩,⟨Z2632,(R (R Z7619 u21 21) u85 85),Z2632,Z2632⟩,Z3784⟩,⟨⟨(R u91 Z977 91),Z5432,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1969 37),(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7783,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z4162⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4748 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1232,Z6774,Z1232,Z1232⟩,⟨(R Z2355 u38 38),Z7357,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3209⟩,⟨⟨Z674,(R (R Z4856 u8 8) u72 72),Z674,Z674⟩,⟨Z1513,(R (R Z6911 u10 10) u74 74),Z1513,Z1513⟩,⟨(R (R Z2486 u108 108) u128 128),Z7509,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3563⟩,⟨⟨Z813,Z5100,Z813,Z813⟩,⟨(R (R Z1735 u36 36) u38 38),Z7014,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2665 56),Z7652,(R u56 Z2665 56),(R u56 Z2665 56)⟩,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z1019,Z5552,Z1019,Z1019⟩,⟨(R u121 Z2102 121),(R (R Z7239 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u64 (R u56 Z2874 56) 64),Z7843,(R u64 (R u56 Z2874 56) 64),(R u64 (R u56 Z2874 56) 64)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5771 u36 36),Z1095,Z1095⟩,⟨Z2209,(R (R Z7266 u10 10) u74 74),Z2209,Z2209⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R Z4776 u8 8) u72 72),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1379 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2403,Z7405,Z2403,Z2403⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R Z718 u74 74),(R (R Z4891 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1547,Z6942,Z1547,Z1547⟩,⟨Z2573,(R (R Z7572 u21 21) u85 85),Z2573,Z2573⟩,Z3647⟩,⟨⟨Z910,Z5162,Z910,Z910⟩,⟨Z1847,(R (R Z7186 u10 10) u74 74),Z1847,Z1847⟩,⟨(R u101 Z2738 101),Z7695,(R u101 Z2738 101),(R u101 Z2738 101)⟩,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4588 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,(R (R Z6718 u21 21) u85 85),Z1138,Z1138⟩,⟨(R u44 Z2239 44),Z7299,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4800 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),Z6840,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2436 44),Z7438,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3359⟩,⟨⟨Z747,Z4959,Z747,Z747⟩,⟨(R u91 Z1598 91),(R (R Z6967 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2591,(R (R Z7594 u21 21) u85 85),Z2591,Z2591⟩,Z3745⟩,⟨⟨Z932,(R Z5379 u36 36),Z932,Z932⟩,⟨(R u37 Z1885 37),(R (R Z7205 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7746,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z4130⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4726,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1199 u71 71),(R (R Z6755 u10 10) u74 74),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z2322 101),Z7333,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3178⟩,⟨⟨Z621,(R (R Z4831 u8 8) u72 72),Z621,Z621⟩,⟨Z1501,Z6878,Z1501,Z1501⟩,⟨(R u64 (R u44 Z2452 44) 64),(R (R Z7491 u21 21) u85 85),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3463⟩,⟨⟨Z784,Z5066,Z784,Z784⟩,⟨(R Z1656 u128 128),Z6995,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2644 u123 123),(R (R Z7624 u21 21) u85 85),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3813⟩,⟨⟨Z985,Z5463,Z985,Z985⟩,⟨(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u56 Z2862 56),Z7792,(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z4182⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4752 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6793 u21 21) u85 85),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2361,Z7364,Z2361,Z2361⟩,Z3251⟩,⟨⟨Z681,(R (R (R Z4861 u8 8) u36 36) u72 72),Z681,Z681⟩,⟨Z1517,(R (R Z6915 u10 10) u74 74),Z1517,Z1517⟩,⟨(R u121 Z2516 121),Z7518,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3574⟩,⟨⟨Z822,Z5120,Z822,Z822⟩,⟨(R Z1760 u102 102),Z7027,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2681,Z7658,Z2681,Z2681⟩,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z1026,Z5596,Z1026,Z1026⟩,⟨Z2117,(R (R Z7244 u10 10) u74 74),Z2117,Z2117⟩,(R u56 Z2878 56),Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4348,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1031,(R Z5670 u36 36),Z1031,Z1031⟩,⟨Z2160,(R (R Z7251 u10 10) u74 74),Z2160,Z2160⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1329 u25 25),Z6803,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2376 u102 102),Z7373,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z696 u10 10),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1530,Z6924,Z1530,Z1530⟩,⟨(R u121 Z2532 121),Z7529,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3613⟩,⟨⟨(R Z828 u72 72),Z5136,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1787 u36 36),(R (R Z7173 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2693,Z7674,Z2693,Z2693⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,Z5793,Z1111,Z1111⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7278 u10 10) u74 74),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4784 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),Z6824,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2414,(R (R Z7413 u21 21) u85 85),Z2414,Z2414⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R Z723 u74 74),Z4904,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1565 27),Z6953,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2580,(R (R Z7578 u21 21) u85 85),Z2580,Z2580⟩,Z3666⟩,⟨⟨Z920,Z5177,Z920,Z920⟩,⟨Z1856,(R (R Z7192 u10 10) u74 74),Z1856,Z1856⟩,⟨(R u56 Z2755 56),Z7719,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z4050⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4618,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1143 u85 85),Z6723,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z2285 37),Z7312,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4806 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1430 91),Z6850,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z7449,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,Z3380⟩,⟨⟨Z760,(R Z5014 u36 36),Z760,Z760⟩,⟨(R u64 Z1622 64),Z6974,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2606,(R (R Z7601 u21 21) u85 85),Z2606,Z2606⟩,Z3753⟩,⟨⟨(R u27 Z941 27),Z5390,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1902 101),(R (R Z7211 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2811 56),Z7760,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z4146⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4738 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u56 Z1208 56),(R (R Z6761 u10 10) u74 74),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2342,Z7340,Z2342,Z2342⟩,Z3202⟩,⟨⟨Z665,(R (R Z4846 u8 8) u72 72),Z665,Z665⟩,⟨Z1506,(R (R Z6903 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2465,(R (R Z7497 u21 21) u85 85),Z2465,Z2465⟩,Z3475⟩,⟨⟨(R Z799 u8 8),Z5082,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7001,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2651,Z7643,Z2651,Z2651⟩,Z3854⟩,⟨⟨Z1003,Z5488,Z1003,Z1003⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7230 u10 10) u74 74),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u64 (R u56 Z2867 56) 64),Z7808,(R u64 (R u56 Z2867 56) 64),(R u64 (R u56 Z2867 56) 64)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4386,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,Z5735,Z1035,Z1035⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z7255 u10 10) u74 74),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4762 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1348,(R (R Z6808 u21 21) u85 85),Z1348,Z1348⟩,⟨(R Z2381 u102 102),Z7388,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u64 Z3268 64)⟩,⟨⟨Z705,(R (R Z4876 u8 8) u72 72),Z705,Z705⟩,⟨Z1538,Z6932,Z1538,Z1538⟩,⟨Z2554,Z7554,Z2554,Z2554⟩,Z3635⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5147,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1811,(R (R Z7177 u10 10) u74 74),Z1811,Z1811⟩,⟨(R Z2699 u120 120),Z7679,(R Z2699 u120 120),(R Z2699 u120 120)⟩,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,Z5820,Z1115,Z1115⟩,⟨(R u44 Z2226 44),(R (R Z7283 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u64 (R u44 Z3069 44) 64)⟩,⟨⟨(R u27 Z531 27),(R (R Z4792 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1399 27),Z6829,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,(R (R Z7420 u21 21) u85 85),Z2427,Z2427⟩,Z3317⟩,⟨⟨(R u7 Z729 7),(R Z4927 u36 36),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u91 Z1585 91),(R (R Z6959 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,(R (R Z7585 u21 21) u85 85),Z2584,Z2584⟩,Z3691⟩,⟨⟨Z925,Z5221,Z925,Z925⟩,⟨(R Z1865 u108 108),(R (R Z7197 u10 10) u74 74),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2771,Z7735,Z2771,Z2771⟩,(R Z4082 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4672,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1158 7),(R (R Z6748 u10 10) u74 74),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z2307 101),(R (R Z7322 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3155⟩,⟨⟨(R Z612 u74 74),(R (R Z4815 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1483,Z6857,Z1483,Z1483⟩,⟨(R u64 Z2445 64),Z7462,(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3386⟩,⟨⟨(R Z775 u71 71),Z5026,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1643,Z6979,Z1643,Z1643⟩,⟨Z2623,(R (R Z7608 u21 21) u85 85),Z2623,Z2623⟩,Z3763⟩,⟨⟨(R u91 Z970 91),Z5405,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1960 37),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7770,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z4156⟩⟩,⟨⟨⟨Z182,(R (R Z4742 u8 8) u72 72),Z182,Z182⟩,⟨(R u56 Z1219 56),Z6768,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2351 u38 38),Z7349,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3206 u128 128)⟩,⟨⟨Z670,(R (R Z4850 u8 8) u72 72),Z670,Z670⟩,⟨Z1510,(R (R Z6907 u10 10) u74 74),Z1510,Z1510⟩,⟨(R Z2483 u108 108),Z7504,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3540⟩,⟨⟨Z807,Z5091,Z807,Z807⟩,⟨Z1712,Z7010,Z1712,Z1712⟩,⟨(R u56 Z2658 56),Z7648,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3875⟩,⟨⟨Z1012,Z5507,Z1012,Z1012⟩,⟨(R u121 Z2093 121),(R (R Z7235 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2871 56),Z7834,(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4464,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1039,Z5751,Z1039,Z1039⟩,⟨(R u44 Z2172 44),(R (R Z7261 u10 10) u74 74),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R Z4768 u8 8) u72 72),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6813 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2392,Z7399,Z2392,Z2392⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z712,(R (R Z4887 u8 8) u72 72),Z712,Z712⟩,⟨Z1542,Z6938,Z1542,Z1542⟩,⟨Z2568,(R (R Z7568 u21 21) u85 85),Z2568,Z2568⟩,Z3642⟩,⟨⟨Z896,(R Z5155 u36 36),Z896,Z896⟩,⟨Z1815,(R (R Z7182 u10 10) u74 74),Z1815,Z1815⟩,⟨(R u101 Z2729 101),Z7688,(R u101 Z2729 101),(R u101 Z2729 101)⟩,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4564 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1135,Z5854,Z1135,Z1135⟩,⟨(R u44 Z2233 44),(R (R Z7288 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R u91 Z550 91),(R (R Z4797 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),Z6835,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2433 u103 103),Z7430,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3352⟩,⟨⟨(R u7 Z739 7),Z4934,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1592 91),(R (R Z6963 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2588,(R (R Z7591 u21 21) u85 85),Z2588,Z2588⟩,Z3739⟩,⟨⟨Z929,Z5312,Z929,Z929⟩,⟨(R Z1869 u108 108),(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2788,Z7742,Z2788,Z2788⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4708,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z6752 u10 10) u74 74),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z2316 101),(R (R Z7328 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u64 Z3173 64)⟩,⟨⟨(R Z616 u108 108),(R (R Z4826 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1498 u85 85) u89 89),Z6874,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u64 Z2449 64),Z7483,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3443⟩,⟨⟨Z780,Z5039,Z780,Z780⟩,⟨Z1653,Z6988,Z1653,Z1653⟩,⟨Z2639,(R (R Z7620 u21 21) u85 85),Z2639,Z2639⟩,Z3786⟩,⟨⟨(R u91 Z979 91),Z5441,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1970 37),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2858 u103 103),Z7784,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z4164⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4749 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1238,Z6775,Z1238,Z1238⟩,⟨Z2356,Z7358,Z2356,Z2356⟩,(R Z3210 u128 128)⟩,⟨⟨Z675,(R (R Z4857 u8 8) u72 72),Z675,Z675⟩,⟨Z1514,(R (R Z6912 u10 10) u74 74),Z1514,Z1514⟩,⟨(R (R Z2487 u108 108) u128 128),Z7510,(R (R Z2487 u108 108) u128 128),(R (R Z2487 u108 108) u128 128)⟩,Z3564⟩,⟨⟨Z815,Z5115,Z815,Z815⟩,⟨(R Z1737 u38 38),Z7023,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2675,Z7655,Z2675,Z2675⟩,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z1021,Z5558,Z1021,Z1021⟩,⟨(R u121 Z2106 121),(R (R Z7240 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2875 56),Z7846,(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,(R Z5772 u36 36),Z1106,Z1106⟩,⟨Z2211,(R (R Z7267 u10 10) u74 74),Z2211,Z2211⟩,(R u121 Z2976 121)⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R (R Z4777 u8 8) u72 72),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u91 Z1380 91),Z6819,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2404,Z7406,Z2404,Z2404⟩,(R u64 Z3277 64)⟩,⟨⟨(R Z719 u74 74),(R (R Z4895 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1548,(R (R Z6946 u21 21) u85 85),Z1548,Z1548⟩,⟨Z2574,(R (R Z7573 u21 21) u85 85),Z2574,Z2574⟩,Z3651⟩,⟨⟨Z913,Z5165,Z913,Z913⟩,⟨Z1848,(R (R Z7188 u10 10) u74 74),Z1848,Z1848⟩,⟨(R u101 Z2740 101),Z7699,(R u101 Z2740 101),(R u101 Z2740 101)⟩,(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,Z6719,Z1139,Z1139⟩,⟨(R u44 Z2242 44),Z7301,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4801 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),Z6842,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2437,Z7439,Z2437,Z2437⟩,Z3372⟩,⟨⟨Z751,Z4963,Z751,Z751⟩,⟨Z1603,(R (R Z6968 u21 21) u85 85),Z1603,Z1603⟩,⟨Z2592,(R (R Z7595 u21 21) u85 85),Z2592,Z2592⟩,Z3746⟩,⟨⟨Z933,(R Z5381 u36 36),Z933,Z933⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7206 u10 10) u74 74),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7755,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z4132⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4730,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z6756 u10 10) u74 74),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2325,Z7334,Z2325,Z2325⟩,Z3192⟩,⟨⟨(R Z640 u5 5),(R (R Z4836 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1502,Z6879,Z1502,Z1502⟩,⟨(R u44 Z2453 44),(R (R Z7492 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3465⟩,⟨⟨Z787,Z5072,Z787,Z787⟩,⟨(R Z1657 u128 128),Z6996,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2645 u123 123),(R (R Z7627 u21 21) u85 85),(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3816⟩,⟨⟨Z989,(R Z5466 u36 36),Z989,Z989⟩,⟨(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u56 Z2863 56),Z7794,(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z4186⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4753 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6794,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2367,Z7365,Z2367,Z2367⟩,Z3252⟩,⟨⟨Z685,(R (R (R Z4862 u8 8) u36 36) u72 72),Z685,Z685⟩,⟨Z1518,Z6917,Z1518,Z1518⟩,⟨(R u121 Z2519 121),Z7523,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3575⟩,⟨⟨(R Z824 u72 72),Z5125,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1761 u102 102),Z7028,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2683,Z7661,Z2683,Z2683⟩,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z1027,Z5606,Z1027,Z1027⟩,⟨(R u44 Z2119 44),(R (R Z7245 u10 10) u74 74),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u64 (R u56 Z2879 56) 64),Z4324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4362,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1032,(R Z5710 u36 36),Z1032,Z1032⟩,⟨(R Z2164 u108 108),(R (R Z7252 u10 10) u74 74),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4759 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6804,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2377 u102 102),Z7375,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z699,(R (R Z4869 u8 8) u72 72),Z699,Z699⟩,⟨Z1534,Z6926,Z1534,Z1534⟩,⟨Z2537,Z7540,Z2537,Z2537⟩,Z3620⟩,⟨⟨(R Z829 u72 72),(R Z5138 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1788 u36 36),(R (R Z7174 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2695 u120 120),Z7675,(R Z2695 u120 120),(R Z2695 u120 120)⟩,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4536,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1112,Z5799,Z1112,Z1112⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7279 u10 10) u74 74),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4785 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6825,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2418,(R (R Z7415 u21 21) u85 85),Z2418,Z2418⟩,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨Z724,Z4910,Z724,Z724⟩,⟨(R u27 Z1570 27),Z6955,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2581,(R (R Z7579 u21 21) u85 85),Z2581,Z2581⟩,Z3670⟩,⟨⟨Z921,Z5180,Z921,Z921⟩,⟨Z1857,(R (R Z7193 u10 10) u74 74),Z1857,Z1857⟩,⟨(R u56 Z2764 56),Z7721,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z4052⟩⟩,⟨⟨⟨Z88,Z4648,Z88,Z88⟩,⟨(R Z1144 u85 85),Z6725,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z2291 37),Z7315,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u44 Z585 44),(R (R Z4810 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1446,Z6851,Z1446,Z1446⟩,⟨(R u44 Z2442 44),Z7450,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3382⟩,⟨⟨(R Z771 u71 71),(R Z5019 u36 36),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u64 Z1626 64),Z6976,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2616 u59 59),(R (R Z7602 u21 21) u85 85),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3754⟩,⟨⟨(R u27 Z945 27),Z5394,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1903 101),(R (R Z7212 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2813 56),Z7761,(R u56 Z2813 56),(R u56 Z2813 56)⟩,(R Z4150 u36 36)⟩⟩,⟨⟨⟨Z175,(R (R Z4739 u8 8) u72 72),Z175,Z175⟩,⟨(R u56 Z1210 56),(R (R Z6762 u10 10) u74 74),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2345,Z7341,Z2345,Z2345⟩,Z3203⟩,⟨⟨Z666,(R (R Z4847 u8 8) u72 72),Z666,Z666⟩,⟨Z1507,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z1507,Z1507⟩,⟨Z2470,(R (R Z7498 u21 21) u85 85),Z2470,Z2470⟩,Z3508⟩,⟨⟨(R Z801 u8 8),Z5085,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7005,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2652 56),Z7644,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3861⟩,⟨⟨Z1005,Z5491,Z1005,Z1005⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R Z7232 u10 10) u74 74),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u64 (R u56 Z2868 56) 64),Z7810,(R u64 (R u56 Z2868 56) 64),(R u64 (R u56 Z2868 56) 64)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4428,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1036,Z5736,Z1036,Z1036⟩,⟨(R Z2168 u74 74),(R (R Z7257 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z2946⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4765 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6809 u21 21) u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2382,Z7389,Z2382,Z2382⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z706,(R (R Z4880 u8 8) u72 72),Z706,Z706⟩,⟨Z1539,(R (R Z6933 u21 21) u85 85),Z1539,Z1539⟩,⟨Z2557,Z7555,Z2557,Z2557⟩,Z3637⟩,⟨⟨Z883,(R Z5148 u36 36),Z883,Z883⟩,⟨(R Z1812 u103 103),(R (R Z7178 u10 10) u74 74),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2700,Z7680,Z2700,Z2700⟩,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1132,Z5850,Z1132,Z1132⟩,⟨(R u44 Z2227 44),(R (R Z7284 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3093⟩,⟨⟨(R u91 Z541 91),(R (R Z4793 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1402 27),Z6830,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2429 u103 103),Z7424,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3319⟩,⟨⟨(R u7 Z732 7),Z4928,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u91 Z1586 91),(R (R Z6960 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,(R (R Z7586 u21 21) u85 85),Z2585,Z2585⟩,Z3692⟩,⟨⟨Z926,Z5257,Z926,Z926⟩,⟨(R Z1866 u108 108),(R (R Z7198 u10 10) u74 74),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2778 u38 38),Z7737,(R Z2778 u38 38),(R Z2778 u38 38)⟩,(R Z4083 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1170 u21 21),(R (R Z6749 u10 10) u74 74),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2310 101),(R (R Z7323 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3158⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1489,Z6869,Z1489,Z1489⟩,⟨(R u44 Z2446 44),Z7474,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3390⟩,⟨⟨(R Z776 u71 71),Z5029,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1644,Z6980,Z1644,Z1644⟩,⟨Z2626,(R (R Z7610 u21 21) u85 85),Z2626,Z2626⟩,Z3776⟩,⟨⟨(R u91 Z971 91),Z5409,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1961 37),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7771,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z4158⟩⟩,⟨⟨⟨Z187,(R (R Z4744 u8 8) u72 72),Z187,Z187⟩,⟨Z1228,Z6770,Z1228,Z1228⟩,⟨(R Z2353 u38 38),Z7353,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3207 u128 128)⟩,⟨⟨Z671,(R (R Z4851 u8 8) u72 72),Z671,Z671⟩,⟨Z1511,(R (R Z6908 u10 10) u74 74),Z1511,Z1511⟩,⟨(R (R Z2484 u108 108) u128 128),Z7506,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3542⟩,⟨⟨Z809,(R Z5092 u36 36),Z809,Z809⟩,⟨(R (R Z1733 u36 36) u38 38),Z7011,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2660 56),Z7649,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3881⟩,⟨⟨Z1016,Z5533,Z1016,Z1016⟩,⟨(R u121 Z2096 121),(R (R Z7236 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2872 56),Z7835,(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4468,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1040,(R Z5755 u36 36),Z1040,Z1040⟩,⟨(R u44 Z2175 44),(R (R Z7262 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z6814 u21 21) u85 85),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2395,Z7400,Z2395,Z2395⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z713,(R (R Z4888 u8 8) u72 72),Z713,Z713⟩,⟨Z1545,Z6940,Z1545,Z1545⟩,⟨Z2570,(R (R Z7569 u21 21) u85 85),Z2570,Z2570⟩,Z3644⟩,⟨⟨Z898,Z5158,Z898,Z898⟩,⟨(R Z1817 u103 103),(R (R Z7183 u10 10) u74 74),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2732 101),Z7691,(R u101 Z2732 101),(R u101 Z2732 101)⟩,(R (R Z4030 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4578 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1136,(R (R Z6714 u10 10) u74 74),Z1136,Z1136⟩,⟨(R u44 Z2235 44),(R (R Z7290 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u91 Z554 91),(R (R Z4798 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),Z6837,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2434 u103 103),Z7432,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3353⟩,⟨⟨(R u7 Z742 7),Z4941,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u91 Z1596 91),(R (R Z6965 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2589,(R (R Z7592 u21 21) u85 85),Z2589,Z2589⟩,Z3742⟩,⟨⟨Z930,(R Z5375 u36 36),Z930,Z930⟩,⟨(R Z1870 u108 108),(R (R Z7203 u10 10) u74 74),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2797,Z7743,Z2797,Z2797⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R Z6753 u10 10) u74 74),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u101 Z2317 101),(R (R Z7329 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u64 Z3174 64)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4827 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1499 u85 85) u89 89),Z6875,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2450,(R (R Z7489 u21 21) u85 85),Z2450,Z2450⟩,Z3446⟩,⟨⟨Z781,Z5062,Z781,Z781⟩,⟨(R Z1654 u128 128),Z6990,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2641 u123 123),(R (R Z7621 u21 21) u85 85),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3792⟩,⟨⟨(R u91 Z980 91),Z5443,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u56 Z2860 56),Z7787,(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z4178⟩⟩,⟨⟨⟨Z191,(R (R Z4750 u8 8) u72 72),Z191,Z191⟩,⟨(R Z1248 u72 72),Z6782,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2358,Z7359,Z2358,Z2358⟩,Z3211⟩,⟨⟨Z679,(R (R Z4858 u8 8) u72 72),Z679,Z679⟩,⟨Z1515,(R (R Z6913 u10 10) u74 74),Z1515,Z1515⟩,⟨(R u57 Z2490 57),Z7512,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3568⟩,⟨⟨Z816,Z5116,Z816,Z816⟩,⟨Z1752,Z7024,Z1752,Z1752⟩,⟨Z2676,Z7656,Z2676,Z2676⟩,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z1022,Z5587,Z1022,Z1022⟩,⟨(R u121 Z2109 121),(R (R Z7242 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u64 (R u56 Z2876 56) 64),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4516 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R Z5773 u36 36),Z1107,Z1107⟩,⟨Z2214,(R (R Z7268 u10 10) u74 74),Z2214,Z2214⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z4778 u8 8) u72 72),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u91 Z1381 91),Z6820,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2406,Z7407,Z2406,Z2406⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R Z720 u74 74),(R (R Z4901 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1549,Z6947,Z1549,Z1549⟩,⟨Z2577,(R (R Z7574 u21 21) u85 85),Z2577,Z2577⟩,Z3661⟩,⟨⟨Z914,Z5171,Z914,Z914⟩,⟨Z1850,(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),Z1850,Z1850⟩,⟨(R Z2748 u85 85),Z7700,(R Z2748 u85 85),(R Z2748 u85 85)⟩,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4610,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z6720,Z1140,Z1140⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7303,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z560,(R (R Z4802 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1427 91),Z6844,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u64 Z2438 64),Z7440,(R u64 Z2438 64),(R u64 Z2438 64)⟩,Z3373⟩,⟨⟨Z753,(R Z4981 u36 36),Z753,Z753⟩,⟨Z1606,(R (R Z6969 u21 21) u85 85),Z1606,Z1606⟩,⟨Z2593,(R (R Z7597 u21 21) u85 85),Z2593,Z2593⟩,Z3749⟩,⟨⟨Z934,Z5382,Z934,Z934⟩,⟨(R u101 Z1898 101),(R (R Z7207 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2804 u102 102),Z7756,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z4140⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4733 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1201,(R (R Z6758 u10 10) u74 74),Z1201,Z1201⟩,⟨Z2329,Z7335,Z2329,Z2329⟩,Z3193⟩,⟨⟨Z651,(R (R Z4838 u8 8) u72 72),Z651,Z651⟩,⟨Z1503,Z6881,Z1503,Z1503⟩,⟨(R u64 (R u44 Z2454 44) 64),(R (R Z7493 u21 21) u85 85),(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩,Z3469⟩,⟨⟨Z789,Z5077,Z789,Z789⟩,⟨(R Z1658 u128 128),Z6997,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2646 u123 123),(R (R Z7628 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3823⟩,⟨⟨Z992,Z5474,Z992,Z992⟩,⟨Z2011,(R (R Z7227 u10 10) u74 74),Z2011,Z2011⟩,⟨(R u64 (R u56 Z2864 56) 64),Z7803,(R u64 (R u56 Z2864 56) 64),(R u64 (R u56 Z2864 56) 64)⟩,Z4204⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4755 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6795,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2368,Z7366,Z2368,Z2368⟩,Z3257⟩,⟨⟨Z686,(R (R (R Z4863 u8 8) u36 36) u72 72),Z686,Z686⟩,⟨Z1519,(R (R Z6919 u21 21) u85 85),Z1519,Z1519⟩,⟨(R u121 Z2523 121),Z7525,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3577⟩,⟨⟨(R Z825 u72 72),Z5127,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1762,Z7031,Z1762,Z1762⟩,⟨Z2687,Z7662,Z2687,Z2687⟩,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z1028,Z5607,Z1028,Z1028⟩,⟨Z2122,(R (R Z7246 u10 10) u74 74),Z2122,Z2122⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4330 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4366,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1033,(R Z5715 u36 36),Z1033,Z1033⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z7253 u10 10) u74 74),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4760 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z6806 u21 21) u85 85),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R Z2379 u102 102),Z7384,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u64 Z3265 64)⟩,⟨⟨Z700,(R (R Z4870 u8 8) u72 72),Z700,Z700⟩,⟨Z1535,Z6927,Z1535,Z1535⟩,⟨Z2541,Z7541,Z2541,Z2541⟩,Z3632⟩,⟨⟨(R u65 Z859 65),Z5141,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1799,(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),Z1799,Z1799⟩,⟨(R Z2696 u120 120),Z7676,(R Z2696 u120 120),(R Z2696 u120 120)⟩,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4542,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,Z5805,Z1113,Z1113⟩,⟨(R Z2222 u123 123),(R (R Z7280 u10 10) u74 74),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4788 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),Z6826,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2420,(R (R Z7417 u21 21) u85 85),Z2420,Z2420⟩,(R u64 Z3283 64)⟩,⟨⟨(R u7 Z726 7),(R Z4911 u36 36),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u91 Z1580 91),Z6956,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2582,(R (R Z7582 u21 21) u85 85),Z2582,Z2582⟩,Z3689⟩,⟨⟨Z922,Z5190,Z922,Z922⟩,⟨Z1860,(R (R Z7194 u10 10) u74 74),Z1860,Z1860⟩,⟨(R u56 Z2766 56),Z7728,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z4054⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4662,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1146 u85 85),Z6727,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2299,Z7317,Z2299,Z2299⟩,(R u121 Z3149 121)⟩,⟨⟨Z596,(R (R Z4811 u8 8) u72 72),Z596,Z596⟩,⟨Z1476,Z6852,Z1476,Z1476⟩,⟨(R u64 Z2443 64),Z7451,(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3384⟩,⟨⟨(R Z772 u71 71),Z5021,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1635,Z6977,Z1635,Z1635⟩,⟨(R Z2619 u59 59),(R (R Z7606 u21 21) u85 85),(R Z2619 u59 59),(R Z2619 u59 59)⟩,Z3756⟩,⟨⟨(R u27 Z954 27),Z5400,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z7213 u10 10) u74 74),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2847,Z7764,Z2847,Z2847⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨Z176,(R (R Z4740 u8 8) u72 72),Z176,Z176⟩,⟨(R u56 Z1214 56),(R (R Z6766 u21 21) u85 85),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2348,Z7343,Z2348,Z2348⟩,Z3204⟩,⟨⟨Z668,(R (R Z4848 u8 8) u72 72),Z668,Z668⟩,⟨Z1508,(R (R Z6905 u10 10) u74 74),Z1508,Z1508⟩,⟨Z2476,(R (R Z7499 u21 21) u85 85),Z2476,Z2476⟩,Z3509⟩,⟨⟨(R Z803 u8 8),Z5089,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7006,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2654 56),Z7646,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3866⟩,⟨⟨Z1008,Z5493,Z1008,Z1008⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z7233 u10 10) u74 74),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2869 56),Z7813,(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4436,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,Z5737,Z1037,Z1037⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z7259 u10 10) u74 74),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4766 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1355 u89 89),(R (R Z6810 u21 21) u85 85),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2388,Z7390,Z2388,Z2388⟩,(R u64 Z3270 64)⟩,⟨⟨Z707,(R (R Z4882 u8 8) u72 72),Z707,Z707⟩,⟨Z1540,Z6935,Z1540,Z1540⟩,⟨Z2560,Z7558,Z2560,Z2560⟩,Z3639⟩,⟨⟨Z887,(R Z5150 u36 36),Z887,Z887⟩,⟨(R Z1813 u103 103),(R (R Z7179 u10 10) u74 74),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u37 Z2703 37),Z7682,(R u37 Z2703 37),(R u37 Z2703 37)⟩,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,Z5851,Z1133,Z1133⟩,⟨(R u44 Z2229 44),(R (R Z7285 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨(R u91 Z546 91),(R (R Z4794 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1420,Z6833,Z1420,Z1420⟩,⟨(R Z2430 u103 103),Z7428,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3322⟩,⟨⟨(R u7 Z733 7),Z4929,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u91 Z1590 91),(R (R Z6961 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2586,(R (R Z7588 u21 21) u85 85),Z2586,Z2586⟩,Z3696⟩,⟨⟨Z927,Z5261,Z927,Z927⟩,⟨Z1867,(R (R Z7199 u10 10) u74 74),Z1867,Z1867⟩,⟨Z2784,Z7738,Z2784,Z2784⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4692,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,(R (R Z6750 u10 10) u74 74),Z1181,Z1181⟩,⟨(R u101 Z2311 101),(R (R Z7324 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3167⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4817 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1494 u85 85) u89 89),Z6870,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z7475,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,Z3403⟩,⟨⟨Z777,Z5033,Z777,Z777⟩,⟨Z1646,Z6982,Z1646,Z1646⟩,⟨Z2627,(R (R Z7618 u21 21) u85 85),Z2627,Z2627⟩,Z3780⟩,⟨⟨(R u91 Z973 91),Z5431,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7782,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z4160⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4745 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1229,Z6773,Z1229,Z1229⟩,⟨(R Z2354 u38 38),Z7354,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3208 u128 128)⟩,⟨⟨Z673,(R (R Z4852 u8 8) u72 72),Z673,Z673⟩,⟨Z1512,(R (R Z6909 u10 10) u74 74),Z1512,Z1512⟩,⟨(R Z2485 u128 128),Z7507,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3543⟩,⟨⟨Z810,Z5095,Z810,Z810⟩,⟨(R (R Z1734 u36 36) u38 38),Z7012,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2662,Z7650,Z2662,Z2662⟩,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z1018,(R Z5542 u36 36),Z1018,Z1018⟩,⟨(R u121 Z2100 121),(R (R Z7238 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u64 (R u56 Z2873 56) 64),Z7838,(R u64 (R u56 Z2873 56) 64),(R u64 (R u56 Z2873 56) 64)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1041,(R Z5763 u36 36),Z1041,Z1041⟩,⟨Z2207,(R (R Z7263 u10 10) u74 74),Z2207,Z2207⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R Z4775 u8 8) u72 72),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6815 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2401,Z7401,Z2401,Z2401⟩,(R u64 Z3274 64)⟩,⟨⟨Z717,(R (R Z4889 u8 8) u72 72),Z717,Z717⟩,⟨Z1546,Z6941,Z1546,Z1546⟩,⟨Z2571,(R (R Z7570 u21 21) u85 85),Z2571,Z2571⟩,Z3645⟩,⟨⟨Z901,Z5159,Z901,Z901⟩,⟨Z1845,(R (R Z7185 u10 10) u74 74),Z1845,Z1845⟩,⟨(R u101 Z2734 101),Z7693,(R u101 Z2734 101),(R u101 Z2734 101)⟩,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4584 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,Z6717,Z1137,Z1137⟩,⟨(R u44 Z2236 44),Z7296,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨(R u91 Z555 91),(R (R Z4799 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),Z6839,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,Z7434,Z2435,Z2435⟩,Z3355⟩,⟨⟨(R u7 Z744 7),Z4957,(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u91 Z1597 91),(R (R Z6966 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2590,(R (R Z7593 u21 21) u85 85),Z2590,Z2590⟩,Z3743⟩,⟨⟨Z931,(R Z5376 u36 36),Z931,Z931⟩,⟨(R u37 Z1879 37),(R (R Z7204 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7744,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z4126⟩⟩,⟨⟨⟨Z141,Z4724,Z141,Z141⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z6754 u10 10) u74 74),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z2320 101),(R (R Z7330 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3176⟩,⟨⟨Z618,(R (R (R Z4828 u8 8) u36 36) u72 72),Z618,Z618⟩,⟨Z1500,Z6876,Z1500,Z1500⟩,⟨(R u64 Z2451 64),(R (R Z7490 u21 21) u85 85),(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3452⟩,⟨⟨Z783,Z5065,Z783,Z783⟩,⟨(R Z1655 u128 128),Z6993,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2642 u123 123),(R (R Z7623 u21 21) u85 85),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3811⟩,⟨⟨(R u91 Z982 91),Z5462,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1972 37),(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u64 (R u56 Z2861 56) 64),Z7788,(R u64 (R u56 Z2861 56) 64),(R u64 (R u56 Z2861 56) 64)⟩,Z4180⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4751 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1249 u120 120),Z6787,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2359,Z7360,Z2359,Z2359⟩,(R u64 Z3219 64)⟩,⟨⟨Z680,(R (R (R Z4859 u8 8) u36 36) u72 72),Z680,Z680⟩,⟨Z1516,(R (R Z6914 u10 10) u74 74),Z1516,Z1516⟩,⟨(R u57 Z2499 57),Z7516,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3572⟩,⟨⟨Z819,(R Z5117 u36 36),Z819,Z819⟩,⟨(R Z1759 u102 102),Z7025,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2677,Z7657,Z2677,Z2677⟩,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z1025,(R Z5588 u36 36),Z1025,Z1025⟩,⟨Z2112,(R (R Z7243 u10 10) u74 74),Z2112,Z2112⟩,(R u64 (R u56 Z2877 56) 64),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4518,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R Z5776 u36 36),Z1108,Z1108⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7269 u10 10) u74 74),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4781 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),Z6821,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2409,Z7408,Z2409,Z2409⟩,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z721,(R (R Z4902 u8 8) u72 72),Z721,Z721⟩,⟨Z1551,Z6949,Z1551,Z1551⟩,⟨Z2578,(R (R Z7575 u21 21) u85 85),Z2578,Z2578⟩,Z3663⟩,⟨⟨Z916,Z5175,Z916,Z916⟩,⟨Z1851,(R (R Z7190 u10 10) u74 74),Z1851,Z1851⟩,⟨Z2753,Z7701,Z2753,Z2753⟩,(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,Z6721,Z1141,Z1141⟩,⟨Z2276,Z7308,Z2276,Z2276⟩,(R u121 Z3138 121)⟩,⟨⟨Z565,(R (R (R Z4803 u8 8) u36 36) u72 72),Z565,Z565⟩,⟨(R u91 Z1428 91),Z6845,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2439,Z7447,Z2439,Z2439⟩,Z3375⟩,⟨⟨Z754,(R Z4992 u36 36),Z754,Z754⟩,⟨Z1620,Z6972,Z1620,Z1620⟩,⟨Z2594,(R (R Z7599 u21 21) u85 85),Z2594,Z2594⟩,Z3750⟩,⟨⟨Z935,Z5383,Z935,Z935⟩,⟨(R u101 Z1899 101),(R (R Z7209 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7757,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z4142⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4734 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1202,(R (R Z6759 u10 10) u74 74),Z1202,Z1202⟩,⟨Z2339,Z7338,Z2339,Z2339⟩,Z3194⟩,⟨⟨Z656,(R (R (R Z4839 u8 8) u36 36) u72 72),Z656,Z656⟩,⟨Z1504,(R (R Z6901 u10 10) u74 74),Z1504,Z1504⟩,⟨(R u64 Z2455 64),(R (R Z7495 u21 21) u85 85),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3470⟩,⟨⟨Z790,(R Z5078 u36 36),Z790,Z790⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6998,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2647,(R (R Z7630 u21 21) u85 85),Z2647,Z2647⟩,Z3830⟩,⟨⟨Z1001,Z5475,Z1001,Z1001⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7228 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2865 56),Z7804,(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z4210⟩⟩,⟨⟨⟨Z247,(R (R Z4756 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1253 u72 72) u120 120),Z6798,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2371,Z7371,Z2371,Z2371⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z687,(R (R (R Z4865 u8 8) u36 36) u72 72),Z687,Z687⟩,⟨Z1520,Z6921,Z1520,Z1520⟩,⟨(R u121 Z2525 121),Z7526,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3579⟩,⟨⟨Z826,(R Z5128 u36 36),Z826,Z826⟩,⟨(R Z1763 u102 102),Z7032,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2688,Z7665,Z2688,Z2688⟩,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z1029,(R Z5610 u36 36),Z1029,Z1029⟩,⟨(R u44 Z2128 44),(R (R Z7248 u10 10) u74 74),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2931 121),Z4342⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26437 ok26437)
