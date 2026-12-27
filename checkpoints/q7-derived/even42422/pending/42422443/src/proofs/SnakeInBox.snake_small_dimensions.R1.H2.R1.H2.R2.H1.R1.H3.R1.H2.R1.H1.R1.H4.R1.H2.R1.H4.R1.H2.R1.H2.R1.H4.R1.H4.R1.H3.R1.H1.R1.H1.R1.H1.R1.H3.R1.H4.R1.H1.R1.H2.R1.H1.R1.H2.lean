import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s24218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035935127954047016) (lf 57349) (lf 57349)) (node (lf 132503030833321) (lf 98417028661280) (lf 132503030833321) (lf 132503030833321)) (node (lf 16980386013) (lf 8560181059691454447664) (lf 16980386013) (lf 16980386013)) (lf 9445872513900345131228)) (node (node (lf 87970662154376) (lf 116561655914580) (lf 87970662154376) (lf 87970662154376)) (node (lf 68723839311931) (lf 9445732839631948070920) (lf 68723839311931) (lf 68723839311931)) (lf 134155989721314) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 131952670801960) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 8781650055176219508748) (lf 106115557105825) (lf 106115557105825)) (lf 139104396091565) (lf 3342667)) (node (node (lf 163834346553388) (lf 1144046258425413678) (lf 163834346553388) (lf 163834346553388)) (node (lf 6375989319) (lf 15972810832) (lf 6375989319) (lf 6375989319)) (lf 16980549845) (lf 107213927612460))) (node (node (node (lf 872488965) (lf 131954482970668) (lf 872488965) (lf 872488965)) (node (lf 1532083) (lf 130853897093188) (lf 1532083) (lf 1532083)) (node (lf 8265145767599913156766) (lf 8781641074365243818044) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140204578693311)) (node (node (lf 10268893331) (lf 1135023667417153620) (lf 10268893331) (lf 10268893331)) (node (lf 139100906021037) (lf 140746884644876) (lf 139100906021037) (lf 139100906021037)) (lf 9076843046387410583718) (lf 3211553)) (node (node (lf 12953329809) (lf 1008911879311720512) (lf 12953329809) (lf 12953329809)) (node (lf 1728707) (lf 103364830920736) (lf 1728707) (lf 1728707)) (lf 9372026984762366017742) (lf 3318163)) (node (node (lf 59927477755949) (lf 8265105231896812109908) (lf 59927477755949) (lf 59927477755949)) (node (lf 1744981) (lf 140753461313646) (lf 1744981) (lf 1744981)) (lf 113643749955258445950943288) (lf 126456924602470))) (node (node (node (lf 13356032135) (lf 878307492533633076) (lf 13356032135) (lf 13356032135)) (node (lf 1564839) (lf 84671522357256) (lf 1564839) (lf 1564839)) (node (lf 6510321697) (lf 1044957166320730180) (lf 6510321697) (lf 6510321697)) (lf 70926889394241)) (node (node (lf 1270064574955216914) (lf 1135030264486920288) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 4362592287) (lf 8707655913298387664908) (lf 4362592287) (lf 4362592287)) (lf 136904835915977) (lf 3260721)) (node (node (lf 1368103) (lf 9150395792063801491480) (lf 1368103) (lf 1368103)) (node (lf 13490503816) (lf 127555160834096) (lf 13490503816) (lf 13490503816)) (lf 9445818464107210014896) (lf 3309935)) (node (node (lf 1433647) (lf 806232303356608520) (lf 1433647) (lf 1433647)) (node (lf 6510272537) (lf 891800691847757856) (lf 6510272537) (lf 6510272537)) (lf 16980598971) (lf 963877532842246168))) (node (node (node (lf 7379454317793767399558) (lf 1135014320964337722) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12953526441) (lf 8117360100739585015816) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 999920069864292432) (lf 6913040483) (lf 6913040483)) (lf 141304224686305)) (node (node (lf 12684894349) (lf 1144050654123114616) (lf 12684894349) (lf 12684894349)) (node (lf 1581121) (lf 8191246158425383026700) (lf 1581121) (lf 1581121)) (lf 7449976939) (lf 3375425)) (node (node (lf 97318121824393) (lf 1080987067146305576) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695939) (lf 14898937924) (lf 1695939) (lf 1695939)) (lf 9224480056518695862450) (lf 3416479)) (node (node (lf 35737416605737) (lf 12617932860) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853147) (lf 9445732852826087604256) (lf 14832853147) (lf 14832853147)) (lf 141304224768237) (lf 1116979578335592478)))) (node (node (node (node (lf 1106053) (lf 1144021519011135528) (lf 1106053) (lf 1106053)) (node (lf 106114751733905) (lf 103366106054716) (lf 106114751733905) (lf 106114751733905)) (node (lf 69825498701911) (lf 1071953475720052784) (lf 69825498701911) (lf 69825498701911)) (lf 9335178535360133824700)) (node (node (lf 792721505079361672) (lf 126457260564582) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35738221977645) (lf 84671790792716) (lf 35738221977645) (lf 35738221977645)) (lf 61029942616135) (lf 3178765)) (node (node (lf 53328528793625) (lf 1026915282704957484) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197695649) (lf 9445795892225754628108) (lf 141300197695649) (lf 141300197695649)) (lf 8855504637150434525356) (lf 3260753)) (node (node (lf 3288702989) (lf 9298167918430513791028) (lf 3288702989) (lf 3288702989)) (node (lf 16040714439) (lf 129757136912476) (lf 16040714439) (lf 16040714439)) (lf 16443416757) (lf 102264246198330))) (node (node (node (lf 4630618117) (lf 878300895061114926) (lf 4630618117) (lf 4630618117)) (node (lf 11363716799950966136882) (lf 1153057307581481030) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510338141) (lf 1044943972181000260) (lf 6510338141) (lf 6510338141)) (lf 9445881521099733975230)) (node (node (lf 7895918115861830975622) (lf 1035945575126450262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472885) (lf 8707556834106585333772) (lf 139101174472885) (lf 139101174472885)) (lf 57731273498665) (lf 3195173)) (node (node (lf 123705863905425) (lf 123158725263456) (lf 123705863905425) (lf 123705863905425)) (node (lf 1459221259480481796) (lf 120957017227296) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9372026984762097385646) (lf 3359079)) (node (node (lf 7315234829) (lf 9150621006130030886998) (lf 7315234829) (lf 7315234829)) (node (lf 6376054855) (lf 990876586591420442) (lf 6376054855) (lf 6376054855)) (lf 1153058410315284712) (lf 136352529252472))) (node (node (node (lf 1188972293469052934) (lf 1026927929504596020) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 2023591) (lf 9127362568) (lf 2023591) (lf 2023591)) (node (lf 8657838161) (lf 1153051255569743940) (lf 8657838161) (lf 8657838161)) (lf 141304359002353)) (node (node (lf 8043618172539877081226) (lf 131956697751652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 8117414146134136815628) (lf 8523341871) (lf 8523341871)) (lf 132506789388457) (lf 3424565)) (node (node (lf 11745435815) (lf 8265105198911463276568) (lf 11745435815) (lf 11745435815)) (node (lf 15570903176) (lf 12617023548) (lf 15570903176) (lf 15570903176)) (lf 1153054011597586608) (lf 3391859)) (node (node (lf 131403519221927) (lf 12013633548) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120868889) (lf 1044923081460056096) (lf 8120868889) (lf 8120868889)) (lf 16846250171) (lf 131954482806808))) (node (node (node (lf 1155085) (lf 963877535526600768) (lf 1155085) (lf 1155085)) (node (lf 16711622809) (lf 1044909887320522760) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 1153042459476590672) (lf 1876069) (lf 1876069)) (lf 141303956250817)) (node (node (lf 1810573) (lf 774702708455473176) (lf 1810573) (lf 1810573)) (node (lf 35738221944865) (lf 9445624755439914237964) (lf 35738221944865) (lf 35738221944865)) (lf 909419) (lf 3547567)) (node (node (lf 128104984289417) (lf 1080962878158569516) (lf 128104984289417) (lf 128104984289417)) (node (lf 1794243) (lf 17180917828) (lf 1794243) (lf 1794243)) (lf 8121131093) (lf 3408255)) (node (node (lf 1369129474381414440) (lf 13289021510) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14698569883) (lf 9445804910420125663264) (lf 14698569883) (lf 14698569883)) (lf 139105067180221) (lf 1144021518340046878)))) (node (node (node (node (lf 1597575) (lf 878304193461829676) (lf 1597575) (lf 1597575)) (node (lf 8855301943827497320616) (lf 135802974158916) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 105785658228184424664186958) (lf 8781650074967428808752) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 115457138711704186634747966)) (node (node (lf 1745049) (lf 138551888470140) (lf 1745049) (lf 1745049)) (node (lf 11658900734477227950124) (lf 9395798028) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 128108608643271) (lf 3293453)) (node (node (lf 1297089473536073752) (lf 109962840899630) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 9445602264933595545760) (lf 10335322138) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1957999) (lf 3178845)) (node (node (lf 892973) (lf 1080987068756918336) (lf 892973) (lf 892973)) (node (lf 22549241934) (lf 129757271130206) (lf 22549241934) (lf 22549241934)) (lf 974951) (lf 13422952587))) (node (node (node (lf 1155205) (lf 1008913530592428078) (lf 1155205) (lf 1155205)) (node (lf 1515699) (lf 76974940848136) (lf 1515699) (lf 1515699)) (node (lf 6510338129) (lf 122052099571780) (lf 6510338129) (lf 6510338129)) (lf 70927023841401)) (node (node (lf 10268893321) (lf 1144031966183538774) (lf 10268893321) (lf 10268893321)) (node (lf 12685058221) (lf 8191075021639542636556) (lf 12685058221) (lf 12685058221)) (lf 1621361843598295080) (lf 3424553)) (node (node (lf 124256760676515) (lf 131956697333860) (lf 124256760676515) (lf 124256760676515)) (node (lf 12027664488512300269574) (lf 130852622024736) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132507192107185) (lf 3178861)) (node (node (lf 130304007577741) (lf 1080990369707769956) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553951430) (lf 1071941381092147226) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153058410315186360) (lf 139651064135806))) (node (node (node (lf 110510650499205) (lf 1135014320561684532) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362543145) (lf 122054918258696) (lf 4362543145) (lf 4362543145)) (node (lf 123710025212065) (lf 1071965570347958342) (lf 123710025212065) (lf 123710025212065)) (lf 141304358969569)) (node (node (lf 1269901) (lf 131956831969382) (lf 1269901) (lf 1269901)) (node (lf 12953575583) (lf 76971183210508) (lf 12953575583) (lf 12953575583)) (lf 136905372803273) (lf 3424567)) (node (node (lf 15503581351) (lf 1080987066475216926) (lf 15503581351) (lf 15503581351)) (node (lf 745539) (lf 122058407919676) (lf 745539) (lf 745539)) (lf 2007251) (lf 3408249)) (node (node (lf 130853696299174) (lf 1112497969007476748) (lf 130853696299174) (lf 130853696299174)) (node (lf 1794139) (lf 9445624766435030515744) (lf 1794139) (lf 1794139)) (lf 68727732019293) (lf 864777999202385950))) (node (node (node (lf 147337511018500) (lf 1035935129564659776) (lf 147337511018500) (lf 147337511018500)) (node (lf 855787295844221082) (lf 999873890375827464) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7047258181) (lf 1062977062656868432) (lf 7047258181) (lf 7047258181)) (lf 9482770506747171700928)) (node (node (lf 1302559) (lf 131951999713310) (lf 1302559) (lf 1302559)) (node (lf 96716463925156082222497824) (lf 1062926485121794060) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1941613) (lf 3260741)) (node (node (lf 1044931881915957384) (lf 1080989266438029356) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8634058124478226382986) (lf 127556637229126) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8389566517) (lf 3277185)) (node (node (lf 106114751783081) (lf 14765416540) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057749) (lf 96762392510512) (lf 68725987057749) (lf 68725987057749)) (lf 141304224719037) (lf 837761898996252712)))) (node (node (node (node (lf 1597587) (lf 963877534184423468) (lf 1597587) (lf 1597587)) (node (lf 8855301943827363070096) (lf 135804584968260) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 140202833862815) (lf 1062952873400762428) (lf 140202833862815) (lf 140202833862815)) (lf 141304358887647)) (node (node (lf 1237015) (lf 1026937276360065108) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 122055186694156) (lf 12953559227) (lf 12953559227)) (lf 131407143526599) (lf 3244315)) (node (node (lf 106113677910161) (lf 131953476108340) (lf 106113677910161) (lf 106113677910161)) (node (lf 1597507) (lf 122056126218266) (lf 1597507) (lf 1597507)) (lf 140203907735783) (lf 3342685)) (node (node (lf 4094042157) (lf 1144046259633373248) (lf 4094042157) (lf 4094042157)) (node (lf 5839167571) (lf 130857453863016) (lf 5839167571) (lf 5839167571)) (lf 2023655) (lf 117660831580246))) (node (node (node (lf 10134560903) (lf 1116999921649516590) (lf 10134560903) (lf 10134560903)) (node (lf 2023609) (lf 630578719991365640) (lf 2023609) (lf 2023609)) (node (lf 53332689952801) (lf 999920069864292420) (lf 53332689952801) (lf 53332689952801)) (lf 70927023808577)) (node (node (lf 12416393353) (lf 131956429316192) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808194401697964) (lf 792710505600253964) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 128108608659625) (lf 3326251)) (node (node (lf 6778331141) (lf 138554572406908) (lf 6778331141) (lf 6778331141)) (node (lf 8486430125394151096454) (lf 108863462883376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 141303419347177) (lf 3309933)) (node (node (lf 129754184654988) (lf 1144050660901109880) (lf 129754184654988) (lf 129754184654988)) (node (lf 6510272597) (lf 8191147090228696973344) (lf 6510272597) (lf 6510272597)) (lf 8523833403) (lf 878300893584719896))) (node (node (node (lf 6198790635083801870468) (lf 1008913531397734458) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12953526453) (lf 140746616209416) (lf 12953526453) (lf 12953526453)) (node (lf 123709958095008) (lf 8707863110767084290118) (lf 123709958095008) (lf 123709958095008)) (lf 141304358772929)) (node (node (lf 14832328845) (lf 136355549569144) (lf 14832328845) (lf 14832328845)) (node (lf 17114325179) (lf 1062926485121695756) (lf 17114325179) (lf 17114325179)) (lf 9150666052579048063144) (lf 3195197)) (node (node (lf 7046832169) (lf 900822191330246696) (lf 7046832169) (lf 7046832169)) (node (lf 1679555) (lf 140750105870396) (lf 1679555) (lf 1679555)) (lf 2056371) (lf 3187075)) (node (node (lf 1450033) (lf 12013748250) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 1153009474127659040) (lf 6376087579) (lf 6376087579)) (lf 68726792364093) (lf 1008893187278503966))) (node (node (node (lf 97316510998665) (lf 1135012668542779456) (lf 97316510998665) (lf 97316510998665)) (node (lf 1126004372998078618) (lf 8560280116893024223240) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307766132963) (lf 8781650099156684619868) (lf 130307766132963) (lf 130307766132963)) (lf 9482761497348356702400)) (node (node (lf 122608365609119) (lf 837761899331797032) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691323553) (lf 8560280119092047478796) (lf 106115691323553) (lf 106115691323553)) (lf 13429788191944845590572) (lf 3227975)) (node (node (lf 3959808045) (lf 9371810776238875213870) (lf 3959808045) (lf 3959808045)) (node (lf 1695823) (lf 14764703824) (lf 1695823) (lf 1695823)) (lf 16712114405) (lf 107212988088350)) (node (node (lf 132504104607919) (lf 16577790056) (lf 132504104607919) (lf 132504104607919)) (node (lf 1567320846287716436) (lf 1062946276330995760) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 139104664527069) (lf 954870334661230632))))) (node (node (node (node (node (lf 155653) (lf 131954482937896) (lf 155653) (lf 155653)) (node (lf 106114751766673) (lf 135800424005664) (lf 106114751766673) (lf 106114751766673)) (node (lf 16980353237) (lf 990888681219424304) (lf 16980353237) (lf 16980353237)) (lf 9445872513900345131196)) (node (node (lf 96766755176584) (lf 117661167542358) (lf 96766755176584) (lf 96766755176584)) (node (lf 33539064504365) (lf 9445777875628221857800) (lf 33539064504365) (lf 33539064504365)) (lf 134156258156770) (lf 3211529)) (node (node (lf 999903581619609754) (lf 783720902826508332) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 141300197728433) (lf 9445732841830971326476) (lf 141300197728433) (lf 141300197728433)) (lf 139104127590573) (lf 3178833)) (node (node (lf 1417261) (lf 8264979113515059462196) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 17180917840) (lf 7449731143) (lf 7449731143)) (lf 16980549813) (lf 107214061830190))) (node (node (node (lf 73733) (lf 1116999921515298860) (lf 73733) (lf 73733)) (node (lf 1466531) (lf 135805658841156) (lf 1466531) (lf 1466531)) (node (lf 9371954918371161129118) (lf 108857020432452) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140203773386943)) (node (node (lf 10671562903) (lf 1144030866671910996) (lf 10671562903) (lf 10671562903)) (node (lf 16980091067) (lf 7305604284502109274124) (lf 16980091067) (lf 16980091067)) (lf 9076870067985174806694) (lf 3277089)) (node (node (lf 15100813457) (lf 1026926277821235264) (lf 15100813457) (lf 15100813457)) (node (lf 1859779) (lf 10737975328) (lf 1859779) (lf 1859779)) (lf 9372026984762366017710) (lf 3375461)) (node (node (lf 59926672416781) (lf 9150548947436481200212) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241820741) (lf 792718201376342042) (lf 6241820741) (lf 6241820741)) (lf 141303956283625) (lf 16107307147))) (node (node (node (lf 1122313) (lf 109964250480692) (lf 1122313) (lf 1122313)) (node (lf 1564823) (lf 87970057289736) (lf 1564823) (lf 1564823)) (node (lf 70925010313297) (lf 1071978764487606340) (lf 70925010313297) (lf 70925010313297)) (lf 70926620958785)) (node (node (lf 1270064576834289691) (lf 1144037459983581280) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523358271) (lf 8781442889593360089100) (lf 8523358271) (lf 8523358271)) (lf 128108608430249) (lf 3309873)) (node (node (lf 3154452519) (lf 7896161310237346398232) (lf 3154452519) (lf 3154452519)) (node (lf 127556839325832) (lf 129754184122416) (lf 127556839325832) (lf 127556839325832)) (lf 1085498367919587504) (lf 3342703)) (node (node (lf 4228259887) (lf 806241099449761800) (lf 4228259887) (lf 4228259887)) (node (lf 8120885273) (lf 87966299488288) (lf 8120885273) (lf 8120885273)) (lf 17114816747) (lf 1008913529116033048))) (node (node (node (lf 7379454317793767399556) (lf 1144021520219095098) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12953526425) (lf 846751501300236296) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 1044956066809086032) (lf 15504023779) (lf 15504023779)) (lf 141304224686273)) (node (node (lf 14832377997) (lf 1144050657881211000) (lf 14832377997) (lf 14832377997)) (node (lf 35738356260913) (lf 8560181039900245147660) (lf 35738356260913) (lf 35738356260913)) (lf 7315742819) (lf 3408193)) (node (node (lf 128104984289447) (lf 1080989266169593896) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794255) (lf 15570108484) (lf 1794255) (lf 1794255)) (lf 2007157) (lf 3441021)) (node (node (lf 11215908654132681343016) (lf 1466436) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070931) (lf 8707908125872637149216) (lf 14967070931) (lf 14967070931)) (lf 141304224768221) (lf 1116999920575774750)))) (node (node (node (node (lf 1138821) (lf 878297596391964716) (lf 1138821) (lf 1138821)) (node (lf 132504104607913) (lf 135802303053884) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332690001951) (lf 8191345257408394657840) (lf 53332690001951) (lf 53332690001951)) (lf 9445872510601273245884)) (node (node (lf 1237139) (lf 16107765955) (lf 1237139) (lf 1237139)) (node (lf 68723839311925) (lf 87970325725196) (lf 68723839311925) (lf 68723839311925)) (lf 108203214782563847118798886) (lf 3195149)) (node (node (lf 53330676293663) (lf 131952939237420) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 9445804899425009385484) (lf 141300197630113) (lf 141300197630113)) (lf 9298240007368015970476) (lf 3293521)) (node (node (lf 7315267629) (lf 8265006138411358617658) (lf 7315267629) (lf 7315267629)) (node (lf 16040845519) (lf 130856648556636) (lf 16040845519) (lf 16040845519)) (lf 9298276040562678857908) (lf 107214867136570))) (node (node (node (lf 565253) (lf 878307492130979886) (lf 565253) (lf 565253)) (node (lf 1098981675520925874) (lf 129754385449040) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332690051153) (lf 1071965570347876420) (lf 53332690051153) (lf 53332690051153)) (lf 9445881518900173848766)) (node (node (lf 1253401) (lf 131955758227542) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 720652910756888588) (lf 12953559213) (lf 12953559213)) (lf 66527500754985) (lf 3227941)) (node (node (lf 123708011454617) (lf 16107765904) (lf 123708011454617) (lf 123708011454617)) (node (lf 11953940565910645915652) (lf 122056528871456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9372022478413690945710) (lf 3408231)) (node (node (lf 59927477723149) (lf 1117024664016584800) (lf 59927477723149) (lf 59927477723149)) (node (lf 47834326425623) (lf 1044919782925172762) (lf 47834326425623) (lf 47834326425623)) (lf 9445854497302812360888) (lf 138548129915004))) (node (node (node (lf 1188972293469052932) (lf 1035935128759353396) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 9076653869361316282518) (lf 108860778528776) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510223393) (lf 999907975236288582) (lf 6510223393) (lf 6510223393)) (lf 141304359002337)) (node (node (lf 1319067) (lf 1117018065000661092) (lf 1319067) (lf 1319067)) (node (lf 8523341855) (lf 8560136003903971360780) (lf 8523341855) (lf 8523341855)) (lf 136904835899593) (lf 3522869)) (node (node (lf 15503532199) (lf 9150548914451132366872) (lf 15503532199) (lf 15503532199)) (node (lf 647235) (lf 108864268189756) (lf 647235) (lf 647235)) (lf 111830139851395718072385586) (lf 3539315)) (node (node (lf 131404458762415) (lf 9396215820) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120967193) (lf 1062937480237973536) (lf 8120967193) (lf 8120967193)) (lf 16846119099) (lf 1116999920173121560))) (node (node (node (lf 17985282052) (lf 1008911878976176192) (lf 17985282052) (lf 17985282052)) (node (lf 1531963) (lf 1152996279988027400) (lf 1531963) (lf 1531963)) (node (lf 7315693667) (lf 1044957166320730192) (lf 7315693667) (lf 7315693667)) (lf 141303956119745)) (node (node (lf 1810621) (lf 756691608480841758) (lf 1810621) (lf 1810621)) (node (lf 70922862567473) (lf 990868890010124300) (lf 70922862567473) (lf 70922862567473)) (lf 16040960235) (lf 3178821)) (node (node (lf 128105521160329) (lf 900825490133614636) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925315) (lf 13288210502) (lf 1925315) (lf 1925315)) (lf 8121131061) (lf 3441023)) (node (node (lf 97318524526761) (lf 16577511494) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846119067) (lf 846773491532791856) (lf 16846119067) (lf 16846119067)) (lf 139105067049149) (lf 878296496611885096)))) (node (node (node (node (lf 1204363) (lf 878307491996762156) (lf 1204363) (lf 1204363)) (node (lf 8855234388183685070992) (lf 12013142084) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 105784551419033653416149022) (lf 891816085010546748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 115457138711704186634616894)) (node (node (lf 14295670937) (lf 139651400097918) (lf 14295670937) (lf 14295670937)) (node (lf 11658900736126696718380) (lf 108861046964236) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 131407277777095) (lf 3326221)) (node (node (lf 10805829777) (lf 1026916382216585262) (lf 10805829777) (lf 10805829777)) (node (lf 9445602264933595480224) (lf 108861986488346) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 69826438291503) (lf 3195229)) (node (node (lf 4094009357) (lf 9298167925027583557696) (lf 4094009357) (lf 4094009357)) (node (lf 184724396580942) (lf 130856782774366) (lf 184724396580942) (lf 184724396580942)) (lf 974935) (lf 13423370384))) (node (node (node (lf 1105927) (lf 1026927929101942830) (lf 1105927) (lf 1105927)) (node (lf 1564857) (lf 5682227753418909384712) (lf 1564857) (lf 1564857)) (node (lf 8657838175) (lf 127550328799300) (lf 8657838175) (lf 8657838175)) (lf 70927023841377)) (node (node (lf 88520954929289) (lf 1026943873429831776) (lf 88520954929289) (lf 88520954929289)) (node (lf 139100905971885) (lf 9445453618654073847820) (lf 139100905971885) (lf 139100905971885)) (lf 132506789404901) (lf 3162411)) (node (node (lf 3557138473) (lf 1135032460087623780) (lf 3557138473) (lf 3557138473)) (node (lf 12027736546106338197510) (lf 140748226822176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141303419363561) (lf 3195245)) (node (node (lf 130304812884109) (lf 1117024664285020260) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108003719927611542) (lf 792721499911225376) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056315) (lf 878294296514854936))) (node (node (node (lf 110511187435657) (lf 1144021519816441908) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362543129) (lf 127552476479496) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490593) (lf 1153030364848586822) (lf 141302345490593) (lf 141302345490593)) (lf 141304358969537)) (node (node (lf 1548443) (lf 1117019164512288870) (lf 1548443) (lf 1548443)) (node (lf 17114341567) (lf 990868890010025996) (lf 17114341567) (lf 17114341567)) (lf 136905372803241) (lf 3473719)) (node (node (lf 8486285992611741450374) (lf 7084324435803647606824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876611) (lf 127555966140476) (lf 876611) (lf 876611)) (lf 2007219) (lf 3424633)) (node (node (lf 130854635831471) (lf 98415686582284) (lf 130854635831471) (lf 130854635831471)) (node (lf 6376104027) (lf 990879885126402080) (lf 6376104027) (lf 6376104027)) (lf 70926889492573) (lf 878307491057238046))) (node (node (node (lf 11611021453) (lf 131954483134528) (lf 11611021453) (lf 11611021453)) (node (lf 1126004373065261234) (lf 1044909887320621064) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7852630117) (lf 1153049056546455632) (lf 7852630117) (lf 7852630117)) (lf 9482770506747171569856)) (node (node (lf 52229017165851) (lf 1116979578671136798) (lf 52229017165851) (lf 52229017165851)) (node (lf 96718788228421268288241712) (lf 1071933684510752780) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 68726792429613) (lf 3293509)) (node (node (lf 1044936279962468488) (lf 1135039059036438572) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906611405) (lf 129755660517446) (lf 15906611405) (lf 15906611405)) (lf 7852564533) (lf 83572548526104)) (node (node (lf 97318524493969) (lf 16577691740) (lf 97318524493969) (lf 97318524493969)) (node (lf 12839492374438441861204) (lf 990888681219326000) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224653533) (lf 878304193193394216)))) (node (node (node (node (lf 1597603) (lf 1008913530458210348) (lf 1597603) (lf 1597603)) (node (lf 434227) (lf 127555362160708) (lf 434227) (lf 434227)) (node (lf 140202699612375) (lf 1071960072789721148) (lf 140202699612375) (lf 140202699612375)) (lf 141304358887615)) (node (node (lf 2080579607) (lf 1035944475614822484) (lf 2080579607) (lf 2080579607)) (node (lf 139101174472891) (lf 127552744914956) (lf 139101174472891) (lf 139101174472891)) (lf 131407143297191) (lf 3277083)) (node (node (lf 123708011454623) (lf 864793392700719162) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 127553684439066) (lf 565315) (lf 565315)) (lf 132507192058031) (lf 3162463)) (node (node (lf 3288702989) (lf 131956429357152) (lf 3288702989) (lf 3288702989)) (node (lf 14430150867) (lf 140753058660456) (lf 14430150867) (lf 14430150867)) (lf 2023639) (lf 123154967126112))) (node (node (node (lf 11208302727) (lf 1135014320159031342) (lf 11208302727) (lf 11208302727)) (node (lf 1564851) (lf 8117197971152999383048) (lf 1564851) (lf 1564851)) (node (lf 70925010329633) (lf 1044956066809086020) (lf 70925010329633) (lf 70925010329633)) (lf 70927023611969)) (node (node (lf 101715631349897) (lf 1117015862219309152) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 8117360102938608271372) (lf 1564735) (lf 1564735)) (lf 136905372803303) (lf 3440943)) (node (node (lf 6778429485) (lf 139654084034686) (lf 6778429485) (lf 6778429485)) (node (lf 8486466157489704943750) (lf 11811815472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507057856689) (lf 3342701)) (node (node (lf 1062952877965025420) (lf 1144052859924365436) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120885333) (lf 8560081971703559094304) (lf 8120885333) (lf 8120885333)) (lf 17114833147) (lf 878307490654584856))) (node (node (node (lf 7379382255801213173892) (lf 1035935129162006586) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416622761) (lf 693629113969360904) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214564941984) (lf 8781650087062056714310) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224751857)) (node (node (lf 1319053) (lf 138554572824700) (lf 1319053) (lf 1319053)) (node (lf 12819226783) (lf 1152998479011282956) (lf 12819226783) (lf 12819226783)) (lf 9150666052579047833768) (lf 3277117)) (node (node (lf 3825541129) (lf 1008916278968844328) (lf 3825541129) (lf 3825541129)) (node (lf 1794253) (lf 13288128580) (lf 1794253) (lf 1794253)) (lf 1859795) (lf 3219847)) (node (node (lf 26941189365801) (lf 12013797408) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967087323) (lf 8191345248612301635616) (lf 14967087323) (lf 14967087323)) (lf 114852675792889672658419804) (lf 1008913529518686238))) (node (node (node (lf 97317584773261) (lf 1135014321366990912) (lf 97317584773261) (lf 97317584773261)) (node (lf 1548349) (lf 8707854069482969071624) (lf 1548349) (lf 1548349)) (node (lf 134706081112293) (lf 9445732885811436437596) (lf 134706081112293) (lf 134706081112293)) (lf 3252619)) (node (node (lf 122608365592731) (lf 864783497096069160) (lf 122608365592731) (lf 122608365592731)) (node (lf 141300197744817) (lf 8781641047976964751372) (lf 141300197744817) (lf 141300197744817)) (lf 1639378441399468076) (lf 3162443)) (node (node (lf 163831125229612) (lf 1080987067548958766) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436465223) (lf 14898937936) (lf 5436465223) (lf 5436465223)) (lf 16712114389) (lf 92368641548328)) (node (node (lf 132503030849681) (lf 15839158380) (lf 132503030849681) (lf 132503030849681)) (node (lf 1567320846489067604) (lf 1071953475719954480) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 139104664527037) (lf 963877533915988008))))) (node (node (node (node (node (lf 155655) (lf 1116999921246863400) (lf 155655) (lf 155655)) (node (lf 132504104607917) (lf 98418102403120) (lf 132504104607917) (lf 132504104607917)) (node (lf 9298167940976811344076) (lf 999895880608383024) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445872513900345000124)) (node (node (lf 96767761850508) (lf 123158725681248) (lf 96767761850508) (lf 96767761850508)) (node (lf 68723570860085) (lf 9445795890026731372552) (lf 68723570860085) (lf 68723570860085)) (lf 134156258181349) (lf 3227913)) (node (node (lf 1318945) (lf 810742500590780460) (lf 1318945) (lf 1318945)) (node (lf 141300197728417) (lf 8707908114877520871436) (lf 141300197728417) (lf 141300197728417)) (lf 9298240007368016167116) (lf 3211601)) (node (node (lf 401453) (lf 8265006135112823734324) (lf 401453) (lf 401453)) (node (lf 7449862223) (lf 122060555403356) (lf 7449862223) (lf 7449862223)) (lf 16443547861) (lf 98965711314996))) (node (node (node (lf 4630585349) (lf 1135014320024813612) (lf 4630585349) (lf 4630585349)) (node (lf 1466515) (lf 1112516664597741638) (lf 1466515) (lf 1466515)) (node (lf 9371950412022486253726) (lf 990900775847247940) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099734106334)) (node (node (lf 14429659287) (lf 1008923977362178134) (lf 14429659287) (lf 14429659287)) (node (lf 106115557138605) (lf 8191048000041778364428) (lf 106115557138605) (lf 106115557138605)) (lf 1908841) (lf 3326241)) (node (node (lf 15101075617) (lf 131954281414720) (lf 15101075617) (lf 15101075617)) (node (lf 1459221260487139394) (lf 108862389141536) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 8855513644349823500462) (lf 3457381)) (node (node (lf 4094009357) (lf 9150593983432754987092) (lf 4094009357) (lf 4094009357)) (node (lf 134155184283858) (lf 891797393312874522) (lf 134155184283858) (lf 134155184283858)) (lf 136905641238713) (lf 16107724944))) (node (node (node (lf 1188963496369373188) (lf 963877534721294388) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2023615) (lf 96766150443016) (lf 2023615) (lf 2023615)) (node (lf 53332555735073) (lf 1062977062656868420) (lf 53332555735073) (lf 53332555735073)) (lf 14167680481138641207360)) (node (node (lf 1270064576834265106) (lf 1144037463741677664) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4228341807) (lf 846753700323491852) (lf 4228341807) (lf 4228341807)) (lf 136905372803301) (lf 3375413)) (node (node (lf 6912548903) (lf 8265096191712208519192) (lf 6912548903) (lf 6912548903)) (node (lf 127556839325832) (lf 130853695766576) (lf 127556839325832) (lf 127556839325832)) (lf 1153054011731837104) (lf 3482023)) (node (node (lf 7449485359) (lf 846775145363636232) (lf 7449485359) (lf 7449485359)) (node (lf 8120967253) (lf 990879885126303776) (lf 8120967253) (lf 8120967253)) (lf 17114816731) (lf 1026927927625547800))) (node (node (node (lf 1155211) (lf 109964250579008) (lf 1155211) (lf 1155211)) (node (lf 16711688377) (lf 74772159954952) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 1062970465587003472) (lf 15504007331) (lf 15504007331)) (lf 141304224555201)) (node (node (lf 14832607393) (lf 1144052856904466556) (lf 14832607393) (lf 14832607393)) (node (lf 70922862583857) (lf 8707754992490189996044) (lf 70922862583857) (lf 70922862583857)) (lf 8255283307) (lf 3440961)) (node (node (lf 101716705222793) (lf 1080990365681238056) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925327) (lf 15838576708) (lf 1925327) (lf 1925327)) (lf 8389599349) (lf 3359103)) (node (node (lf 1369121227842879528) (lf 974916) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16846151899) (lf 9445777888822361391136) (lf 16846151899) (lf 16846151899)) (lf 141304224768189) (lf 1134993976845107230)))) (node (node (node (node (lf 1597573) (lf 878300894926897196) (lf 1597573) (lf 1597573)) (node (lf 132503030800529) (lf 1044938479656304700) (lf 132503030800529) (lf 132503030800529)) (node (lf 69825498701855) (lf 8560280138883256778800) (lf 69825498701855) (lf 69825498701855)) (lf 2089087)) (node (node (lf 1269907) (lf 136352865214584) (lf 1269907) (lf 1269907)) (node (lf 68723570810925) (lf 96766418878476) (lf 68723570810925) (lf 68723570810925)) (lf 108203214755541699262988326) (lf 3244301)) (node (node (lf 53330676293657) (lf 1116987275252531244) (lf 53330676293657) (lf 53330676293657)) (node (lf 7121298999747529801888) (lf 87971265249306) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9298226494919463764140) (lf 3342673)) (node (node (lf 499757) (lf 9298167921729048674362) (lf 499757) (lf 499757)) (node (lf 184724396580942) (lf 140752253354076) (lf 184724396580942) (lf 184724396580942)) (lf 991351) (lf 105562781081664))) (node (node (node (lf 9463472261) (lf 109964250431534) (lf 9463472261) (lf 9463472261)) (node (lf 516135) (lf 1153042462899437660) (lf 516135) (lf 516135)) (node (lf 70925010329693) (lf 1153030364848504900) (lf 70925010329693) (lf 70925010329693)) (lf 9408965512754617893054)) (node (node (lf 2214797321) (lf 1117010368419266646) (lf 2214797321) (lf 2214797321)) (node (lf 139101174472877) (lf 720652911562194956) (lf 139101174472877) (lf 139101174472877)) (lf 66527500738601) (lf 3309861)) (node (node (lf 123708011454609) (lf 1026943870007279712) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 127554087092256) (lf 1630279) (lf 1630279)) (lf 132507192107241) (lf 3457383)) (node (node (lf 103915728511117) (lf 1135039062526099552) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609976631495) (lf 999883785980477466) (lf 122609976631495) (lf 122609976631495)) (lf 1153058410315284664) (lf 138551552508028))) (node (node (node (lf 110510650499207) (lf 131954483036212) (lf 110510650499207) (lf 110510650499207)) (node (lf 4362543157) (lf 9127460872) (lf 4362543157) (lf 4362543157)) (node (lf 70925010214945) (lf 1044943972181082182) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002305)) (node (node (lf 10805797005) (lf 1135032463510175844) (lf 10805797005) (lf 10805797005)) (node (lf 12953575611) (lf 8707709956493916209164) (lf 12953575611) (lf 12953575611)) (lf 136904835899561) (lf 3359031)) (node (node (lf 15503515811) (lf 9150593950447406153752) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 12617121852) (lf 745551) (lf 745551)) (lf 2056437) (lf 3252619)) (node (node (lf 104465417232550) (lf 16577036300) (lf 104465417232550) (lf 104465417232550)) (node (lf 1549304248956272724) (lf 1071944679626932256) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 9372081034554964132026) (lf 1134990678310223896))) (node (node (node (lf 147337511018500) (lf 1008913531800387648) (lf 147337511018500) (lf 147337511018500)) (node (lf 4094124059) (lf 9445624753240890982408) (lf 4094124059) (lf 4094124059)) (node (lf 59930430971973) (lf 1071978764487606352) (lf 59930430971973) (lf 59930430971973)) (lf 141303419248833)) (node (node (lf 14832607373) (lf 1008893187614048286) (lf 14832607373) (lf 14832607373)) (node (lf 70922862567457) (lf 999876089399083020) (lf 70922862567457) (lf 70922862567457)) (lf 15906726115) (lf 3195205)) (node (node (lf 828759099802173576) (lf 131954818514988) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925339) (lf 120959567364166) (lf 1925339) (lf 1925339)) (lf 8389566565) (lf 3473791)) (node (node (lf 106114751783085) (lf 1466448) (lf 106114751783085) (lf 106114751783085)) (node (lf 9224371956933029675162) (lf 8707709976285125509168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719085) (lf 878297596123529256)))) (node (node (node (node (lf 1335435) (lf 109964250415148) (lf 1335435) (lf 1335435)) (node (lf 8855301943827497320592) (lf 16576544836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202833862871) (lf 990895278289092668) (lf 140202833862871) (lf 140202833862871)) (lf 141304358985967)) (node (node (lf 1745077) (lf 963886881576763476) (lf 1745077) (lf 1745077)) (node (lf 106115557187765) (lf 9395896332) (lf 106115557187765) (lf 106115557187765)) (lf 131407277777063) (lf 3162395)) (node (node (lf 15100813471) (lf 131953073455150) (lf 15100813471) (lf 15100813471)) (node (lf 9445602264933327044768) (lf 10335420442) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13503516619794991923246) (lf 3277149)) (node (node (lf 7315365933) (lf 1117024661869101120) (lf 7315365933) (lf 7315365933)) (node (lf 184724396580942) (lf 140752387571806) (lf 184724396580942) (lf 184724396580942)) (lf 2040055) (lf 116557897359444))) (node (node (node (lf 1543577607) (lf 1035935128356700206) (lf 1543577607) (lf 1543577607)) (node (lf 1515687) (lf 6493884492663606050824) (lf 1515687) (lf 1515687)) (node (lf 6510338081) (lf 130849266335812) (lf 6510338081) (lf 6510338081)) (lf 70927023841345)) (node (node (lf 10805780617) (lf 1035951072684589152) (lf 10805780617) (lf 10805780617)) (node (lf 16980091061) (lf 792710504794947596) (lf 16980091061) (lf 16980091061)) (lf 136904835916005) (lf 3195179)) (node (node (lf 6778363945) (lf 131956831551590) (lf 6778363945) (lf 6778363945)) (node (lf 127008023060679) (lf 103365904662576) (lf 127008023060679) (lf 127008023060679)) (lf 132507192074417) (lf 3244397)) (node (node (lf 103365905588364) (lf 1117024664419237990) (lf 103365905588364) (lf 103365905588364)) (node (lf 1108007568553853078) (lf 792721500716531744) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8523849851) (lf 878296495538143256))) (node (node (node (lf 110512261177481) (lf 878307492936286266) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120705081) (lf 129751499767816) (lf 8120705081) (lf 8120705081)) (node (lf 141302345474209) (lf 8707854103567829532742) (lf 141302345474209) (lf 141302345474209)) (lf 141304358904033)) (node (node (lf 1810587) (lf 1135033563021803622) (lf 1810587) (lf 1810587)) (node (lf 12819325103) (lf 999876089398984716) (lf 12819325103) (lf 12819325103)) (lf 132506789159081) (lf 3440955)) (node (node (lf 1384489) (lf 8264916056523206393896) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 129754989428796) (lf 876635) (lf 876635)) (lf 2056419) (lf 3449251)) (node (node (lf 1071961176731410598) (lf 1153019920293822476) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869907) (lf 999887084515360800) (lf 6241869907) (lf 6241869907)) (lf 70926889492541) (lf 109964250300446))) (node (node (node (lf 7527046280383705464964) (lf 1116998270033264704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9224227824150620029082) (lf 1071931485487497224) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 1153051255569743952) (lf 7315693637) (lf 7315693637)) (lf 9482770506746634698944)) (node (node (lf 122606352326811) (lf 774711504548495400) (lf 122606352326811) (lf 122606352326811)) (node (lf 96718788228421268288241696) (lf 1152998479011381260) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1639370194860933164) (lf 3342661)) (node (node (lf 8560118009301034123400) (lf 9150422825756193669166) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14832738445) (lf 130855172161606) (lf 14832738445) (lf 14832738445)) (lf 7852433461) (lf 107212585435160)) (node (node (lf 132503030849705) (lf 14899634270) (lf 132503030849705) (lf 132503030849705)) (node (lf 1567305453124927572) (lf 999895880608284720) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 141304224653501) (lf 878307491728326696)))) (node (node (node (node (lf 7158066364012550996100) (lf 1026927928967725100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 483379) (lf 135805256138820) (lf 483379) (lf 483379)) (node (lf 140202699579551) (lf 1153024867290349628) (lf 140202699579551) (lf 140202699579551)) (lf 141304358756543)) (node (node (lf 5838675991) (lf 131955624009812) (lf 5838675991) (lf 5838675991)) (node (lf 12685107381) (lf 129751768203276) (lf 12685107381) (lf 12685107381)) (lf 9076870068535266394310) (lf 3293467)) (node (node (lf 12953329817) (lf 131953878761530) (lf 12953329817) (lf 12953329817)) (node (lf 581699) (lf 130852219371546) (lf 581699) (lf 581699)) (lf 140203907735727) (lf 3211615)) (node (node (lf 7315267629) (lf 131956697792612) (lf 7315267629) (lf 7315267629)) (node (lf 14698586323) (lf 130857722298476) (lf 14698586323) (lf 14698586323)) (lf 2039929) (lf 123158389719136))) (node (node (node (lf 13355786375) (lf 1144021519413788718) (lf 13355786375) (lf 13355786375)) (node (lf 1466535) (lf 8781280757807751200776) (lf 1466535) (lf 1466535)) (node (lf 6510321745) (lf 1062970465587003460) (lf 6510321745) (lf 6510321745)) (lf 70926889590881)) (node (node (lf 828750302635278472) (lf 1117015865977405536) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362592315) (lf 8191147079233580695564) (lf 4362592315) (lf 4362592315)) (lf 132506789404873) (lf 3178801)) (node (node (lf 1315106069726691332) (lf 6862963498122637312024) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 128106595147913) (lf 120958090969136) (lf 128106595147913) (lf 128106595147913)) (lf 141303419347121) (lf 3211631)) (node (node (lf 129754989961356) (lf 12013600776) (lf 129754989961356) (lf 129754989961356)) (node (lf 5839167513) (lf 8781442900588476366880) (lf 5839167513) (lf 5839167513)) (lf 16980599019) (lf 109964250251288))) (node (node (node (lf 7379454313395251101828) (lf 131954483085370) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416622745) (lf 720650711733633032) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668512) (lf 9445795924111591833670) (lf 140752589668512) (lf 140752589668512)) (lf 141304224751841)) (node (node (lf 1548449) (lf 139654084452478) (lf 1548449) (lf 1548449)) (node (lf 17114325167) (lf 891789697402585100) (lf 17114325167) (lf 17114325167)) (lf 9150666052578913616040) (lf 3309885)) (node (node (lf 7046766601) (lf 1026930677478359080) (lf 7046766601) (lf 7046766601)) (node (lf 1925325) (lf 655428) (lf 1925325) (lf 1925325)) (lf 1859763) (lf 3375485)) (node (node (lf 35737416622125) (lf 16577200160) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832853203) (lf 9445723845626832846880) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672658419772) (lf 1035935127282958366))) (node (node (node (lf 97317584773257) (lf 1144019867797536832) (lf 97317584773257) (lf 97317584773257)) (node (lf 35738222026805) (lf 8781641045777941495816) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008067021611234) (lf 9445777922907221852254) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3318163)) (node (node (lf 855771900802187414) (lf 109962438246440) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197744801) (lf 9445723834631716569100) (lf 141300197744801) (lf 141300197744801)) (lf 139104396091621) (lf 3195211)) (node (node (lf 163834346455084) (lf 9150593962542034059310) (lf 163834346455084) (lf 163834346455084)) (node (lf 6376005711) (lf 15570108496) (lf 6376005711) (lf 6376005711)) (lf 16712114357) (lf 107213659177000)) (node (node (lf 106114751766697) (lf 15973376110) (lf 106114751766697) (lf 106114751766697)) (node (lf 139103322218709) (lf 8117459201921619902512) (lf 139103322218709) (lf 139103322218709)) (lf 139104664395965) (lf 1008913530189774888))))) (node (node (node (node (node (lf 548883) (lf 1135014319756378152) (lf 548883) (lf 548883)) (node (lf 132503030833297) (lf 135801497747504) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826911) (lf 1044931877553176624) (lf 1826911) (lf 1826911)) (lf 9445872513899808129212)) (node (node (lf 96767761850504) (lf 125357748936804) (lf 96767761850504) (lf 96767761850504)) (node (lf 68723570860077) (lf 9445804897225986129928) (lf 68723570860077) (lf 68723570860077)) (lf 1892455) (lf 3326217)) (node (node (lf 35736342749209) (lf 864785696119324716) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197695665) (lf 9445777877827245113356) (lf 141300197695665) (lf 141300197695665)) (lf 9298240007368016167084) (lf 3244369)) (node (node (lf 4094042157) (lf 1080987067951611956) (lf 4094042157) (lf 4094042157)) (node (lf 14966972615) (lf 127558113624156) (lf 14966972615) (lf 14966972615)) (lf 16443547829) (lf 107214464483380))) (node (node (node (lf 106501) (lf 1144021519279570988) (lf 106501) (lf 106501)) (node (lf 1482805) (lf 1153030368271532102) (lf 1482805) (lf 1482805)) (node (lf 1843297) (lf 999907975236206660) (lf 1843297) (lf 1843297)) (lf 9445881521099734106302)) (node (node (lf 14429708439) (lf 1026938375871692886) (lf 14429708439) (lf 14429708439)) (node (lf 12953559221) (lf 8559982881516640485388) (lf 12953559221) (lf 12953559221)) (lf 66527500755045) (lf 3178789)) (node (node (lf 106113677861009) (lf 1135012668878323776) (lf 106113677861009) (lf 106113677861009)) (node (lf 1459212463387459588) (lf 10738073632) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 9372026984762365821102) (lf 3539301)) (node (node (lf 7315365933) (lf 9150593984532266614870) (lf 7315365933) (lf 7315365933)) (node (lf 1761367) (lf 84667764604954) (lf 1761367) (lf 1761367)) (lf 141303956185273) (lf 136349106659448))) (node (node (node (lf 1188972292462395396) (lf 1008913530995081268) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1368215) (lf 103363220307976) (lf 1368215) (lf 1368215)) (node (lf 70925010313249) (lf 1071984262045827140) (lf 70925010313249) (lf 70925010313249)) (lf 141304359002361)) (node (node (lf 12550660251) (lf 1035953271707844708) (lf 12550660251) (lf 12550660251)) (node (lf 4228341791) (lf 7305757406889440149516) (lf 4228341791) (lf 4228341791)) (lf 132506789388489) (lf 3391797)) (node (node (lf 6912598055) (lf 9150539907251877609496) (lf 6912598055) (lf 6912598055)) (node (lf 127556839325832) (lf 140749300564016) (lf 127556839325832) (lf 127556839325832)) (lf 1153054011731804336) (lf 3359091)) (node (node (lf 11142328850567662002214) (lf 9395658764) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6510256153) (lf 999887084515262496) (lf 6510256153) (lf 6510256153)) (lf 17114816699) (lf 1035935126880305176))) (node (node (node (lf 1269899) (lf 954870336271843392) (lf 1269899) (lf 1269899)) (node (lf 16711622825) (lf 990866690986770440) (lf 16711622825) (lf 16711622825)) (node (lf 8634112179769926238370) (lf 1071977664975962192) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141303956250849)) (node (node (lf 1548429) (lf 756688309945958424) (lf 1548429) (lf 1548429)) (node (lf 35738222010417) (lf 8781541968785162420236) (lf 35738222010417) (lf 35738222010417)) (lf 893035) (lf 3522881)) (node (node (lf 128105521225897) (lf 1117024660258488360) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695883) (lf 15972810820) (lf 1695883) (lf 1695883)) (lf 8121131109) (lf 3383707)) (node (node (lf 1369129474381430828) (lf 2023492) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14967070875) (lf 9445795903220870905888) (lf 14967070875) (lf 14967070875)) (lf 139105067180253) (lf 1144001176099864606)))) (node (node (node (node (lf 1138823) (lf 837764098019508268) (lf 1138823) (lf 1138823)) (node (lf 132504104607889) (lf 1062952878165819452) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825364418591) (lf 8560289146082511536176) (lf 69825364418591) (lf 69825364418591)) (lf 70927023726687)) (node (node (lf 1482905) (lf 138551888011388) (lf 1482905) (lf 1482905)) (node (lf 11658900736126696767532) (lf 103363488743436) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 131407277777123) (lf 3260685)) (node (node (lf 1297089473536073758) (lf 810743600102408238) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 9445602264933595545776) (lf 96767358402586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9298240007367613317292) (lf 3227993)) (node (node (lf 368653) (lf 1008916280579457088) (lf 368653) (lf 368653)) (node (lf 184724396580942) (lf 127558247841886) (lf 184724396580942) (lf 184724396580942)) (lf 1040503) (lf 107215269789760))) (node (node (node (lf 1122437) (lf 963877534318641198) (lf 1122437) (lf 1122437)) (node (lf 93696104730989123072213014) (lf 1153057309863182440) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690051105) (lf 120952453726276) (lf 53332690051105) (lf 53332690051105)) (lf 2105473)) (node (node (lf 10805780631) (lf 1135024766928781398) (lf 10805780631) (lf 10805780631)) (node (lf 16980123837) (lf 8117288045344570212364) (lf 16980123837) (lf 16980123837)) (lf 1621353597059760168) (lf 3326245)) (node (node (lf 15235080355) (lf 131956428898400) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511682) (lf 129753110380576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 141303419363565) (lf 3309929)) (node (node (lf 130304812916909) (lf 1144046261780856928) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609976533143) (lf 1044919782925271066) (lf 122609976533143) (lf 122609976533143)) (lf 1121531563521933496) (lf 139647641542782))) (node (node (node (lf 110512261111943) (lf 1116999922052169780) (lf 110512261111943) (lf 110512261111943)) (node (lf 8120639541) (lf 120955406614536) (lf 8120639541) (lf 8120639541)) (node (lf 141302345490653) (lf 1062958370958999622) (lf 141302345490653) (lf 141302345490653)) (lf 141304358969585)) (node (node (lf 12684894363) (lf 1144039662764933220) (lf 12684894363) (lf 12684894363)) (node (lf 12953575599) (lf 891789696731480076) (lf 12953575599) (lf 12953575599)) (lf 128108474212521) (lf 3408183)) (node (node (lf 11745419399) (lf 1080958479172468766) (lf 11745419399) (lf 11745419399)) (node (lf 876623) (lf 120958896275516) (lf 876623) (lf 876623)) (lf 2007267) (lf 3375481)) (node (node (lf 1071961176731410598) (lf 98415686483980) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549291054145634328) (lf 1153009474127560736) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2072701) (lf 1135014318682636312))) (node (node (node (lf 17985536013) (lf 1026927930309902400) (lf 17985536013) (lf 17985536013)) (node (lf 94905178124558541550665754) (lf 990866690986868744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 1153043558988234832) (lf 7315726437) (lf 7315726437)) (lf 9482770506747171700960)) (node (node (lf 990895282853200012) (lf 1026907586123563038) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 70922862469153) (lf 1044912086343876620) (lf 70922862469153) (lf 70922862469153)) (lf 16846282987) (lf 3227973)) (node (node (lf 1044936280432255142) (lf 1080987067414741036) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1794187) (lf 122059079008326) (lf 1794187) (lf 1794187)) (lf 8389566549) (lf 3539327)) (node (node (lf 97318524526737) (lf 2023504) (lf 97318524526737) (lf 97318524526737)) (node (lf 1810525) (lf 891809487940780080) (lf 1810525) (lf 1810525)) (lf 141304224719069) (lf 878300894658461736)))) (node (node (node (node (lf 1597579) (lf 954870334929666092) (lf 1597579) (lf 1597579)) (node (lf 8855301943827497287824) (lf 135804450734148) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123710025162911) (lf 1044938474622844988) (lf 123710025162911) (lf 123710025162911)) (lf 141304358985951)) (node (node (lf 954862087250788484) (lf 1008922877850550356) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106115557187757) (lf 120955675049996) (lf 106115557187757) (lf 106115557187757)) (lf 128108608413863) (lf 3195163)) (node (node (lf 106113677910169) (lf 864790094165835828) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602263833815416992) (lf 120956614574106) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 13503584176538449985582) (lf 3293533)) (node (node (lf 7315234829) (lf 1135039060378615872) (lf 7315234829) (lf 7315234829)) (node (lf 22549364817) (lf 129757942218856) (lf 22549364817) (lf 22549364817)) (lf 2089207) (lf 117657408987222))) (node (node (node (lf 4764803079) (lf 131954482987054) (lf 4764803079) (lf 4764803079)) (node (lf 1515671) (lf 6936606350433440595976) (lf 1515671) (lf 1515671)) (node (lf 70925010329681) (lf 140746078945348) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808609)) (node (node (lf 12416458905) (lf 131956428505155) (lf 12416458905) (lf 12416458905)) (node (lf 16980091053) (lf 7305703363693911605260) (lf 16980091053) (lf 16980091053)) (lf 128108608659657) (lf 3309867)) (node (node (lf 6778429481) (lf 136355549151352) (lf 6778429481) (lf 6778429481)) (node (lf 7896134315035445444742) (lf 11811717168) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 141303419363505) (lf 3260781)) (node (node (lf 129754989985965) (lf 1135043461646352504) (lf 129754989985965) (lf 129754989985965)) (node (lf 9076798001593970114710) (lf 8117360113933724549152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615675) (lf 878297595049787416))) (node (node (node (lf 110512261243017) (lf 109964250529850) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639529) (lf 130851011411976) (lf 8120639529) (lf 8120639529)) (node (lf 140752589668572) (lf 9445723866517553774662) (lf 140752589668572) (lf 140752589668572)) (lf 141304358904001)) (node (node (lf 12684845197) (lf 1144040762276560998) (lf 12684845197) (lf 12684845197)) (node (lf 12819325087) (lf 1044912086343778316) (lf 12819325087) (lf 12819325087)) (lf 136904835670185) (lf 3522875)) (node (node (lf 3288670217) (lf 1080958479843557416) (lf 3288670217) (lf 3288670217)) (node (lf 1486246157188972610) (lf 130854501072956) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2056403) (lf 3473785)) (node (node (lf 130854635823270) (lf 1153057303689166860) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241869851) (lf 1044923081460154400) (lf 6241869851) (lf 6241869851)) (lf 70926889361469) (lf 963877533244899358))) (node (node (node (lf 88520417976457) (lf 1116999922857476160) (lf 88520417976457) (lf 88520417976457)) (node (lf 1126003273486450842) (lf 8191345235418162102280) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 107598678076773038304280644) (lf 1153052355081388112) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 9482770504547611443392)) (node (node (lf 122606352326807) (lf 810740301567524904) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115691421857) (lf 8191345237617185357836) (lf 106115691421857) (lf 106115691421857)) (lf 1639378441399517228) (lf 3162439)) (node (node (lf 1044936280432255112) (lf 9298023799943902789678) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 15906480269) (lf 140750776959046) (lf 15906480269) (lf 15906480269)) (lf 16980582645) (lf 86871083409438)) (node (node (lf 106114751783057) (lf 15570722920) (lf 106114751783057) (lf 106114751783057)) (node (lf 1567320846489067610) (lf 1044931877553078320) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 141304224522429) (lf 109964250382376)))) (node (node (node (node (lf 1089541) (lf 1035935128222482476) (lf 1089541) (lf 1089541)) (node (lf 1482931) (lf 129754385449028) (lf 1482931) (lf 1482931)) (node (lf 9371954918371161194702) (lf 8707755018878469062716) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140204578824415)) (node (node (lf 5838725143) (lf 1117009268907638868) (lf 5838725143) (lf 5838725143)) (node (lf 12685107373) (lf 130851279847436) (lf 12685107373) (lf 12685107373)) (lf 9076870068535266394278) (lf 3178785)) (node (node (lf 15100813465) (lf 109964048859200) (lf 15100813465) (lf 15100813465)) (node (lf 1630403) (lf 96767761055776) (lf 1630403) (lf 1630403)) (lf 140203773452463) (lf 3244383)) (node (node (lf 33538393350157) (lf 136355549610104) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698602707) (lf 140753327095916) (lf 14698602707) (lf 14698602707)) (lf 8658034793) (lf 125357412974692))) (node (node (node (lf 13355901063) (lf 878304193998700596) (lf 13355901063) (lf 13355901063)) (node (lf 1466519) (lf 9445363544462503018504) (lf 1466519) (lf 1466519)) (node (lf 8657838173) (lf 1071977664975962180) (lf 8657838173) (lf 8657838173)) (lf 70926889590849)) (node (node (lf 1269787) (lf 1135030260728823904) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 8560081960708442816524) (lf 4362592303) (lf 4362592303)) (lf 132506789404841) (lf 3211569)) (node (node (lf 1315106070263595012) (lf 1080958478769815576) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 15570903238) (lf 122057602613296) (lf 15570903238) (lf 15570903238)) (lf 141303419314353) (lf 3285391)) (node (node (lf 1062952877965025420) (lf 16577003528) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120967255) (lf 846764695439769632) (lf 8120967255) (lf 8120967255)) (lf 16980599003) (lf 954870333587488792))) (node (node (node (lf 7379454317793297612932) (lf 1116999922454822970) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16711622837) (lf 792708306576998408) (lf 16711622837) (lf 16711622837)) (node (lf 140752589652128) (lf 9445804931310846591046) (lf 140752589652128) (lf 140752589652128)) (lf 141304224751809)) (node (node (lf 1810593) (lf 1135043458626453624) (lf 1810593) (lf 1810593)) (node (lf 17114325151) (lf 8117459182130410602508) (lf 17114325151) (lf 17114325151)) (lf 1925227) (lf 3350935)) (node (node (lf 89464347826477860678582280) (lf 131954818482216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679499) (lf 14764703812) (lf 1679499) (lf 1679499)) (lf 1728691) (lf 3391869)) (node (node (lf 35737416622121) (lf 12013928496) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846135515) (lf 8781650066171335786528) (lf 16846135515) (lf 16846135515)) (lf 114852675792889672658288700) (lf 131954482855966))) (node (node (node (lf 792721505079361672) (lf 1144021520621748288) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35738222026797) (lf 9445723832432693313544) (lf 35738222026797) (lf 35738222026797)) (node (lf 129757943210210) (lf 9445795942803289505896) (lf 129757943210210) (lf 129757943210210)) (lf 3547567)) (node (node (lf 999887088878043286) (lf 1008898685172187176) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 141300197728441) (lf 8560289126291302236172) (lf 141300197728441) (lf 141300197728441)) (lf 132507057823917) (lf 3293515)) (node (node (lf 1342130966965370924) (lf 1135039059170656302) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449747535) (lf 15838576720) (lf 7449747535) (lf 7449747535)) (lf 16980549861) (lf 94567664803884)) (node (node (lf 97318390276241) (lf 846775146974248992) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101305045) (lf 8191246178216592326704) (lf 15101305045) (lf 15101305045)) (lf 139104127525053) (lf 1026927928699289640))))))
set_option maxRecDepth 524288 in
private def p24218 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f63ad87328143028408282a31a0a15a40bb8065010a0414033836f01fe0d9c20f80a701fa0b5c15d84070f361e343d78789021a163c2dc86e10ee505de31786e302ed15a60828065010a04243d585690546019c08280ff082e34140508755168e19743d38d130ee51d563178cdf0dc71654651456981421ebc151810500ce028c07e82d70f1216e42c781090f560aec12280ff080e15a4370c6130eca1d9c3708cf88ad318bc45f8cde8547028408482a30ad21b8c68688788dc72d1c084810506de0d9c3718b0f084a1d5467587ae8eab041431c8ceb0b361d543d388bf0f551b8e08287e70fca18e43f08595117e223a2b4c2a3168e02841b7836708462c3c3ec87d10c761f9a151c0a106de0d9c151842307e10a8e08280651a1e34443178109020a019c032808507e21ddc3d5844f058203bc151865d0122023c13d87890f4e1e543c282550ad2320c371821a9a230414447c065010a1d523e6c7cd10f10286084810500ca028404287ab0c96343203fc7ab00fe223a050c10500ca02140504d0d820a341e200845e917f09a4651407f80ca014c03f479780ce0b4405380fc8aeb134c68140a181421e321afc2d30cae0c52084c575020a0194042879b117e0d7c084877286bf02441af43f1820a019c07f8d0682130194082808500ce04243bb82d101fa029c1e0879686bf15d40328105010a1e6c2e7836f06be10143ca83f10896300a45fc57500ca0414042879b0f1a190405088bf021a34343b94575820a01942ba8d0f1a22041418980eb08bd344e1e187969a2315d408280651a1e19b40828065010a1e8a137c21d04dd343e042878c9a0b019c461c237046603f22bac10500ca34145a386350aea230c04287ae8aeb15d43bb4d058c5e15d4682810500ce01940428777118603fc20387af0b1e16d468782c30c261dcc3b282530ece1b84077827b05e5343e0828d0d80ce028c07e82bb01fe101c3d78cf90b1e16d43098d0b8dc234263b387648aeb3414082806700ca03c41608d090c5e02143aa80ef04f6023c04887850f2a09342ba821b0dc60bca684cd05020a117a682c10500ca3414684844f010a2d1c3aa86350c7e1e8c3d787a70b2e330c26887909a133414683cb0f0eef04140328776961f2cfc03380f3161d3416082806700ca230c07f844f010a2d1c31a87ae9a07165413385aa9a03090c18a4cff824a0c4a67ec121062533ee676806c99f3019c051808f01fa1e1416b82d10f12320c3c646ed8eb61bb267bc73506511dde042877699eb324c3444cef863600a4677806a90eb135c43a4cf3814e0e6e1cd83b299e30c6c0368cef864e33b634986df0de933ae032808499d31c6c3ac8702814304140338017002a002c0078367117e03fc20e82df01fa02843cd810d0ee522fe3bb810b0f351d563bb81070ee51b263aa86c88f9b22fc08687cc99cf05240e6823302dd3396106808499c712fc66e4ce188c211da66fc78d0f4e18e43d74cdd8296128266dc4790ac1040e081821a936f165413389b699b3165426685aa90fb16544db486b8b2a099c2bb84d30b551b2e16e85248cff0984169820b061d05de0bb886b10f908a633f86ca8437086c1144cd78b2e16ec31249958802049403380651329335610381b899a71d9c3a748c380ce106407f487d90fa190c46146e58dca1d4e3aa875299a315fc302486b8c6e18e44354ccf8a3a0742666c5bb0c05040e363875081ff03fc12181029997081c2a44cc98aaa1802663c5830c091b9e33f86e68e5b1d143964cc58b2a15e466282350b551d1e2ca857d04be16aa340c6810e8e152a662c46309411b8e37186c78ec21b1a4dcc5c70c511b3634086cd045d1ac63aa86b08e531d9c39449b78aee16aa4cac2af01dd2536153809685e31b84178494b8442165c2e385608457087c115494997f2174c5f94947831e0644560460b832e139c27b41d38b76189a0e8c1d10482074a303c60b0a9a181a2a7c2210b8209da242c22104e111fe2ca8948862f11fc2a7848486270c5c119831291c326544db863513710c1e2c2847c85f70c1c17d824a8e5f1bcc257867d8cfa1cba39ac7350ddf1d3437746d184820c3a35dc2650b61071e0e3822f0d761d543684339863e0ce245dc59510eb099c2d8417791c222ec31d887482e305c411a81768843099c2d740a181460284210836f003925164a2894712960ee44a64cc384d216c24a4c2690b5d25164a18949077625124a1c3bf078a250a660c5790b5132fe345875b0d7d32f63ac86b28cf701b4346867b0dde0ca265dc46d09e932e63478cb78e7e1c5265ac31b08ea00ac1944cb382ba04f2658c02302ba011a657c67d0d6d04fe015831b065204fc656c6f30d5b1c843564cab87c6158235ac75b0d6932a61f38370991f009c647806c994f00dc0234ca589d207140be4ca38aee16b2650c02b02b2327e238813c993b098c18a4c9b8ec21d2237bc7590ded326627384f48d8b08bc36287670d99325e35987590d113256059824a99271d6434a4c918e721c843484c8f827a1a34355c74d0d55323623784f499170fc42b785de99130e2c294427585b2171c13a451f8b2e147c4dac1510945259e4da84a912cd321e0ff8c8580e606fa0b1c16702c6092a4d4c5910b2626a24bac2bd057e25d2641c24d04fa0bca640c4610915250612682531281) (q (ReplayFast.packedGroup 6 0x119e19184668263088c098407580ca01d21d8c59b07610ede2cd83b6876b166c1da486b8cb621aa4d4c58d1351355e2cf84b09aab1bb4341468b8d161a0a69bc31b1a6d0f7e1c4837087bb0f7c1ee47418e421d026a9c60f0a2d354623784fa9a6f00a40d48d369a9700e46a5468b8eb61a2c6a7c1a900d9353617c81cb042d352e01d824a9a93009c03546e18e6a13d2030c02900c11a1e010806080c71b7c34340618dc201aa004c0610012018a6a3c5d907ed326e01b87368d9f08bc2a58c9b0d9d0f761ee85608cf700a433d4c4b98960e041c18c6c8d3b32bc34e46978eb61a5a691c75b0d153076190837095cb30542e98c1c84eb088413a49ef90da21fc31b88768e2b1c5439f86f0932b0f1c1fc49738b8a18a2447c5d909ed1d260dd89728e7300bc02c4737815a0112350c7eb1026077c405434b80e61e3a184c34b06f62d34350834b06f62dfc184837b07022dec07a8b1501e206841a7834d0e6e1ce45bc473786f60e045bd80e301ea2c5407881a10e6e2a52184c34b06f62dfc1c18b8107022dec350830901b62a52184c1a1069e0c240d58b7886130de41a78d1d06122e0a39cc5d9111d1cde1a689948db71a7435bc7210d6e0602350c34b06f61a845a646c38e92152a350c34b06f62dfc36186a106960dec1a781a10e720ba45bc85d909ee1cdc39f86db051e03441bd8d228e732b941a546c38d420d2c1bd834f152a2de40d58b7e8d430d2c1bd8b7f06961a8436189ef15ca0ba41bd834f03422e0c2ea84f70e6e1cfc36d87389a4709b458a4ae586f62c9a4f7c34b0d420e041bd844f16f51b0e1bd81d90d86113c1898b7f164e02145c182e90baa100449346c387020dec5bd46a186960dec1a786a10d862dfc5938b8303420ba42ea84f70e6e1cfc36d837b0e730a3c13680d916291b0e1bd834f152a2dfc5c181a30613175418446a186960dec5bf80e9069e068435084f70e721c84348834b06f601bc54a46a186960e0c1c0837b06f2173c35083750d851a862e7834b07060e041bd83790d421b0e4f78b7b17020f6c57246a18b9e06841c1838106f60de41ae8b7b152a2e045ae861900de1a843488b7d0e4214cc3618d229a8b11041fa4d43815a00021a5c34b169535061a683a3072e0fd469fc7130e0934ee38287668e671ccc3ad87049a4719d469185268d0b00a4025cd0d00d901263a686850003012c000804899ef0e8c6774c9184860c32627ccbb08da33da350c34f005232ec34fcc9100e109ce110827286970d2c5b546958d2a1d6434f434b8d4234ec1be834b16dd1a9636f86a486970d2c1ba837f0d42173c1bc83db189e2dca1cdc59b073534f624285cc86971a841a58d3b96e617645b64d3985d2043a1a5c0df069633ce5b58c5986fa2dba628c25906190d2e5b58b7306fe0f6c1a586a10b9e0de4627c5d513d62dd45bb844f15cb347430c840519e6107a1a5cae5069e31446278ae506960df45708c59184e00a469bc4750cf53146572834f1a6e313e6278add18a2308a69bcb730d4217541bf835d15ca0de41a78b2515262d6c5ba8b7705d201bc30c86910e421ce43618cbb03ce2dc40e08d3698a301bc34887210e7211d427a4c4b98b631441c28c4a98b70dfc1be8c5a9a6f14cc2934d35831613da3f2c4530fc9188e31184229a6718642934d318b8209ca697c3230ac11a863508b6a8db31d6c36c4d2d84c60c32695c42d07ed34a665e87309a4f02d402d4d2383820b840f34d15838205f260fc73f0db52b960d0819f15c921e6136828e8d271b7c34946a1869e307c68a8b73169613dc39887590d2a1a84592837d16de03d458980f1069a21e2350c2e90e661d6c35080f11a451a8e39f86a2911f223c27b4d258d7e079a359c6b30eb21af2447c88f0e611c4e3ad87129a47112c0874d1586fe307c1be8379069e0d3468a8b7516e62dbc5bb8d1d09ee2db439b873f0e2a10f41fb43b38b360eca690c7051a3f112c1cb4d1d87b618642278422983f061c0c58c1e9a37110c1cb4d19889a0e5a68bc44d19bd34561a78b7309ee1ccc3ad87051a21344e0108cd29a2311241cb4d0d8d261b7c38683969a0b00840364cf983d233ae3ca870a99bf1c141cb4cd3869e1f42651c59b0b2e1092641c59b0b2e107a397c72f065116962d28560961f008402349b986f62d6a34dc73f0d3526560378689111f1d6434a887984da030a43ac44b15551f9e2258bc48fcb186421145f1887a2a5a2f2c5e50be215823f0c15703c91f463e8806c835717640d5830989ee324403742fd85fa0c2412547d9844a088c00e47d1992213da3e6c43d08962f6a3d7c43d15ed1e9e1be8b608f2f1c8435b817c8f2b1c84361443388661e54218843d18f51e562198c69085231ba219c433089210fc630416b82d602e402f4777828a32023b3c445072d1d9639087388eab165c16c89b88c53165c3144271844209c2380c06d0dc31a4c36f870d072116e638083568b631bb438245ad805215a6036838f05af1a4c36f870c84e30b5c13843f185a60c3a1b7c5950b590d9e2ca887485771d3434242a38b2a099426885b0821316542d840a1836a1dfa03fc10905461eac03f8105055e0c4c15d807f020a193405083f085770a8c03f8109132a1eaa151c10519d502861b7836708461e5c20f407f821204142b480a100fe1f320bbccd30ec9) (ReplayFast.packedGroup 6 0x112c1c74e3388720e3a024c0490d1938c620c82df0c5538be717847108ea2e5a717cb6508de2d8a1a3c20f010a0c4c076845e80af015c26a83469c4b10c41c74bed892607342924acd9c4a2b32560cbed1581357e0128d5f008938b61948e2b8b620e3a022c025008938a6014806c9c4f05644b14e2583462fb2384c47508de2b5a34dc69b0e111aae2978df88d331aac34c43dd88f20f726c3c0291b0d2fb60cd81a517d92b360ce81991599388e23a8b049c4310c470fc37d072938762d883909c3716c41924db78ad636da6e8c02919e10d8e1b68363134f16642cb8520934b00fc19c49a383ce0c243ca8dd0928b251439f89a193420f041de89a49343268c1e389a68e7f0f2439f83c313413866270837f0da5385e3828dde9c2b00b403b805a9c270df470987051c21384e1e9837d06ad384621e838e8a1f00b42874d7b817635ea707c71507f13836193871507e935ee03e8d7a9c17139c0c04e09887a0e8c1c785b1064d36ce014806a8b7f34fc1c9450f86ee36ca283c62b0c4a08cc2a6836e8843135c210435d8a0e0d7428745bd8b7a16fc1b84e0784d202f2164c2c90c2105fe0e2817e9c0b0cf401e81649c0719dc33a857708411a7e013846f0d3d19ee18d867a8c0316ec32586009c03049415383109bff16d43084dfd978a174c5e541d38c920b7428e81d285eb18d416182f499d314643154411871a33a42084dfb869e1c1c1c84df989d6142a6fbc5bb0c5134ae1e98d2a9beb0f6c1c583709be7009c6a74df186fe0e42644c619191137be6e98dde9bdb110c1c64deb89be173c2854d8389d6360c1b84d61889e35826f4c37b08960e3c38380230576326a6f3c37b0896326c653838e9ac30e2c6b04de59ba60e3a6f1c59509b10cc669183310e0a0e3a198c0370d121a3437b82bb008a0f041984de1861608626eec1911bb9377e222838e9bbb139c23784f5027a1abe357873a9bb71c0c1c64d9d804636743ac8ca780c61c32199cca7066537660ae818f191d375e2f984049bab1be43834dd385ae01aa6e8c70b07211a7e34f84f49b9f1d6416b806c9b9b0f5c1ab4ca78952329a627c31b189d372e0128d309b9313ac2934dc78b0e08aa656ccad0651366e0e08524992b0e8c64a42c580560b126a2c02b1b3532b6656813c858b0e8c6a28715064d071e16281c69b8b018c023446388c615826ddc4e7031636ea6e1c02b08ea0caa6e0c02b064d36fe27383569b7b18642904dbb8da61cc427a4db989ce062c0be4c95864e1c5464a4db7849e16826dac71b0bb936ce03c8db1836201d26d7c3b9066135161d18d448263053423281309b5b11d46d243b5814e0ed26d5c3850da536a60c48ca4992b10bc64a46d787b60dc22a5c26f0dae152a6a5c4e902f902e605c8d4a8967149c259852a9b330c7c6cc4da78082092a654c06706e613ac296838b1952360e1918d829b4b138427a4da380523686035868d0dde35926cfc4eb1953019c6544d9d82ba329a0b2c38902c9366e65086ad0de635926ccc4eb07bd36362be8d8c9b2f09840b74d958052066c2388d9380da33b667683289b2317cc28544b18cfa12c26c7c3a9066116e634985b89aff00846bf494389d60e2429689429b1b097c1b74d7f87460c9c37a86931afd362e6918d89831201b26c3c3291ace1bd26aac18f00d92c3e010815d1aca35545874d8587d215826c1c3730a0a30762fc85e707ba30742b04d8185aa1c926bfc1891a0935f635a8ca49af7058402c4d798bda15826bbc3731aeb17cc2824d73804e01c464b8ca49ae3173c2824d6f8d1201c2316c2d90b8e18b266dc47b19b535b627585310a1135ae03b80749ad313ac2968508992b0f4c1fa40bb817632526b3c69300d5359623883289ac716043024d618c32107a654c38b1951357e6aa83289ab7356c0be4d5d82fa34a427a4d5b8d7216e26acc07d02d2085a6a0c0291a630e8c1934d1d89ee0d541fb474d87ce1d32671c6190ce93206059816098b7324c1eb80c5000e1b4a39cc0b50e71312e27386d29287124c29247e5834634123bbc389066d1dc624a81528ec3171c16c827282cb124c19c416182c20594125472f86361cba3afc43d1a811d6e1bd86868eb30dec1c8416b805e05aa3a6c38b0fc9188e1c586228e9716443bb4745830a251a39fc3cb1285184e2c88c80891b1644246448b8b22122a193c31b064d0cae18d832a864b0c6c192432986360ca22d0c58d0b41163e2c786128c23163c308432f863a0cba199c31d06650cc618e83308e4b088469846e998960dec62d46df8716347236bc6e90dad1ae636f86b88d5f1b7c35743578eb60d5a354c75b0d511c863a287248d871d84361471b8ec21d7a36ec7210db91c3e39f87708dff1d3438746f98e9a1be2369c7590da51bf63ac871a8a971d2c2a543578dfa0d5a37dc6ff06ad1b4e37d8356845f1b4c11748bf8b2a22fa151c669054533762cc8cdc99b3166467141d38b2e074a662c26719b112d625a8cc48cff195c33f4cc38b2a330a660c59519811aee2ca86ba8843165421040c980ce032219dc31f067518962cb8624928309544a04279844209e213bc22104ed18b62cb862c8c4f165c31345af8b2a16ba2d5c5950b5516a62ca85a88c57165c31544a18b3212824dac5991369128e2cc84a2893b166424e449f8b32127a19bc31f066d))) (q (ReplayFast.packedGroup 6 0xdfc6ed4d3188560df46984f658e660e326e0c6ed1b8134c61c687050dda00ac6984931862e24c26ddc4751b753d8e0e284e91ab53d8623881851d853d7e0a4816e9ebb3b1c65a4f5b859e0c3a7acc3291eaf1cd427c469581861a547904f5588ea06740ab8ec29ea71a8c3604f5185a618aa712ccb50dde1c1c7124d8f9b1e32d22e4c5c904ed3d3e1368ebc9e9b0cdc19d84930691030e13680c29dbb0e8c21e8edc9e973d143828f498dda372a4aec34912b934d62738d349e8f061c65246bd838a1af27a2c43d072d3d0e0d085d91e83138427b4d1d8342176468e4f3f85d2071479ec18703cd3cee364872b8e5a1d5a361c6c30e561d2a6f3c0251bcd3ce665a8f0f0de53cde1e188aa9e6b0e9404b4f3388ea3b0a715ce2b19693cc630c844f0ced3c5e23a8f169e5f11d446446e1805611d40ce86e09e5b089410f80969e5711146054f29805638226c7c6ef1b1d3c9e3ac8f258b623a4265dc48719753c8e65a86ef0e0e38da70ec1c11e3902c61d48412815332d41bd8e1c811702c404580a89e4303cc69c4f1f996a1bcc6578f1d89ce06440be4f1b8e161d0465d4e63805611c473183289e3316c465a4dfb996a00ac23a819d0dde37ec3704f1789c21b8278ac5b11c413c3678686f29e2710e43e64e638dde398a788c2d5039d1af60c386bc997713a465d4f0f88ea3c363b28c989e1706844474c9983163262784c3d707e93c1e177843b021d3c161eb8ddf1c321c0a694c1c5031634a2209c0f307b2104a35ec2e904da079c65e86bc9a53352c694805a9e0711d40ce84f49e0303f402d4cbb838a1452650c2d106191abe0c884e719761abc6504eff85de07a2725ce4b1c653ade1ba8eb69dfb111c77dc2ed021d36066c080ee9df332e40384ef787ae0fda77ac35b06da142a779c37f07291ade014826d0d6e01c2540c42b08862a02778c1af1ddf17fc1ae4be18856110c5f04eed88e23b0a775c59906753ba60d78e7886670dec01b83329dcf3ad471946d386fa0f643694dab87a613a46d54bad87ae0f4c5d640c387b203cc0614c7b8872113463d4ee580521c02771c3a31ba13b860c0834f071d36161f58d849dbf1c1c7194edd864e3b6e2d883969db30df4704475f9b66348c382875f1bbd3b5e1d183fa9dab0dfc7544ed38a9a15542404ed18b36029c1254de38b32378a767c2591cfd01861bf80609aa70e146a94ecd8afe1202765c60f12753b261948ec78b62387a762c471190100ee03e803a9d8700ac656429183260a42758c37b1bbd1a7e0d4869e9ae706246b940c587ae031239fc0ab0e7d380612c8e009d2300ac6b24e8780463592703c3771d61045e16881168e9b0b0c743448d89521232052c0a51c0d03d607a874c8e9712a43a546e18dc20ca2154c2a91d213b0632e88be9d7f02941cd4cc58af2331275ec4e9030105ae0b5836e9d773ad41c84e7986e639e275cc07d0602086275bc3e107bd3ad62d883288d6f1a4427486b69d6710dc1c94dad83123742640c3290d9716c46f841618d96148202dc19d1b5900ee01d805b1902017201dc03b007202ec0b080089d6306cc03a4d27805e349a757c26906dd3ab6244872e9d5706d46b44ea980523822753c44b1d4b39bc1cb4ea386fa387465a4e3386fa38ca750c3d307ed3a7e2388dd89a5f0c846974e619cc21a326e2c0231b893a760ab80469d3715ec2d44e99863a0f4c1c086d29d2f14941b282df09de3a5620c86289b8b05746ee4d8f8e0e38d26c0c08d019114a66e286f48a470f4c6d54117822e38fa150c2a11b010d9629483650a451d8e1c08d8e8d93159c25682570b41177e2ef86c90ec53a4e2b8821a9177134c45d4e9184b23a3e2c1822a9d1b197c13286e29d17019c590826d16191b26364821a9cf7019c73d4e8985ba18aa743c6351d0b16d42c74e8385aa149a407c80f03de1e22740c4691b0d39fe1688310983f097c2be822a852309b40388291183e1a3a73ec0271bc939ee16a84849cf317fc285479d863e0c8471e479b8f3a1e6c00e4e778c8e1b8a1f8c2650ca60fc223fc57b08fd39d6155831285af0b5c0374e7399d6079a738c3931cdf1c146918e6a9cdb016c26a80589cd7009c6c44d8b8eb2362c3824e6980da348c3828df08bfb17f42b04e6783323942732c36b0a5505fe274817e9cc71c1c68f4e618576350a023c037008e1d6272fc51506a605f272ec03d00b937b6136818098b709b42748c5a9a7f0dfc22185d71bda329e69f83f69833131c18b46db8db60e423a1cad90326306236dc7051a4635221a9c6b90e850d4601e8338808f329c023400786a2001c1a980c504da1b6a062c26d0189396e65c806e9c3f10ac70f4e5986fe0df4621448d828a11842464333804a1c1438187070dda1bdc15d83330651395e1bf83929cab13ac1b98df512e60dc237dc4e7032a09b437d8e53995e382a728c2e903d1393e21783d31a8d39361c98e4b8e6613d2724c1a300d9334e0d18cd29c8f0c9c38a83f29acf0fdc6b387189c77112c0568e3a9baf17d41ae4da787b6113c6eb41c7838e060201fc03f1b4d0b5e16b8758872b11241ca4e4580f20d02721c1890d0939060d2806e9a1b11346868db287bf0c7c1ef46cf88c21b3a71fc263062138f605283b29c77000415d8707072d32f665e817a9bab37541c84e3984060c4a71bc37b1c6b) (q (ReplayFast.packedGroup 6 0x3e9a209c7331b4903061d480f308260f6438e871f0d2e1be426d80c0842706b41094a8180563b122d8c44b0b611b2e3658cb494ff00ac78b4a7786460d641b5850b1d9a14224fcc133109927ce0c68ac6871b11341c649eb88e23ab24dfce910dde3b7a486c37f06fa2c023f8c50b06ba13b424045fd992e352a2f5c5eb0bf91dce2228c7a8ec7111c63047378562025a36bcda3002513765c98e0516dd136e00287628433084411a8218866b3a041ae4291983e025a10cc23303ad02be5408a77086e29fa009c18f0432004c05782911dc62e1a148c219031e004c057802916fa03ac5a980df165a01b43488caf01aa2c6c12fc26d1f1e04461a78180816f05a429d81af1d7102be0578dd107462de405b8b291f1e0cd41bd8b8b1c0a2db205bcdd1074600a403686890dee05a4017807d016a397402c8b6d00660dec6d785ac815f00a4036868d0dde0ca423481690a76037c77880d5005201b469187050d12324c05b80af04be044426d84dc84bf2c9c7bb8b2a816f0dcc014806d0d1a1bbc19484691bc61a4465783db016e097c26d84dd13da2c545c0826d09d60e2c2828d830b9e153c3f8813705211376014806d0d2232bc7c7834f06f613747028ded162513766f68b1c89b70cd435b8b14866b0dfc7c7425f969a3e3c1a7837906fe0dec4868b4a816f00a40368d230e0a1a446578b2716422c3419a8f7d04da2cc40e0818109d60e2c293834f0c320e5459940138052063c0098a5316fa01b434686ef065211a4691870513f227dc10c80691b963ddc05b8349170e2e3c5b8837307b60e1c06f8b2d0102112c7c787911f460dfc6c18b9883d700a477c81678bae34aa088cb7b01862c52057cb4d164238cc5a840a593d227ac2b04013815e086429d818f005201b46e886910d1a0e8c65782bb0026293c5bc8c9b1f1e2db41a7837906fe136c5c540138052063c036868d0dde0ca423482bb00d202bc0828081043214ec1b98ef1002629345a680ad0e6e326c0198b6b02ce0c7c5c084eb09260e246b681eb1e9a14140b08521014a17cc3b98e54802708641b98069015e0414040818f1eee3e3c1bc837f06f6004c1a08b7516de1e4c3c884eb0dad004e0c780af1f1e0dfc7bb821906e600a4036868d0dde0ca42348dd1074201a408280810a7604444df89bd14a2295c1ed84dd09d635b40f58d9904be09a4009800b012d04460c78f8f069e112c014806d043214ec346868f0d460aec3488caf015a350c0aa811105c2345410b490d96ae136e27584931b3605f2057c2190a76063c014806900da374434683a30dde0ca423480af13ba2c9c59480811486276c7bb80b706e63bc45958b2516420f6c1c38335166213ac6548d830a0a153c7458788866b1adc06a8b0c815f063c6e883a3043202bc198c0df16f107ae24983890a4a07ac26c41678d6e3dfa057c02900da37441d180af01be293c5b680b786f60cc2057cf77005201b434682bb1ba20e8c06f8a4f13e227cc5c280af02aa059c00084dd078e2e2c1bf85ac815f037c6e883a31eee2e140658b17070e27cc4f8802900da1a34377832908d2348c38283a10a7602bc05b833501ba136c26e86b7171513761c3853b09d6124c4868161007d02de26c80b70926114c7cf4335805201b469187051ba214ec2d38f9f01ba13ac24984db0a4a07047be40b789b20cd426e40af81962c5c1c389f313e200a4036868d0dde0ca42348d230e0a374429d80b7015e24345c58f9f1bae1adc26d4dd7835e375a486c53b09d6124c0e4852491d30b3410b42198432063c69b8b971ba234dc5bf88e90b5a2dfc1d1844b1712037c59748e986fe0dec5ce8e0516e5086669b8b97031e00a4038868d0dde0c9c1948d230e0a0aec69b8a5500d22dfc7ce8f9b165e02046a18155026e08640de80eb07462e2210cc219120a0a9c60f808f121a0f244744f9b9a6e00a4038868d0dde037c7cd4fa78e0a38d27d2c5d707f50cde19e83369a4f02d401780091a4e01627d1c531071a0dfc5cc4edb9db60ca27d0c5ff06e614327cfcb8b1de62e327cec5351be22e727cdcb891b962952777c53b1ddd02e6017805d017200227cbc68d0dde32d20e4c1c91f2d3e6618182189f2f072c1254f6f843e3dba7cac65d1b193e4e18182109f2337441e385ac9f1f112c2d64f8d8e0e34427c5c30b0a7e35626b7cdab1add0cce19987589f1317547a04f878e1637c27acc4751eb116e627085b8807f00fc1d7833a9f0b03545d8468588921a126c9c6ef0e0e3bca4a2c4691b250cd619a89448c1717543054f838b2a165c33b4d27807a0cfa4d2ce2f0cf50d9603e833d007a349a0b2c53f0712124c0b289a506ca058a0b2c53f02c93e066c280c89cbb0cf472e461b9dc629ba26dc3a3169d05961c4849302ca136c4d280410b4e092c1b2c1cb0c360d927bfc0d516293df61368cbd1add3c1e0798f0699e300a420283a119e116c674885b11cad3dee0148dce98e33654638404982ae01247354f7583463dd2058c43501613a862178ea09ef311247214f7786fa10c42d64d2180da1c966918d2085370b3414d87249eeb11d433d4f738afe120a28ac37f0a293dc61bf8ee49edf0964125436386c6328a7b6c3a31c1e372a311c45107b6188a7b5cd29180505fe136817e8a2b138428a4f698e06387a74ec0251d393d9e1d984249bb7) (ReplayFast.packedGroup 6 0x1f6622287d8932b0f5c4ca8ef69a7700946768d048b5316a466085770a09348635a81c51b71002619f80088b87170c31247d987461f647044cef88ca0e846774cb3863636aa5f1ce0516712f262b58db7132736d43a8498988ea11bc61d469d84da030c34e8e0a81830e0406048e991d22f2220bc98904fa264a1dac4170769156e2ad855507d91cee0118cb289f3139c39d84f8979711d44748be2936300ac7ac49658a9a155424149639362258c2538964936312b425589b091d311bc2388bca85ab121416a88e88e77060439d49c383021c624ddc15d1dd9266670c8dda8827104c72b425b84b63a3a081c56b020636da470c9c311c226ec4cc4d1d83222d5205ec235048e02f24e1c60d138532960d78eee97c3019c75b49a1820a3c4a491c44517c11cfe39f89a092330614652462384ca24621b1c377124503e607c862281170e2c1b140398072022a515c17514552fb61c48bec934713c44d14347825a0d1a68bc37d1ba63842205c40b16a1343e69187051e89338e2df83f4999306243804a2d8e0637c2507cf250721283601589ff88e23b6a4fec3290e2a0fda4fdc49909d927de6918d3a8967070425949f582c207324b9c52102c225ca4f8c2ef16b127a62e985d916b1278e35c8096807700bc01d49e1874636b24efc51d05ba189a4e2c57f1992120a4e1c8e11376270a16dc2db03a926ee31c89ba938718c44cb49bb8c7e26ea0f8c1f104c23d6a4e0c4711c4507d60fa8f5e937b1a343778d4092d70e2c29585250c32152248ec26d12391aae2298ce288c70f8c1f2836d0716186429786ab0a1214842f6846292bb0c7c19f879292a711146ef87050e2603f468e4923836617d4355491f86fe3842232c3731b4d05360a684650941246e0c28f62923319a426285aa922f09942bc866b06dd1b0e2c884610d85157e0cd81a517d5154e2af8553074913b62768466922b0784179491386e617cc355490f81b6021a35cc57b06dd060635c8180921300145094905859a1732481c1751a6e278a473c02703521a7c1a7870082eb05d44f145dd894a004a0bac1750bba239c238801291cf361c2eec00501b627220bac5dd13f605d401588f71392063c3808dcf1aaa0d3c1bf8691195e05f40e088e691ef036c00248e793fa27dc4a189e88abb05647b04175894a15742a98481047a08c4252817508e225740ae81591385177601785dc8ebb13ac1b98df48bbb00142a9855f016a3cb406f83a4809f063c16b404d8d660792002c04f1392013400289fb034617743828d2300dd177668f89da809b013c00281d9043e239c47b804d122e1a443ca80850bba079448a8903121e13fc09b89128bbb07144fe404d800a013c278804d04f623dc484862f0bea14bc288890513b60764110821f010a247448c8915127216dc2b885dd1cd61d746918d090e0a0b24719893b0c3227d2484c90913b6245c691870512361d9c516491b9a46345a48bc9051cd60012484c0eb0099241602789c891f71c1447cc6b51a9523de11e800503b208ec0e6404d809e00140ec81b513c2001402789db11ce076411d8231061a0ba4687890710260224026896a91cf061400247d9869a3832112c84d044709f442e404f93b600140ec823b0462061447b88e701ce0c341bb802d00ca088c10f822513c20ba447c80730f1e245c48f801d0a06013c3ec892291f300b4032807512d6204c02648f793c600146fd89fa91cf26f400288f711f206cc0c1891b046208f40ec816d02ae23ec5008231047e02f447348fb82ae3ccc4fd48f991ee246c118823d000a07640b6855d0aa6087c0c288f5120a04dc48484830062381a47bc91b046208f400281d902da270447b8157030a23d247bc005123627040ec823b04620c3411e816d030623ec4e281570442087c47b88f904fa254a4e2ca091bf6283a47dc183000a246c4e081d9047608c4186823d02da27144ff8a0902ae23ec77682ef141a2d6429c8900938b001448d89c1046208f40ec816d0442087c4e2815711ee09f447c49c5800a246c4e081d9047608c4186823d02da055c47d49c183b208ec118830d047a05b42ae8553043e27044e2819905d2241c3ec89171246140c24149d99afa1c12493c2e91025239e05688e6923700140ec8086922f088410f891712360a14493495392a601cc47d47d991f604dc48b400593b600144fd8d1f0e0a1bb465a89e28d2f065c69040c580421c02002c9db000a2724013872500d502967438012808b3a7c009400593b6277c28789e3137a001407489f0800b1114012837700ca03444ec83d71c1a0e8401880e71e5a278405587d9014a1c143838697057603140028044814b11142ae85590aa6157c758838f014a0dfc6cc89fc8fb30da43ec8033008a0aec38387669bdb0dcc6cc45ad831e16b26ebc195000d01460108de4809b013402887d89b63112c4904daf80e6021235bc1930d6d324e64980c49adf064c6b74da58d1236ca30ec6790cea169c30e824a9b3717ac2024c6f8b0e1582634cc69085e31ba1fdce4119720fea6c1c19514fd136e26d806e87bb11ec1ee4c7b98f6377a0b9c26702e5350e13580c89a570ddc6d84d15831a3d3a345c0230d16326a64bc19109ce11bc726400787ae001c37d4c7b98b61c0a399c4e91cbd1c7e01387008e3b203409b881c8df311744d744db9a46)))) (q (q (ReplayFast.packedGroup 6 0x3403a82050f49042e3bc801b001a004400c810b05161e6c68387ac9b17031c3c5828104fa1eb43c386071d1e036446140a980f62f9c03d8bcf063e02a45e84b3380f6362c5994e9d86b2003415580749b5b3cec3a54d8b81ce01ec0ec831316b20ba43c78073030e204a587c07b16651e661a0888a80f71e64587831f16d22ddc03d8b47170601dc74e8a58961f2c3c550407b961e1e6403d8aa0961f0c7c5bb8b0f168e2da40148d8b17052c3e0348b690f320c7c03e8a591b5a2ddc01b8b0e8f332da406d8aa10f321b5c5a34cbd86d60d640d78f3c8f33036c3cc8aa08d4f32f435347998f323f3618f83410f251e663cc895d016a1e4c61b800d002201643ba84d70f52066c1e48dd08f3325743c987990f5213443d2479992ba3f347e78321063e38f43cc819b077637427e7c00d002239b43d24fcd92ba1e4c0068011063e30b41bd80b500b21dd426b87a9004e066c1e585689f970c7c19f4fc990f6214413e88609f8f22141dc83c71f8b220c3ce87bc9f870f041df87ca9f83225c44f8fbf86420c7c1e583bf0f7e38f444a4fbd87463b7a7ddc3bd0f953ee61dd83c90f813ede296833e9bdb2bd436b8c369a0308dc6804337807a0cda1f0c06707c237b27d2c4431f49030621a80c09f6b02542024ec9804a3b221abc3570e091d6e56d8a6b0eb630b27d9cb59033e2d1a7d8c1891a751cde04b8737183d39fe4618e7e9f5f16ec2bb86470c051b96130820b06bd0bce37282f29a5b049c6964d7b8b821822160c233046a08c411c82371af5040641d863f1071028e05182df0832040406a845a8137026c16086cc9f5b0f1c6e84fab822a02127d4c2b304b53e9e2b385a09f47047469642f3857e0bca7ceccc506b9188e2bc86229d270aac7ce46c58d8a3a4a7cfc26506dd32760938c9c9f3b083c32b8cfc9f370964152830e9f1f131c19f4ca1918632820a8c52102a2149a0a6c14d09420c8c00e4f8789d614b42904c3d931230f2627c02b09ce06446274f7f89ce1f424dec029137a39227bec4311a813ace1be8eb29edf26ac4d6863f13213d8e18286aa9bf314b46fc49eb82b227aa7b0c5311bf13d360c8881c93b7276c5934f3d8bd2142a6a2c28b109913d6273819109e9276e4ed8b2300560ca43778707063e1d6459249dd8bd206cc70349db964600ac6a2831f164a27744ed846908ea11c45978b2d1e7a14e429d8b33163e2c9c175837b164217a470381b303061c045454f3d964611d4597847108d235141b5835913ba276c28485050bd23d3c5908b3305d62c7c00981b115153cce0128eba9db70d0c4454d459e7a2a2c79984a51db609ec6a28b2f16460c8c0758b2908ea06a4437881309060ac415b8579108221ec43b85d302053cf60738eda9e6735145978b23165a11b418b886e9db72c846a28b2f1e7a3b6c5914d459a8a204c7998b1f1e9a061c5904f4d9a8a204c7998b1f0312039c5454f339a8a0dac1ac89dd13b63d342f4850b0a6214ec7998b2c9e9b2c846a28f3d831a204a799c4a5063e2c941918f3d166135165918d45163e06bc7998b209a8b07646a28f4c9e7b127479e4f5f8b020e926a2c18316463514596852d10e53d66757805e9e9f17842f68d2e9e9b2c7c59881d1038a20aa79ec48910e13cce0d88a8b00263cb67488f258dea17ee3498e408bd317a42fd8d2e9db7060c09f4cad804a32b2399c1850e6539e62348eda93fb142c28485cf08d227f24a2c0290bfe39e4282818312893c5e0a385130c2537ae1758f3c86af1c4c1ab8deb07ed3c4e01e833d00bd24560ce8b3488370e7c20d83ec8c4f094448a449b8ca6189a020c04109360ce2671c43d19c51cce0e287329aef11a46bb4d918a723642026c04d12313be66f88ef78e0a1ad448c488f89ce06544474eef89d614c477444b18b3e12c43794edf80523b3e1eb8e0c80a310f40284d33871614bc6994ecd84ca19ac35c4ec5856a331a138c2a71d9d031e06382709d7b170c66b850a9d73063475e4e5d82d23972745c37f153d284e6898700920723dc50980db12053a0618586aa9ca705d450949d387fe0e924e4c3fd074923de74088f713a623dc74589b1832a04fa47bc8f7139104fe23a84e7196a26c409f86f3050a394a75bc18f1dd9274e69b89d29d5b020c3d14e999d321a22745c0e7169927b624387328d671acc7a049cf93da001406d81751206272669b89c89207240c4e7497d8c6218cc4be4e858a0218c443d4911838a2442359c7651f0d078e35981e28207093c0814e8182ea27b2314c37d0e01155e2248b46883b107416f80a70c52155c1db4e658886111c5e14935926a24da6e7cbb91b9e2eda0c5c18b032e2ad267dc32306d6120424185391c990cae0148cfb0655397e2e68d2e8fe31fc418b4e4d86b2142c24141f9859e07e418a4e2385a6194c18a49478316251a51aca3502ba2afa70cc0291db9381e1ac836b0a190b2e20682cb1d09374e0298dd29bb70d847324dd3824e02226e7c42f08562ed26dcc3770a091f3621887cc9b6b064c7be4dad96d2004c5504dab95362b960098b628bab17545728b548bab175c2ea8c3c9b4f165c1698f6e926b12ac49a496792ce236268ec195158926ce1438d1c92cf12b4401496392c6259c4d94273859a09ca16dc14905b535f669b8b549aab3c947104d4b8a3a073a6a0c0270ad1) (q (ReplayFast.packedGroup 6 0x275644688910c62224a493c4a500c6151a244c31f142212245114101820220aa484c31f17f612245f749038236201a3bcc7790ef912ce19182938af21202031c31f00c60c8c259849d16c60a4c18f833f11110a4e25982928f33221c253888c8f0f2364468875b8956200a3acc36b06b221f42d585790a0912ce0318531063e0cfc4454293863e2d9c2448b5a822f045c46a42239046207c25587ea83fb04cc421411b8fea18fc402411791a618fc43840a990ca223431f889080c7011c29d8063022e02a465e411786d60d640d7850b0b2a165c15788dd11b218e443940638a76011c1b5836906c2018c11c82450b2a165c4d38a2311ba236430786370c72286445c88731946046c188406380c614ec023811703622b140fe82230507080c3d2422391b6136c4398c1f1a8907f6031811703622b141b58359015214ec191801706c230742818047119207f4439822311b218e446e85bb0ec2331c1124223983e15dc4268d2f0b82088a0fec1fd055209ae401817b826e213208bc0a90a760dac1ac83210a12142c66d85c1022e208442e827f050621cc154884c822f0c7c562850f0f31018e5a4804702f60d841ac80a906460dac00b8117183a18840d28027063e018c176829280c701b434786a30d221b742e78069051e12cc13580f100c518867328c2f089a2f12259c31f021e0a4e5e084b31785045e0bd8069015214ec1b583590642142c282847b022e336a0b5c4db09963d6208bc04706d20034190801106c20c7c149816902d6089c22e84db0406016471e8e3f022e188421244db91b6236431f8872852702043d2416b899605aa113c293117105ee29d836b06b2011c113850502f6037c26d84cb183e215c44882851085136e0d280270526136c2eb88da89b70c7c6178c2509670dec2b4429391b618f446c417b82f61b743488e4082f7011c29d836b06b21d84044826b0a0a069414785d701be0694013836b06c201c43488caf1d7205ec2598c3e844f0d841ac80a906460dac00b8c1d0a76089c2e080cb04ed089e0d2802700e21a3c65b86910dba032c2e78047001a006418f8227109a088c147826d174e2ea47d283a1012e02d408f83411f8d089e2e78047044e3b1460f82930b760cce46e863911b10cae423863b10a502a648189088113237431a88da80f7132c445406386d23602023c047065602a418f875b186d011e1958063008e1d6403d8926808f011c199832b09b602a403d87870a762d1c04481890f011e1e023802909b60dac1ac850908d233b40238b33161d011e03184db01520dac1ac89d513ae2c24023850b0bd22d64345c18d1041011e3ac832b015228fc0128063161201ec19984db0a7614b4585808915ea0e0c3c08ebb026a011a199c32b01521a2c51f8b070eb20ccc57a468b8d162d1c6ca89cf00f60cac3458b4700c6136c1b5835917ca2a0c517878718fd249e63a8a851bce2f9a345c9270d16222a493c68b00260c7c19580630eb20c8c4938531093a22242448c7706662a1a493cc7506662a12345c31f06560d12031c0630eb20cac03d8927179e1a2c53549279a6e018e0548adb08ea02a456d832b147e009419486f500c602a456d8759065628fc012807b19362aca3acc0a9063e2ba461687591a6e31723acc31f065630b40548ae900f62f445368a29144e136c1b583590eb22d1c3c3c9270bd214342348fb08eb30c7c61680a915d200a403d8bd11452289c1b583590646005c1b08c5f183a315c03589f718a50cae054831f0eb22ba46168b9f168e39ac348832b1e1e3172195c31f01521d64574807b17a230b45cf8b471cd6348c382819b124e28a451384db06d60d642f4850d08d20cac1d08c530f0e0e5a62fc31f01522ba4616802909b60dac1ac850d1ec211a462f8c8118a52e7e18f875901522ba436b8c2c924f3ecc5a384db00f6249c5ac475981522e7c3ac8ded168d1d665b4875909b6003400c8189102a1e046e8805307421ed404b83c91b1a208a5cfc75916d2136c1bd8b9f168e062440a87811f22014c3da4b9f96d22cce36b8758961f39ac5a349278626249a57ec88d0f170efc44147758f7a0f2c446475981522a8226dc7590152136c57e807b0eea0e8c18f878b15d1136e07584da8f172acc57a8e371b821c123c3c31f1452289c1b4835906460c8421384451b36315a3acc31f16ee060c3ba8e291a461c143ac8b828ef312ac3d4477581522b6c18f8c2d03060b5c61b44db863e2ddc05487750306136c7bd8aa089b71dd41bd80a903062c3c26d8ada8eeb060c0548af5186e00a403d8bd900e21a343778775168e3594009477596b202a403d81d905d20c4c042878e815302a45c1428790820a1442a40a996d22ccc5a380a90a1e0c7c5878b7714b2009414386ef0e0e3ac40748b8c850f2ccc5a380a90a1e06c40068d2b063e0dac1ac832908d2142429d820d0686205409fc1350fed02a60738b59031a0c7c5998b47015201e409f8341102904fe0c18b5916d204fc5cf427184e2204c141884084e309fc13e880c8217031c4068851050e20fa063c0c710220a3443040c785060a1441240a996662d1c03d8359001a01d40d68b590152031c6c5878b0f1e09c473f878701b20a1430387ac81531de403d8b33168e02a41ac800d00ea06b45ac8f3b0f1e041c08587751e7b023c3c34f3b86b2) (ReplayFast.packedGroup 6 0x12e40f08beb04fe217c31c886289730a84411850111b10a8631c81dd104d092650382eb1415073e10f82e102aa0d8415985e90b3209141248597140e3e1c0f081cf0d41078e15081e28667281c1778a02854313c472989e70bd1078e031804703c62d240e98063008e0dac1ac8323002e0d843ac82eb140e30745f98321087e3d7c006832100320c7c04b8e3d023e22f47e08229877622920f1ca0505d62822066c4b9019a074e2bb859506d60d64191800d0642005c1b080190dc6363445f8231183a3cd2066c1e3097203342d481f509e2011c1b5835906460c8418f8333173e074c28f82dd0a1213646fb82a11f5208a432188b9082a22ac1dd84cd113908a646588d310be213c230824d04fa15cc1144b9f808e16a40f18333173e2ea440284d511192ea631c880909aa224a5cfc36b06b214240ee88d88667078c25c804709fa0ccc25c85a909e20c842cb85bb1ca6336a0f1c1e30b521fd443989c989aa2192266c581139112e60f185a9008e133425c4b3391c618d446f44b983c616a40238903100613443fb40cd80c616a406687ed100614b4089425b90ee21fc742887283bb18fc31c88e50a022372066c1e30b52011c06681dd105612e412d81008973011c25c883d0b2e273c2f444b98c7220dc269883883bb03340f185a900c6011c1b5836109722ccc0ee859509a617a42938a05038a28820eec323063e0774439887f139e14b466c85e910e2144c5114b3389e2165c587ce530bd10776587863911b2273c28085e903ba208a587c8dd139e14042f4882703bb077450344b98b52018c25c81129567011c541863f0c6a38c4471454f808e21ec43b86310c7a21fc718886c819b078c2d48047019a133612d84db09aa02a212dc36b06b2134c266850482272d9c0e28b36819b011c03185a903c62acc191831f02261d842a780cd16921d64439882b10fe14b466c8b670a2621c2089c25b008e018c2d481e315660d640068b0f166601d40898b9f17d62c2c5df82ef10252e7e138875910a92cce12d8501169208941a5426784ce1b8a587c25b161e14045a4801906d203241a582eb174609b442e4b0f961e2c2c1388855051220fa585c18517d52ace0da855f15662c2c409882304b618e44138761161f20441388b48944f1d645f582ef177d1d6617582ed1765078e2d48063008e0dac1b483590642289c130875903c60c3c122823b05a60b342e68cdb0a0a135426989d483c7018c0f18b3689730dac1ac83610a5a149425c850483c7279c2d48a270eb22c2c14b818304c20b84031836b06d20d641908b0f062a08ec16985cd19b6141429681e2961f0dac1ac836105ee2c3c2968505097214940a481cc961f2c2c0c182e103c72d9c48c81c503c52c2e1b583590a1613247034759944e09842d480630eb20abc1874ae9830a2082559c36b06b2134c26685088eb308ec12285e900c6098412082d306260b3c3ac8ab301b606d2559cab310411d66191831f0a5a140466c8ae9103e209c3ac880a95d30984559c359001a05b46b5855e944f289c401850109fa1fac3ff82a902761fba513c5a900c6011c40388030a5a289c40286310c7a20243fe82d30c5610543fd8ab304c60f0c3d94ab3824a0d7a513c5a900c6200c1b5835909761314132850d0556289c1874a878776219a542c1230f512a0e31f864111791c9e3e5863f0f75151e28e8546845311dc39382290435289e40082cf05a61fb44048ddb0eb3144c5b345a996c607d60318323063e12942d48759144e2a0c28084fd150e2a140fa84ad111233743fb4a8786460c7c46988cb1046337409a880483eb1d645418501139e16a4252806306460c7c54284ad03ea165c2f48a870a321272543c359001a200440f81710abe015403a41f5939e011c5598639150e2ba440081f51bb6151a0fac26103e92ba6191831f0b3212842f486d1846a1b42559c323063e235c66e8808950f0c8c18f887119ba1fd2542c4fd139e011c191831f118e166424e84a10a3217a411a8241119e0c3c31c886e95070c7c25283230b521d645138a83150a127428c8047067e2752542c31f11a612b44638f8f11112a0e51387590b52129403180471506234c08b88d5100218c431e826111ae22d41af812d0f412a0e191831f093a0c8c18f8cdd0a32201440386311011289e2528323063e289c2508235021129b61458a29919a04dc4034a27894a1d1c3ac85a91096289c28089b7103e04cc4004a27894a16a402388d5144e235c31a86bb10e1289e2d488d50eb212941b58359144e21c4311850d1d261e82513c04706420c7c32088b519863a6c3e3889b077a22a4493c41507611d6625285a906460c7c46884a1046a1d64513475b8eb623622d4c927094a0dac1ac85a9124e289e46c859f008d19fe2cb85bb1a5d07c60f8867f1bb5249e03184a5144e05c44938a290f3201543cf84a70f5128fe1b583610dca09840fc852a945322ec513c927094a0c7c51384a9067e221a513c4a5063e0cfc3fb4927894a249c2598779124e12942598323001a006418f84810b0e16145148a27068628be02980969453011c2cf8804944f12ac44649f782f2217a4ebc31f00aa0d0a2afc55f158a066455a4927894a018c0b88927198a13f4243804713ae257402a888d112218fc31e8865110a04b437249d7894a0dac1b08ce70a55))) (q (ReplayFast.packedGroup 6 0x81414b418b824e07740f8826503f2078c25d805f16ca388c6ed818b022606e440541dd824e09940fc81e3097613441078e231bb607720f8c359001a3a7403a82050625049e0f1805f024e099425d81f1040a0ab40908e9d07e23d6c6ed8544855b07c402f8205037107c60f1812709a2017c12b81f1045e20520f8c2570602018c40a412780be2d9402382a104ae07c4150825700be08bc4118781024e04b43da83cb1035095e1ac800d04ad0a86102805f055606da0f8c30105560abc092818b1046209431e881a83c7017c0f181f105562d9414bc1910f01082e20c875483eb063c56c41f183ea07c41ac81e3001a081403a805f045e1e020f8c05f03ea2d940f18541041614747ad8265052e07c460b8bf7034206ec3c041f180be07d42a0820b0a3a3d6c132829703e20c8c18f86d1094206ec1178222852f0c4c02380e319fe181c149420b86460c7c36884a103ea017c2a081f103c60dac1b0852b07e2082c3bc87a08417017c0fa81f1001a078c008836b06c21504191831f0da2128429582d3061e098c02c8bf714d2055c3be41f186460c7c66e81f1041615020fac7a503c7017c18f81e303ea38e414b82a100ee3b6a150c1e303ea080c02f81ba852f080c2a441f580be07d4107854883eb078c02f81f5063e208411780791db508be3a181971a3907d667e81e380be0aac1578299054e078c02f831716ca152406641e3841207dc18b81cf0fd61fcc0bc87ec819b208446484f311b5027e4b388c880c7062c5b2405f83ea2d8c031809f0a5a074406681e3013e14b402f8063008e044c41d88390c6218f441e883105a63d4420a882f052e08bc18a429784c60f0c3db429385260a5c462863111810a5e31b863d11c90a4e46f88e30c6622f2117c1d1022620ec41c87830c7a04b441841dd822620b2066c09f00be033428084fd03b9078e04f89cf00be03342ca862303c614042f48c1f039d078e02f8265019a027c4e78595045e34bc2be86230a5a018c1498f5b03c50a4e04f805f0c460dac1ac82ab0a1908be04f805f0c460dac1ac850d0a5a018c1b48293052e173474981d102261e0a04fc05f06d60d6404f850508f63e7c117429384ca0dac1b483f1120a0c3a117c09f045d096e3e483c9113908be1b583590a16017c03182ab008e33fc113409f813e08ba12bc12100e908be02f82a9019a05ae4fc8820813f017c746806300be0ab436880cd02aa140c1918361063e136404f84a31b920b3c7cd884d026e232204fc0cd02aa140c6f1805f055a018c1b583590646003400b836100320b4c2dd8f9b061e08c41318c1d1ac6025a02fc05f10e6033402f822f10ee095c2c6804702d6096c14981f500c613c428084ff0a5a21ec437854f0c7a15943e9886d05420ccc4ef8e8910e2171c20a814508c221544348477043a027a150c113105508be149805f045e1344432422f8b2a08bc2788b0f00be0a4c023836b06b202642824293845e05ac02f80cd03ea011c50e8a1b0bd20a84420813710de13fc14984da854308bc158816b82d6017c0c28812845f05ac02f8063045e204c0c38b0a845f018c15081b4813f0b1c390809f045d0cce191831f0a3626d2172cb4d04da2e9a150c05f0695078e0898833026e20a20eec2a9039f1c740998135109105ae0318b36813321940b584cb09b5017e0fa8063008e0b840e7805f17ee026403dc16b00f5026602f8063008e02640e78e0703060dac1ac850503ea2fdc2968bfb17e2078c5f580cd02aa0da400c8a6d05420b9460f833311be23040ee8e310ec22184064826d17450cce023863f05022ccc3b0885e85cb011c42886350502214c3b0883e8543190425c8c1f10a1078e18f8bef0706281c50289dd156a350422180e517e50266031805f140e0c7c5f78a0503ea2fdc0e7804706d60d643ac8bb317d60264703850513ba060c2968ab517f62fc40138383089a15a204cc04700c6017c0fa8bf7039e0b8404c816b898e1314054409983ea018c02f8bf7039e0b8403d804680bf073c17080cd02aa018c0238323001a0c8400881df05d60bbc0f081e301322efc19982a105ca11ec4a5815714ba05ac0068011098e13fc02f808f05710b96500836b06b214144ee852d15560b945e642a185de28041758bbf01120a842968b33179a13144ee8aab05cb17f4735409983c603340f081cf008e026404482a11666134417243ab8756239431d88c08757190431a88c485cb224431a88928133078c0e782e1008e0dac1ac80990a0a01ee03d84da8133078c0668047039e151c26280990c82233409b8d8d10a102660e781e3019a14b40ef8063013216a4460409983c603340e78547098a12ec02382e503be09440fa84f106420c7c45f8831116a22cc4ef8591028a15b423085b30b8e11dc42c8723043a1ca43668681091a02641d583b3114922fe0f180cd0a5a077c03185a9824607443c14547808e12e42a38a830c7e2a122a3c7ad0246230225cc6410c86237a0f1c047019a077c0e782e100c6078c25c81010a8e136a2b9ca8311be190c460429386d60d6419182930a0912e666187471d3609260068019012d078e02380cd03c2073c006801905422ccc3a38e9b1986025a0e9c1371199073e0fa8063008e073c50e8a1b17ee17a41758c16839f0334031804703a6078c10f8583039e092469785bb0b82) (q (ReplayFast.packedGroup 6 0x28c42f80cf10462a1408a87a8819f0b8408d82d90b8e136c31f876104f20a7406b80cf109e1ea40998ce51205028e02382e10c7e028c3938047022e040402382e109b61ea40fd81d0820315cc08f82e10202136a08bc573023e046c17084db0a3a040608087a9022a05e44114115840e36ba051c0470c7e028c3f181070ae60b843d4812313b5028e023811b0ae60b8426d82df15661064674851d022e04040a382df0832011c31f820b10be0a0410e8ab30a3a25d418f841d19d226a445681150572028c023863f1f76227a15cc091012a1f2c4a0884f013a1b12150c2df1d29099e1de888283eb0b1c43941cf91b6190445c412984ce27ba08dcb330c7e18e4472409986f63d9469a407b82521e3a031c58106420e9202fc11b00f6017c0758c1e80bf01ec04c811b00c6017c02381cf0c7e07d41508b65032220920fac04708020ad415c41cf80f6026408d805f008e07d40e784010573160c666826683eb03b415881e31045073e023805f00c6136c5b287a906960644411407b8132046c031805f008e01ec0e781f509b62d9415c88df109e13cc41180eb026e0cac48142b9839e01ec23481f50236011c04c857307fe162c03184db00be0c8c190863f0c722144472894b08060fc415c4403826e04ec403832b104907d60e780990236011c20081f5055b22e432188d883eb011c04c81cf023610041338597080601ec02f83230642273c2f582ad0c86213c09b813b03ea208c195c201037e038c51342ad912e22f41e483bb0f861e74452426784ce231431c88bc84cf190c31d88e283eb1ff43218804839f026408d805f008e07d42008577039e0ab47d782670aea1ff431d880884cf099c40142c791ba18ec45c42ad8b2a046c19183210bd608c437141cf83ea15dc08d840100f611a404c805f008e0ab42ac8603056e073a156c59506460c842f58faf026e0caa0fac1f5112208bc46d41f580f607d40bd805f16ca01ec279822f102a0d2c3c941f5891a22ec11787f680f7026408d805f008e01ec191840103ea3dcc4598643119507d619183210b2a0b1c459863b03ea233a03dc099008e01ec466863f1192232c12bc887045f0c7c268833e80f7011c02f831700c601ea04cc06300be011c191822f09060c5c2bf8098845f046c031886f04ae12ec43d8401080621b443382ad0fea21ac11742ad80c621bc25d887b00be2d9425c82b7055a073a25cc063097621ec08d840110da12e4031805f008e160c60f860310ee16ec31b887e8977017c12b8b650236018c02384f3102612ec43b863d10da0ffc43384fd0fea04dc420808f0a030f243dd44fd8236017c10084fd01da06e227ec06300be321c3c744bb80c6095c08d84bb11761fd225dc0eb183e12e609b8840855b0ad4158887b09e6204a117c3c510ed046e1178063023621ec02f8607056e204c15a8841138a04ec437411b80c6017c023811b062e21bc61e85d316c9046e023805f0baa018c08d82c710de12e43fa8137026a0ab225cc4d710c9046e023805f0baa173c03184db1392018c023805f0b9e2d9408d84b9013221ba25cc4f3026e0ab640982b11081095e0318872845f011c02f82570baa08bc15882ad045e011c02f863f0b9e018c26d84b91292081c3d444b9808e017c31f8a8305de2a146fe42ad80be0b1c15684a39192213409b848d90060d9c445447786420c7c49342ad80be0b1c0238b650ba622ec1568c3d09a2210c09b87f6855b1ffc15684d1110d0ab602f800d0022332c61d8cc302ba0164533422f808e017c11782c7055a11dc5b284d30ba626247a64477858e208446484f316c90ab602f82c716ca11dc15684f3039e1ffa23bc05f058e1fac6c681ce845f011c31f805f045e208a12bc25708ee123402f8607056e011c25181e31046190c31c881b104e20843008581102e0f243da811f19ca1e02251c05f01ce181a246c47700be181c15b82b5138a0a0e14181cf0fde04ec3ff447784ae011c02f84b911820d6400683f1104a078c03a812308bd11862c3848287e3011c03184db00be1eb41a5c07319a90a8625c88c109b60ac4150834b02461eb2150c2ef05da0a8459a434b977e1d64150c2070f59095e12b82a1069609a4084889109a2236a1a5c32106960e0e2bd83a48697003400c8736858f0c8c16342a184ae209402f8323055a0a84163c57909050ab60f88c1e8543095c46688250276214212bc05f0c0e15dc15b8257054207c440e42a1856a0adc2bb82570542213443581cf0fdd0a8615a82b70aee095c09d882110d60a0e0e787ea84af0c8c241422f83222d920fac9cf0bd63eba0b5c3bd1155049e46c88dd0c62236a031c16b00c6049c02f80470c0e175446d416b81be05aa0c5c63711b1018e155816b04ae0c04093805f00c620820b5c12700be062c0b58283104207c607381e282d7062c093805f06b200340f8882103ea20dc11780750412200c0b5825906220b340bc885c83eb049c0c581f70f4907c60c581270505078e0c881f483bb003400c89e2831739d4189812700be039c3a28820824f049c0c581dd03e2083c18982a101da0abc15381e304c2117c0238621052f206c3fe8133108d078e1078d01008e0da41908361063e0d7c18a829305a23d9c22d41dd824e017c0ee8e7500c602143c041dd96ca081410782968317017c5b281dd0316) (ReplayFast.packedGroup 6 0xafe190858907490ae646588a704860eec049889885470dac1ac8dc70a090a860f9877c853b0aac1b583590a160c5a14bc8db109a0a2c43941d383a63f22149c36b001a005c008836100320c7c0a8814d0a410a1e410828d109909e6191846084d30c8c190821f18dd098e409828b1019074e0e9828684c32d540cc8ac084af16542cb86708497049c4554235846a2362121c8cb0f8a0f0c453423591a2129c464422f838a2cea0f9c1f30f49052e0a584c3094105ae7e0816b07920f1c45e416b8f8605ac3e541fb845e1f040fd87be845f08bc0fd83c1112d08be45283c71129089e33486570417029c0fec20b03fa22941e588ac84171f0c3e583bf0f81029e1b4832106c20c7c1d883b3014e108a063c0c710190816190831f014e0eda0fec3c3078222f20fdc3bd07721f0a0f9c1f312b907e628982c883e713543c941ed91be3e9c46640898112006c43d40a38036028c47241dd8646158c2b685650906232a0e9c28b050220fa01cc23f007105fe16e8d4a82f70b4c0bd416b878a3efa0a9c18702fd04fe29b8e80824b07ec667411d841e374a058c3810161046e336811a821300a4194409b8c660b2a03dc1f305b501061c480408037173c00d40579f06187201fc35b08c500e611b803e8037026c02381090072089c02b820f0035015e02b809b00f6011c0848039044e0a4c372835f04b2047440288230266213a08ec63d052d006e00d800d002200643d4863d0f35015e04d8047021200e4113807b040a39d201cc125013601ec09f826303f2047418f80570022006c19f84bd02a60d04029845d064238f44e780a30f62165c16984190072092a09fc09b024a04740068011063e0d0419f83471cd9049608e831f068204943e4811d00a61e92092c1250146237423b8f36824f0f0c3e441258212236208ec88b0212026c03d8047023a1b944ea411d813601ec08e87f70f26083c749835f102a09640fe411d821227540234109813601ec0518265021208bc449835f041e1e4a084c09b04ca01ec051836b06c2222c7e583670982132c6c6836f0a9a23741698e23093614940f682828137026c023808900f621dc31e886d08ba022402388770c7a21b4051887f082a21a408483c30f75042604480a310fe011c43b863d10da10544348091150d01ee0448127023a01ec4368873024a09a443284d10211049643987bb024a0f1c4334125813a219203dc11d0112049c08b80a310fe11dc434807b10ce0ef43dd411d824a049c051836906420d8418f811d048608ec16982d1059a05ec17b88c510c61fa4211857d076e214c45882850815047608e812704ca0374187411d8602049c1328c1f023a0772093c089027e011c093863d10da048c3c7413f808e049c31e812500360034008801902421e6a093c08910ee04843d440a38112011c30680a30526049c09f863110ee05ac0e9812d0f51074e023863103a6082c14c83128417011c31881d306260aac0238631109e208c11a8839041607e211ac0470c6227dc411420b84c204cc402416b81460224023813f0c6221dc3068127139e0a4c092816b10be0a9c7008cff02f608142c388231c0e26ca0e9c20f0f5105ae12c82cd052a0c4209fc0a311be04fc0b588a1011e073e1e487ce82d7028c044887b008e1834093816b041e1eb20b5c60d008e028c4e7808910f604fc2c4817b052609640b5831482f70dac1b48245059a397a0b5c12d0f5904fe05180470c1a049c09f816b09aa27520b5c047014618340b5413f8146011c306813f02d73f2c4ea413f900e21440e980a3008e183409384c713a9046e1208235041e040609683148147363402380a30202026c48b84a28203236c31988b8814705ec12b809b0546028a054c885022e2202051c09b0d76134c3fb8d8d026e210a04dc08910e608bc4324089808e026c30686350236022411788908137026c4728047014615cc17088df020223340548477115e136c18f83c307760cfc3e788a109aa024c481811f826e2142080c04705c2028c05480a3008e0b8426d831f1f1d028e04d80a31122132c7e540a38136236c04d80a309a22242051c09b0e8e22441b38a2910a102762688e9a8137011c32080a3013602741d581cf13be15342ba8100813b026c0518117027e047c1178333112611dc4ef854d0b66171c75785750fee220444387bd1106215c4448251028a15bc04e85930732087415e86ce823f04fc08f88c8827f011c2bc8eaf02f6022444e87c908ee05aa04dc0a3008e026c09f811704f2082c044822f1125082e1b58361063e11dc1058e31054216cc15c829d096a05ec29242b986c23f2c11784c11d2d0a76288888b0fee2204443888310ae14642b78399043a1b0c444427986ce224c150854d0aea222a09fc0470c8209e2080c13f0201026e05180470c82026c13cc1cf117609e4080c10102f622ca13cc047039e04fe268888482031ff43a38137108d026e051809b1176028c04d810102f608bc09f87ff02663634424417b898a12ca04dc0a3008e0c8c1908089106e1f7c23b82bf1156164c08f88c9198a15e44018eaf129609440a181df0f922174083821d0502026c178411f91160d9c4018d8d02f50406051822f0202205408a8792822f0c841ff83828203028c11781230f25033e191831f111233643fb40a3808e18fc17084db0ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x73e3fd816b826e0d1c121411f863e017419f834100aa236c08dc05d025a083c336811b098e340400d80a3119a369c08f8806820304040ed804302f2073c0b5801a82f30ccc03d410183b6010c02e8653003604040fb8203107620940eb829902f221820ebc1d704510406329801b11420994169805d0202327410541cf839e237a114c2d304ca194c188416b8cb205aa106c3170505082e3e783c71181081602e836b06b2083c101850a83c3003400c809703c231420edc1db0086028c335807b066619b412d88d8839f073c45041db80f6017419581db02d507d611b8c9083b7010c0068019012e16541b58369043e15f469785cd052a076a0f0c00d003225320edc00d00320a420ebc12100b904ee191831f046a337404f41298f721ed409d87c481930c8418f82291f8205ac45e83b91c7a22b204ec4cb00f5021e0dd8282808f1a840ed8802808701740068019063e01ec16c8043010e0324023812903ea134404e83430e8e28ba064c04305b201ec02e834b00a603242f9830e82bf0c8c265847c8193010c16c808701920ab403d805d069601540af835b183e0a0c02e80730379062e11085c10511057e043804301923e0c191832111ee1792064c07b063e03241a040cf859612b425488d2819301ec021805d00a6196c0af408780ba0abc04380c90cc60c1a043c05d024201ec02a8209010d0326157805d024223dc0648313048a3d3c0428073019d032602182d90192011c746818a8193017447b807b063e39141b082d900860da410680c8819f0d6c15482828193197c02e829b0242010c03d83690032020402980cf019208140fe40cf80ba014c32f82af024203bc2f185ef019e34ba0afc2d90415033e2cd81fc8087033c0318043043e0174039815f04720bd20afc05d00c63e54021807308020acc09180cf0cc23ea416d82d90b9e0dac1b08dc7010a07bc293809f00ba0214213801302be075c57583a31139075e745838e82bf1c143898ed7152d03ee02e84d513ad010e031807b0666025406786650cba0d9c067865d0cca198431780630b060254200805d02460ad403d833305b20c8418f81e11af618242d9833f0682116425280550086021407d83b3046e08aa07dc36906c2109415a8e8f01a2230a021c40700860af402e812306d20c7c0ec8079042203bc6c080bf01f60ed40af876b0daa163c431830d04dd057e3a986b106de09440af814104f2075c288827f0d920ae21b7c8051f721fe20f0c21f06d60d647a785090472371a0edc1e103b620aa031c40100f60ccc006801900c6025a1b3c8670a0221da1afc05d063e0cfc1a0805509b10a262ca85771a5d033e067805c84e309c442a8289107d0d6e1918f72860f083c67e42b780ba0adc64242d980f60c7c18382d9047e08c41cd83331cee154c1fe81fc86970c7c1a0433380ba0cae18f8314860f01ec02e831f060e0c560298340860f165c2dd81f904910bde7e5807a85eb0c8c1908f4f0bca06f2179c66d044d0b7640c87b5077a205a0bdc23b02f509fe47188771046217c15e827f0c22342c313418b83162372156c2ad0cee011a161c8cf10a604dc404426784ce1f6c20487d684cf103420788a484a70f4c48d420d814e107a080c05d020202220fcc32306420c52092c56504aa264c2d0410d8aca095417985a0819f048c68340a99b861cd4781409b824a017203dc88b139e02a403d809b019e193c16e8088819f01ec06788848137219444288930136033e4468775110a0c7c1e288811d7e1e2a04dc63b008e196c448809b0516210c04787bd012a0f1c440409b8c76011c32d889101361dbc37387690e3616d46458881019e0bd408680910f79033e12882530fee1ef4269847e81371d3404d840708121f541028882815301ec02e80a9019e07e4169864d193a273c17b867e83f302a403d88851126222c33180470c6e3a3444640cf815201740fb8203105a205414d817910ad02a6448801b0152195c44540a99122006c03d8885014e2bf4334888a80f7222c05487f7019e0b0c446820d0c5e19b4330865510ca224444985b50666132413381f900f620b2106c0a90fee0b0c44689cf008e006c448820d10ca18e4449867f0b020caa161c6671175099e00d862f0aca0c8c19087690e36099c4408585074a0c1c1f784f10bb501ee16185b5003618bc02e8321063e1d3403d861086670b0c2da8255003618bc2ce805d06420c7c443879905e21d3c3948d091e2e1d34308882d00f7101c28883b100f6220c20787d4841b1984191831f19b20174106812d0626117c51f85ff0a8902a6054888d06660cac1a3c3210b0a274a199c887066604dc04a8842866702a4446832b9102099e1dd83c91f8902a62138321063e199c054801b11223b0437187bd046e0ecc133414b86460c7c0a54315843e160c2b0428985122042187c0a700c607ea186c86304fe209a15ec2c3057a218a156c2ad10e508a60b58fc10f3a0f1411442f78b0215dc0b542f18ace129c2d0424584720914186418b831622e216ec5770cfd0b6e19084cc85b3160433f42d1909e04dc465429386460c7c149849c859b237428988d08597232c25588c685430c7c25e833e83e70c7c29c833e80bb07cc00680111f9a01743d2831f1f1e0a840f9800d00223f3402c879f026e3cf2164c90917ed0b1e40284a70ffd) (q (ReplayFast.packedGroup 6 0x2d342158c14813b04e42e7810d019e13c4094848700f6006c02f862f063e05fc0a380fb0c92198c04e81010612268c1c882e705c61c1438580fd0f2a13dc27d81e509ca1d2c394872d0e9e1db4178861111c505fe00d805f06d60d846198a15186a14cc29086150c9a1d840fc822510e504e62e7810d019e13c4094807b0036017c02e84e1028e03ec33186b303ce2d340db881d0fd6204c09c815705d21f445328bc300ee2b420a3c48703a505062c1867f0559049e03d89d700b9021e00d805f0642160404383a4821b033c0868127028103262a980c8828b006c1b58361134e288a0a0c01b00be09ec094862f11b2208415981d6824f006c02f85f706d20c8c18c832106c2273c33085e5143a28546418a170a662864511842b024d0436067848700f6006c02f862f03a603ec0ed810d01460274080814703da033c051807b01f613c4094801b00be18bc12a81dd0e9e1ca468481450ffe201c3f68613028208b40bf8dff101105160a2874b0916138c6ae4147890e074c03d80fb0252201441182b105a104060678147020220120a3c01b00be18bc0a381ed90de36b43fa4147828e006c02f862f03be09543ff82f10e56184a086c1db00f6121c06781d301f609ec094801b00be18bc0f881c103da208c40988250d4204320f6c51100ba006c103811283bb006c02f862f03da07742d041f183e207f600d8b5c83e3144409481f083cf006c02f8c330a7e2fc20edc07b090e033c0e980fb00ba04a400d805f041e195c0ed853303fa079c04e8bf10a2607c647d81f083cf0b8400d8209186a07c4385879503ea079a104c2e10a26079c47c86be83fb209c15282c283eb006c08941f180360c7c6f8839106f630aa0edc01b00be195c02e820f05c213c41b58361063e30a42a18c3317ee14ac1bd81c11ce60e420ebc1031099074e1af807a8253060c094817902f706440bd41cf834e24520bdc01b031a07c45aa40cf890e01ec11a80cf01f60b1a0bcc01b00be0dac1ac84f10a1a1424729852f0a723d3c2448a1c8253060c03d801b00be0dac1ac812902f204a40c6817682f307cc285412982f604a413c89f8825304a40bc817b983201ea0bcc07b00ba200c26789d6825304a40c1807b0036017c1b5835902da142c40184cf143628747a741778036017c2fa8a0914163d3a0b6c07b003607cc02f4129830601ec00d805f025207cc0b5c4a514ed04a62528316824f0f4c4cc411b80362cda080c1df10ed02f608985148147006c02f853f0a6e311a04ec01b00be2fdc2998bfa81130b3441b40878bc634ba021c12711b1006e0bc801b0086021c044811b0cea040417b80bd0b460d641b5809d0a0a095c190831f145634bc30b83b103f60c8c021801b01120bdc05e85a30642021c08d8675129604041ac836b013a14141b483a51f6a03ac0518b548237040417b80430036022405e85a30b3a0d641b5809d010e14141908361063e109c328811b07420e94227807b098214843748b7f071e1c1c37f83cd16e60ea45c8411b82f2021c3e48087113a0ef408d411f8c2e0ecc11f8d2e8237010c00d808902020d641b5809d010e1414190831f0746046c1d8844f1711046e04388aa822b07bc7884101810e027479740bd810e010c00d8089020219c2043c2f7010e134403d4087863e01ec19f805d00f603ec04e804300360224190831f0a7e021c05e811506660ec408f808500e60b7408d8243025204d43fc41299f720ef4456411f8246017208dc7bf0f960eec3e04115810e032205ec0870192101c04380430036022429f85390a6612942138655089e02f41d18115072e1c143768cb5171104566338f6b18c902f604e80430036022431788a110ce226444f88a30ada09542d081770e99021e02e807b0086006c04485390a7e03ec04e831f068202f415f8087022a0a0a043c09d00ba01dc06e8086821711d45bf40bd80ba010c00d80890a7e037c0748084813b0bdc04e84c700f5027617b80bd013a0406021801b011201ec33c88d9066611dc12540bd85ee010c00d8089013a19c2051c01b0086074a048ce1f19661c0a00dc0910236006c03d80a30666089a04ac36b06460a94726409186b20dac02181010122161428280a3012a046c00d807b023e19bc169805d02d6033405e820903ee3e4c5aa8761021502f60b5805d024205ec17f80e70e8a0a0c411881b00aa05b41e580bd025105ee02e831f1a5a07d41cd81fc82d7017410182ab1909024602181010146046c00d811f0cde165c190831f012223dc6978617076207f208fc11b00360404021836b06d20c842ca857b0ca605ec1d280eb01aa23dc69e8d2e8237010c08d88df11b6040413286690d71046e02180a311820c8418f811f115e38f408d411f8146010c1df88c082370f2c3e740a38202010c190831f1d9a01ec199811f057e046c46f87cf078622bc23b83b1089e028a08dc1011d9a01ec021831f00ba0cfc1a0805502362364080807b06420c7c08f82bf0036113c1d8804300ba0cfc1a0805502360ccc125411f808601ec18f805d067e0d0402a811b109a010c0808ecd00f60c7c02e833f0682015408d811f039e05ac1018286839f236400d862f063e0cfc252810282d7010c0808ecd00f60c7c02e834100aa047c199812d04f60a340fa839b02d601746d7882282d7073c1e1816b0f65) (ReplayFast.packedGroup 6 0x87c11d823d1442022414181ef03a90066006807b0036017c32e8647014e165402e831f010e0c540fd40178036017c006865d0c8e029c2bb8595002e16bc0fd8231010d005e03d805d00a60d22008c00d0aee062c2ca807b0036017c0af85e102ee140c0fc8270801b01ec1b58359063e010c008800d002e141425b833e802f0034021801b00be0c8c18f852f0a721272006c011001a010c03d801b00be005c0f98678802f010c03d801b00be07cc031807b06661f1c469800d0022006c02f867108ee0f0c4544011801a010c0318177002221c400b821f0442212c13e885a802f018c0088017116a010c00d805f0bda0da41b08f4f0cfe166c64188d71152102450c401780c6004446980430036017c27882db1ca6226c7a7859b077622a2008c0430036017c27885991ca63d3a006c0430036017c00686650be600442cc80168023006c02f800d0c9a010c2f986650cc6017400881f7011203240a28f4e8023006c02f800d0c9a018c46b80430bea17cc3328011002f03247a74011803601741b483610b36320c1228a190232099a006c04300f6006c02f805d06d60d6410280470cae141404a8097013600340868786801b011c1ac836b0086006c02f86570a0a025404b82d30b2e0814191800d002e004400c831f093a053430a823d1a5e040404e805c8137011c1ac836b0086006c02f86570a0a025404b82d30b2e081402e8323063e286c04d849d0c2a34bc080809d82420a747d181e08137010c00d805f008e195c04a82d3040a018c02e832306422354425809b04f60a14696885b0242252c08081e08137018c469801b00be18bc02180470cae02544258db70ea21b1c12788d50aca086a04bc04309e2018c03d801b00be18bc1918321094a11ec25b894b11a62354425885b0b6e0a145e4404780f60ccc021801b00be011c04a853905ed025612c836b06b2142c15282a2808f010c00d805f06d60d6412482f70a7214141a3866e808701ec02182a10036010c02e806302f6207c1038b3700c6010c023801b00be19b402e817b103e01ec039811d044d011e0318047008605ec03d80fb100221c40ef88350136018c438801b00be19cc03d83330f8e017440f820700360c7c03981231f561f740838bc317820b5c555404780ba010c031817b103e081c15b404380c601ec021814b11a1010e04a806300f60274021801b012e0334023809f15d22fe204fc01b00be0c0c04f40478086025c066809509b2006c02f8323063e19c428f804704222fe204bc043012a378c00d805f06460c8404b8a1f0bca027e3458b54812f010c04a8de30036017c1918321013e087c2c182a90bca08ac04b825d05b606443da88170792208a04fc04305050256021801b00be0c8c18f8127062e027c04a80a3143a0834066849d052618540fc40a380c62342021c07b063e0d040fe81830036017418f807301462b3c1bd8dd503fa0174039831f0036060c03d80a3159e0dec02980630085028e03d805d00a6006c18f806f0d12348c37b87051be2028c61583970036017c02e831f089610c421e8bc1184e30940908f308147018c1bd832f1f860e3a04ec4b711a1025e10f801b00be050433c404380860cba04ac01b02763112031c0cf012e018c03d836b06b20c8c04a81790a16131c2c38480812b046c00d805f012a14bc29e8539188e0b2477c8c32812b046c04b80630036017c1b5835906460c842828587012a09a42d980a305460964338894b11b621cc42e82810139028e031835906d6025c282809504d216cc08d827b054a027604b809d0036017c31788d911b60494439409586b20dac28285870036017c11c8257012a0a8a04bc063043e006c02f80cf0bea3d3c11c8e8e80c7033c04b8063090e006c02f805d06d60d842f985ed0bea05b40648f4f0cfe269c5118f83011204840fb8244812f04a400d805f00ba0c7c04b8073019e046c0518539186630a416b8ad68147025c067807b001a0064051835906d614141a3805d00e6006c02f8679040a0aac0da40cf813a031e00d8b64812f0274094801b00be18bc411880d104a15ac04b80cf1b6e040c3ab827b04c6031c390813919c2207209cc96504e5025e03d801b00be01741b58359001a006418f81790a16131c1a1805319f6161404b40cf894a0c5c067411b819e04a4243807b023603ec27f82228237129403d805d02d61d6c0ff810d80aa05c2080c36b06b216042c28504813b01ec18f809d1f1e027427881290036017c31788d9104209e442681010eb60d6c081805d04f60a5c1018c84820301ec267831681470ccc04b409d828e01ec18f83410146046c03d805d00a6040400d805f0a66028c04e810d09e204a418f8309027213840bf81f503a6077428b860d0ce6075c43d86b305d22f0c0ed807703562b420eec01b0e821c2c6f88b5c83af176418f84f10612006c0eb82e903b61c7c591801b00be017403b845515a5076e00d805f185e11545e141d780360c7c4d18b5c83a7006c0868b4882ff006c179805e8273040400d805f0a66006c5b34101819e006c5b140a380f60174067831f02020d0c03c8daa813b033c09485cf013a07640a381e70d66028a080c129090e006c02f805d0a7e20840ff84d8813b043406784870036017c1b58361027202745048c17183614cc29086190c9619fc5a888b90bde))) (q (ReplayFast.packedGroup 6 0x2cea0fdc2ef088e26420fcc04316f227845ae41f78c3629920facd8716b9019e2ad83ed0aa2120200ec067011a007202fc64b1bed006617585d7087e167c02f80190c8905fe4fa8524806f010c5bf8037008613ac0f8837703ea14c428781b10a1211a45be817f149907d60218b5d16fa157459d41ed885e1a5207cc1ed01f229ca0f9c55d15dd03e60f6815914bd00de02180f916fe010c0f8850f16fa2d74238803683e3010c54a40f980862a5407380f883db055c0ae8c06830f055c51a403780862df45ae8a4d006e05740128529065103e659d81871699002603e80b5001103de0c48ee480c703e41858f8300c61b7c79880f70b4e07247688495024104e61b9852f0271079e23683a31c35070e1eb8d468087010c79381c283c311bc38280fd09e9077e7018de0809f060c0d2804e810f11a4084404f89d6244c7748b588087070c196804f010e010c1bd81dd8056037c0e941c3809e070a0edce091679075e1d18b3c83ab382457b41d39c122a5a0e3c5231ed1070e0218a90831713ac699417d83461c7a0bcc3d30856329c70f414d95022d12021c0e902f205f40a68b5f0316039c287837b00862d920c5cd9d1491052e0a58e6682ff00dc65886830d521cea0bec17d02f22d7a021c043169105f60a6817901ce0dec19680db013e2cdc5a48ddf02b205f20a6c179029a2d8a0bec70b02f71e54733417981b601a41968f27010d05de2ae8a6082db0e2c08c80d70c0a123c6de416b969e26c45af4119871604620afc15f0d962cda0afcdf11a421c120a6c069065a129406d8086829733ac68f41218a6e322208cc3e509de0402045c0251dcd021e04f808b0242021c5488e370e0a1bb465a8a9b1c6e1c1437687030dfa1b64002802b02320c9c23483a10296035454c80b11511052e54e89cd06e613ac2968ca908ca35a42828a891542060c2e785ff151e0bb443c41478322104a043c09f0242021c7918a90810f027c0458121010d0516494892b0a721172043ca911c6e046438284690d6a2a6c54e8a9f010e2a3465280d5151e3454544414181d62cd209cc4eb1ae9049e4d88b50824b03b40e7412181d2022a08ec3130182263a08dc4390d2904660158eb51c6d027622e809c8183049c5a382ed1669027604e8b47166a11341768920813b049c6d8408b82360464045809d013e0304548411b8116027454b411981162a7404ec11d0236027c04e80c116c5027608e809f0236027408c80d101820dec18e8b37162201e40b483d71e0a2d9c29a819109ce1bec6ad8b490382084a08cc44506f6254c1c987051bf6067435a837b063a382c10e89e50231047608d837b1e522d9208dc09f17123c8c5af40c188ea030204ec09f027237a404e809f06f6385c1bd831d09ce37340688a4082331ad407e819d09ce326469a8f1d1b7e382c6e6846b08e617440e183d50a95027604f8de914a9022e04581190236143c04e8a908237046404f809d1bd22922060c0c11d61046604581390a1e2a5a06bc38b020e0492060c7050dda00ac194408b823204740a08a91013e2d8c59b837b1bbe1c3435287050e26111400280d7169234e4078808b01a22c440608b60811714b41bb806509d60e2c006808b02020f941f1811b19b635c206bc52d06ee06cc06b8120828304645af4139813e37a4527411d813e046408e809f166e0dec6ef87050d6a24645b3411d823a347a08cc37b1e5204e408c8a968277123c2764119970e039c04f8e37167a13ac29687050dda00ac19484691b72173c1bb8d6903061b640688b4f02322c5a09cc37b1e52027c59e8e370e0a1ad448c8b8a825324a422f85391255049e17489f0824b0e2c4d38cab02010486222837b063a2c441eb83571bbd047e77b8392823b1c1435a8c3f12322fca08dc3f707a20f5c080838b1d422c6208cc2e910f1027e04f8b24822f009c664400d801a367a08ac00d0eb904360068e54820f00342de4103801a37d2080c00d06e10076006801c813f013c04f40fb92462f72067c18f02f903366f880c98e0a031e35a8da8814f064c7bb409f813e2a2a051ce0f0649027e074809e810f0dec043409f964a2ca4591809d86f63ca204dc7050d6a3d1a04bc5cb04ed02561e9842b07ed024e01589ea81130e8c21e8e0c810f3bdc1c8407b82a62c32031c3db1ac1017e17581e880bb064427381c71e39014e2e984431a260e4a026cd1b05d633e2023c5e11af1010e1c8870501fa223a00dc1c502ae061402640198e1e1b0200bc5f306e60cd40c18cf11b0e0db46bb401182ae0574607400d801a005c08b80110036017c00680170cce01ec19987c9077a2272008c01b00be003400b866706d601ec18f833f06b200442658505018e006c02f800d002e199c1b5865106c201ec18f805d067e130429085a3099600442ca83690642033400c83b3047e091c69785cd022a02245b34019801a005c00d805f0cce22aa00bc019001a01ec00d805f05ee13442d18043002e22ac45c83c107721f24049889c808700342ca801b00be0c8418f83b1023e029a00cc00d00f6017418f805509ae0d1200bc01b00be00342d1807b09960d641b580110a0a0c841418019002e0e9407480eb0379006642288a7026e1fea00bc26b11660ee444c4011801a01ec00d805f00ba0dac1b086470cbe196c2bb80110842005c26085210032) (q (ReplayFast.packedGroup 6 0x7d454a411b80162d72067c00b013a38140048bd71786033c287855d1769033e04e800b00122f0c7028bd71b462ab2005c09d1c0a002406780650a1e04c400583e101da045410e817b16822c6c5a9811b171d05ee110802b08e235940ac8ee70de605ec5a8421d965a3554595400b8262027427580cf06ee01941ef83d11c0a08740058b86843b00240988e63043908864df8b3e843b083c5944131813a033c032850f1c0a002409883e101da04545888b4916c22d8c5918b37033210e407981591ca23d4c69c41318a1e38145b18b2316be2cdc0ac81310427039c5a441319cce1e543858766819f027400480cf0262084c0758e0507c208746d18b1b16a636cc0d28691195e097a10ec029165a359437a86931cd6390458f8eef1641084e098809d019e0f84702800915362a2c5448e910de61bbc6578707089615745468eef151e06341368ee082632a44067800902623bbc59b8ea7164504c604e80cf15220f840048b2316222d246a4818f004e1a44225826d195e0872067c09d1c0a033c098821300521d7c6d08b868427033c54b820f80563b72098c09d019e38140048a8b1b462cb2067cb5f041e2a44098802700d637bc3488d23069e32bc3828d1916d2062c0e080ce841f0024591413180122a445918b5f16c2009c1be8dee803b00bc098801c840f009c0fdc1a50ad1052e7638d64813b00dc5b58009006e02740a5809f16b600ac03281150fb22db20a5c037013a143c59c83770012027c0a5852d040e06cc1b180ed1bf22ddc22d8b6d055e07ea103c09f16de143c59c8b4b02362c4c06a8c5916b600ac7048b6c813b00dc004814b0a5a13ac04e820704422a4c5ad8f7716de3b8c1078b6c840f3ba45498b5b19ee2db204ec0370012052c10d8207010a06d43bf809d15262d6c7718b6c813b027c27583731b220454189809c840f00dc0a584a5040e2a4a0a5c03716d6002404f814b042600dc59c8b71089605640c283970e0a1c2c69187951cd63bfc549836316ed08860c78185156d052e01b8b6b0012027c10980370295087e0c681851669052e59c8b4b16e205640a54213806e143c1098a92843b04442b4421b831e27ca004c0db001108166318c7303d631aa08bcb4d1e5a2df200cc4711676066c33d4009803200247028a95040a2df2081c1991dd902ee1be811681732a6c5488a99154200ac059c4711d6a3aca043c1591aad006606f80dd0032002470280870dae33dc59e8d95170d021e00c8b5f1692343c7204019810e0024702801915222a6c5468aa108e23a440ac84b0803300640598a9100562a6476c8a968033021c0048e050712032c05c8019152e2a241eb800a80332ad456b8ad30abe2b1456d8159003102e6275852f152202e405d86190a42121c081421587ae0e8c671410380562a6c546847102b21cba05cc37d1a62283c57c408781ba2a440048087069a0df454c8a8f152e0e8c21e802b1c8e173c2eb813f1541021e702803d00fa1ce40aa8f290205002e0158088801302e4005803700122a4c5ad852d06e613ac4a2818f06e638a434686ef036a021c6b441ff865211a475540b9806e2a4c5ad80371b6600a401dc68d0dde35945b8400b806e00245498b5b006e2db401b89e11671002601b89cf00760024252821500fa14c427583730016129462c8a930026063c7be8c26801300dc05c8add189a308c0ff8008817314c4275803b1dd200dc05c807d0dae063c013806d1a461c1401b833f0f22388408a8c2681732b3c5718ac708e206347618155001100ee03e8531006e02e401d85990b2a27445088a25126a3ada05cc037094a02e410acadd0026308a05cc4a50172081e0098b5a817302dc5678adf158e032c0018aa28077273c01b833f00fa14c405c81af040e00ea05cc0b90427009c0c7806d0d1a1bbc5b88d6516b502e603e8acf15c62b1c238818d1d8605546a680b8841700dc54940d782ba035a103c1cb05f20852001c3d7074610f4044800307e907f65f88ab91d6e301a01fc4eb071600fc08041f181962c52081cac915f22b4c06bc18d1dd902ee56a87af15ee2a941d1802b1d9d02ce29785f51ec502c651880131491002e0b48d4d0716040c4d3800f001600541608059016602ec0e48770806f00dc05889cf03e2010c1038b2716ba00ac1bb81b11ec201942988d6d0afe13ac23c80d716f607f45bc842f07a627f2103c0db03e107f607481f083f310ec77d41f183e2010c54a820716f907c60588043094a2a540f6c01316b9000e3888003192502c60fc820b0162010c27581ed15722fc403283770056036c5da8441074632547068c0507a20e2c08041ed83e203440fc81f106ee036c032820b008613ac0f6838b02020f4459382c516b907b602181f903e2036c073820b175a07b45ea82c5186107b60218b4d03fa07b458a41fd80862c9a0f8c0b103e107e6058804301d22a52058c0b101be07e2058c0b100862d72058c21303fa39ac34686ef1d221a2437e81f90086086c5eb80b101aa2eba10dc1f903fa39ac34686ef00520ca4234837300d213ac2968d69128a06d2109c1fd033607e4021832d16f6083e1b9806909d6040c04287910efe06d47db8944841b33d406141f9808607e459d420b80862de2104c013186500de0218b7d09e200dc103c043040b2d7423881f483ff055475b41fd8086) (ReplayFast.packedGroup 6 0x224527400f801601941bb8d9909e205d41c484eb0a62269c0d88ef5020e14242bf8605007e173c0078b5f02f22d82007c4f102ea01941c484eb0a62269c1bb81b11b323bd408385090afe181401f846901a2019c1f68943092605941cf839d03963e1c265833b00be00cc39f8d5e8017002c01b800f16d5005601b8b6a801f002c54a80150a5a0e24275849302c23e1c004800f00723bbc041817f047a1e8c0b94039802a002c0048039031e250c0e0802703ee01b4348868d0f2a1bbc3f0806b1805003e00a852d071213ac24981611f0e0024022800f010601040da89130219003e1c484931f0e0f8413a852d09d605844a184a50016273c0b9800f03de1e2400982e4808b002c5a681a5002a14b41c484eb0926250c00480450106390434686ef00fe013c0ab81f6809f0694027407f9806297c035cdcb17e1013e0da817f029223d2022c015001600e625281ec802b002c5ae800b0012005401c8a3915de011455c8185137628e2022ceef01ae2d3201cc00900723a7c0058b7c802b002c54a8015001200e60058da314e500560048045001603e400a8e870dea1a4c73581fc802b318c6bf8c068023175c77e82ed01e2350c147400f89260e247c3852d09d605840b9800f0676269c1b989131ad237e42f3817b1bed002e0048011006e292c008800914620e24008800b09e205d400484eb004e005429684931f0e05840b98ead1286070425283e11dde004c01c40158022002400a8171010601ac5294041831e028200ac027001600442788175001214c477780150082063c3148a5080830f8408881c10073010452d40159dde009c0098d651e4a291a008c0150022082a00ac011001613c40ba800909d60e2402789430a5a124c7c3816102e60054275808302fe05243bd815715190056249838909e205d47c3852d09d605840b9800f06760e9c00a860d07c200e454c837d15120f642188410809f013c0088a90809f01fc1be8011001600240278187141e008c2758abf014a060c0cc891315962c1c7d084371cf10296656846902722c1c759870b0f2a07a417580eb159501fe008800b001201fc01184f102ea14c477780a502ba0f8454c8a8f151204c4088818d04da11a40e086a702790296777853107c213c40ba8aff154e2b2c08a8111031a09b473d880e80ff05c404181870ef6045454c404f80463bbc54d815d1d0e1bcc3568a8f031a327a008c0370016013c0088b5b0a5a1294011837309d6004c08d40118162004402780ce8023013c0058009006e01fc041801080ff3bbc10d8d050d1a1bbc052404f8162002c027800901060e24278817509d601fc4a1852d09263e1c0b0816302e607340a4877b02ae2cda0b9c4eb0a5a269c1b98101021a0f7409c41638a5a008c1b984eb023725140c78d050d1a1bbc0ff407f8016013c004808302e2004403f815d0ef604540c7815d1a0a323c69184690e0a04e46888b9480ff046c3bd815700fe063c5dd877f01ca06d208dc11518810046004811b0022365459f411b822a0d243c840118022046a09dc18f1eed046e6078e6b03361a4469d879508d204e463e80eb03d20bac5a8404f809e02c61be80230235013e00484f102ea14c40278115001e005401c813108d213c40ba804f022a003c00a80391dde008c6ec80b0822304c408a800f07b60e2427589a706e63724292861f093204442fc85850692101420a87768263045400a800f071213ac4d383730a0a17e42f389fb022315841d683490eed00e61c484eb0a62269c4a1849303963e1c01c833b0c3e058c0e483ad19b6136409d85a481630f840c78d050d22348c657870516362d4c6da826d038204440c583951735013e5b08531002605747438471195a1bbc7c6804e8017002400580b1149d046e2188de482073c5474340b180162d7c08d800b0162040c59e819b1f5a0122081c0b11d4a2cf2058c0b11d3e2d7a058c01316bd01ae5228e6b02b2348c48087050a5e344452c40419b6a298a005c0410016046c0048da314910106005811b00120104522819b1dc62922020c0090162002e004800b0082020c00484a502e2057447e84a50691010608d80271a2e002c08d810303ea10f4035853102ba00242528b61069201040988b690b3e257c0b9899e80d72c8c0ae80271cc201aa0fac00b1d3e046a005c43d03ea046c081800b1d4a2d020fac43d0206046c0058ae482f70eb466d400b92860704013818f1a0a002c2b4411b952e046c0118edd152104c630c84530616380c4ad411b801228c208bc34f1c11040e01b810315262db40cd8ee3019d040e01b8a93019e1b5c59c40cf806e2d6a04ecd9518c500662258e4280171a441a787968013002c04e8e0516fa0274005810307c2033c0048065022a046c58a802b01da2d34287847116f62cec0cc8159027a1a6406140098236033c04e8103001638140048019022a0fbc54a811704f63bbc2ff808500fe1eac0cd877f05620a7c15587850f121e3412685710b6e0bbc2ef40198236033c04e810307c2002c7028a9516fa04c45a68eef003104c658a8b7b152a0834720410380160274702811b0262143c0bd8c63180605640738103169905ee067813106ee0274275806507be0f44162811a8263046c005809d1c0a04c45758da318c504c608d800b013a38140988cf715dd04c608d800b08e2)))) (q (q (ReplayFast.packedGroup 6 0x2e4c59f818513b23bca007c00d001210dc1be800f023e020a053c9af1ea22642041c00d151a00341be84370b5a2cda007c37d086e003a01cc31b167a13a40e3400f968a39c454f400d81b6003c54a800f001a2a640048a9f01ca2a3c75987050d6a345400ac0d51511003e01c85dd001a005401c800f01ca3cb45a6404580122e0201ccb5d002b0054252801316c2002400680e5086e396401c40158012003400a803f17262e3c0148d931ac900fe01480b3002500565b0837d086e005401cc02703f62d2200ac3730c5e17fc7748ef1035e0c042e187f10af22382006c015001a01140048aed15e6183c01f400d808a0054317800d1862318401c80b7169a10cc2eb83a307f500e6022800d1862368c635400d808a00e40068b4d01062de202fc3530a2d00fe03e803f127500e60228c2f001a00e45a64045802a0024022890d007e017c56a80658056075202fc07d1d962a7a022c0150012003401f804517260dfc02f8029170a110c6f2405f819e39f2022c07d1d96011402f80a71841017e0148ed8807f01f43178f510c4a335c7448d590a9a00fc6818216808b30fc60d80399c8232e40b3400d802a18bc05b800c802b00e454a80450bba0052022cb5d007300542528009007201140098ef30e062a646598a96808b004c54f4039952200240678e591cf900563178009001a005431780090072019405c4015969a005402f802b063601145378a7114ea35bc51c405f985e2b4402f8c310bae0f4c07c8d66802b00540d28aee80cb00ac06b890d07261c143768d6500c9035e01589ff002502e631780391cb20e4c3828d23017201367208b48808b11c40ae8cad031e2a52006c045009a0c040048cd70019019600980b8809b0c040d78045001203c2022c00900ca011401f8f510099019602280fb001207440328f51025a010401c80d7045e25fc4be898080cb002407d88e10c56189412082330aaa3b4c24f816f12c6048c7b7803916f9011635d800901f6030c0328457008901960e8803901ae08bc4bf864100c903ee00481af06020d7476986251982238207cc02100522992078c9b7043221f206bcc67085a31b2006c43308ae0032067c443086e30e2061c62b0c4a08cc2a685aa8067172401940b183b2073a057c37b18b102962788946814700244b540a18c5e175204bc19109f102565e588e88113064434e4083832607aa03fc085125d019e2188bf480cb25dc31989788017002c03280670ec62f52039cb6100d72c8c0798b10808326ac02089ac8017002c6348bd880cf10ec2168bd280cb1134491843717b5017e617842d1861013e6e784391e55013649b893b0c6224e2022c9af135a18d44c840418c6226ba01fc939126e18fc4924039888610dc5c240338ec23a0c24240318b363baa011c023082e2632011c02305160a144c5402393060a044c2401595de0814619400f84122bba006c9af135618e44c8400b8ee603ea004c009001a0052004c00b00ca13ac1c4800f0046002429684931f0e058401c81728013002c073800d0012002c007802309d62f8403283771b32025c5a680f902e20d240228b148047273c019400f801601941bb8d9900460f440068009001e06c46b68f61006211a42e78a6f14ca0e8c051400f809e14b41c484eb0926058403283771b320f9c0078039847a2fb2018c00d001601941bb8d9907a206c47b085cf16ba3db45bc4023801a0024526800b01ce0024011800d169a03e45ae8b7d167611c401840238016039c00589cf00ca0ddc1c481b11ec2041c6b68d99004600e403340379c661a6c061400d801603a4006403380ca0ddc6cc8389022a13ac29881b11ec2269c4898c1d093225ca007c033009d003600580e7001a002401b8a4b001a00dc5b6800b09e205d4007802306ee13ac032838b02020f8c08c800d006e00fc29689a7043e336c6dc816d0bda2d2c59c8b7702ae013201fc00b006e003400784f102ea008c5a58b5b16722dc4238815700630664656402386ee13ac032838b0202046429881b1134e00fa007c00d006e00c40078b6d0a5a00dc00584eb16b62dbc7648e1f08d21c146dc87130b9e0252007c023001e2d6c2ae8b70806300dc0068b6d00160ddc0d88f610b9e00dc006803101b6027a018cc59088a2dbc2df8ea0801f2ff46008bef02962ffa006c009001e002c1bb805f001a013c0188a4709e205d40208a4500d614bc03f406b8332294c0ac804d0aba29aa02fc009001e002c01c804f02e200c45238a450332294c0ac805f0a5e02bc22b895500e623fa02fc90100e6255a027c06506ee36641c484eb128614b4027403380ca0ddc6cc83e907d60e24275852d0926269c4b98cdb1b7217b40198d848083299c0bb8a7880630024005806506ee3664007803900d614bc296805f0062060c0208cad08e22c6c5a98171012e0d24022c26d12b100c60188377121e01d201fc03f008901ae0078039001601941bb8d9907120024275806b02e20d2402f895e80ff0e2427589a700ca0ddc6cc83e30232062c30c852102a212640e68561059e17b433885791b7101ae4a1804f8926013c0a7817e80bf055c0ae8b40809f0e242498f870676171420d40458a12334477a404183062d7c5b48b37009a2d2201cc0d1001500ce1c4849908ce04bc0bf400f80160024007806506ee366452483d10056) (q (ReplayFast.packedGroup 6 0x5c0208091014f005c02080df15a20c6c0048af315da2bac1e98aed070a246a048c009153e024454b40178082029c05d8b4708aa005c59b40a7814e010400480bb01f604ec59b40fb98222fd476a8c0a8177029c0208009017603345c940bb8176029a064c0c9072d029e0208b3b01be01145bd838516ba0c6c1298b788083029c0208b42816f10c41be8c96814f029c0208b371d462cea058cc9717ed01560218b38808302dc5b2804100aa03b402a804101c602dc05880fb01fe01cc0db894e81f7010406c8054808303ec05b8055014e06740808040820f03fc03988f0820306745b484550372040207dcb5d016f015405380fb020e02dc597810d021f03a454e410d9cde38ca05bc0fb020e029c02a837d01c62a74772819f016d041e6fd80fa820310c44b740fb9e722dfa079c4351e41030e23a8f0d1b8502a627080a881730c5c0df897080ab01545b280551712029c6988b7f00ab030c5af80a707a602e4215837d00aa387c079870480ab029c05c80c300aa387c38280fd111e03e60708b48819f38145b340c39bf602e65ae80b91eaa293205ccb5d16f2030c05386af16fa38145c083850171030e5bc80a7018633cc05c40c78746370c38a80c68187029c1c080b987a60c6c6dd40558172015405380c3019e035e0218ace819f0df402181011849030e05c80a700aa0c6c07d40b9952a2de44de8055014e30bc5688c23019e39aa02ac0b9152e030c02a8f5d014d030e54880b980aa029c1be817c80ab03e40538b5d00aa381454a831b033a38a434887650186016c633405581f22d7418b8475020e2bbc05c80d700aa2672083cf7516b903e65ae80f91eaa28e207ccb5d01f23e5c7244101885639c207dc04309ce384c5b640f39b7e116445b40f180862a4a077ce5b1a8d035e2378e26819f139c74c40c787a610a42ec83f281870f4c5c08e6b070a16e2060c46f188102e623a8930814f2cfc0538b90816f03945aa40a796f637ec5b0408d83463b92041c0b51e2501fe5808c431d5231e2035c19d082611d45b04069833a104a020c0850372242a01cc6910eca34d2007c1a10bb21d22005c00b001e0034004803918da2f545768c0505de07140c480c71a4900e6007800b008200245c9806916a200e468c870b0f2a343479f8abc80d303ac006800b00d2010201ccad500722fd2034c62f08b6113403f4041801a002c007800915622f7c5dc8bc703123dc2005c00b01d2003c5bd804101aa002a020c00f001a0024020806916a2020c176844d1a321c343528073021d01a6075800a80832ac45ef8bc700230dfc22485ac8017003c004800b16f603440738b5117262e1469f83d71631002e006862f0016003c020806900d630c46308aed005236cc348868f0dba1a8c0698b510bae359c1e8808d03260042035c069001a18bc22d800b001e01ac5a882ed1322029c57b8ad51a321c1438983a31f49029e4978203032625ba035c0d3008101a6006800f00122ac45ef8bd517b63b545e34041801a03bc004800d001e01a4317845b0016029c6188c6115da2eb4014806b0c5e00247a881af12de0abc153835d0082261c662813312c101ae00481af00d6264431a8d66814f2d84041cd0d153101a6317800b15622f7c5ea8bc7005200fe1bf8de4801f01a4074800f007e01a404180d5001203ac5a680a7152a1adc58a40a785da10ec5798db30d1e1a8c08780f31f09020e317800d08ba003c01f862f087601a40048c350c1e03ac5a682ed014d01a601f800f00d20034317845b0c5e00245a682ed087602dc022406981ce003c01f800d0c5e116c041800901720304307843b014e0bbc6018069157103060048c0901ce2bcc6d9868f0d463c1c0698bb0817310ec3178bf1186a0bbc05bc60f014d020e006862f08b600fc21d800f001206bc035860f170101ae31780a7135e0b8466b8e891ede3e7410840699966369201fc00d164e003e007806b007e076421b800d0c5e020c22e80ed00d1020e007806b007e076421b800d0c5e116c073806880d701ac307800d007e003c21b862f001211741bb862f014e26bc1758ebd03662c82035c00d00bf0024598403f801a003c0ec84370c5e117403f400f80be03a401f800d0c5e002454f860f08ba10dc317800e80bf00fc006862f0012116c02f4069862603044c8405f886e18bc02f860f001d017e02f837d086e0e3c38287131716059c5ab405f81ce2a7a01fc03f001a017c035860f06e60df421b862f00120e4c3828d231c52060c034406b807e017c59b837d086e0034035808307261c343528b4903f20354039408386fa081c5df406b8c1e0dcc21b800d0c5e00240d780699d7a1be202fc00916ce00a41be84371bc900fe21b800d0c5e002422d803f0c1e26bc315862d1ea2189466b8f6f0186129421b860f135e0b7c4a8859700d2001403f805f002601aa02fc5550a9a02347c0403f801a18bc22d8069086e00245b3803f00fd00e60668c42801f029c4d782e119ae141c7b7400d801e2dec007800d0072183c1c2805f010502ce7208cbf1bd5017e11784e900be2462041c00d001e2cea01cc045001f003c0718083001200e477c8b9281070024006803917260dfc5fa8f29181500e600780e3010600e41be8437023d00e6041800d00722cda041c00f01c600245c58d3116cd003e0068009001e) (ReplayFast.packedGroup 6 0x7045b384931c220df45b4812116c101de5b28dc516c501461bf8050807f00845b28197142500ee1e98c4a803b0e1c19e8351007a0072008c1c1090e028a007c19703560d54077400d801a003c59b400d81b6003c546800f007601dc008800d0a72155c0048029007e2d1203bc00f002f005c546403b8076003c06d8a8c8077003c01d8b3680db064c380806b86fe2d1201dc00f002200ec0a68b408077003c00480179a6e2d0a008cb3b001f005c008800f01c62a42007c011001e00ec6b98b66807700247028b6509ce1a7c5b14011801e005c008800d01c62a5401d806b067a3a2c54f84e9038a34a448c8733153a1ad424385390e7a0d445508d53070e2a62035c55d153500ee0048e051536313c54e4011801a01ac0368539007600440cd8e6b0d2232bc48c8685174101b601d8011002e038c3a2807680d700ec0148d890d1a1bbc3488caf123235945cc403b801e005c07180090e8a381400489a4802300446b98b808023002401d400f8022003c00b80e301e2003c00b80e31529003e00b80e5001d00ee7ba8b7e801f003c00b803b00fe01aa032c4e71e0500ee0078017001a2d3401d8b81045e019429c80b3170500ee004853317060624014806d0d221d943058b7e801f004400b80e3001e03c454a400f8076003a008c06f16b9003e0c480110012003a03fc00d0a72010c0c7868516ed00ee0c78043005200ec0364077805237ec7348b9c80d70394014819b06121c02032c0e300ca38a434686ef02160422032c19d03362bc202cc02b022e1b8200bc0db002d00be0218c24802f00bc5488017005e01640668b6680b3005c017804300122d945ad8e05011900be06e802e808f2e2c5408b86808b37ec54e402f80b200bc0048017008e3a2c564804515f5011e02c802f0012005c0148b8b008e2d3a02cc20f002d011e0cf8e68808b026c1c8402f802e00340218059008a011c19e802f159a12fc1a883790e3e2a5a023c30915be011c62a404580b2005c00680651c0a0cf40178acd097e032c1a88379070e3b8c0228b551eba2d42022c045042a2aa2022c5d9008a05e43d7806b00fd019600b804300ca005c0218b7300862a4c022c5d90089016600b80591bf62e2202cc745002e37ec771855d160901160148cd302f9005e06d8b5d152a062400b80091c521a446578044805f00bc041404592322e0200bcb79002e2dfc2e9819b00523dfa00bcb5d002e011457a800d15d60e8c29c8af10a6602a4579404583363b8c5bc401783e606247718058801f38a434686ef001e0422008cb8116d6024c5be400f88ea31c2006c045002e0024007800d00ee038c0728451166a2cec04c8a8d0022021a04cc1d10131021e5fd81930d0901de06d8077002e01140048087156a2aec04ece8b1e51021e022800f0c5e005c03b85570012021c5fd837f1cf9021e02280771c322cf203bc045157201146018cf717e1011600b8009001e0034022807701c611440e880870133044c224897a810f11440438449038a25ea043cf79153d01de06d800f008a005c004807706fe021c0388a90810f3de4053407796ce2a7c70c8b8a808b036c0228d731529016604e8c2e808b011400b403986fa2a6200bc0591686016459b8017001e016401c80e3167a00ac22185d303ae38241a68e4680b301645b28059002e003c01c80e3171200ac1d18e09064e0dec1bf86f316e62e7433e8e05172e38bc0434059802e003c01c8dfb0132038c5af84430ba6038401e80e300ee00b43178b490c0e0284175899702561b4470a8059067a365a04ccdfb0131028631780a10c0e26b204cc0e316be2d6c22185d3013100e601c8b4300722cdc01c8a8d002e003c052868481230dec71540398072005c0078a9d1ef22d9201cc09100722a42048c039002e003c048806f1c0a029e5b384490191024600b8039011b239c5b1406f80862d6a01ccdfb002d00ce70280f0802f036c5bf8a951a6e2d72007c0db0066003c0048017168e2a840668ba0802f01bc019800f09e205d4004801700aa00e40468ac3156a2a0455f408d811a33bc59b408d968a0dfc59b802903b501be019800f001201bc5488e8b03b901c601581d2807300f41c3803108a600e2037c0170066003c00480cd16ce00a46778edd1715003e0078b43001e2a3469b8b36808f0234612400f81ba003c02380df1719003e023800f161231247d98ee2801f0fbc303800f16b1011e00b8453016a011c5478b4916aa068c0374047802e011c54e8b65033e114c05a806f837625bc7d6893e808f011c00b81a100de01c40df896d067a1c2405c40718342114c05a81bb12de24fc1e380df1ba22d7a037c03300862a4c019830902f901966098ac706123aa2023c033002e114c0df806504c2011a032c19d008f10f44b7403381b600cc59d4039867a0cdc01c835080672a5406f80dd006500e61d783ad0922125c17e804700ad00ce5a6803316ba067c0f8802900e21a44657800902a63b8c633403396762a545c18b7f00660cc401c80dd169900e60d185d900de1a443478765196e3d0c0658bb107ae0fe41d18c3480670cc400b8b7f00660c1435585cf034600e40374033969a176407a81a307162c540dd803309ce09b40c08719016a265449e401781b6005a020c04315cd005e00b8a8d01be005c548801700820024053890d00ca))) (q (q (ReplayFast.packedGroup 6 0x12b4479400580062b5405b8ad68007000c0028011003237ec010403f88ea01a2010c021000600140088019167a01540008e0500d600fa010c003000a004400c8dfb005d00665af8001087a0064037803d070e0cf419c84870092033a00cc001087a010c5f7803d070e381419e833917f6121c72b870b0e8202f2008c0030022001401080191bf62d0200cc041088a0062020c059005f00040068b1e804300846fd8c0c804337ec03d8a0c8023000c0028011087a02345b140118002003461d8bc517e630f40ce81590fce347c20987050e1630fc07e87950cfa00440104003805e000c002820f1362039c5a7402f80060104017800100f200b472e804300a6039c6094053808626e40688052805f00040018079005a010472e8005005d0106001800516be084c21e8b6319be176407e808680630e8c1e74003952200c40028003008100fe78c8dde8007000c02b8001007e38147458e2a80af010c0008adf1c0a1b2c57d4041952200c40028003008236ac1d180568083283457c40319522001402080dd00860004018809d1c0a00fe01f8f288063000456f8e050061015e23683250dde1c1c2f8839680830374000807d1522270418b800500820274031860713d224ca020cc4f15f100fe1bd8a9280632b246c18afa800b03a40028a911bf62a32002c0e90002001406f8a9101e238145458e631b55001606f800502be2d9c6fd8bbd00d6363a002c00501da2a7c3658a90800b03a454f804101be1b2c000803d070e00c40028875158a00fc72b81a7067a0cdc3828351075e03f424b8f411f12173c02b8ada807f21d4384803f15890106000804100f20202020c04100de01740008375005a01d40c18a7e808301b406b81a714fe0102040c09301ad01ee000800d08962eda031c1bd00c501b60218ac680c714dc185861908a6077a024c37f1e36395a001c43d08962aba000c00100062922008c4af03ca137c0084021833a3232001c0490006038c031400380c60004010800316be139c7a2870501fa3c2c07c4063800200840ab80011c762c8a02ec04316e90126000802100ba2a4402480ad16450176000802100062a443f28d230e0a3d14022c0df16bd000e00180011491005e0e2805e800700045b2800100ba01da000c017000600046fd8a548033079c1cb4001800237ec00c402580863b745b64019804a000c000804500be018c00c810e80c73d2c5c44045800237ec0018f4b01be2e22012c6cb000629540128001000637ec022406180f62c82022cdf10e0a3d2401bc0e91711009601b837f0006000407b804480070024001802514ad000e03080e71df2000a030c009004a295c01b8025804a03a4030402580ba00940048a9e80c3002402e8f4b1715017677c8000804b00040128189019a00242788d051a461c1406f805f1c662e4c023ccef1a322e82012c001019a00240c48ee31715005e00180e7002d000e00180e9002d000e00180d1002f005c00080210dae28c2001c001149e000400180470012290c52a8025148211140414047800229040008003148e290c52b837f18f500960008a468007037c06d80250002008402380cb0005011e6be8a36800700840008017004a000c51d8d3714f5000e36b8002804b036c0124003800628ca012c0010042002401b8a3d0052009201bc0611461009676e8a7c802f2914000c03701d200840128001002d009601280e9006d009601b8001004200940a0800900da2a3201bc00101362cf2011c37d167d002e3658b008003000407480468003008436b8001008e008454c800b1516022c2348023153a00542388a9a802b2a646528a8f006e0052011ca9901462a2a005ca9900ba2a7400581031535002e0048a990a76002c55085f301ca10c40118a8e80bb2a6401ac0391c49000601086d7006a011c0108a9d00122a7c06f808100022a0454d40019516002474580250a7602b471a87050e0e1bb415d8329000211a40aa80d5194a0b54544891d151d00d60108d3700c6026454589cb138e02b423a8cb503223c7c6af86f3195a050c01a8caf00b9018e02380990042273c69b8cb50dde1c1c0318c4f1535018e54f84510a6a018c6888aa08107139c04140a388ea022a050cc4f171d011e04d8047014200245c480e702d5011e04d8046811f2a0459640478042028402380db014602945948b890a760e447998707057606c40568001026e04d44b4808f127d02961bf8b8a81471b2c5c540a180421b5c54b809b9e96008204cc6cb0041024e02186cb15cd008659b8021149101fe1bf86da80a3112c0464021804201440748b5e807f069c209402180fe00245b2803f1522008434b8b22807f01fc548802100122d9401f81971a9e173c0628d2306fa1c145b08d11027e2da203fcb6700fe2a4202bc53f089e0bec02b405d82b60172011c30b08aa19d433c862d183e008a046c1e1072d020e1eb8195010501460288b36810f069c6a84083810e351a02fc05f165d0146028808301a2039c1bf8b111692316c516408396ce020c028809309ce064421e80cb011a2c42049c09301062d9a049c051164611140688b1109ce0644046c0e71692070c043c26d1385020e0048b6480a7375c5d2405195222924028805280ff0dfc343405380862d6c029807780122d9a029c1e300ee2d946828d230e0a1a4465780531e3a) (ReplayFast.packedGroup 6 0x11d400f402f81aa0072013cd37003d008e01180e7005d008e01780190046004400f83a3000200cc005850f004e001a019cdcb0de232dc1d180db01a2005c00e84411e1100be001801f0dae008e01780230063034400e4023803e00bc06d8011002e11041d18f090e2e32bc002801901ce008a017c019000a35cc001402d84da025a012c1d9004900ae1898ca10dbd00a61d180c2804b06ec01289068043039c010400f801e0002013c4e10bb211d46e181a71ead00960ec8acc8047054c0004021936200060008b4c803f00045ae401d80022c5200cc0011701005e0008b26802b00045bd401180022de2005c0011499001e0008b7e800b000459d4003952a00060008007000600245b3820f1715000600580111cd6348c3828d1f0016004400081d9001a001c001800903122f34002868517d100460038003001203a454f400b8016000c0038009002a2d142ee8010802b001c001800900022a7c2878b44801700b4003c07f06fe00640038017003a0054005810508b2112c00880030002008419e899b0a72039c08e401d800e005c00c801d0002112c1bf8011071e1c2c3a0801f004200f419e838719760ce2010c02b0049007e7948b3c8017001c00b844b020a004400080850086002c19e8a92803b001c00b844b00320dfc00880030002143c0b48a970086377c0e98a930e0e007c1c38f130dfe0cdc05583a70061005e003801906fe0084003801906fe005600180010a1e01c2003c0e9002e006400e8015008604140088001010a112c0038a92802b004400180010a1e2a640158ee708d2005200ec017020a0044000801d0046009c19e80e9000600240e880851221009e00b801d0086008c5498d1f01da009c385402381d22a3200ec01700320dfc00880030002143c29d844b0056010c716838f152611a43828ef10d6a2a3c68a801d1511005e0008023001a00bc54580ed1642066400b8b2b1c421c1406a86b500c1005e0008011013e0cf401e837f000613c41c38339002e27b2011c0030002143c06f8a8a80330dfc00180011522008c287800d164600a45af8ddf0e161e54073801880530004001850f001a2c8c0768b490d7a03545884011802200a40018009173100a60198011000600242788b67005200d45c580370fb2017a01bc0110006002401a8b8b0066000c0048b67087a0e8c76f80cb163900d60018011006613c406f805f000600245b3802908e2359477386ef17261c1c0234033806600440018009153e004400080030a1e00342788e6300bd00ce008802d80ee000a013c7951e7e2d2a011c00300022cdc2878a9080233be40084021800200347948b2880333cfc5a440118042006400885b11681008659b80198022006400080030a1e16c46d5401986fe0004001850f0db62a42008c001002200345dd8001001a2a04591401186fe000c000850f002200640108a8b1d522ca2010c0010006143c6d5837f00e23aa474880dd0dea17ec5a7401981be023a008cb2301be2d7c48f87051a460004001850f15220374026400b8252000a003c33d028a000a002c00300123ddc6778bde8007002c00080050006001c0218b73089628345cb8e051df22e72005c0030002001c0ec800d165d001e0018b43000a1b5c003820f0009001e0018037153900165b28003800634dc00180050e4a37ca002c001000a2c8c00683650006009c000800d16c601f46ee8155000d0016001809f000a06a4013804a800b10f4022400380060044000800d000a002c00c8021004600d4001800500020044006800b0032008401189a1008600fc26e4023800200340108023006500865918b291eba2caa00cc00b00060044000800d000a013c59f8b370636024459e8b3907a638144cc8b448017000c00880010016001400c8021008600b401984dd006b38cc38280fd00c900ce0218001019e2d6a016c003000a002c0088019004234a4011cb611dee38ca010c003000a002c008801900022cfc21c8021166e02445f18b448043002c008812500062cfc2708b3708ea392a00cc001001a027c7028b1f16462cac598831b09c2016c39886d301b22c32008c00b01ce000c002800b0022000403c802d1cba02bc00c8021063632d437589b100762d3a010c003000a002c008800100f200b472e80190042027c06c8043169602245894021800201e40168e5d01c603840218b4b018e2db200cc00100f200b472e806e8023000403c802d1cba02bc0b48b61196a1bbc3838011013e0e345ca853f024e06b47cc401180222d82005c00500060004548800b001a010c5458a8d15322a4c7198e050e0a3c0454f400b8032002c00280011522008423a8439028d00860198a9e8017000c00080051522010c5708e050015006600180051522006400180351521006601c8ab1000232d437986ef195e1c1c1ca8b031c3a3e2a002c003000a3a8c050401181c2049a003cd27000100160018005000e02dc5b14007800207640068bc700a23102002c003000200140088007001a013c00c40078022001c22c800100f21f343d38317125a30f404a80c107261c143898e4f0425001e00880e10f4e008460b8c3b034e001c0658baa80431e9c64b843d086230e2008c01100ce006601180b080230dd400080e3005a01e406c8075062e03fc03988ef012a112c476845d020e080433388eb16c6)) (q (ReplayFast.packedGroup 3 0x1e0068009004e001a006c003003e00340108006801b002c004801880171444006802c8003000400d800a801b0fbc0114001802600340148017000200442208003001e00747de801e801f005c00884410046002406980110006003c0034001805e004c00680170052000c0758001000a0ba404280bf003e36cc34786a301e6005401880070066006401580248067004c01480031b661a443b2805b000900c600080051b661a44657800902a60062014c029005b03a4008402987de008c0048013000a001c014801e802700b4001801f0026007c0168da3000500b6287800701ce000401980e90022176401680308067) (ReplayFast.packedGroup 0 0x7c00380190016000c00086d70009000600380010031))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24218 : (runProg 6 (evenMask 217) (s24218,get4 s24218 0) p24218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h36 h38 h44 h56 h71 h74 h78 h82 h85 h98 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4296,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1240,(R Z6310 u98 98),Z1240,Z1240⟩,⟨(R u78 Z2371 78),Z7656,(R u78 Z2371 78),(R u78 Z2371 78)⟩,Z3205⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z4556 u36 36),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1504,Z6877,Z1504,Z1504⟩,(R (R Z2591 u82 82) u98 98),Z3341⟩,⟨⟨Z773,(R (R Z4795 u8 8) u56 56),Z773,Z773⟩,⟨Z1646,Z7029,Z1646,Z1646⟩,Z2794,Z3670⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R Z5583 u56 56),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u37 Z1969 37),(R (R (R Z7150 u7 7) u71 71) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2978 121),(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4356 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6562 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2430,Z7721,Z2430,Z2430⟩,Z3253⟩,⟨⟨(R u91 Z541 91),Z4616,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1535,(R (R Z6900 u7 7) u71 71),Z1535,Z1535⟩,Z2644,Z3470⟩,⟨⟨(R u78 Z817 78),(R Z4852 u8 8),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7071 u7 7) u71 71),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2853,Z3756⟩,⟨⟨Z1110,Z5789,Z1110,Z1110⟩,⟨Z2117,(R (R Z7172 u7 7) u71 71),Z2117,Z2117⟩,Z3074,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4428,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1387 91),(R (R Z6732 u7 7) u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2448 44),(R Z7759 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3280⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4668,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u27 Z1559 27),Z6979,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2681,Z3548⟩,⟨⟨Z936,Z4988,Z936,Z936⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z7114 u7 7) u71 71),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z2907,Z3824⟩,⟨⟨Z1148,Z5970,Z1148,Z1148⟩,⟨(R u44 Z2230 44),(R Z7444 u98 98),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z3138 121),Z4092⟩⟩,⟨⟨⟨Z192,Z4508,Z192,Z192⟩,⟨(R u91 Z1425 91),Z6823,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R Z7803 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3304⟩,⟨⟨(R u78 Z711 78),Z4726,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1606,Z7004,Z1606,Z1606⟩,(R u37 Z2703 37),Z3614⟩,⟨⟨Z1021,(R Z5399 u56 56),Z1021,Z1021⟩,⟨(R u101 Z1894 101),(R (R (R Z7132 u7 7) u71 71) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2945 121),Z3875⟩,⟨⟨Z1212,(R (R Z6126 u7 7) u71 71),Z1212,Z1212⟩,⟨(R u101 Z2311 101),Z7482,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3186,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4312,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1244,(R Z6494 u98 98),Z1244,Z1244⟩,⟨Z2388,(R Z7665 u104 104),Z2388,Z2388⟩,Z3209⟩,⟨⟨(R Z405 u104 104),(R Z4572 u36 36),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1511,(R (R Z6885 u7 7) u71 71),Z1511,Z1511⟩,Z2600,Z3372⟩,⟨⟨Z784,(R Z4807 u8 8),Z784,Z784⟩,⟨Z1651,Z7035,Z1651,Z1651⟩,Z2802,Z3692⟩,⟨⟨(R u21 Z1098 21),Z5636,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1996 101),(R (R Z7160 u7 7) u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2982 121),(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4372,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1330 u10 10),Z6600,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2436 44),(R Z7737 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3260⟩,⟨⟨Z560,Z4632,Z560,Z560⟩,⟨Z1539,Z6929,Z1539,Z1539⟩,Z2651,Z3489⟩,⟨⟨Z821,(R (R Z4861 u8 8) u36 36),Z821,Z821⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7076 u7 7) u71 71),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2857,Z3784⟩,⟨⟨(R u18 Z1114 18),Z5829,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u44 Z2175 44),(R Z7356 u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z3099 u108 108),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4448,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1391 91),(R (R (R Z6738 u7 7) u71 71) u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2452 44),(R Z7767 u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3292⟩,⟨⟨Z670,(R Z4680 u56 56),Z670,Z670⟩,⟨(R u27 Z1571 27),Z6986,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2686,Z3566⟩,⟨⟨(R u91 Z967 91),Z5029,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z7118 u7 7) u71 71) u98 98),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R Z2911 u104 104),Z3835⟩,⟨⟨Z1181,(R (R Z6030 u7 7) u71 71),Z1181,Z1181⟩,⟨(R u44 Z2239 44),(R Z7449 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3149 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨Z247,Z4524,Z247,Z247⟩,⟨(R u91 Z1430 91),(R Z6844 u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,(R Z7807 u104 104),Z2541,Z2541⟩,Z3308⟩,⟨⟨(R u78 (R u74 Z715 74) 78),(R Z4736 u8 8),(R u78 (R u74 Z715 74) 78),(R u78 (R u74 Z715 74) 78)⟩,⟨Z1620,Z7008,Z1620,Z1620⟩,(R u37 (R u21 Z2716 21) 37),Z3620⟩,⟨⟨Z1034,(R Z5439 u56 56),Z1034,Z1034⟩,⟨(R u101 Z1898 101),(R (R (R Z7136 u7 7) u71 71) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2949 57),Z3882⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R Z6134 u7 7) u71 71),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2320 101),Z7488,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3193,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4324,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1249,(R Z6536 u98 98),Z1249,Z1249⟩,⟨Z2403,Z7680,Z2403,Z2403⟩,Z3233⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R Z4584 u36 36),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨(R Z1525 u14 14),(R (R (R Z6891 u7 7) u71 71) u98 98),(R Z1525 u14 14),(R Z1525 u14 14)⟩,Z2623,Z3378⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R Z4816 u8 8) u36 36),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1655,(R (R (R Z7058 u7 7) u71 71) u98 98),Z1655,Z1655⟩,Z2806,Z3742⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),(R Z5734 u56 56),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7164 u7 7) u71 71),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4010 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4396,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z1378 91),(R (R Z6713 u7 7) u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2440 44),(R (R Z7743 u98 98) u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3265⟩,⟨⟨(R u74 Z593 74),Z4648,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u78 Z1543 78),Z6941,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R (R Z2673 u36 36) u56 56),Z3510⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z4890 u8 8) u56 56),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R Z1787 u36 36),(R (R Z7080 u7 7) u71 71),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2889,Z3810⟩,⟨⟨Z1137,(R Z5853 u56 56),Z1137,Z1137⟩,⟨(R Z2217 u108 108),(R Z7375 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3103 u108 108),(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z180,Z4464,Z180,Z180⟩,⟨(R u27 Z1399 27),(R (R Z6743 u7 7) u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2465,(R Z7774 u104 104),Z2465,Z2465⟩,Z3296⟩,⟨⟨(R u78 (R u74 Z702 74) 78),(R Z4696 u56 56),(R u78 (R u74 Z702 74) 78),(R u78 (R u74 Z702 74) 78)⟩,⟨(R u91 Z1585 91),(R (R Z6993 u98 98) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2690,Z3575⟩,⟨⟨(R u91 Z980 91),(R Z5294 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1882 37),(R (R Z7123 u7 7) u71 71),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2933 121),Z3859⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z6068,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2276,Z7460,Z2276,Z2276⟩,Z3166,Z4210⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z4536,(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨(R Z1494 u85 85),(R Z6858 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u18 Z2557 18),(R Z7812 u104 104),(R u18 Z2557 18),(R u18 Z2557 18)⟩,Z3312⟩,⟨⟨Z724,(R (R Z4780 u8 8) u56 56),Z724,Z724⟩,⟨Z1627,(R Z7013 u104 104),Z1627,Z1627⟩,Z2753,Z3637⟩,⟨⟨(R Z1038 u82 82),(R Z5495 u56 56),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1904 101),(R (R Z7141 u7 7) u71 71),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2953 57),Z3890⟩,⟨⟨Z1232,(R (R Z6146 u7 7) u71 71),Z1232,Z1232⟩,⟨Z2341,(R (R Z7644 u98 98) u104 104),Z2341,Z2341⟩,Z3197,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4340,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1253,(R Z6552 u98 98),Z1253,Z1253⟩,⟨Z2418,(R Z7694 u98 98),Z2418,Z2418⟩,Z3245⟩,⟨⟨Z512,Z4600,Z512,Z512⟩,⟨(R u78 Z1529 78),(R (R Z6896 u7 7) u71 71),(R u78 Z1529 78),(R u78 Z1529 78)⟩,Z2632,Z3445⟩,⟨⟨Z811,(R (R Z4834 u8 8) u56 56),Z811,Z811⟩,⟨Z1659,(R (R Z7063 u7 7) u71 71),Z1659,Z1659⟩,Z2837,Z3749⟩,⟨⟨(R u18 Z1106 18),(R Z5749 u56 56),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u57 Z2067 57),(R (R Z7168 u7 7) u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4412,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1382 91),(R Z6723 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2444,(R Z7754 u98 98),Z2444,Z2444⟩,Z3271⟩,⟨⟨(R u74 Z605 74),(R Z4660 u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1548,(R Z6974 u104 104),Z1548,Z1548⟩,Z2677,Z3525⟩,⟨⟨(R u18 Z899 18),(R (R Z4899 u8 8) u56 56),(R u18 Z899 18),(R u18 Z899 18)⟩,⟨Z1814,(R (R Z7109 u7 7) u71 71),Z1814,Z1814⟩,Z2896,Z3816⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z5870 u56 56),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u44 Z2224 44),Z7429,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z3118 57),Z4072⟩⟩,⟨⟨⟨Z188,Z4488,Z188,Z188⟩,⟨(R u91 Z1421 91),(R (R Z6747 u7 7) u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7788,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3300⟩,⟨⟨(R u78 Z706 78),(R Z4712 u56 56),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u91 Z1592 91),(R Z6998 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2695,Z3599⟩,⟨⟨(R u18 Z1002 18),(R Z5353 u36 36),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1890 101),(R (R Z7127 u7 7) u71 71),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2941 121),Z3866⟩,⟨⟨Z1201,(R (R Z6106 u7 7) u71 71),Z1201,Z1201⟩,⟨(R u37 Z2291 37),(R Z7467 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3178,Z4226⟩⟩,⟨⟨⟨Z391,Z4546,Z391,Z391⟩,⟨(R Z1499 u85 85),Z6870,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2568,Z7835,Z2568,Z2568⟩,Z3316⟩,⟨⟨Z760,(R Z4787 u8 8),Z760,Z760⟩,⟨Z1640,Z7023,Z1640,Z1640⟩,(R Z2778 u38 38),Z3645⟩,⟨⟨(R u21 Z1044 21),Z5541,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1958,(R (R (R Z7146 u7 7) u71 71) u104 104),Z1958,Z1958⟩,(R u121 Z2974 121),(R Z3984 u8 8)⟩,⟨⟨Z1236,(R (R Z6156 u7 7) u71 71),Z1236,Z1236⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z7649 u98 98),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3201,Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4300 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1241,(R Z6312 u98 98),Z1241,Z1241⟩,⟨(R u78 Z2374 78),(R Z7661 u104 104),(R u78 Z2374 78),(R u78 Z2374 78)⟩,Z3206⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4560 u36 36),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1505,Z6880,Z1505,Z1505⟩,(R (R Z2592 u82 82) u98 98),Z3352⟩,⟨⟨(R Z774 u71 71),(R Z4799 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1647,Z7030,Z1647,Z1647⟩,Z2797,Z3689⟩,⟨⟨Z1095,Z5591,Z1095,Z1095⟩,⟨(R u37 Z1970 37),(R (R (R Z7151 u7 7) u71 71) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2979 121),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4360,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6564 u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2432,(R (R Z7733 u98 98) u104 104),Z2432,Z2432⟩,Z3257⟩,⟨⟨(R u91 Z544 91),Z4620,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u78 Z1536 78),Z6923,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2646,Z3472⟩,⟨⟨(R u78 Z818 78),(R Z4853 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z7072 u7 7) u71 71) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2854,Z3775⟩,⟨⟨Z1111,Z5793,Z1111,Z1111⟩,⟨(R u44 Z2128 44),(R Z7333 u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3089,(R (R Z4034 u8 8) u56 56)⟩⟩,⟨⟨⟨Z141,(R Z4432 u36 36),Z141,Z141⟩,⟨(R u91 Z1388 91),(R (R Z6733 u7 7) u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2449,(R Z7761 u98 98),Z2449,Z2449⟩,Z3283⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4670,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u27 Z1560 27),Z6980,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2683,Z3550⟩,⟨⟨(R u27 Z941 27),Z5021,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z7115 u7 7) u71 71),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R Z2908 u104 104),Z3825⟩,⟨⟨(R u21 Z1150 21),Z5982,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 Z2233 44),(R (R Z7445 u98 98) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3142 121),Z4096⟩⟩,⟨⟨⟨Z193,Z4512,Z193,Z193⟩,⟨(R u91 Z1426 91),(R Z6829 u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2516 121),(R Z7804 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3305⟩,⟨⟨(R u78 Z712 78),Z4728,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1608,Z7005,Z1608,Z1608⟩,(R u37 Z2706 37),Z3615⟩,⟨⟨Z1022,(R Z5404 u56 56),Z1022,Z1022⟩,⟨(R u101 Z1895 101),(R (R (R Z7133 u7 7) u71 71) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2946,Z3876⟩,⟨⟨(R Z1223 u56 56),(R (R (R Z6130 u7 7) u71 71) u98 98),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2313 101),Z7483,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3187,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4316,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1245,(R Z6496 u98 98),Z1245,Z1245⟩,⟨Z2389,Z7673,Z2389,Z2389⟩,Z3210⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4576 u36 36) u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1513,(R (R Z6886 u7 7) u71 71),Z1513,Z1513⟩,Z2616,Z3373⟩,⟨⟨Z787,(R (R Z4809 u8 8) u56 56),Z787,Z787⟩,⟨Z1652,Z7036,Z1652,Z1652⟩,Z2803,Z3694⟩,⟨⟨(R u21 Z1099 21),Z5656,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1998 101),(R (R Z7161 u7 7) u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2998,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4380,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1355 u82 82),(R Z6618 u104 104),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2437,(R Z7739 u98 98),Z2437,Z2437⟩,Z3262⟩,⟨⟨Z565,(R Z4636 u56 56),Z565,Z565⟩,⟨(R u78 Z1540 78),(R Z6936 u98 98),(R u78 Z1540 78),(R u78 Z1540 78)⟩,Z2656,Z3491⟩,⟨⟨Z822,(R (R (R Z4864 u8 8) u36 36) u56 56),Z822,Z822⟩,⟨(R Z1737 u38 38),(R (R Z7077 u7 7) u71 71),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2858,Z3786⟩,⟨⟨Z1115,(R Z5847 u56 56),Z1115,Z1115⟩,⟨Z2185,(R Z7358 u98 98),Z2185,Z2185⟩,Z3100,(R Z4042 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4452,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1393 91),(R (R Z6739 u7 7) u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2453 44),(R Z7771 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3293⟩,⟨⟨(R u78 (R u74 Z698 74) 78),Z4684,(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨(R u27 Z1572 27),Z6988,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2687,Z3570⟩,⟨⟨(R u91 Z971 91),Z5033,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1878 37),(R (R Z7119 u7 7) u71 71),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u57 Z2929 57),Z3841⟩,⟨⟨Z1183,(R (R Z6031 u7 7) u71 71),Z1183,Z1183⟩,⟨(R u44 Z2242 44),(R Z7450 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3150 121),Z4112⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z4526,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1447,(R Z6847 u98 98),Z1447,Z1447⟩,⟨(R u18 Z2548 18),(R Z7808 u104 104),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3309⟩,⟨⟨(R u78 (R u74 Z716 74) 78),(R Z4768 u8 8),(R u78 (R u74 Z716 74) 78),(R u78 (R u74 Z716 74) 78)⟩,⟨Z1621,(R Z7010 u104 104),Z1621,Z1621⟩,(R u101 Z2729 101),Z3632⟩,⟨⟨Z1035,(R Z5454 u36 36),Z1035,Z1035⟩,⟨(R u101 Z1899 101),(R (R (R Z7137 u7 7) u71 71) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2950 57),Z3883⟩,⟨⟨Z1228,(R (R Z6136 u7 7) u71 71),Z1228,Z1228⟩,⟨(R u101 Z2322 101),(R Z7633 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3194,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4328,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1250,(R (R Z6538 u98 98) u104 104),Z1250,Z1250⟩,⟨Z2404,(R Z7688 u98 98),Z2404,Z2404⟩,Z3234⟩,⟨⟨(R u74 Z501 74),(R Z4588 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1526 u14 14),(R (R Z6892 u7 7) u71 71),(R Z1526 u14 14),(R Z1526 u14 14)⟩,Z2626,Z3380⟩,⟨⟨(R u78 Z805 78),(R Z4820 u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1656,(R (R Z7059 u7 7) u71 71),Z1656,Z1656⟩,Z2824,Z3743⟩,⟨⟨(R u21 Z1103 21),Z5736,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7165 u7 7) u71 71),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨Z88,Z4400,Z88,Z88⟩,⟨(R u91 Z1379 91),Z6715,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2441 44),(R (R Z7744 u98 98) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3267⟩,⟨⟨Z596,Z4652,Z596,Z596⟩,⟨Z1544,Z6945,Z1544,Z1544⟩,Z2674,Z3517⟩,⟨⟨(R u18 Z894 18),(R Z4892 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R Z1788 u36 36),(R (R Z7081 u7 7) u71 71),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2890,Z3811⟩,⟨⟨Z1141,(R Z5857 u56 56),Z1141,Z1141⟩,⟨(R Z2220 u108 108),(R Z7424 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3105,Z4060⟩⟩,⟨⟨⟨Z185,Z4468,Z185,Z185⟩,⟨(R u27 Z1400 27),(R (R Z6744 u7 7) u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2471,(R Z7775 u104 104),Z2471,Z2471⟩,Z3297⟩,⟨⟨(R u78 (R u74 Z703 74) 78),Z4700,(R u78 (R u74 Z703 74) 78),(R u78 (R u74 Z703 74) 78)⟩,⟨(R u91 Z1586 91),(R Z6995 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2691,Z3577⟩,⟨⟨Z985,Z5316,Z985,Z985⟩,⟨(R u37 Z1883 37),(R (R Z7124 u7 7) u71 71),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2934 121),Z3860⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R Z6070 u104 104),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z2278 37),(R Z7462 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3172,Z4212⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4540 u56 56),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1495 u85 85),(R Z6859 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u18 Z2559 18),(R Z7814 u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3313⟩,⟨⟨Z728,(R Z4781 u8 8),Z728,Z728⟩,⟨Z1628,(R Z7014 u104 104),Z1628,Z1628⟩,Z2771,Z3639⟩,⟨⟨(R Z1039 u82 82),(R Z5504 u56 56),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1939 101),(R (R Z7142 u7 7) u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2955 57),(R Z3974 u8 8)⟩,⟨⟨Z1233,(R (R Z6148 u7 7) u71 71),Z1233,Z1233⟩,⟨(R Z2350 u38 38),(R Z7646 u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3198,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4344,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6554 u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2420,(R Z7695 u98 98),Z2420,Z2420⟩,Z3246⟩,⟨⟨(R u27 Z518 27),Z4604,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1530,(R (R Z6897 u7 7) u71 71),Z1530,Z1530⟩,Z2639,Z3446⟩,⟨⟨Z813,(R Z4838 u8 8),Z813,Z813⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7064 u7 7) u71 71),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2839,Z3750⟩,⟨⟨(R u18 Z1107 18),(R (R Z5770 u36 36) u56 56),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u121 Z2093 121),(R (R Z7169 u7 7) u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4022 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4416,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1383 91),Z6725,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2445,(R Z7755 u98 98),Z2445,Z2445⟩,Z3274⟩,⟨⟨Z608,Z4662,Z608,Z608⟩,⟨Z1553,Z6976,Z1553,Z1553⟩,Z2678,Z3539⟩,⟨⟨(R u18 Z901 18),(R (R Z4900 u8 8) u56 56),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1817,(R (R (R Z7110 u7 7) u71 71) u104 104),Z1817,Z1817⟩,Z2898,Z3817⟩,⟨⟨(R Z1145 u85 85),(R Z5871 u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2226 44),Z7430,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3132 121),Z4080⟩⟩,⟨⟨⟨Z189,Z4496,Z189,Z189⟩,⟨(R u91 Z1422 91),(R Z6769 u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2485 u104 104),Z7789,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3301⟩,⟨⟨(R u78 (R u74 Z708 74) 78),(R Z4716 u56 56),(R u78 (R u74 Z708 74) 78),(R u78 (R u74 Z708 74) 78)⟩,⟨(R u91 Z1596 91),(R Z7000 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2698,Z3602⟩,⟨⟨(R u18 Z1003 18),(R Z5375 u36 36),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1891 101),(R (R (R Z7128 u7 7) u71 71) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2942 121),Z3868⟩,⟨⟨Z1202,(R (R Z6110 u7 7) u71 71),Z1202,Z1202⟩,⟨(R u101 Z2304 101),Z7474,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3179,Z4228⟩⟩,⟨⟨⟨Z393,Z4548,Z393,Z393⟩,⟨Z1500,Z6871,Z1500,Z1500⟩,⟨Z2578,Z7836,Z2578,Z2578⟩,Z3322⟩,⟨⟨Z766,(R Z4788 u8 8),Z766,Z766⟩,⟨Z1641,Z7025,Z1641,Z1641⟩,(R (R Z2779 u38 38) u56 56),Z3661⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R Z5568 u56 56),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u37 Z1959 37),(R (R (R Z7147 u7 7) u71 71) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2975 121),(R Z3986 u8 8)⟩,⟨⟨Z1237,(R (R Z6158 u7 7) u71 71),Z1237,Z1237⟩,⟨(R (R Z2355 u14 14) u38 38),(R Z7650 u98 98),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3202,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4304,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1242,(R Z6454 u98 98),Z1242,Z1242⟩,⟨Z2376,(R Z7662 u104 104),Z2376,Z2376⟩,Z3207⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4564 u36 36),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1507,Z6882,Z1507,Z1507⟩,(R (R Z2593 u82 82) u98 98),Z3353⟩,⟨⟨Z777,(R Z4800 u8 8),Z777,Z777⟩,⟨Z1648,Z7031,Z1648,Z1648⟩,Z2800,Z3690⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),Z5601,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u37 Z1972 37),(R (R Z7158 u7 7) u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2980 121),(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4364,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6588,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2434,(R Z7735 u98 98),Z2434,Z2434⟩,Z3258⟩,⟨⟨(R u91 Z548 91),Z4624,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1537,Z6927,Z1537,Z1537⟩,Z2647,Z3475⟩,⟨⟨(R u78 Z819 78),(R (R Z4855 u8 8) u56 56),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7073 u7 7) u71 71),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2855,Z3780⟩,⟨⟨(R u18 Z1112 18),Z5799,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7353 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z3093,(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4440,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1389 91),(R (R Z6736 u7 7) u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2450,(R Z7763 u98 98),Z2450,Z2450⟩,(R Z3290 u56 56)⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4672,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u27 Z1564 27),(R Z6982 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2684,Z3563⟩,⟨⟨(R u27 Z945 27),Z5022,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z7116 u7 7) u71 71),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R Z2909 u104 104),Z3830⟩,⟨⟨(R u21 Z1152 21),Z5986,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2235 44),(R Z7447 u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3143 121),Z4100⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4516 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1427 91),(R (R Z6840 u98 98) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2529 121),(R Z7805 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3306⟩,⟨⟨(R u78 Z713 78),Z4732,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1615,Z7006,Z1615,Z1615⟩,(R u37 Z2708 37),Z3616⟩,⟨⟨Z1032,(R Z5408 u56 56),Z1032,Z1032⟩,⟨(R u101 Z1896 101),(R (R (R Z7134 u7 7) u71 71) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2947 57),Z3880⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z6131 u7 7) u71 71) u98 98),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2316 101),Z7485,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3188,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4320,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1246,Z6518,Z1246,Z1246⟩,⟨Z2392,Z7674,Z2392,Z2392⟩,Z3211⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4580 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1518,(R (R Z6889 u7 7) u71 71),Z1518,Z1518⟩,Z2618,Z3375⟩,⟨⟨Z796,(R Z4810 u8 8),Z796,Z796⟩,⟨Z1653,(R (R Z7053 u7 7) u71 71),Z1653,Z1653⟩,Z2804,Z3696⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),Z5691,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7162 u7 7) u71 71),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4384 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z1371 27),Z6670,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2438,(R Z7740 u98 98),Z2438,Z2438⟩,Z3263⟩,⟨⟨(R u44 Z583 44),Z4640,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1541,(R Z6938 u104 104),Z1541,Z1541⟩,Z2662,Z3495⟩,⟨⟨Z823,(R Z4883 u8 8),Z823,Z823⟩,⟨Z1765,(R (R Z7078 u7 7) u71 71),Z1765,Z1765⟩,Z2886,Z3789⟩,⟨⟨Z1135,(R Z5848 u56 56),Z1135,Z1135⟩,⟨Z2207,(R Z7372 u104 104),Z2207,Z2207⟩,(R Z3101 u108 108),(R Z4044 u8 8)⟩⟩,⟨⟨⟨Z174,(R Z4456 u56 56),Z174,Z174⟩,⟨(R u27 Z1395 27),(R (R (R Z6740 u7 7) u71 71) u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2455,(R Z7772 u104 104),Z2455,Z2455⟩,Z3294⟩,⟨⟨(R u78 Z699 78),Z4688,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1580 91),Z6989,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2688,Z3572⟩,⟨⟨(R u91 Z977 91),Z5039,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),(R (R (R Z7120 u7 7) u71 71) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2931 121),Z3854⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R (R Z6032 u7 7) u71 71),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z7451 u98 98),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3155,Z4114⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4528,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1455 21),Z6855,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2553,(R Z7810 u104 104),Z2553,Z2553⟩,Z3310⟩,⟨⟨(R u78 Z717 78),(R Z4777 u8 8),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1622,(R Z7011 u104 104),Z1622,Z1622⟩,(R u101 Z2732 101),Z3633⟩,⟨⟨(R Z1036 u82 82),(R (R Z5469 u36 36) u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1901 101),(R (R Z7139 u7 7) u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2951 57),Z3884⟩,⟨⟨Z1229,(R (R (R Z6138 u7 7) u71 71) u104 104),Z1229,Z1229⟩,⟨Z2325,Z7640,Z2325,Z2325⟩,Z3195,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4332 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1251,(R (R Z6540 u98 98) u104 104),Z1251,Z1251⟩,⟨Z2414,(R Z7691 u98 98),Z2414,Z2414⟩,Z3239⟩,⟨⟨(R u78 (R u74 Z504 74) 78),Z4592,(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,⟨Z1527,(R (R (R Z6893 u7 7) u71 71) u104 104),Z1527,Z1527⟩,Z2627,Z3441⟩,⟨⟨(R u78 Z807 78),(R (R Z4822 u8 8) u56 56),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1657,(R (R (R Z7060 u7 7) u71 71) u104 104),Z1657,Z1657⟩,(R Z2829 u56 56),Z3746⟩,⟨⟨(R u21 Z1104 21),(R Z5747 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z7166 u7 7) u71 71),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4014 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4404,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1380 91),Z6719,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2442 44),(R (R Z7746 u98 98) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3268⟩,⟨⟨(R u74 Z602 74),Z4656,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u78 Z1545 78),(R Z6972 u98 98),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2675,Z3519⟩,⟨⟨(R u18 Z896 18),(R (R Z4894 u8 8) u56 56),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1799,(R (R Z7107 u7 7) u71 71),Z1799,Z1799⟩,Z2892,Z3813⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5863 u56 56),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2221 u108 108),(R Z7426 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z3106 57),Z4064⟩⟩,⟨⟨⟨Z186,Z4472,Z186,Z186⟩,⟨(R u27 Z1401 27),(R (R Z6745 u7 7) u71 71),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2477,Z7784,Z2477,Z2477⟩,Z3298⟩,⟨⟨(R u78 (R u74 Z704 74) 78),Z4704,(R u78 (R u74 Z704 74) 78),(R u78 (R u74 Z704 74) 78)⟩,⟨(R u91 Z1590 91),(R Z6996 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2692,Z3593⟩,⟨⟨Z989,Z5320,Z989,Z989⟩,⟨(R u37 Z1885 37),(R (R Z7125 u7 7) u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2939 121),Z3861⟩,⟨⟨(R Z1199 u71 71),Z6098,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z2281 37),(R Z7463 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3173,(R Z4216 u36 36)⟩⟩,⟨⟨⟨Z296,Z4542,Z296,Z296⟩,⟨Z1496,(R Z6861 u104 104),Z1496,Z1496⟩,⟨(R u18 Z2560 18),(R Z7816 u104 104),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3314⟩,⟨⟨Z754,(R Z4784 u8 8),Z754,Z754⟩,⟨Z1629,(R Z7015 u104 104),Z1629,Z1629⟩,(R (R Z2776 u38 38) u56 56),Z3641⟩,⟨⟨Z1040,Z5529,Z1040,Z1040⟩,⟨(R u101 Z1940 101),(R (R Z7143 u7 7) u71 71),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2956 57),(R Z3976 u8 8)⟩,⟨⟨Z1234,(R (R Z6150 u7 7) u71 71),Z1234,Z1234⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z7647 u98 98),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,Z3199,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4348,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6556 u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2427,(R Z7696 u98 98),Z2427,Z2427⟩,Z3247⟩,⟨⟨(R u27 Z522 27),(R Z4608 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u78 Z1532 78),(R (R Z6898 u7 7) u71 71),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2641,Z3447⟩,⟨⟨(R u78 Z815 78),(R (R Z4845 u8 8) u56 56),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7066 u7 7) u71 71),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2841,Z3752⟩,⟨⟨(R u18 Z1108 18),(R (R Z5775 u36 36) u56 56),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u121 Z2096 121),(R (R Z7170 u7 7) u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3052,(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4420,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1384 91),Z6729,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2446 44),(R Z7756 u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3276⟩,⟨⟨(R Z616 u108 108),Z4664,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1554 27),Z6977,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2679,Z3545⟩,⟨⟨(R u18 (R Z906 u17 17) 18),Z4954,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨Z1854,(R (R Z7112 u7 7) u71 71),Z1854,Z1854⟩,Z2900,Z3820⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R Z5958 u7 7) u71 71),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u44 Z2227 44),Z7432,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3136 121),(R Z4084 u36 36)⟩⟩,⟨⟨⟨Z190,(R Z4500 u56 56),Z190,Z190⟩,⟨(R u91 Z1423 91),(R Z6783 u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7795,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3302⟩,⟨⟨(R u78 (R u74 Z709 74) 78),(R Z4720 u56 56),(R u78 (R u74 Z709 74) 78),(R u78 (R u74 Z709 74) 78)⟩,⟨(R u91 Z1597 91),(R Z7001 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2699,Z3603⟩,⟨⟨(R u18 Z1005 18),(R Z5376 u36 36),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u101 Z1892 101),(R (R (R (R Z7129 u7 7) u71 71) u98 98) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2943 121),Z3873⟩,⟨⟨Z1203,(R (R Z6112 u7 7) u71 71),Z1203,Z1203⟩,⟨(R u101 Z2307 101),Z7478,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3180,Z4236⟩⟩,⟨⟨⟨Z396,Z4550,Z396,Z396⟩,⟨Z1501,Z6872,Z1501,Z1501⟩,⟨(R Z2588 u98 98),Z7845,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3326⟩,⟨⟨(R Z771 u71 71),(R (R Z4789 u8 8) u36 36),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1642,Z7026,Z1642,Z1642⟩,Z2790,Z3663⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5569,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u37 Z1960 37),(R (R (R Z7148 u7 7) u71 71) u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2976 121),(R Z3988 u8 8)⟩,⟨⟨Z1238,(R (R Z6162 u7 7) u71 71),Z1238,Z1238⟩,⟨Z2367,Z7654,Z2367,Z2367⟩,Z3203,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4308,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1243,(R Z6456 u98 98),Z1243,Z1243⟩,⟨Z2382,(R Z7663 u104 104),Z2382,Z2382⟩,Z3208⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z4568 u36 36),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1509,Z6883,Z1509,Z1509⟩,Z2594,Z3359⟩,⟨⟨Z783,(R Z4802 u8 8),Z783,Z783⟩,⟨Z1650,Z7033,Z1650,Z1650⟩,Z2801,Z3691⟩,⟨⟨(R u21 Z1097 21),(R Z5634 u56 56),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1995 101),(R (R Z7159 u7 7) u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2981 121),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4368,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1307,Z6598,Z1307,Z1307⟩,⟨Z2435,(R Z7736 u98 98),Z2435,Z2435⟩,Z3259⟩,⟨⟨(R u91 Z557 91),Z4628,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u78 Z1538 78),Z6928,(R u78 Z1538 78),(R u78 Z1538 78)⟩,Z2649,Z3488⟩,⟨⟨Z820,(R Z4857 u8 8),Z820,Z820⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z7074 u7 7) u71 71) u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2856,Z3783⟩,⟨⟨(R u18 Z1113 18),Z5820,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z2170,(R (R Z7354 u98 98) u104 104),Z2170,Z2170⟩,Z3096,(R Z4038 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4444,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1390 91),(R (R Z6737 u7 7) u71 71),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2451,(R Z7764 u98 98),Z2451,Z2451⟩,Z3291⟩,⟨⟨(R u78 Z647 78),Z4676,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u27 Z1565 27),Z6983,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2685,Z3564⟩,⟨⟨(R u27 Z954 27),Z5026,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7117 u7 7) u71 71),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2910 u104 104),Z3833⟩,⟨⟨(R Z1173 u7 7),(R (R Z6029 u7 7) u71 71),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 Z2236 44),(R Z7448 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3144 121),Z4104⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4520,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1429 91),(R Z6842 u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2537,(R Z7806 u104 104),Z2537,Z2537⟩,Z3307⟩,⟨⟨(R u78 (R u74 Z714 74) 78),(R Z4735 u8 8),(R u78 (R u74 Z714 74) 78),(R u78 (R u74 Z714 74) 78)⟩,⟨Z1617,Z7007,Z1617,Z1617⟩,(R u37 (R u21 Z2710 21) 37),Z3619⟩,⟨⟨Z1033,(R Z5412 u56 56),Z1033,Z1033⟩,⟨(R u101 Z1897 101),(R (R (R Z7135 u7 7) u71 71) u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2948 57),Z3881⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z6132 u7 7) u71 71) u98 98),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2317 101),Z7487,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3192,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4322,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1247,Z6522,Z1247,Z1247⟩,⟨Z2401,Z7678,Z2401,Z2401⟩,Z3219⟩,⟨⟨(R u78 (R u74 Z497 74) 78),(R Z4582 u36 36),(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨(R Z1524 u14 14),(R (R Z6890 u7 7) u71 71),(R Z1524 u14 14),(R Z1524 u14 14)⟩,Z2621,Z3376⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z4813 u8 8),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1654,(R (R Z7056 u7 7) u71 71),Z1654,Z1654⟩,Z2805,Z3727⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),(R Z5710 u36 36),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7163 u7 7) u71 71),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4392,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z1377 27),Z6700,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2439,(R (R Z7742 u98 98) u104 104),Z2439,Z2439⟩,Z3264⟩,⟨⟨(R u74 Z592 74),Z4644,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u78 Z1542 78),Z6940,(R u78 Z1542 78),(R u78 Z1542 78)⟩,(R (R Z2670 u36 36) u56 56),Z3496⟩,⟨⟨(R u65 Z872 65),(R (R Z4885 u8 8) u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1786 u36 36),(R (R Z7079 u7 7) u71 71),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2887,Z3799⟩,⟨⟨Z1136,(R Z5849 u56 56),Z1136,Z1136⟩,⟨Z2214,(R Z7373 u104 104),Z2214,Z2214⟩,(R Z3102 u108 108),(R Z4046 u8 8)⟩⟩,⟨⟨⟨Z177,Z4460,Z177,Z177⟩,⟨(R u27 Z1398 27),(R (R Z6742 u7 7) u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2464,(R Z7773 u104 104),Z2464,Z2464⟩,Z3295⟩,⟨⟨(R u78 Z700 78),Z4692,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u91 Z1584 91),(R Z6992 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2689,Z3574⟩,⟨⟨(R u91 Z979 91),(R Z5218 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1880 37),(R (R Z7122 u7 7) u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2932 121),Z3858⟩,⟨⟨(R Z1196 u85 85),(R Z6062 u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7452 u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3158,Z4116⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z4532,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1470,(R Z6857 u104 104),Z1470,Z1470⟩,⟨(R u18 Z2554 18),(R Z7811 u104 104),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3311⟩,⟨⟨(R u78 Z721 78),(R Z4778 u8 8),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1626,(R Z7012 u104 104),Z1626,Z1626⟩,(R u101 Z2740 101),Z3635⟩,⟨⟨(R Z1037 u82 82),(R Z5490 u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1902 101),(R (R Z7140 u7 7) u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2952 57),Z3886⟩,⟨⟨Z1230,(R (R (R Z6140 u7 7) u71 71) u104 104),Z1230,Z1230⟩,⟨Z2329,(R Z7643 u98 98),Z2329,Z2329⟩,Z3196,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4336,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1252,(R Z6548 u98 98),Z1252,Z1252⟩,⟨Z2415,(R Z7693 u98 98),Z2415,Z2415⟩,Z3240⟩,⟨⟨(R u74 Z509 74),Z4596,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1528,(R (R Z6895 u7 7) u71 71),Z1528,Z1528⟩,Z2630,Z3443⟩,⟨⟨Z809,(R Z4827 u8 8),Z809,Z809⟩,⟨Z1658,(R (R Z7062 u7 7) u71 71),Z1658,Z1658⟩,(R Z2830 u56 56),Z3747⟩,⟨⟨(R u21 Z1105 21),(R Z5748 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7167 u7 7) u71 71),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4018 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4408 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1381 91),Z6720,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2443,(R (R Z7747 u98 98) u104 104),Z2443,Z2443⟩,Z3270⟩,⟨⟨(R u74 Z603 74),(R Z4659 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u78 Z1546 78),Z6973,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2676,Z3524⟩,⟨⟨(R u18 Z898 18),(R (R Z4898 u8 8) u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1813,(R (R (R Z7108 u7 7) u71 71) u98 98),Z1813,Z1813⟩,Z2894,Z3814⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z5869 u56 56),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2222,Z7428,Z2222,Z2222⟩,(R u57 Z3112 57),Z4068⟩⟩,⟨⟨⟨Z187,(R Z4476 u36 36),Z187,Z187⟩,⟨(R u27 Z1403 27),(R (R Z6746 u7 7) u71 71),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7786,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3299⟩,⟨⟨(R u78 Z705 78),Z4708,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u91 Z1591 91),(R Z6997 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2693,Z3596⟩,⟨⟨(R u18 Z1001 18),(R Z5323 u56 56),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7126 u7 7) u71 71),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2940 121),Z3862⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z6100,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z2285 37),(R Z7464 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3174,Z4224⟩⟩,⟨⟨⟨Z390,Z4544,Z390,Z390⟩,⟨(R Z1498 u85 85),Z6869,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2562,(R Z7817 u104 104),Z2562,Z2562⟩,Z3315⟩,⟨⟨Z757,(R Z4786 u8 8),Z757,Z757⟩,⟨Z1635,Z7022,Z1635,Z1635⟩,(R (R Z2777 u38 38) u56 56),Z3642⟩,⟨⟨(R Z1041 u82 82),Z5540,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1941 101),(R (R Z7144 u7 7) u71 71),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2973 121),(R Z3982 u8 8)⟩,⟨⟨Z1235,(R (R Z6154 u7 7) u71 71),Z1235,Z1235⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z7648 u98 98),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3200,(R Z4276 u36 36)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4352,Z35,Z35⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6558 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2429,Z7702,Z2429,Z2429⟩,Z3251⟩,⟨⟨(R u27 Z531 27),Z4612,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u78 Z1534 78),(R (R Z6899 u7 7) u71 71),(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2642,Z3469⟩,⟨⟨(R u78 Z816 78),(R (R Z4849 u8 8) u36 36),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7070 u7 7) u71 71),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2850,Z3753⟩,⟨⟨Z1109,(R (R Z5783 u36 36) u56 56),Z1109,Z1109⟩,⟨(R u121 Z2102 121),(R (R Z7171 u7 7) u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u44 Z3069 44),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4424,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1385 91),Z6730,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2447 44),(R Z7757 u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3277⟩,⟨⟨Z618,Z4666,Z618,Z618⟩,⟨(R u27 Z1558 27),Z6978,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2680,Z3546⟩,⟨⟨(R u18 (R Z908 u17 17) 18),(R Z4962 u56 56),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7113 u7 7) u71 71),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2903,Z3823⟩,⟨⟨(R Z1147 u82 82),(R (R Z5960 u7 7) u71 71),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u44 Z2229 44),(R Z7434 u98 98),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z3137 121),Z4088⟩⟩,⟨⟨⟨Z191,Z4504,Z191,Z191⟩,⟨(R u91 Z1424 91),(R Z6821 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7796,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3303⟩,⟨⟨(R u78 (R u74 Z710 74) 78),Z4724,(R u78 (R u74 Z710 74) 78),(R u78 (R u74 Z710 74) 78)⟩,⟨(R u91 Z1598 91),Z7003,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2700,Z3613⟩,⟨⟨Z1014,(R (R Z5378 u36 36) u56 56),Z1014,Z1014⟩,⟨(R u101 Z1893 101),(R (R (R Z7131 u7 7) u71 71) u98 98),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2944 121),Z3874⟩,⟨⟨Z1206,(R (R Z6122 u7 7) u71 71),Z1206,Z1206⟩,⟨(R u101 Z2310 101),Z7481,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3181,(R Z4240 u56 56)⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4552,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1502,Z6873,Z1502,Z1502⟩,⟨(R (R Z2590 u82 82) u98 98),Z7850,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3339⟩,⟨⟨(R Z772 u71 71),(R Z4792 u8 8),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1645,Z7027,Z1645,Z1645⟩,Z2792,Z3668⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5582 u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1961 37),(R (R (R Z7149 u7 7) u71 71) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2977 121),(R Z3990 u8 8)⟩,⟨⟨Z1239,Z6306,Z1239,Z1239⟩,⟨(R u78 Z2368 78),Z7655,(R u78 Z2368 78),(R u78 Z2368 78)⟩,Z3204,Z4292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24218 ok24218)
