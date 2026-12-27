import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s23525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864790095776350248) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 8781641052375011262484) (lf 15503515811) (lf 15503515811)) (lf 121510733455517) (lf 141304224653533)) (node (node (lf 13490135177) (lf 1112510063769780238) (lf 13490135177) (lf 13490135177)) (node (lf 3557072917) (lf 8560280149878373056580) (lf 3557072917) (lf 3557072917)) (lf 107598678076773038304280612) (lf 3277083)) (node (node (lf 10671562903) (lf 120955406614536) (lf 10671562903) (lf 10671562903)) (lf 17181450430) (lf 16040960235) (lf 3375461)) (node (node (lf 6375596059) (lf 7231817309306648477710) (lf 6375596059) (lf 6375596059)) (lf 184724396580936) (lf 2023651) (lf 8264898035527627112476))) (node (node (node (lf 1335431) (lf 1080980470076440616) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 8560172040397571784730) (lf 128104447385737) (lf 128104447385737)) (lf 105785658228184424664186958) (lf 9445881518900173848766)) (node (node (lf 1171471) (lf 2023504) (lf 1171471) (lf 1171471)) (node (lf 1564851) (lf 1071984262045827152) (lf 1564851) (lf 1564851)) (lf 130307497435301) (lf 3309867)) (node (node (lf 84122707067016) (lf 8707502790911056789516) (lf 84122707067016) (lf 84122707067016)) (lf 15503909065) (lf 139104127639725) (lf 3342703)) (node (node (lf 999903581552427150) (lf 8560172033800502018062) (lf 999903581552427150) (lf 999903581552427150)) (lf 121510330785989) (lf 16980549861) (lf 864786796436111388))) (node (node (node (lf 10000343173) (lf 131956697563236) (lf 10000343173) (lf 10000343173)) (node (lf 15839109284) (lf 8707908122574102265882) (lf 15839109284) (lf 15839109284)) (lf 1843297) (lf 9482770506746634698944)) (node (node (lf 1812111379) (lf 76974940848136) (lf 1812111379) (lf 1812111379)) (node (lf 12953526441) (lf 8560289170271767347292) (lf 12953526441) (lf 12953526441)) (lf 16040911015) (lf 3178821)) (node (node (lf 8043618172539944263818) (lf 8781388846397831544844) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 15638012041) (lf 140203907735787) (lf 16107536451)) (node (node (lf 1017911383462019235) (lf 8560289127390813863950) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1108007568553951382) (lf 141303956283625) (lf 9150485866255372320796))) (node (node (node (lf 11208302727) (lf 9298113886230101524552) (lf 11208302727) (lf 11208302727)) (node (lf 130853629116558) (lf 8191345250811324891172) (lf 130853629116558) (lf 130853629116558)) (lf 6913040483) (lf 3260685)) (node (node (lf 117108257235091) (lf 8559982879317617229832) (lf 117108257235091) (lf 117108257235091)) (lf 173726729928732) (lf 136904835899561) (lf 3293521)) (node (node (lf 761885) (lf 8191345237617185357836) (lf 761885) (lf 761885)) (lf 7449747535) (lf 132507192107241) (lf 864793393237540888)) (node (node (lf 125905424130181) (lf 882786896194338836) (lf 125905424130181) (lf 125905424130181)) (lf 16846119067) (lf 16980599003) (lf 9372080982320913285148)))) (node (node (node (node (lf 155655) (lf 8412553059507934543912) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 9445777882225291624468) (lf 1384489) (lf 1384489)) (lf 1135030266232520916) (lf 2089087)) (node (node (lf 1171595) (lf 135800021450778) (lf 1171595) (lf 1171595)) (node (lf 134702322458773) (lf 14764703824) (lf 134702322458773) (lf 134702322458773)) (lf 128108474425509) (lf 3211553)) (node (node (lf 14429642899) (lf 130851011411976) (lf 14429642899) (lf 14429642899)) (lf 1613893) (lf 16846282987) (lf 3408231)) (node (node (lf 52228882915343) (lf 8191048001141289992206) (lf 52228882915343) (lf 52228882915343)) (lf 14430150867) (lf 1859795) (lf 9150341751067296202780))) (node (node (node (lf 729663413244969092) (lf 1135039058768003112) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1044928033423917192) (lf 1044919782925271066) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 123710025195735) (lf 70927023841377)) (node (node (lf 1216014783430770703) (lf 14765416540) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564823) (lf 130856648556636) (lf 1564823) (lf 1564823)) (lf 8707908163813707907236) (lf 3244337)) (node (node (lf 1269787) (lf 81373255860236) (lf 1269787) (lf 1269787)) (lf 117661570236550) (lf 139104127590573) (lf 3473779)) (node (node (lf 158331687895064) (lf 999877188910710798) (lf 158331687895064) (lf 158331687895064)) (lf 121510330671253) (lf 16443547829) (lf 864793393505976348))) (node (node (node (lf 11074117765) (lf 1080987067951611956) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 8117450188125295378468) (lf 1433647) (lf 1433647)) (lf 70925010329681) (lf 3252619)) (node (node (lf 10134659219) (lf 8117206978352254140424) (lf 10134659219) (lf 10134659219)) (node (lf 16711622825) (lf 8781695135152958406748) (lf 16711622825) (lf 16711622825)) (lf 57731273498665) (lf 3293509)) (node (node (lf 1946378261) (lf 8191237151226128269324) (lf 1946378261) (lf 1946378261)) (lf 745551) (lf 140203907735759) (lf 864776900562878488)) (node (node (lf 10773348921001831055364) (lf 6051225691885624573972) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 6376087579) (lf 1153058410315284712) (lf 8412724189696705167388))) (node (node (node (lf 1171591) (lf 1117024662405972040) (lf 1171591) (lf 1171591)) (node (lf 2490414) (lf 13153992772) (lf 2490414) (lf 2490414)) (lf 15369789603) (lf 3211535)) (node (node (lf 99516339658901) (lf 738665111048454152) (lf 99516339658901) (lf 99516339658901)) (lf 12953575611) (lf 9150666052579048063144) (lf 3178845)) (node (node (lf 6241361933) (lf 8560289126291302236172) (lf 6241361933) (lf 6241361933)) (lf 7449731087) (lf 132507124990184) (lf 1144019868669952024)) (node (node (lf 6641602578041397330052) (lf 9445615752638705991700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68725718605909) (lf 17114816699) (lf 1008900885134966814)))) (node (node (node (node (lf 548883) (lf 131954281611304) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 8117306067439661121562) (lf 57727112224777) (lf 57727112224777)) (lf 1135030266232471708) (lf 141304358985967)) (node (node (lf 17985282052) (lf 12013830180) (lf 17985282052) (lf 17985282052)) (node (lf 9002839869819446395028) (lf 15972810832) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 134706081112293) (lf 3227941)) (node (node (lf 7895918115861830975622) (lf 8707854069482969071624) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11953940559313576148996) (lf 200118431989860) (lf 3244397)) (node (node (lf 122606218076303) (lf 738668409583337486) (lf 122606218076303) (lf 122606218076303)) (lf 14430134419) (lf 8121131061) (lf 900814493943660572))) (node (node (node (lf 4630585349) (lf 1008901985586118702) (lf 4630585349) (lf 4630585349)) (node (lf 7181131823) (lf 129752707727386) (lf 7181131823) (lf 7181131823)) (lf 140202699612375) (lf 141304359002337)) (node (node (lf 13892968591) (lf 15570231400) (lf 13892968591) (lf 13892968591)) (node (lf 2023575) (lf 130856782774366) (lf 2023575) (lf 2023575)) (lf 108203214782563847118798886) (lf 3359031)) (node (node (lf 10404369013426501156891) (lf 7231817308207136849932) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1646665) (lf 1135037413930598572) (lf 3506553)) (node (node (lf 158336117080088) (lf 122055320911886) (lf 158336117080088) (lf 158336117080088)) (lf 990909030104334484) (lf 1040503) (lf 1035933477881298972))) (node (node (node (lf 13221798021) (lf 1080987068354265146) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 999889283538616356) (lf 7449468967) (lf 7449468967)) (lf 8657838173) (lf 3178761)) (node (node (lf 14161240211) (lf 8117233999950018412552) (lf 14161240211) (lf 14161240211)) (node (lf 483355) (lf 8781713150650979549278) (lf 483355) (lf 483355)) (lf 57731139051561) (lf 3195211)) (node (node (lf 1946378261) (lf 990868890010124300) (lf 1946378261) (lf 1946378261)) (lf 1794255) (lf 140203773452463) (lf 1080956279746527256)) (node (node (lf 99517145063587) (lf 8117261028144852451348) (lf 99517145063587) (lf 99517145063587)) (lf 14967087323) (lf 1153058410315186360) (lf 8486529180390187106332))) (node (node (node (lf 9740061028098481635332) (lf 806229004821676040) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 483379) (lf 1153029265336959044) (lf 483379) (lf 483379)) (lf 1053968771944571042) (lf 3178773)) (node (node (lf 117110136348821) (lf 8707601867903835865096) (lf 117110136348821) (lf 117110136348821)) (lf 12819325103) (lf 7449976939) (lf 3342685)) (node (node (lf 121506572181645) (lf 9445777877827245113356) (lf 121506572181645) (lf 121506572181645)) (lf 16040845519) (lf 974931) (lf 6198817663272125448220)) (node (node (lf 8412526040113556504708) (lf 1044916484390387732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68725987057693) (lf 2072701) (lf 8412553054010376405022)))) (node (node (node (node (lf 1138821) (lf 8265042157312772997160) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 882790194729222170) (lf 92919941079177) (lf 92919941079177)) (lf 69825498701855) (lf 141304358756543)) (node (node (lf 11610988677) (lf 1112516664463523908) (lf 11610988677) (lf 11610988677)) (node (lf 1564857) (lf 1071977664975962192) (lf 1564857) (lf 1564857)) (lf 134705812644005) (lf 3162411)) (node (node (lf 3825410069) (lf 9445777875628221857800) (lf 3825410069) (lf 3825410069)) (lf 116561655931012) (lf 132507057873125) (lf 3162479)) (node (node (lf 855771350710796430) (lf 8781388847497343172622) (lf 855771350710796430) (lf 855771350710796430)) (lf 51132995625029) (lf 16980582645) (lf 131952939335708))) (node (node (node (lf 2483200005) (lf 136352328155256) (lf 2483200005) (lf 2483200005)) (node (lf 163834346553378) (lf 8781641055673546145818) (lf 163834346553378) (lf 163834346553378)) (lf 9371954918371161194702) (lf 141304224555201)) (node (node (lf 1163404) (lf 15973376110) (lf 1163404) (lf 1163404)) (node (lf 12953526453) (lf 140753058660456) (lf 12953526453) (lf 12953526453)) (lf 16040927463) (lf 3277117)) (node (node (lf 120407194837147) (lf 8559982881516640485388) (lf 120407194837147) (lf 120407194837147)) (lf 57729796874249) (lf 13503516619794991923246) (lf 3408255)) (node (node (lf 811043) (lf 8191345238716696985614) (lf 811043) (lf 811043)) (lf 1761367) (lf 2089207) (lf 7822320292945868685340))) (node (node (node (lf 2617319431) (lf 136355549544568) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 127554355527716) (lf 131403384938639) (lf 131403384938639)) (lf 15101313244) (lf 3326217)) (node (node (lf 83418980732527781374738436) (lf 693629114774667272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857181) (lf 128108608659657) (lf 3178833)) (node (node (lf 237589) (lf 127552744914956) (lf 237589) (lf 237589)) (lf 1794187) (lf 8855513644349823500462) (lf 954857689203769368)) (node (node (lf 125906229436579) (lf 90169885884436) (lf 125906229436579) (lf 125906229436579)) (lf 14967070931) (lf 8389615675) (lf 1117024659453181980))) (node (node (node (lf 9740205152083657170948) (lf 12013633548) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1532083) (lf 129755526299716) (lf 1532083) (lf 1532083)) (lf 59930430971941) (lf 3293461)) (node (node (lf 7822230218758660702340) (lf 8191237149027105013768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17114325167) (lf 7449960547) (lf 3318163)) (node (node (lf 990878240020267148) (lf 8191020979543525720078) (lf 990878240020267148) (lf 990878240020267148)) (lf 1513262256791076936) (lf 2056437) (lf 9371657643955939688476)) (node (node (lf 11745435815) (lf 127553281785876) (lf 11745435815) (lf 11745435815)) (lf 12839492372788973043740) (lf 8389501021) (lf 1080987066475216926))))) (node (node (node (node (node (lf 155653) (lf 1080962877890134056) (lf 155653) (lf 155653)) (node (lf 11745419399) (lf 9445723839029763080212) (lf 11745419399) (lf 11745419399)) (lf 123709890928797) (lf 139104664527069)) (node (node (lf 13490266249) (lf 806234503587856410) (lf 13490266249) (lf 13490266249)) (node (lf 101716973625493) (lf 8560289157077627813956) (lf 101716973625493) (lf 101716973625493)) (lf 107598678058756990325784612) (lf 3293467)) (node (node (lf 10268893319) (lf 122054918258696) (lf 10268893319) (lf 10268893319)) (lf 17181450424) (lf 15906726115) (lf 3391845)) (node (node (lf 4228112399) (lf 693632413309550606) (lf 4228112399) (lf 4228112399)) (lf 5839167571) (lf 2023635) (lf 8412471988117571960860))) (node (node (node (lf 1204363) (lf 1080987067146305576) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 8781532969282489057306) (lf 128105521160329) (lf 128105521160329)) (lf 105784551419033653416149022) (lf 9408965512754617893054)) (node (node (lf 1215997190170861574) (lf 122057803939920) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466535) (lf 122060555403356) (lf 1466535) (lf 1466535)) (lf 134705543946405) (lf 3326251)) (node (node (lf 101165338640532) (lf 8781289767206029213708) (lf 101165338640532) (lf 101165338640532)) (lf 14430052487) (lf 139104396091621) (lf 3482023)) (node (node (lf 8191210140077751713934) (lf 8781532962685419290638) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 121510330785941) (lf 16980549845) (lf 864790094971043868))) (node (node (node (lf 11074084997) (lf 1008911881324986414) (lf 11074084997) (lf 11074084997)) (node (lf 129753983254668) (lf 9445777885523826507802) (lf 129753983254668) (lf 129753983254668)) (lf 53332690051153) (lf 9482761497348356702400)) (node (node (lf 5570207763) (lf 8559919828922833928200) (lf 5570207763) (lf 5570207763)) (node (lf 12953526425) (lf 8707863122861712195676) (lf 12953526425) (lf 12953526425)) (lf 9076870068535266394278) (lf 3195205)) (node (node (lf 8043618171440365453450) (lf 882782498147827724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 128106595131529) (lf 132507192090799) (lf 131956428857440)) (node (node (lf 1351717) (lf 8781650056275731136526) (lf 1351717) (lf 1351717)) (lf 1794139) (lf 141303956283577) (lf 9298059818845317169180))) (node (node (node (lf 1122439) (lf 1080987069293789256) (lf 1122439) (lf 1122439)) (node (lf 130854635823246) (lf 8781641061171104284708) (lf 130854635823246) (lf 130854635823246)) (lf 106993846205060452603936802) (lf 3293453)) (node (node (lf 99516339626131) (lf 8707556831907562078216) (lf 99516339626131) (lf 99516339626131)) (lf 173731159162908) (lf 136905372803273) (lf 3342673)) (node (node (lf 1946329101) (lf 8560280119092047478796) (lf 1946329101) (lf 1946329101)) (lf 5436465167) (lf 141303419363565) (lf 1080966175351324696)) (node (node (lf 99517413499013) (lf 107762072190996) (lf 99517413499013) (lf 99517413499013)) (lf 9224371956933029675162) (lf 16980598971) (lf 6862945487022662680606)))) (node (node (node (node (lf 286727) (lf 1080966176425066536) (lf 286727) (lf 286727)) (node (lf 2751782921) (lf 7231862351899992031258) (lf 2751782921) (lf 2751782921)) (lf 1008927827197329564) (lf 70927023726687)) (node (node (lf 1269899) (lf 882803944261713956) (lf 1269899) (lf 1269899)) (node (lf 828761849185206420) (lf 14898937936) (lf 828761849185206420) (lf 828761849185206420)) (lf 130307497681093) (lf 3277089)) (node (node (lf 10671546503) (lf 140746616209416) (lf 10671546503) (lf 10671546503)) (lf 55531042054213) (lf 1126030764565946594) (lf 3424615)) (node (node (lf 87421577519247) (lf 8559982882616152113166) (lf 87421577519247) (lf 87421577519247)) (lf 14698586323) (lf 1859763) (lf 810742501396086812))) (node (node (node (lf 872488965) (lf 837765199745728558) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468488) (lf 120956614574106) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 140202833862871) (lf 70927023808609)) (node (node (lf 10671480967) (lf 16577708126) (lf 10671480967) (lf 10671480967)) (node (lf 2023615) (lf 140752253354076) (lf 2023615) (lf 2023615)) (lf 9003056068993060733092) (lf 3260721)) (node (node (lf 50031738724379) (lf 8117234002149041668108) (lf 50031738724379) (lf 50031738724379)) (lf 126457663258758) (lf 1135039063399416036) (lf 3506547)) (node (node (lf 1297089471254331416) (lf 1044913185855504398) (lf 1297089471254331416) (lf 1297089471254331416)) (lf 134705007206549) (lf 16443416757) (lf 1080966175619760156))) (node (node (node (lf 13221601413) (lf 1008911882130292794) (lf 13221601413) (lf 13221601413)) (node (lf 516143) (lf 8191237164420267802660) (lf 516143) (lf 516143)) (lf 6510338129) (lf 3318163)) (node (node (lf 10403094675) (lf 8559928836122088685576) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 9445777921807710224476) (lf 16711622809) (lf 16711622809)) (lf 66527500754985) (lf 3342661)) (node (node (lf 1946378253) (lf 8560172032700990390284) (lf 1946378253) (lf 1946378253)) (lf 876623) (lf 140203907735727) (lf 1080949682676662296)) (node (node (lf 10773348927598900822020) (lf 7231817312605183361044) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 6107586587) (lf 9445854497302812360888) (lf 1080987066340999196))) (node (node (node (lf 1237127) (lf 1117024664016584800) (lf 1237127) (lf 1237127)) (node (lf 20401471528) (lf 990899676335702084) (lf 20401471528) (lf 20401471528)) (lf 15772475619) (lf 3244303)) (node (node (lf 117108525703317) (lf 90169080578056) (lf 117108525703317) (lf 117108525703317)) (lf 12953575599) (lf 8855486620552901755048) (lf 3195229)) (node (node (lf 86322065875085) (lf 8707863078881247084556) (lf 86322065875085) (lf 86322065875085)) (lf 1827023) (lf 140753663541484) (lf 1080973871932833816)) (node (node (lf 8412526040113757855906) (lf 9932767252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 68725718605853) (lf 16846250171) (lf 131952939352094)))) (node (node (node (node (lf 548899) (lf 1116998271979421736) (lf 548899) (lf 548899)) (node (lf 3825541129) (lf 8191093043734633545754) (lf 3825541129) (lf 3825541129)) (lf 1826911) (lf 141304358985951)) (node (node (lf 17985404941) (lf 107764152664132) (lf 17985404941) (lf 17985404941)) (node (lf 1098977826827436180) (lf 17180917840) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 130307766132933) (lf 3309861)) (node (node (lf 1253401) (lf 9445723832432693313544) (lf 1253401) (lf 1253401)) (lf 11953940565910645915652) (lf 200119438647402) (lf 3260781)) (node (node (lf 122608365592731) (lf 90169483231246) (lf 122608365592731) (lf 122608365592731)) (lf 14698569875) (lf 8389566565) (lf 954857689472204828))) (node (node (node (lf 1409392645) (lf 105565197271092) (lf 1409392645) (lf 1409392645)) (node (lf 163831125229602) (lf 130852219371546) (lf 163831125229602) (lf 163831125229602)) (lf 122610245099679) (lf 141304359002305)) (node (node (lf 7600842271574514024582) (lf 16577790056) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9076653869361316282518) (lf 140752387571806) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 13208400238713586335782) (lf 3408183)) (node (node (lf 10404369013426366930962) (lf 693631313797922828) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 57729796874309) (lf 1135039063399366828) (lf 3187075)) (node (node (lf 1335331) (lf 127552879132686) (lf 1335331) (lf 1335331)) (lf 1098999269653364884) (lf 974951) (lf 131954281512988))) (node (node (node (lf 1105927) (lf 131956429291616) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 1071946878650286116) (lf 7449600047) (lf 7449600047)) (lf 8657838161) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 8191020976244990836744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104466155454618) (lf 9445804944504986124382) (lf 104466155454618) (lf 104466155454618)) (lf 66527500509225) (lf 3260747)) (node (node (lf 1946378253) (lf 1044912086343876620) (lf 1946378253) (lf 1946378253)) (lf 1925327) (lf 140203773255855) (lf 783720903363379224)) (node (node (lf 125905424130211) (lf 8781343814799604269076) (lf 125905424130211) (lf 125905424130211)) (lf 14832853203) (lf 8523849851) (lf 1080989265364287516))) (node (node (node (lf 9740205143286557491204) (lf 1112479277041090568) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 417827) (lf 120959433146436) (lf 417827) (lf 417827)) (lf 1876069) (lf 3195157)) (node (node (lf 6641530511650192507012) (lf 9445471630853560107016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819325087) (lf 7315742819) (lf 3162463)) (node (node (lf 86321998758028) (lf 8781713105571002810380) (lf 86321998758028) (lf 86321998758028)) (lf 14966972559) (lf 679987) (lf 6420178592157042720796)) (node (node (lf 8412526040113757855876) (lf 1153002877057892372) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68725718556701) (lf 8389615725) (lf 1008911880251244574)))) (node (node (node (node (lf 1204357) (lf 8412616109902717845544) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 107762474844186) (lf 128104447402149) (lf 128104447402149)) (lf 69825364451359) (lf 140204578693311)) (node (node (lf 11611119757) (lf 1062957276212330564) (lf 11611119757) (lf 11611119757)) (node (lf 1515687) (lf 1153042459476590672) (lf 1515687) (lf 1515687)) (lf 128108474179749) (lf 3195179)) (node (node (lf 84122774184073) (lf 78074720927756) (lf 84122774184073) (lf 84122774184073)) (lf 125357748953220) (lf 132507057873069) (lf 3211631)) (node (node (lf 999886538786652302) (lf 107761669537806) (lf 999886538786652302) (lf 999886538786652302)) (lf 64327672045637) (lf 16712114405) (lf 1116987276057837596))) (node (node (node (lf 4630683653) (lf 138551351410812) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966965370914) (lf 8560289133987883630618) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 8265145767599913156766) (lf 9482770506747171700960)) (node (node (lf 1163400) (lf 15972884590) (lf 1163400) (lf 1163400)) (node (lf 12416622761) (lf 130857722298476) (lf 12416622761) (lf 12416622761)) (lf 131407277777063) (lf 3309885)) (node (node (lf 120407194820755) (lf 7231862344203410636812) (lf 120407194820755) (lf 120407194820755)) (lf 12101532530700077006856) (lf 13503584176538449985582) (lf 3441023)) (node (node (lf 11208532131) (lf 8560280120191559106574) (lf 11208532131) (lf 11208532131)) (lf 14967038163) (lf 2023655) (lf 8265042150715703230492))) (node (node (node (lf 2617368583) (lf 138554572800124) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 129753378816036) (lf 131404458745999) (lf 131404458745999)) (lf 140752589668572) (lf 3178765)) (node (node (lf 83418980840614172431630340) (lf 84671522357256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 8389091381) (lf 128108608659625) (lf 3211601)) (node (node (lf 6241361941) (lf 129751768203276) (lf 6241361941) (lf 6241361941)) (lf 1925259) (lf 9372026984762365821102) (lf 1008900884732313624)) (node (node (lf 99517413531813) (lf 8191093040436098662420) (lf 99517413531813) (lf 99517413531813)) (lf 16846151899) (lf 8523833435) (lf 1135039057962696732))) (node (node (node (lf 11342520455) (lf 16577036300) (lf 11342520455) (lf 11342520455)) (node (lf 1466531) (lf 130855037943876) (lf 1466531) (lf 1466531)) (lf 57731139018789) (lf 3162395)) (node (node (lf 7822230220957683957892) (lf 9445615746041636225032) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 17114325151) (lf 8255299691) (lf 3342687)) (node (node (lf 120956816359564) (lf 8559955861018387841038) (lf 120956816359564) (lf 120956816359564)) (lf 1513262256791076936) (lf 2007267) (lf 6862945485923151052828)) (node (node (lf 11342766215) (lf 129752305074196) (lf 11342766215) (lf 11342766215)) (lf 12839492374438441811996) (lf 141304224768237) (lf 837764099965665320))))) (node (node (node (node (node (lf 286725) (lf 864793394311282728) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 8560289130689348747284) (lf 15503581351) (lf 15503581351)) (lf 139103322218653) (lf 1153060609606975724)) (node (node (lf 7379454317793297612932) (lf 882803943590625306) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134702591025317) (lf 8781650085962545086532) (lf 134702591025317) (lf 134702591025317)) (lf 130307766132963) (lf 3326235)) (node (node (lf 14429659287) (lf 127552476479496) (lf 14429659287) (lf 14429659287)) (lf 565315) (lf 16846266603) (lf 3457381)) (node (node (lf 6375596047) (lf 84671925010446) (lf 6375596047) (lf 6375596047)) (lf 6107603027) (lf 2056419) (lf 8486258964412544385052))) (node (node (node (lf 1335435) (lf 1080989266169593896) (lf 1335435) (lf 1335435)) (node (lf 828755251310133384) (lf 10335420442) (lf 828755251310133384) (lf 828755251310133384)) (lf 105785658228184424664121374) (lf 2105473)) (node (node (lf 1216014782356905990) (lf 127555362160720) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1466519) (lf 127558113624156) (lf 1466519) (lf 1466519)) (lf 9003074085041039229124) (lf 3178801)) (node (node (lf 101165338640520) (lf 5682263784414951669772) (lf 101165338640520) (lf 101165338640520)) (lf 15503908999) (lf 132507057823917) (lf 3391859)) (node (node (lf 2080612377) (lf 9530114062) (lf 2080612377) (lf 2080612377)) (lf 117112149942421) (lf 16980549813) (lf 8264952078723155656732))) (node (node (node (lf 13221568645) (lf 1080987067548958766) (lf 13221568645) (lf 13221568645)) (node (lf 15839109260) (lf 882795692287361060) (lf 15839109260) (lf 15839109260)) (lf 70925010329693) (lf 3187075)) (node (node (lf 1812127763) (lf 8781280757807751200776) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 8781650099156684619868) (lf 16711688377) (lf 16711688377)) (lf 1908841) (lf 3227973)) (node (node (lf 8043618172539877081226) (lf 107761535320076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 127556839309448) (lf 140203907735783) (lf 131956428505155)) (node (node (lf 55528894308389) (lf 8781695092272004923406) (lf 55528894308389) (lf 55528894308389)) (lf 6376104027) (lf 136905641238713) (lf 8265105201110486532124))) (node (node (node (lf 10134610055) (lf 9298167929425630068808) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 8781650068370359042084) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15504023779) (lf 3326221)) (node (node (lf 117108525670547) (lf 9445426594857286320136) (lf 117108525670547) (lf 117108525670547)) (lf 173731159113756) (lf 132506789159081) (lf 3490133)) (node (node (lf 51129237020685) (lf 8781641047976964751372) (lf 51129237020685) (lf 51129237020685)) (lf 7449862223) (lf 141303419363561) (lf 131954281480216)) (node (node (lf 125906229502117) (lf 8117450179329202356244) (lf 125906229502117) (lf 125906229502117)) (lf 1810525) (lf 17114816747) (lf 783720903766032414)))) (node (node (node (node (lf 548871) (lf 900825489865244712) (lf 548871) (lf 548871)) (node (lf 2751766537) (lf 738675006653104154) (lf 2751766537) (lf 2751766537)) (lf 1135030266232520860) (lf 115457138711704186634747966)) (node (node (lf 1155085) (lf 98417297195044) (lf 1155085) (lf 1155085)) (node (lf 1098979476296319140) (lf 15570108496) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 130307497681061) (lf 3326241)) (node (node (lf 14429708439) (lf 8191345235418162102280) (lf 14429708439) (lf 14429708439)) (lf 11953940565910847266882) (lf 1941613) (lf 3178861)) (node (node (lf 122606218076311) (lf 8781343811501069385742) (lf 122606218076311) (lf 122606218076311)) (lf 14295916691) (lf 1728691) (lf 837764099160358940))) (node (node (node (lf 1409359877) (lf 105564794617902) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962452104) (lf 122056126218266) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 123710025162911) (lf 70926889590881)) (node (node (lf 11745353871) (lf 15570108467) (lf 11745353871) (lf 11745353871)) (node (lf 1368215) (lf 127558247841886) (lf 1368215) (lf 1368215)) (lf 9003074085041038983332) (lf 3309873)) (node (node (lf 10404224882845128286226) (lf 9445399575458545303564) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 126458200129670) (lf 1080994218402152620) (lf 3252619)) (node (node (lf 158336117096476) (lf 1071934784022380558) (lf 158336117096476) (lf 158336117096476)) (lf 134704470204565) (lf 9298276040562678857908) (lf 1008911880117026844))) (node (node (node (lf 11074183301) (lf 131954281758778) (lf 11074183301) (lf 11074183301)) (node (lf 385039) (lf 11006509092) (lf 385039) (lf 385039)) (lf 70925010313297) (lf 3326211)) (node (node (lf 14161191059) (lf 5682263782215928414216) (lf 14161191059) (lf 14161191059)) (node (lf 9150449853405299277976) (lf 8781713149551467921500) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 66527500738633) (lf 3490121)) (node (node (lf 237595) (lf 8781532961585907662860) (lf 237595) (lf 237595)) (lf 876635) (lf 131407411994799) (lf 774711505085333528)) (node (node (lf 10773348927599102173188) (lf 693635711844433940) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8255135771) (lf 1153058410315284664) (lf 9150593952646429409308))) (node (node (node (lf 1368199) (lf 9298276029010826690656) (lf 1368199) (lf 1368199)) (node (lf 2490408) (lf 999906875724660804) (lf 2490408) (lf 2490408)) (lf 15504007331) (lf 3293455)) (node (node (lf 117108257235077) (lf 8117306057544056471560) (lf 117108257235077) (lf 117108257235077)) (lf 12953575583) (lf 9150666052578913616040) (lf 3277149)) (node (node (lf 121506572230805) (lf 8781650055176219508748) (lf 121506572230805) (lf 121506572230805)) (lf 1958095) (lf 140753663541480) (lf 1080987066072563736)) (node (node (lf 8412490009117514285188) (lf 990873288056635412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68725987057749) (lf 16846119099) (lf 1080959578684112926)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144019869743693864) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7046766601) (lf 8781388854094412939290) (lf 7046766601) (lf 7046766601)) (lf 69825498701911) (lf 141304358887647)) (node (node (lf 147336437276676) (lf 999906881429028932) (lf 147336437276676) (lf 147336437276676)) (node (lf 93696104730989123072213014) (lf 999920069864292432) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 130307766132901) (lf 3326245)) (node (node (lf 1677910037) (lf 8560289124092278980616) (lf 1677910037) (lf 1677910037)) (lf 125908377215173) (lf 1639378441399517284) (lf 3309933)) (node (node (lf 122606218043535) (lf 8117306060842591354894) (lf 122606218043535) (lf 122606218043535)) (lf 981902380739747986) (lf 8389566549) (lf 1008900885000749084))) (node (node (node (lf 2483134469) (lf 105565599924282) (lf 2483134469) (lf 2483134469)) (node (lf 163834346455074) (lf 140747824168986) (lf 163834346455074) (lf 163834346455074)) (lf 140202699612319) (lf 141304224751841)) (node (node (lf 9597722761) (lf 15839158380) (lf 9597722761) (lf 9597722761)) (node (lf 8120639541) (lf 129757942218856) (lf 8120639541) (lf 8120639541)) (lf 131407277777123) (lf 3178813)) (node (node (lf 10404369013426501148690) (lf 84671790792716) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 44535120437257) (lf 1957999) (lf 3219847)) (node (node (lf 303139) (lf 129751902421006) (lf 303139) (lf 303139)) (lf 1098995421161226388) (lf 974935) (lf 1116998271174115356))) (node (node (node (lf 1006706695) (lf 1135030264285593696) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 120957285662756) (lf 7449468943) (lf 7449468943)) (lf 141302345490653) (lf 3227913)) (node (node (lf 1220629) (lf 6051225685288554807304) (lf 1220629) (lf 1220629)) (lf 137451705688242) (lf 132506789404901) (lf 3293515)) (node (node (lf 6241361947) (lf 120955675049996) (lf 6241361947) (lf 6241361947)) (lf 1695883) (lf 9372026984762366017742) (lf 837764098891923480)) (node (node (lf 99517413499043) (lf 7231862348601457147924) (lf 99517413499043) (lf 99517413499043)) (lf 16846135515) (lf 8389615723) (lf 9150611967044938924060))) (node (node (node (lf 9740205152082650513412) (lf 1044933528968298504) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 417811) (lf 122058944790596) (lf 417811) (lf 417811)) (lf 59930162520133) (lf 3227925)) (node (node (lf 7822122132367603810436) (lf 107761266884616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 17114325179) (lf 8255283307) (lf 3277151)) (node (node (lf 120956816408724) (lf 81373390077966) (lf 120956816408724) (lf 120956816408724)) (lf 16040714383) (lf 111830139851395718072385586) (lf 7895918118056491204636)) (node (node (lf 3154452519) (lf 120956211920916) (lf 3154452519) (lf 3154452519)) (lf 12839366271999406669852) (lf 8658067565) (lf 131954281529374)))) (node (node (node (node (lf 1335429) (lf 1080973873006575656) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 8117450182627737239578) (lf 101716168319113) (lf 101716168319113)) (lf 69825364418591) (lf 9445881521099734106334)) (node (node (lf 95118293049477) (lf 1071964475467087940) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515671) (lf 1044957166320730192) (lf 1515671) (lf 1515671)) (lf 134706081079493) (lf 3244331)) (node (node (lf 101715094446217) (lf 8190993956846249820172) (lf 101715094446217) (lf 101715094446217)) (lf 1026937276696404100) (lf 139104127639781) (lf 3285391)) (node (node (lf 999903581552459926) (lf 8117450176030667472910) (lf 999903581552459926) (lf 999903581552459926)) (lf 51132995510293) (lf 16712114389) (lf 1135001674567352348))) (node (node (node (lf 4630814725) (lf 139650863038590) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 8707863086577828479002) (lf 130303739076749) (lf 130303739076749)) (lf 9371954918371161129118) (lf 9482770506747171700928)) (node (node (lf 1147016) (lf 1071977664975962163) (lf 1147016) (lf 1147016)) (node (lf 12416622745) (lf 140753327095916) (lf 12416622745) (lf 12416622745)) (lf 15638257831) (lf 3326269)) (node (node (lf 6862900449933387776138) (lf 90169349013516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 15638012101) (lf 13503584176538181550126) (lf 783713205909569566)) (node (node (lf 15235063971) (lf 8707854072781503954958) (lf 15235063971) (lf 15235063971)) (lf 14430134423) (lf 2023639) (lf 8412616103305648078876))) (node (node (node (lf 9597689991) (lf 139654084427902) (lf 9597689991) (lf 9597689991)) (node (lf 104465350049934) (lf 130852890460196) (lf 104465350049934) (lf 104465350049934)) (lf 17181712606) (lf 3195149)) (node (node (lf 83418980840616371454885892) (lf 8117261021547782684680) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8389091357) (lf 132506789404841) (lf 3244369)) (node (node (lf 237581) (lf 130851279847436) (lf 237581) (lf 237581)) (lf 128657491869834) (lf 9372026984762097385646) (lf 131952939302936)) (node (node (lf 95119098552453) (lf 8707601874500905631764) (lf 95119098552453) (lf 95119098552453)) (lf 14967070875) (lf 17114833147) (lf 9298275991627431346204))) (node (node (node (lf 13490004103) (lf 98415820800014) (lf 13490004103) (lf 13490004103)) (node (lf 1466515) (lf 140750642741316) (lf 1466515) (lf 1466515)) (lf 64328745918533) (lf 3195163)) (node (node (lf 7822230220957885309060) (lf 9127460872) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9371810785588751483038) (lf 909419) (lf 3514795)) (node (node (lf 1302559) (lf 8781316789903305113614) (lf 1302559) (lf 1302559)) (lf 184723389923400) (lf 2007251) (lf 864783497901178908)) (node (node (lf 15503532199) (lf 130851816718356) (lf 15503532199) (lf 15503532199)) (lf 123709890978005) (lf 141304224719085) (lf 105564660367400))))) (node (node (node (node (node (lf 548869) (lf 7379535391378320605224) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 8781650059574266019860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139103053717661) (lf 1153060609606975708)) (node (node (lf 1155211) (lf 98416626106394) (lf 1155211) (lf 1155211)) (node (lf 134702591025301) (lf 9445777908613570691140) (lf 134702591025301) (lf 134702591025301)) (lf 128108474425541) (lf 3178785)) (node (node (lf 10671546515) (lf 129751499767816) (lf 10671546515) (lf 10671546515)) (lf 811075) (lf 16040943843) (lf 3506533)) (node (node (lf 6375858207) (lf 8117261024846317568014) (lf 6375858207) (lf 6375858207)) (lf 5704933395) (lf 2056403) (lf 1080956280014962716))) (node (node (node (lf 1335443) (lf 1117024660258488360) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468516) (lf 990876586591518746) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 105785658228184424395685918) (lf 70927023841401)) (node (node (lf 1216014783430647814) (lf 129754385449040) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564839) (lf 129757136912476) (lf 1564839) (lf 1564839)) (lf 9003074085041039229092) (lf 3211569)) (node (node (lf 101165338624136) (lf 7231790286609372577804) (lf 101165338624136) (lf 101165338624136)) (lf 126458200178888) (lf 139104396091565) (lf 3424627)) (node (node (lf 6509813785) (lf 990869989521752078) (lf 6509813785) (lf 6509813785)) (lf 134705007206597) (lf 16443547861) (lf 1080962877084827676))) (node (node (node (lf 10000375941) (lf 1008911881727639604) (lf 10000375941) (lf 10000375941)) (node (lf 129753983254668) (lf 107763145932836) (lf 129753983254668) (lf 129753983254668)) (lf 6510338141) (lf 3219847)) (node (node (lf 5570256915) (lf 6051171642093026263048) (lf 5570256915) (lf 5570256915)) (node (lf 12416524441) (lf 9445732885811436437596) (lf 12416524441) (lf 12416524441)) (lf 66527500755045) (lf 3260741)) (node (node (lf 1286173) (lf 8117450174931155845132) (lf 1286173) (lf 1286173)) (lf 647235) (lf 132507192058031) (lf 6198808653873847435288)) (node (node (lf 10773132748219717271556) (lf 8781713106670514438158) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 6241869851) (lf 141303956185273) (lf 9371909845535072895004))) (node (node (node (lf 11208351879) (lf 1080989268317077576) (lf 11208351879) (lf 11208351879)) (node (lf 20401471528) (lf 9445732855025110859812) (lf 20401471528) (lf 20401471528)) (lf 15772459235) (lf 3162383)) (node (node (lf 117110136283283) (lf 7231862342004387381256) (lf 117110136283283) (lf 117110136283283)) (lf 4228341807) (lf 9150666052579048063176) (lf 3490139)) (node (node (lf 6241361941) (lf 9445723834631716569100) (lf 6241361941) (lf 6241361941)) (lf 6375989263) (lf 141303419347177) (lf 1135012669415194648)) (node (node (lf 125906229436549) (lf 8560172037099036901396) (lf 125906229436549) (lf 125906229436549)) (lf 68725987057755) (lf 17114816731) (lf 837764099294576670)))) (node (node (node (node (lf 286739) (lf 1008911880922333224) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 90170288537626) (lf 7046766629) (lf 7046766629)) (lf 1135028616763703452) (lf 115457138711704186634616894)) (node (node (lf 147336437276676) (lf 135800692539428) (lf 147336437276676) (lf 147336437276676)) (node (lf 1098979476296319124) (lf 15838576720) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 125909316706469) (lf 3195173)) (node (node (lf 14429642887) (lf 8560280116893024223240) (lf 14429642887) (lf 14429642887)) (lf 11953868501719538221060) (lf 1639378441399517284) (lf 3195245)) (node (node (lf 105014032031887) (lf 7231862345302922264590) (lf 105014032031887) (lf 105014032031887)) (lf 14698602707) (lf 9224480056518695862450) (lf 105564660269084))) (node (node (node (lf 2483101701) (lf 954858790057574446) (lf 2483101701) (lf 2483101701)) (node (lf 7181033507) (lf 127553684439066) (lf 7181033507) (lf 7181033507)) (lf 123710025097375) (lf 141304359002361)) (node (node (lf 13892837519) (lf 15570722920) (lf 13892837519) (lf 13892837519)) (node (lf 2023591) (lf 129757271130206) (lf 2023591) (lf 2023591)) (lf 1892455) (lf 3326257)) (node (node (lf 10404368998033204142098) (lf 6051225687487578062860) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 126458200178822) (lf 1135039063399415980) (lf 3449251)) (node (node (lf 158336117096472) (lf 120955809267726) (lf 158336117096472) (lf 158336117096472)) (lf 1098999269653364932) (lf 991351) (lf 1026926278626541596))) (node (node (node (lf 13221666949) (lf 1135012671696896058) (lf 13221666949) (lf 13221666949)) (node (lf 909359) (lf 990882084149657636) (lf 909359) (lf 909359)) (lf 6510321745) (lf 3383707)) (node (node (lf 10403111059) (lf 6051198663690790535176) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 8781695136252470034526) (lf 1531963) (lf 1531963)) (lf 66527500738601) (lf 3162443)) (node (node (lf 6241361947) (lf 9395896332) (lf 6241361947) (lf 6241361947)) (lf 1486246157188972610) (lf 140203773485231) (lf 8264898033328603856920)) (node (node (lf 95119098552483) (lf 84672327663636) (lf 95119098552483) (lf 95119098552483)) (lf 104576584825608357357961242) (lf 1121531563521933496) (lf 9371954881531346681884))) (node (node (node (lf 1122313) (lf 1117024664285020260) (lf 1122313) (lf 1122313)) (node (lf 434227) (lf 1044942872669454404) (lf 434227) (lf 434227)) (lf 15772442787) (lf 3326223)) (node (node (lf 117110136316053) (lf 8191093033839028895752) (lf 117110136316053) (lf 117110136316053)) (lf 17114341567) (lf 1925227) (lf 3293533)) (node (node (lf 121506572230797) (lf 9445732841830971326476) (lf 121506572230797) (lf 121506572230797)) (lf 1695887) (lf 140753663525096) (lf 1135039057694261272)) (node (node (lf 8412526037914533249156) (lf 999880487445594132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 53332555767837) (lf 9372081034554964132026) (lf 864793393640194078)))) (node (node (node (node (lf 1106053) (lf 7822320299542938452008) (lf 1106053) (lf 1106053)) (node (lf 89464347826474012186542088) (lf 9445471640749164757018) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 53332690001951) (lf 141304358887615)) (node (node (lf 10537246853) (lf 1044942877702815812) (lf 10537246853) (lf 10537246853)) (node (lf 1515699) (lf 1044956066809086032) (lf 1515699) (lf 1515699)) (lf 134705812644037) (lf 3375401)) (node (node (lf 1677893641) (lf 8707908112678497615880) (lf 1677893641) (lf 1677893641)) (lf 125358554284229) (lf 200119438647396) (lf 3342701)) (node (node (lf 122608365592719) (lf 8191093037137563779086) (lf 122608365592719) (lf 122608365592719)) (lf 1744981) (lf 7852564565) (lf 1026915283510263836))) (node (node (node (lf 4630618117) (lf 123158188621920) (lf 4630618117) (lf 4630618117)) (node (lf 163834346553390) (lf 8560280126788628873242) (lf 163834346553390) (lf 163834346553390)) (lf 140202699579551) (lf 141304224751809)) (node (node (lf 9530605704) (lf 15972810803) (lf 9530605704) (lf 9530605704)) (node (lf 3825541145) (lf 130857453863016) (lf 3825541145) (lf 3825541145)) (lf 15638257891) (lf 3195197)) (node (node (lf 87421711769747) (lf 8117261023746805940236) (lf 87421711769747) (lf 87421711769747)) (lf 57729259970569) (lf 13503584176538450182222) (lf 3416479)) (node (node (lf 319523) (lf 130851414065166) (lf 319523) (lf 319523)) (lf 1098999269653250196) (lf 2040055) (lf 1135012669683630108))) (node (node (node (lf 1543577607) (lf 1144037463540351072) (lf 1543577607) (lf 1543577607)) (node (lf 7449468943) (lf 122056797306916) (lf 7449468943) (lf 7449468943)) (lf 140752589668572) (lf 3260681)) (node (node (lf 46732801187861) (lf 7231817306008113594376) (lf 46732801187861) (lf 46732801187861)) (lf 137451504287898) (lf 136904835916005) (lf 3342667)) (node (node (lf 1946329101) (lf 122055186694156) (lf 1946329101) (lf 1946329101)) (lf 1925339) (lf 9372026984762366017710) (lf 105564660236312)) (node (node (lf 125905692565667) (lf 738671708118220820) (lf 125905692565667) (lf 125905692565667)) (lf 14832853147) (lf 8389615707) (lf 9150620974244193681436))) (node (node (node (lf 9740205152083657170950) (lf 98415686582284) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1482931) (lf 127556503011396) (lf 1482931) (lf 1482931)) (lf 59930430971973) (lf 3277077)) (node (node (lf 7822230220957885309074) (lf 8117450172732132589576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819226783) (lf 893035) (lf 3293535)) (node (node (lf 120956816408716) (lf 8117234003248553295886) (lf 120956816408716) (lf 120956816408716)) (lf 53331750412361) (lf 2023669) (lf 8264852999531353325596)) (node (node (lf 11342766243) (lf 122055723565076) (lf 11342766243) (lf 11342766243)) (lf 12839492374438441861148) (lf 8658067549) (lf 8412724190796216795166)))) (node (node (node (node (lf 1204359) (lf 9298059825442386935848) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 8191237158922709663770) (lf 128105521160357) (lf 128105521160357)) (lf 69825364353055) (lf 9445881521099733975230)) (node (node (lf 774704907278172292) (lf 1466448) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2023609) (lf 1153043558988234832) (lf 2023609) (lf 2023609)) (lf 134706081079461) (lf 3260715)) (node (node (lf 828746454143238280) (lf 8559928838321111941132) (lf 828746454143238280) (lf 828746454143238280)) (lf 125358554259588) (lf 130307900350637) (lf 3309935)) (node (node (lf 999903581552459918) (lf 8191237152325639897102) (lf 999903581552459918) (lf 999903581552459918)) (lf 12544308438262509879316) (lf 16712114357) (lf 6641611578635998052380))) (node (node (node (lf 9463472261) (lf 131956429127776) (lf 9463472261) (lf 9463472261)) (node (lf 11611177100) (lf 8781650062872800903194) (lf 11611177100) (lf 11611177100)) (lf 9371950412022486253726) (lf 9482770506747171569856)) (node (node (lf 1204243) (lf 6051162634893771505672) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 140753461313646) (lf 16711622837) (lf 16711622837)) (lf 16040911075) (lf 3350935)) (node (node (lf 8043492070650799079562) (lf 8191093036038052151308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 13490495625) (lf 132507192090855) (lf 131952670171176)) (node (node (lf 15235080355) (lf 8781641049076476379150) (lf 15235080355) (lf 15235080355)) (lf 14967038103) (lf 113643749955258445950943288) (lf 1080973872201269276))) (node (node (node (lf 10134560903) (lf 8265096218100487585864) (lf 10134560903) (lf 10134560903)) (node (lf 130854635823270) (lf 140748495257636) (lf 130854635823270) (lf 130854635823270)) (lf 17181712604) (lf 3244301)) (node (node (lf 99516071190675) (lf 8191047997842755108872) (lf 99516071190675) (lf 99516071190675)) (lf 8389042205) (lf 132506789388457) (lf 3260753)) (node (node (lf 6241361933) (lf 140746884644876) (lf 6241361933) (lf 6241361933)) (lf 6376005711) (lf 9372022478413690945710) (lf 1080962876816392216)) (node (node (lf 125905692598437) (lf 8781388850795878055956) (lf 125905692598437) (lf 125905692598437)) (lf 14698569883) (lf 16980599019) (lf 9372062967922403770396))) (node (node (node (lf 11342651529) (lf 990890333842407438) (lf 11342651529) (lf 11342651529)) (node (lf 1482805) (lf 8191345268403510935620) (lf 1482805) (lf 1482805)) (lf 59930162274341) (lf 3244315)) (node (node (lf 10268893331) (lf 1044909887320621064) (lf 10268893331) (lf 10268893331)) (lf 12953567416) (lf 876643) (lf 3309923)) (node (node (lf 2080595983) (lf 6051225688587089690638) (lf 2080595983) (lf 2080595983)) (lf 184724396580942) (lf 2007219) (lf 7379454319987958022172)) (node (node (lf 11745419427) (lf 140747421515796) (lf 11745419427) (lf 11745419427)) (lf 139103053766869) (lf 141304224719069) (lf 131952939434024))))))
set_option maxRecDepth 524288 in
private def p23525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf54615471f8df21c7a24bc487092e163a575c4f715d530de305853a986b017c61a44eb895e13aa61ac061056530ce1888c318e22144232cc6bf0cb130be2d0860495df0d24359c5f907ed0a5614a857515de1aca0f9c21f056507ae0f9801d03d530b60c582b298570f4c2c7493382ba24ca5fec64b0d0519f639a867c8d1706c403b8bfd0d1530a601380f8984f0b0417f4b3583621bae59a86ea984b085403b465d8e6a1972611c1df04513086028831a974f022c5d346ed8dda1c743634c1f8bce0b4a60ec5f90a25306e588826c98330a6412f4c17962209a25ddc61704b6156a49bc15d029a058449b467b86960d242fc8bba861b0d2c1a3830c8ce319ec06c87330ce1305608b89fc982708541364c118bf22aa2357c6bf0d5d303e099800f047130361c4858e9817171c1594bbb9776144a392c7250ae91ad61a486b49813011c0b580cb01f5301e0a68161144d301616888d8980711040d64c01804207b2499c14d12651ad6171813115ca1ad2387c70f0e6a2f025ffc34316e92ff638e865697f700dc23b8b0097f32efc36d4bf78e1e1cd436d467381b2194c03cc7350ce501de03c800100ed1cb615482fe8cab09b432a872d0d512d36586847716992fc65f8840897eb0e9c1d08bde97e719845e181b097e30e9c5f7c3a117c12fb6320863b058a0bfa5f5c0dd0ceb1cb433a4b03818204ca38ac67b0e661b02186cb0d08ee1c54581830c83f307e412f42d584f20b525f4c11717962f9e0d48be58cf61ccc3434be384da2e845b8468d8d7e1a325f0c35d17bf1424283858e977302245dc4bdd85720bfa5edc28305652f6608980f497af18542ad45e38bc60b525eac16b019603ca5e9c24d04d11ade39a86b697a30b0c17f4bcf961e1c325e6c11d05652f2e1a48b5097930b441714bc78e260b8c35cc71d0d71199635f8664978b1594308855a97871c743454bc18d4e09a234cc6990e661a925dfc7350dd52ef603780bc8e171c2c397873a97771c4c58483f6977302cc5dbc05d01792ed61e8861508aa10f25d9c5a30c092ec60b083f6975f012c24d831a975b022c0658b26975709241344ba982ba024a5d3c0cb07ba04fa5d2c381174709b45d0c6ad0dc12e0e1a58b82973f16f42dc843e973b16f42dc84389737087404245c58b8a163a5ccc27f03dd1a0638e8680972f113c5544b9585a204c25c9c44f14e52e462278954971f01140424b8d80c60cfc1954b8b84ba157a5c4c479148d2d3e38687150e661be433d8663169d2e0e5c18090970f144c5b786ee970b09f413d802897072b842894b81842a20725bfc44f15452df6004812e96f712e419e832a96f3044c042820904d92dde2f885128d5b1be43564b49806e2d22011c0230036027a111c223023a02125bac04f07520c625b9c03302ae023a5b8c44f07012bae0198aeb01292dbe37c871496db014418e461f82120f02169c5b90c3d0a3613c828f051a0b4c02681d516d7032c0144b6984ee03a415e828e96c709e45b146d78dae0d3a5b3c6c30db52d9633286bf0dc52d8e17982d28b9b16dc2e64b6180ea2d7e396865496bb0974102855496b719a45acc7350e1d066614e829903312d5e0438b55811202e25a9c3c9031204ba5a8c0c1025d2d3e0478003025d1b0e39a86c2969b1c441884b4b95ca196a5a4c08f061e2d1e33286bf0d952d160fc825d0532089a5a1c4850b1d2d0617c8558967f059c49b4b3d8116021c011801902ee03d259dc5a10c0d0a4e13b82928d6309e4358419f84ee0ae4147419b83360aa40cf4b3983562cde32e8b358e6a1a22599c5a50c0d1ac617482d28c9f193c3588294966317742c74b2f8b520a42596c27705190a4613b829084c713dc289426184c20a9c1314b2b8376081a33bc71d0ced2ca61c483b4964f0f5c09f428b84ee0a2a400c77d10020b644024b2584f2178c16b4b238b7a04141c483c0963b16dc2cd8b1c96331614253481584f20b4a164c5b7059112b62db8b18895316ec100846d09850c0e2bc85870765049e254857b09590486093829d02410c0618182990601204e40a880f0c56204a164c2c90b3a173a163c2c704551c4638886c58e5a1b122e8c04b063515062db82c90ba108b611682a90c410ede2de854106ba0e3c21885e707820aa430f43b1876215f41db4b218af2161c1d74b1f820a0492116c5b90782161c30e422984520a6c1164b1d8592173a58dc2cb0ba12c6616585ce962f081423284c2962b166c2e44b13821a10dc17d83c10b0e187a588c65d0e6a1a9a587c7330d311a6e182847700620c42323c6470d3608d2586c4770a212c2e3308b098e3a1bb2583c30508fe00f418846a1805e084403a464b8c961a82582c50106b92c0e37c86c896030c44324c6490d892bfe36486938df21a4a57ec3d90b1d2bee0538ae304692be639a869a95ef09540534ae395c61a6a57ac3dd06b92b7e01a8adf0121191632d86450d322bce27e824f04692bc601e820f08f60722577c7370e491926324865f01212bb627b851095d7198c32587150a212ba633480a695cf029c1a582348ccf1ccc3334ae58e6619ea571c7350cd12b8638a86f90cc52b7e0e4865f0d231cb43484add88f2144256dc3710ab907f62dd81fd05652b661ba80b283c3074c0f0802895af0b0c0924ad583fa130a0eec1050781073e0e781dd0051) (ReplayFast.packedGroup 6 0x11e42888d550d2b1a5438b4d598cb21b8a6abc601081135560da81c888770dcc21d4ae18a222b840484d5396ca02426a8c2670152353e33386a49a9b11a42328029065a0cac1b5861e973704745cd4d4b88aa10326a4c00b1a25351e1b58b229a8b12f41594d4386d60caa6a0c45506012d361828b4c9a7f079407b4d3d8a02156a5d3c191174d34ee1a880af17891cee025873a9a730c4436486cb0d26196469bc1c91a6b002c03a4d3382fa06a2698c33d175d337e1248cde9a5f0b542f5835c9a5b11cc2e84d2b95fe0722694c4650b1d349e1ed83d919f9349627b851116de1b3a691c4691a4307fc0e04d1f807a11fc1894d1d872e2f6239dc0cb18121cec04f4d1b89ee1b42100c4650402075c0e04cad868632b268cc42307720ca268bc36d17c1345612a80a89a2713dc11a4cbb828632ec09f45af8b5e0c3a57bc36915ed34461ce8c770b5f1bb463642b5856a16ba687c2ad04bd343636386cb0cee1964684cd0901b1342e206840b0b46177c2c74d09801201ca683c0c119b13416179814298ef00ec63b4d0382fa06aa680c389076533fe1f083df19fb122c24e858e99f705fc1b480a90a721c7c336446d840211b40e04cf988fe33ca67bc33f16e933d602083a9177603d407d85a9023a2cb2679c4f10a2133c62d084a699df13dc5864ced86ca1932675c2bd051d33a60d98af299cf096412d82b299cb0e8c6514195832a065c1594c6d888e31b2671c0cb028533861ae81430bd60b5266fc17d01653376066839587760e5266dc1d9005133660c083c9025d335e27e823480cb019403382b2985b063c6164cd5873e334e372857499a3328c1ae4ccf804207ba666c61508bd332e57180a8964f05b45934cc982360aca663c06d056533161b381850149330e17982d49983180c1d5840e997f140457ac08b15e932f6207814319770bcc2f14cb989422eea65bc33f009e0ea407a80fb02020af40924ca5994a023a65ac11700e51ca61b687288e2b1c541874ae7849a06d45734cb3847a012404f4cb18a0230e25a3cb4717d132be25e832c8b9b167c2e64cad89262c6a655c367031202a2654c0f30b5603d2653c03708f60244652cb470621328e2828ca18a06163a64fc0f301ea16ac5964c9d8c0214ba624c4fd036a312207ec0fd038d326e615858f0a0a0d7264cc4cd0f11325e29685310c0215b264ac58907812dee280836d0ac22dea2e6c2bf0b99324e06683949923128461040fd84fe03de07e801b01ed323e245849d062a30ac2078c8d8a3a0d72645c3df0b1d322638486f90901321e3018c2b06b9321617885e2990705941ce8b4899032d7c0394c7f8bfa163a63ec6010a551526331865b0c96199c2a44c7b867e128458d4645806a06d4322809498f311ec1884c77873a0c3a63ac2bb0c4716ac14745e980a2128418f42f585ea17a43114b4389222d0a381c46509851b4e24087030da531ce317860698e31a4432f809498df0e241e04c6d878a0fd2635c3bf02211996332808e98d3127429885a3063d319e2d1860698cb0cc41954c638016028a630c04701f5317e1c680d298bb001411a4c5b8c2a10e262cc2490469315e33380a498ab06d411a4c5389720c9a57ac37115e9314618c8c4f8b4e129a626c039039a03742398397063d312e031802895d309345748af909ee0934368801304691cee07a85a903ca0af459646d7846a1a8c36b46bf8c1e1afc39d4489837a1222624c2570469311e1e286d6988b0dbc03482490165310e0dd802898830e942c74c3f82ca00cc04a4c3d809e0c7a619c513069a0fda5fdc48f0946163a5f4c39d0625139e25784e680232b941e3812f00221932581c3c716052f16065813e9777013c1d4831e976b0cf45ba4b7b8972156225ac36d0651122624484b508e12d4e1b7806901652c9e06580f496030204194473789ee093411b47358bd20bd416a473383122d4c397c00901491cae27882550a751ca625c832a8e4f01a437e4549814e002c11a43b78a920eda392c14917d11c8e01b8b008e330c145fd470586ea2eea2dfc5091789088e0208222845b16e411644b38b6612ca258c5b309610c3e182830e86270c141894311860a0c422d7c5af0b7d183e2d8860e8c1b16c430645e384f2178a37ec36d16f51b561b88bb48d7f1cbc36a40158d7e005235ec6bf0d791a8e35f86a28d2b1afc34a46858d7e1a12337c6bf0cdd1b4639a86d08d1f1cd434743cf8dfa0f3a372c6fd0dc91b3637e86cc8e071c8c38246ff8e6e1c9237cc7370e05118e37c84628d771be435d464d8e661932379c7330e311b9e39986f28aeb1cac2ba46d58e4e15d2369c7290ae9118e37f8462879f1b9c1e7434f8da60d3a368c6d1069d1b3e36a834e8c9b1b3c1a740158c9a005258ec305066e11dc0188c329637011418d461f8722187a58bc08b164d2c4e2dc8b128b6f16dc58d4b158b6e2c5256cc5bb162d05060458140827b022c09e41438116050a0a2c08b02891a6e19b869a95ab022456c40b3811202ca30ec5b90c390b5e13c82d68c4716e4311413f811604fa04fc087013d173e2db85ce8b9716dc2e545c98b6e1722310c5b90c41034e13e80d2851f09dc147471d8b762b52261c5bb0985070613d81c083bb16f40ee43c18b7a0f02270c4e116391bd638e86f4987701441d384a3063d30e61b6835c9857)) (q (ReplayFast.packedGroup 6 0x11341bf4beb97d6197a5a4c30516913a0e025809e975b05b45d64e81867e2c6a6dbc27104de05741704d5d9b6e3572688c15b1a212d9671d8b651c910de636d8378979705245e54ddd86f637746834e7f86d60d7273ec6d90cce1b6c57c824d1cf735247124d8386be360a1bdc35f06f52f6e7328bda9cf301546624e77878a0fda65ec17101960f5c65e8d6c9a0f05246834e75847a14c2739c16b174d356e0178d5a9ce316742e44e6f80160722736cd5504ce39ae34886a887fb0e841fe8be09843126c6104d5b8422356a68cc3671a3139a6022833f063134ae69583108abb083402a802f0aba01d21bdc44b06f52b9e1b18d5c8abb1944333865315f22b9a2abc55d06a6155a733c0cb027939960368c428aa70414091454f8a9e154c1ae40ef8b5603bc6754b5d86b60d540448b5d04c10ae615c8e638b4a2cb2307c5990b91174e2e9860e9cc30bc42ad4e5f810e02e239ec1890e7908de5878ae5046e08cc1a6800f0265332e1b48ccb189139760c28a2c9cb7199c572800b001e05fc052c0a5025d0afe15f828e9cb31ae433040a586920292515c14b02be28aa72bc17f030226c2588c26d1622024a72ac59d0959394e15483c09ca30f1c1688b7d17fa365a727c0a91a9f353c1344e4d86fe2e841344e4b82de027a724c1690125391e0da8af280b300d4048405780ae0162722c0690051390e26082b29c83093471fce251a9e099a71ec24d04cd38ee227837e9c73063c0658ce09b2f13f46cb4e3786be0dfc36d865d0cfa023c0018cd89737010c5cd4e35838200a2351c5390d4608d2710c0690dc2388438f834d0a6d38ce35b82e097f32fe41fb4c0199520ebc07a4017802e3002010c02109520caa718c5390d471a8c3904e2f80c60caa716c36300aa0df46ac807496fb0b440aa8132814705fc0d686890d0e19f433380a901460d245be428b85760a2a715c16103591ca603487289c5308640dd81e89c4f032408d80f89c4b09340534e23893e12342c74e2186de1b8436c871f0dce1094210817d077202cc1978249095e14f270fc4431c3b0d7c1bf4a8586c20d7c5424e1b808a0c7270cc4610965315e0c28c569c2f0dd403484bf065538561b0837e963b13dc58e44fb89e213ec3694dc78a02362460f835c8d9f0ccc6e38dd8869f13dc168834f0d9e1a043258133001e36a2709c3c7029e04ba359c161088e0f143594e118a32147c3ff4e0f89ee0dfc706cbf70a21382e0188335061d38261a18b1a9a330f143738667088e33140c280531a311bc608683c08ccb0fdc33286f09c0f168c1d94b4b9696023a6abc3d108aa355a585cb0b012532be0368cae998f01ac6634d7982de35e2702c1910289380e025831e80b30164327401d804e007407c4c29809a30a40f84e0187060e7a6ffc2d5028537f65e186df06f537d65478df514f137ee0a58da49bf3356403b4df780d20dbc1944c5386da314a6fac335120d37ce194836b08b937c63568bd29bdf0cd41bd4ccf802e333a661c143198604fa6f6c04d01f237ae01381ee9a870d8c1bd40ed9a860f02070c0ed01c200a2419cbfb00a20c7a3c7c78f106a0b644194c5780aa315c03a4de98972156412e806907820cba6e5c83b106a0b6c419410381de372a07fc10301fe00a26f3c037012137961b180a69bc7151c4334c6184ee09f46304825841e20926f0c1470821377e23f847912951cce572866706ce1cca6eec6810dbd376e32e86db06f9073610782810399376623b83330621375e2b18d8c9bab1a4c0e3467f8d2219fa6e9c4851855329601b8ca49ba304240144dcf897e0cba6e6c5bb0b72157a6e5c5ab052137261b180a89b8f2d9c1be4dc580760c3a6e1c37d0076369a433c82710cd23c610a820f11e116462b1852a856b164415a4649806e19241874dc18b7616e42aa4dbf805e015403a4d9380d60caa437c04d01e51c8e182872290d30cd46c9482790d2209c268886e90d3134c266882490cf207443384cf10d136f627883610c9936ee1c08511066211cc18e442782fa0ee42134db98e5e04ba0b2c165187e2c2e58583f49b6f1b6c3618c769b6b0f141af86d09b6711042084c63849a09a435386a515f2199c6318d1299f7095467d4db18296024a6d7c0371ad52c0e58180dd05b60fe235ec6bd0de136b618786ed07e936ae5b2837e9b5313dc11c4da796ce0c3a6d2c037011d368e2a38da1840a130a6cfc3dd028136760148b8503fe0aca2f0c5df0bc20d726cdc0ad0341366600b802103e1365e12782369b2b0d04031872885931384164831c95c300d423c8ae0885715e42be842b07820aa41694d938d362c743628d9186961b741be4d8f86c60df46b080a69b1b14042974d8b8bba0b4a6c4c3d11b0f0dc41ae4d8586c20df256fc47915bd360e221837895b7185456d4d81889a0de26bfc5f10811359e1e18d669a0b14042954bc59a0a2f126beccbd027d35ee1ab852c9af30f5c2054d7786ae102a6bac45518b535ce0238171013d32d60168cb49ae30eb46204d6f87ba35b60b58bc49ad7057c0474d6987ae050a6b3c5f10819316e1b88c5a98af315c328412b95f2197427b86d101260244095800504713286299852d0bbe32825ccc05109360c7a06dcb9901b535962828503074e0e842c74d6398ae1b626b0c66f0dc5357e0bf80a49abb113c1bd4d5b89ee) (q (ReplayFast.packedGroup 6 0x23341af834b0dc21ab436d8b5919de144c2df82690bf217d4124890f121a244c25c856515b516fe1a586db16b2144c677835f0d862be446983971b8a0c3c0028d131b5209242df83d107ae0b4446f48d38be20f9467183d11205233678d800500762332468c5f902c230ca466c6db15f22d6418284f719de344c6d485130da2092416783c30b7e233416885f919122372466c3c311a236d41e388d31d7a23322dfc6db16b213dc28985f1059e2bb423986e30d1a1b84356837504da0b4416e85f50412005c60188cd10e2239447083ab074616fc244858e980705040b7817d1806103278ec171081d3c6e36d830509ee1b44361830f16b2144c1f485f107860e5c671c6e30d1a1b843568901081e10240a3844104d231140d64017881e102422081ad02fa2b5404d8016991305ac67144b188c232242584f09885a117243dc0bd0d4702d443d80b50d453bb623f8eec823b047478446a38d46253a78cc3c71b79343e1548d0e9e2f2c3c689428b84ee09ec0f741db83b60a2a78ac37d1e272e841334f11807a31e2252c27704f615fc2c584a503dd3c3e020811b019203d2786c2a703393c2e10e821905651afe12986be8d2f2bb4579847303663c2a327c47315d9085e3278697042d3c2e12281ec9e130a0c4374f07823603240884f0583023bda781c15903591a8e05a86a29e0313dc62a46a38d46256a77fc6e11b231c7c7664935985a2eb2351cd9106de01741a0832b095e24d46ca86a312793646178893512b224f423b803d0d9e0d2c6184b07960e00f423f86c51b2230c249ac0b512690d3e1e3834e9dfb2f2c5184efb93f22f2c5174ef1821a06725bfc44b16fd3bbe5fb8cee9a8b0d041118d45065524d649a895a9d9b13f4766493585e23bbc36486e1126a3654778493592b2376400289349de336144ae49359de213dc677870d161e344c11c824916a6064416889349de30df41af89569ddf289c021805d16de192c7788eef068208840428efb01bf0dbc1948105065612f404484f715da144c23985f11dfa048c159819716a6092468981b30052037c0f74efd85320b2c161825f09da2d4c2b5842d086e18fa77dc05d1dde0d040218ef10c9602241b783290c3e00a40d98af312b93b9e021821d1dcd3be61348c4582fa311277bc14d0359390e194832b17360efc7214ef5832e3bce12d8b529de336547774bdb811205b45d680cb01f6062c0c78bda9ddf2dbc67789589d730dbc75c4eed96de2bb2775c61f00512d460a48b509dd31ab47604ed3878e3b4a76fc24f0a752f1e2fa8bc70a253b5e76f85169da7053c1fa4b17803e05bc0558b16819f04040678b169da3096c0cb8ad483e7086c0f940119c76004436c4ec1849e09a2595c16f07ae103a25dc4bb16550bc67608ed11dae02f41788ed29dcf0a0c0f442f186621ca40348a9106de0cac25e84b705e22894772c24f046d0bc6044819107ba02cc6b6825f05320bac1788d9f01360d7428585790bc20a3c6e54ed386123b4c6fa4671822e341c0a480c10ce13b8e0a682d11b2e2ff47514ee183020f242114edf9dba09b25c3c6b30bf22e1a76ecb590d4d0d3e0a6834e9da70cc41b78069065612bc76e8ed3151508de0a682d104d208dc3524ed982b63b6276ec3310e522a4276dc0cb02d603d276cc39d18d905060b783d702813b5e76880b5129d3a461ee8e909da7093c27883651d9d3b467608ed3066a0cc41848df506de01a419584af0e523b444844ed59a160d72769ced31d811a8e76a8973036a0d8427e824f0d453b564ae8bcf836a33e45e78af29da702d44ad833106de02d4034832b095e1ca44ae8ed189ee0d841278ecf8a721c8639086af04d13b3612785389d970bb417f4ec982d6399a706ce0d1c391bae0b084470d661bac0d64ec19d8202d4763cea5066a3b1619989049d871bcc3524ec1929e38e6199895899b70f5c71c4a27811201740218b8493db289c68389ec93a3052c0af89d083cf079c66d4ebf82f63a440bb4ebd83222b5400f81449d770d5c2974eb98b7616f4034832e9d6f0e241d74eb586c20d7c5624eb39aa60df2758c47b036a332a757c5bb065d335e0da8cd69d5b057c6364eab84ea0dea754c35f1d4f0f243264ea5951a0cdc47e4ced878a13f46764ea3879206040984ea186c227f274fc107020221ba563c44b08a62b1a74ec33306f931c601b8c7115e109ae124826a99170f846454db7806e36da70ec44b1c393a6e1b08e3a9d330c3c74bcb6707013a561ab85309cb31b6c70f4e3981122eb40b68e389b6f36dc72c8090811f36ac0474e93868a0caa748c0cb02893a3e1a98530965b16a45964d9b8af216142554d4d89de08ea695c5bd021a0aca61bc365186d30060848c00999700f469541cd807207322c0c5811a9932de65b8b749907095c6654c5786ce315a39dc73b1c052df61e38b7c98d70bdc6cd406b80d631aa231c30519050c1e183846297d300ec5f44e278082389a714c0431c51373e1b68dce986330c418842f986e6065c17c80b29d1b012c18c4103857a040a5b4c5a516d1122628384888c3f16f430f427384e209cc27e82389d1709d41be4beb81160f5c61c427596ce0c42137c03704ea09bc5f58da484cb0bac1324e8986663612743c3c50845300608283bd18012d065a08554987f119426d871c968f00dc5a38c3e9d0b) (ReplayFast.packedGroup 6 0x1cc08980f701ea09fc05f812f0d062b9435d868705ca06b42f88db280e7060403981a900121a2433e8cd88d6f2bcc34c8ec08d6b06a405f8bd889b306045f38d06834f23f40d384d91ce6289226cc121115221a41b9803101120f4426c8397061e1b2436386cb0c9619dc32c87b10016014c0048681139a06440a080b306ba0b3c1248d4c8d03056406c44d990d227ac512815902de35e46a08748869f05340d441a791fa2a3c3d581a685c7136419741a7829a069c32986b7151217e45e441a78062053454485f9069e0b4434082e30d6a01cc35d81a70dde2bba1a7c305069d1eae47e8a8f1122011c1b9808907a2053445a86c90c9601a475c835d170a04a416887ab1b2e0e8c1d58bdf152122d609488fd00620c3c1cb82d10f55224644888a995121c944f5489190d20dcc018808907a205341ae84ef1122194c32b8b590d862f0c18781b1072e11045bb840891231a043d84869822e27aa340c009001605341688da90d3e1a04096817d119a2d4a3d8ccb513d51eae0b883d108163c7422a8b2506021ea2392c031022e31dc1ce815b1a191af635e82e4802b1a8c178801510f515d60b783d716ee103a1e7c3cf0ae91c4636d8b708e0f346c36d47018bd60b5a372c3290d630cbc25c83448ae31304197430d829a084e1688ea2802f032c0ce40159d720c3400a801704262c1c2b88b7114a915c636d8571089e185e5df8b5911a115c65838a54842708bc01886db0dba19f434786c316be296c106807700ea045c0058009041a382c1cb8031038e09fc55389fb18122df45184017802a0c3400b8b07042636141bd837d07021104229857114ae2c1c30b83971c161b245b783d104c617c44ec8171081915c65838a57022e2c1c1e88617072e382c38386c9028e2dbc2b8840c8c2f22443728a5c873f187c07d80f5057a2c7a109c015002e1b6c5ac8af90d861b745af86e30d1a084c18686db0d86382c1cb8b59160e0c1413185f1073e27643808a5684270c34705839704c617c4109439f87a23c744ec4017802a005c186424b9a6a071a00bc089073e36141bd8017155e0f4455d824b116a27ec1d583a31a2d092e1e8824b0701005e08b8031002e01dc329868f14b606d414081c6873f0e7c4fd84b1848235ca1cfc6dd16be045c03b8017841a296a00ac015002e0e7c2588d8516e22aa2258c6e10d5a3b0436d8b591822098a1cfc017002a0c341cf8d8506f60df41c0844108a6185c5198ab1157e0b440a68237090209247508b5302e205f42588c028d3706f4238461782de0f5c6bc840d072e17c4705871104c50e7e00b8015061a1b6c3618e0b072e1b8c34686dd16be1b843568af916b2098c2f8821316b2098c2f886c31c160e5c1828617073e3c741b0835f07a22ac230bcec113f9084e08b8cb50016344c124821316a5005e00a830d00620dd400b861706f60df41c08b7115460d2c22988a91dea2aac0348b1d0c2a30c45528473097215941978557077e09640f987250565185e01886db0d860c44239869b0dc21ab45ac8017009202241318069170a17e40348375154a17d4134826d09722aac1248209065e15945a984bb0aae13a408686171815005e0248089002e0dec1be83810882114c0348b850d611c962e384e88d6321a41ba87250f622ab455989f70aca05c466d8a2d05a205343d586b10f651ec61a4808907a23bd46c4850905aa1b941cb8e0b0d921b045b786ad15ca098c13485f1049210345a98ebd028e05c40be8b95139d1b961e880890dca1024168814d046e17c462286b48e4b022408b848102b21c1c1cb8d790dca28b2383c0311a1a382a372c3d11af2102451a85ff18b60eec68b401780620c1436d86e10dc61b0c356868d1c160c441cb84730dca09a41368249041219f45ac84f704c617c400b83c307ae1b441af8a2d16a60b440a68c328e030d7c1cf46e58dc61a3437086ad0db62d641e8826904da09241048571002d15ce2778c38802f103c0a380168ae317c413144b18be21ad2240c237188a1c921cfcb5909ee098c36885f107863c72109c17d035e06a42208de0802b0054109426b84d62d4a1c3cecd095e0caa109c2131b0a2aea109c6e10d5a084a125c441081605c44fd42139d822aea00ac015042608be5b88aa684271b8437186ad0d1a2a9c22780579df238aa00ac30d002a015a105c2d1029a1ea202bc37b009202241be83810882114c0348b8500ae2abc1e88d890a0e27ec55e817118b60eec6854057822e0564557805715ca2af43438d330da9015e55e86d502fa064477e401580621b6c36183111c16070c1828cd30b2e0e5c37186d90dc21ab41f2853504da304c13482130416092c25889fb197a1ec4671859709fe08bc24087010e0e1b941cf85710ae60e1c02b801499c72abc7548a308f6332f40b883d1081611541808ab5146212e40a687b099a71b8c34686dd16be1b843568117196a014c0ac81a902fa2eac56a430d9d720c32601c3d11a950c361868c03120d30ce0be813098072c1c47545bf89720cba1c1c38319a63802186c30d0b7e36144844adb89e2144a469c36f19b516fe37086ad1d822422186c9070b7e0dec1be838116e2110422989010696234c6778b4d061a1c340028397161e36a46bc82d111b5234e4818905121612e42b286d50c2a06442ab88db119b092411b45bf920e)))) (q (q (ReplayFast.packedGroup 6 0x1a3c34448b997ee33ca096cbfd025922de5b38f10916b0d841af896c9163040464f48af895616a42d3801c915b10b41e048a982ae2baa43dc44f158d1ec640a878e8a3b147420440f58746033407a4131825a04c4007834d04711da61ee84388e930e74553472f82fe1cbc70947239b2a270a38ac0d107691b966ce820305651afe1a4834b181d1aee0208f0f01f609f415946b78302260a351c357081d1a5e1b089c289d711cc275467586820ca2320ce97062118662fd858e8b07160c1d742ef85de156a2f9c14301a2163a25dce651859019e03384ba8bb3054c2d7c2d11b52003c096454987c60d7229bc5f515b511f608a83cd8e3e1b846c243cb95160cd4481437780c60cb2189ccc7077e0cba183c5b90aad0b9e23f847714b105a60b1816914050b8673282b2852b2a241ce89ea84df15240484145991605120fac3bf056506e604886630cb6192c3338e7a832f369c1be412f8bc61cd432040fd80d20ca206dc1b9060d031e00580fc8187003c0d980da802b005404680bd002a00dc0618a8f0122198c3258b6f018e2a442788cf9161a29340978a8c818f031c00a803701862a3c048866316de2bb419880c3151e11dc3948a8c818f005406180c7152200dc0488ee90cc504be1108043151e023434b40d5888e39da063c015011a02f40618015151e1c646ca8a8c818b12bc1b08ecc8187031c00a81f5018a030c01b80910cc62dbc06a8ee914ba037e23f8aec8187005406280c701aa00dc048865d0db6387433180c31dd22ac2061c0c70662005406281f501aa01a475c80370122197436d83350cc6192c5b780c31c2a037a061c015018a031c06a80370122198c22780c31dd22aa2061c453018e110400a80c501aa0cc41b7806906520efc01b8091066a198c1e880c31dd23ae41b7806911722afc48489fd1a8a065c30c843c8187113c0638377002a03140fa80d506de0cc4034832b095e070c01b80910cba1b6c70e83350cbe1b1432d8ae50cc6192c38f86ad16de13141828157025e09bc189847d08ea0a542788dbd018616c429b429580d23ae406fc8b91212088402180df010904be77c830b19e614441a68b51052a28ca06ac3310e51031e00a81f5006e3acc5c186490122197436d838106be1c8c23a847d1b0a196c57286630d5a03542f883ed08820e5c1a488b715622aa445d84111df2051c14a8a33179604bc09880c70bb2335214ac1910529035600a80c5011a03520fac1f5066203143948abb06c20dbc1848df500ba0cac2578015006e0ade2d78090852b2eac5a941f5818a005401b80910cba1b6c0468d85157603566ca80bc818b005401b82e10122198c32f865d16de1c7c33a86c50db637640628331066a241445888ad00ba38741b7832b155a12bc0fa8a2f02960adc55b80d51dda296206ac8af11660cc406a829513f10ade01b80910cba1b6c70e86630e3e2dbc32d830506c213c470a8cf31b7a045429b845308fa11d41e583cd0d7d0a561b7805d1dea390a06ac331115e03541858aec83eb12bc0c88b530492045455b854d15e9035606a804306de017419483bb077e0cac04481290182034c06c8e65079e044c26180851dea08740fe40c5806e024432f86c51bb2197436d86611786196c57286630d5a2c1c3918eb30c9236141c0847d08ea0d241af8b83072e0fb43518a59070217c422088b113f22adc45988ad115e2ab45528453009a104455c8bdb028e1b54517817d04da09a42f9812f026207d40d482e7018a031c15b82948d470d7c01b8dd901aa2adc5568aa508a62ae436a817d03223bea170c68305c2005401b80910cbe1b1435183108d6b05b45d346a3956a11ec52d468386662ad2170c0150d0600dc04886490cba1b6c170839713f601a4044804d170a3ae41178bdb14610b8600a814b006e024432f86c5062211cc33186bb0d5a0234122826d05a20b84104827f03d51a0e23180370122196c32e8ab5154e2b9436d8d8506f63a741c08abb155e0d242298abd0daa05f40c88b511461194e2788b0c8ca3092478040178192005a2ebc2e90bc517166168b528b5f364433144fb82962d2c08c43cf837a00a2129c1730821094626787d2842f0f5c0a241198296336208ac361061d030e27880910cc62dbc28985d70cbe19d435681570186036408c811504d209b41298251042d030e06180c1079d13e627c84fa8aa311ec66544dd89ba15a220fc35f15a1106e06683ae86f30b446cb434f8a961544274430f89e214e2178c3b902fa3a1a109cd1b06f106be12784fd036a1b5a0d3c2b303e61714274407385d6097a00ac2f10d46005443d81a711fa2a3c0d78a8b00e600c41098047151228940b086b3019605ac68e85ae842706043758a88835f2a2c0398047006205c40d786530cae19f43618bc3061e0e5c65e86b5144906be03981711516011c0d78031029a1a0c10983970e2906be4698a2480e722a40908a8b10d200c418280730ca6194432b86c317860c3c1cb834f144a0f5c0b78d79081e110422e86310c7206bc3b484f7083e106c326434f83020d3a039ca8b10d200c43d8800b00a601cc51283d702de0dbc434830901121adc4f58a9102b21b943a4861f02860ba46704073829a01ca448c38903ba03ca3d5c14d04262f9478246b58302053435a8cd88d67111c359816116691a0e0c083c9029a) (q (ReplayFast.packedGroup 6 0x59230cc5670c31328e1e28706960b02241ba8b04930b395c72e8984849700bc35386a90d1e2d7c12546198c32328c2fe84910a651866296852f0922121430c4b359cf62cd44764e7b841e08344874e7785a2282a5c4cb8914ed39161d68e02963315e458c458588d207022a4c5890b0a0f8a237c1c10b12161423785489adb06140bf8a3a864b187c19280289a5f205416a80cb07c23382112c2a70532089234acd550d2a2bb2668cd2719a1064e1ee8d6d1912064c6974e4386c61cbc573451f9a4e147c1ae4e3384223ac26c3c5011b0d36f60278cfd0635303e6de8c0e967306040a58b391bf538c61a88c8e9c4322e470a4e1397be3622597c44702c92b5612d8ad48d03045c34040e781ce2cba2f7c35106a617ba42dc85b10b936760228d9c998b33146b08e1c99bb011419f806301092f261068b35842a2962055c08b0155086e59a8bc880cf086c0334671805a19c239dc16b0e751cae1b4872a99b7123466d4bc581962f12142c21f050913fe1ec8cdc81b713fc06d405f80be3c1a635c10118d536ce0868db2914f02bc4534de986da37a2670c08b19c138061b28e209a1705647194d09805a342224dc3571a150c762f2835c81df011424d8221063a07ac0778b8e9b771b6c1c04d4580c63512585cb0b0cc619741cb8b6f0db636ea6ffc49b1d01226e44d8bb6975f0d0c5d7472f8db61cbc36c48b7866622dc74e4641807a0ccc23d86409bc305fc3bb4ddf805e083403a4bd9890a2f62249c04b0925336e0de84bf19b536fe1068dbe9bb32d0412e4dd3897232c46e2c5551682307a2bdc5890af60eca68ac3691a29364e6c98c6e9b6710b4637458d9bbe24ea2bbc5770b1a3c2a42dc8590c4e216a398c6270c562152366c6cd0e6132f61d48cbc9b4f0f5c0b6840a8a9b15341028b509b3b3a0419f80630b02340265bc0cb196d36460ab8b3916e533d6065816d19e935fe22183c507ea2c2436f8e1e9abb11cc7014d4d9c063a0c294840e9a9733f42e841b9849a06e26a0c3dd011639fa69acae304751cbe33e86670e5d34ce2788c1c9a53064421e4d1d87b20f6c1ab83710c2a158c6eb852d0aaa17f46944d0d810e3a345facbf51b11185e2278e3b0c2e1b6a680ce81189e39a2621c59d1a01160e1618552875f0ec4065811d011615dc2c68043186a0ebc08d8c4305650ebe1d880cb164232a41d7838b1bfd15de2bb85828b1b16342bf83ae99c711245594445888a2aac2218a92888b11142248a8895672acc545844d1545336e281847098bf041c09b80e518bd335e226838099ab33f47404cd3894201440f64ccb8c02375a65ac451036132561c8810901a51afe33e8af90d7e1b42640c0af112504ae32e8091000e04aa5dbc06906de0caa44ec71f113712bc766427b85460a5c442827b092a08aa44bcd850db63acc57c8895800a2bca13ac2751bdd09ee13d8277047a32cc04b81f09117083c758488584f609dc024823d03d121e6044827b04fa3912438c5011b11124e249833d0635194619c86a08c8b06d4106821795e6093c34c8266815f21c40578bb7002a085c44d8bdb0179085e0578bb7002a191410b8bdb144e222a322c871017a21e40578bb7002a2f6c32284f715c2365444b464590f202bc5db801517b6016432e86db1c3a2254328805d06e602cc0c888850296191444e465190f20164331864b0ca12f6e0448bda988b028405c4bb790e202e23d8cbb715a9101609c8176815f21c4057823f10e202e451380bc842f21c405e40af90e20a8414b82ff04f609e413b827d0f1e372c5aa80bd0172017401480410f6205ec10b83d7080a02b40578191106e20b41ae844b049e1404558487990e221e2583c44f007635741ce83491b5921c6608887091070cd45834871810e0a8414b82790176325404c809b0156220c65a88709107320405d8c950136021c04c80ab1106083414b82a3044a0a8417f8c4491070a8414b8279110632d617f820a815709e413e813d01562e1264ac0bb010e09ec13e8e45012e0a8414b827904ee0bfc3c74c81810e01246408b848ee7026c3b94c8180d202ea630c4731c1d1e8604d87a098b72d645764c4b86621742622c27904ee1ff404d88009817012c11e8c0a98670ea45f24c31869a0fe2616c2db1b5130460438c109843021c0258b84842f09e413e8216919b00e44664c11807e2ff2607c6d91c29302e13d8277094207c25fec27b04fa312a5f3c27b04fa01046254be582e231825edc05d13991ea63db82db0f51049609280f281fb01a41b7808901fa0cac30f84bd1c692f662488c9a966b0cd459a4bcb86722a925e4cec511e92e0e034836f01122e0a5cac06906de02241a28b8381fa00847754b7d83ba0cba008c14f00210fee0b083fa96ef04345a94b67867a30825a5cb4b15152d4623584c29697111c5444b35867229da3acc3b10eb10a16142849903d52c7e78c86d8963b12446e94aef819a03ea56dc191016510ee1ee819108752b1e61d8051063e11cc247850f145b30ac6bf4a038c0214ca34ecc810d3927560c88e9087f717e41fd446788ce142a4e7c473177527360228b84938712a40e08c95065d2346233850b0af2129a3e9c45306fd1e9e27e8e3119ad18163e98787038a1e9a2c3c5870c091ec60b987b0919b0a040e540338066249c01c893a806700d401989d49177) (ReplayFast.packedGroup 6 0x30b40e5493984ae24e46244f558afa0f8a66bcba319ad3d4e0de81f09ea307b40f581bd0b56163a7a7c0cb009e00a2148c5ab05760a42628cc5116353d362d5819e8833022c1f08d1687230e3c1c88cb1083130362d38c0c9e9705c46b9808707ae04026b0c33d03432edc25b80fc8217373c0e041018196011c644813f178a068441d8101021632a414680f29a77256c748891a9163358468a442f82da0f5c0658cbb178a2eb40238ce1081a34ec217883b116206827a4c2d114252ee65dc80b8863b307c18e82d29e8f0ce41c04f4580c2081a7a1c33f1bed3d0619c8b70943b13c450e85109e7f1ab41364edb955e06144da4d6386fa358c0cb4e5b998a357c5094e579cae1b623a4c74913f51cb614e872c984f241c446c11713f5084e1e2835f0886084a3edc0af11190b061608c2703be1f6a639c5dd0b3231ca671c29d055a08aa340c02d0d010c4e152831299a3052c72d4c0b981633423bcc0630ef12c1e3128ce29397011c76d406784b2019a2cfc5990b3d1bc61c786f080db0db40364313853a0c4a077c34301dd22be0ad8b068fa70d843e9446988d222ba26cc14909b1138e2718e7082a7054c0ab81511261054e4e58153124d0bbe17582ee9e7b3ba43704f3b85a2286279cce7501793cbe1278f2e99bf166c2954b8b85a2286a54fccdf03592a6e54d8d11153d16e62dd82ab055e16e45c54f37889e3c8a581c15100762c0a79acb0f0d4a09a2751c3730112078e1ed8ea283ab07540f1802896972dfc5a5467580c619d2661c08b07ae32c22c3c57d0b0d09f613e8cc2883703dc20d80f284fb09f40688e229e670a6c1478e2892a735041e0492b82ba05840ac892a8c6f254c54b89f1168e29ba2cfc6370b3d0a5614a8a689e630f6471147898f1229a2797c24d13453cb6693831a95d30d9c1e28ae89b5b00b41ce83371b59314e19e8c529dcf3b9c013811c9a530f741b98d2898bb317404848ad821a22b244fc4f7113d3cae14d87029e5302b412e4f2787a210326edcddb01253b2e663832e80cb0194059419983323b2a792c555040a156a791c3630e5e0dfa5f0c5010ac21552588c3a307562f82501c56714052bee0ae8b10837309340dc84f7000a000457d4d51830a35423c5c2db0f15189e313883c9e4314041ba8dc118562c12672cce50d453c7e1ea85e1081d36ae6d5805886b339a41d083a71d02018c19f804506a20d641ea832717fa16042c74b15962a39c418f4f1b9b56024276ac3a11b0f30ac76a43278b7a16ec193469b897e1a6a5f7cc2b17dd20ee14e82990341189e41d86271071349e6938d868a1f0d342874f19889e1eb269cc3351a71227e44f82669a7300c469c4225844a309a783c5a5051d2c0e06083c7073a31dc36086c715ca19dc5848b02976717845d94f01854e0a641154efd88f635525a6c4f716991bc621986f09df70ccc5a64d638002358a776cb090dbe360a775c0871b391c4632e87109d8b109412486090ab53af6031834101093ac61a28e168c270e3c21883e28bdf0c0c701443d87b6184c2f7843c9d4b0eec1974ce586ae33046724b4988aa2d22749c087007e0c92036c06d09820caa743c24f0f4d1c66199871888030dd42004e7d8b460e2c1d94c9d8ace3272702c0ff0245378627b8c1c8803100c200840717e10ff61d383fc912b22540484dd1868a37da5ebc50108b2117c317c3710ac62f5a2e5c62f1b15167e16285ca83ef01140fb8b8e857f167c15f410f821e3742076c38901d935761b08e8499a332cc25085e91aca101c73a4c99872e357262ac257006a09ba5adc27904fa0f747024665878a110c33244a585460a5c11584a4967f01a41b78e9295c7111c7434ab384aa0da471f4a1d8e2e1abc384c25504d11be6021828a8907118438486f9090527465768b5b1c4924e65718de4924b09345768edd04cd227e3538af918a9224e00a8bdb11252196057889e90c30d8c73e837c90bf093443e47e1893a33423efc431183d1efe3ec878709a61efa3ddc7cb0f761f623edc2a7044d1e0e41083f310510fc6021878287df053c6f043ed87da0fc41f983ef10c90fc643083f110bd1f561268e4e8fa3005405c435b86b600a23dcc35900511e161eb83d301a51e0e10c87b889970d6c29844c79836024220ac4c7082a1f52263c4cb0f06131c3c244cb8996133c3e8462d80de02ea314c62d0c521f7a20bc4170fb6134464c47db8faa134c3c147bd87ae102220bc4170f791f363e687c9099e1e023ebc01501751f3e0b0814d14391f1e2258e908f8b093411b47c385da0672222c44515651f0631587e08ae301b41b685708f7718b43ed47b9837607b23c4c21b1d491de61bb832906da12a23bac15d029a24e2276c49509d90fb63dc87c307da1eea20ec161029a28da20cce650985058e0b18419124a0554495441982a22cfa0b1c16313a1105e3bf84cf0f8110563eb84c90f110ba617482d483f707ec20a87c5083a1f3a20ac419082e1f1a0fdc7770eea10543bc41f783f607da6d0cda1065d3a8e284835c917322e46c2451d9aca14747014c2f87a2021c0b88bbb075235342058f1d08aa17846174e978b922c542cc852a9d230d8c73e837e9cff2be468d824f0027004c6894d15830a34520fbc1f7005139762f2861c96930f443008d57081a0e5c0a38b489caf0c146764165873a))) (q (ReplayFast.packedGroup 6 0x32fc2808087187200fc1b68063084b116421246f781721bdc0578fc313351bde28080b9010e30e46ca86f7198621c41ac86fb14422a0c6b6814d0e67112c39986871ded1bee280808718720d644388cc306c60f0c0318899066212d41dc8a7f02fe1f52337c4230df619bc7e94a7f943e29fc21186e70d492266280808718720d644388cc3113205fc7318fd50db1398e1c08d3d889629d244cca1f1f1e29fa37bc0b9015e36547e186f71502113c44c8f23144122662278d95113202bc1b68501025232fc7ec818502c206b43438bc31a321b7c1988ae6974311a429885e107251bde05c80af1f861bdc50d8f3714e529fe7ae8a0a8def02e40578fc306c614040438c390786018c65f8d3d066212d41dc86f714fe292c107826d174238ea37bc36308461bdc37a86ad0dbe38ec7ae8a489a7b02e465f80af1f86398c371868d1a7a29247df8a4a88470d8c0c2844b0845398e573837b14fd34f665f8b7f1f160e02212c3630786021c28081851b92109412486091a7a158c2af83010fe604ec7314fc3810e00fc7e18fe786da0cfc1938f2c9f8714040438c391b2a018c734833f07163f0c25a4fe59d020cfc1938cfe9dc30d7c225837b1dc20cc41dc84b49fc701045b54fdf80823f7a7f0c02508dd3f665418fd914753f7e2368b6a9fbb0a7464f4fdb9b2a018c734833f096a01b41c482269fb323fc7404fd7830a06b43438fd58cce3f4e1268dc89f7f113c7df4e4d88a639327e8c29b05fd3f3e12681851c9d3546107824d1aa13f36180845d0f593f2e180809b0f593f262b1850118720db4234852b0bf60e4e1c983e3071e15c2376cbe90dda0e727e3c6f1065d3f161b188b69f8701b4113cb2319ba089c14e83c09b0314046e0835d1a4e36027d9cedf08e632921b8c50106e234741ae4d8187b23ecc18f4bf98bee2fe46c04b858bc22cca442c3d7160901ee0248087110a09ec03d8b849f83184431d4aff829a1dea0e6caff03993c8609a8a0c989b3134353448d9dbe158c246849f1e413eae61e85e11ae11af60f186bc98d314046348fab0a593efe0c28e2a9f7b057c7248fbb8cc619843568bc3153e09a2263c035041e131a6cdc08d017911a66cd84689f7334843dc439387c611bc1c9802888d315241f1857d095501f6020807d010211a40144fb7819a032c1f14fb58a920d725b5c08b16d518c63188d8a9a9f353c7124dd99bb215627d9ce070a553ec62958f558bc23d5430348ff811633fc1ae48e9979223a447f4e7d9cfa380a474cbc9041e23a27d4ce030a56168c7d44faf80520e4c0694fad97921e1a169ccbf05a6063c56a801f027939f673e852a9f5714c42b18fa98bc2181a798cb051d463cc27d3c57b1c053e962808cb30ac6375c2fd8dc10a5a388c1ef81748e4b1c944f84fa39e3e20ca6edc15d1bb53e8636d865d1bcd3e7e312845c9f3b0f846b84f7f8a02158c2aa4edf8ac63dfa6f5c3a10bd1006e00d8dea9933141464c49db89fa3b7a4e4c9db13913e6e4758cad14b5139e23984e69cb336d472c4a2d945a145a44ac65d15f222527ccc0590cba3962317c5fd0a551486280862e804705bc1eb840d0a42008c65d4f978db62d6413149dd84823a0a38ac7151975276e4ef89dd197e276a735ce6b04d9342e136828105a2342c3534f9588f22bb2118c23104cd3e4e2d48e029f231c1c1be4aef83ca2bbc5fd4f8f8d5a112c37083809a9f09346a7413182fe0b440a68130965b05c46598b7507522eec616808101ee0a7c5964f8d8dc21ab46094f8b8dc21ab47ae4f8990c226ea7c3ceef1d393e162b183009f07222c47641e386e2078a64cc3db06b92b6e1b98ada86f3286c1bc8a7a986b0124043816b0196322408e8bc5059e30d46d481b30051143e71d83fb8db62efc5ac850f19320fea7c0c44f1761030e00280c297633cf470a450f8bf2143c5d84d779e7a0dfa121c243107d25be229844b12dd30b60438c2c973b19f457c813096230dc41e88b9d010e36240b88b111aed3dfe2808c7c9efb09047254f7b91c23dd448a4d2d9c8e192c58786e10e1a361467983311a59119e58c84671edd2afe2298abe8c5b02843164f798c8a2aea7bbca830f5628827bac44b0f553dce2258ab09dc73b8c50d4f718136300a7b7c08707a20dcc1ae4ce58a4233927b6cf3d1b092b4e229844b15a53dae229844b14cd3da62278e909947328c1bf4f67949600544cb4f658dc61a340d84f5f82fe393a769c0a101752ec62fc8bb09d67032c5e28ce09a270e5c7694c419c0639146204afd849e344a4e5c3971395263e05a898e8d7b0dc46e08afd06b903560b086bd01a9398e23680289b1f1ab4106826c9afb272c60482bd1cc531e61998c78995700dc1998eb298b7316c36d44358c2a116218ec43506390f361e68ecc826b093409a4b1f963e36121fac16f01a235f20c4c2551b1d04d616883c9031232ac334867d15f23d7c09a439d873a0fd27b1c6db0db22be43338af700162bca7b0c5f7089a2fe46a14f5f801e08ca6eacdd50ddd3d76107826c9eb717b416b4f59878a110c1fb4c4d80f21a3c6264f578ace31f276ac3931c4538c661d837501120c6c18c848f08020ff476a43078b760c1a666cccd087d35d60ca80649ab30f446ba4d3f9ae60ea40b88d3f177530b65ba83a902e22eec7188d4c8a2b35646c141cb8a2a) (q (ReplayFast.packedGroup 6 0x4641f78a9c8233042c094807d002236540018a8d00b2196c57286630d262214578800f02322892094c10b002201f40448cb106b222146ca800314322914537814b006a083c60d80948023000c52680110216000c02c86630d263654546803707dd042e001894e8023000c03e80890022042c0c387db149e283452283c7025239a40b28a51072e2cbc4eb4187800601f4044818714d205965f38164830f004401a810b000601f40b180950cb619845728b09030e08c4534808917b604a20c3c18713d908c603e80030112228c0b28a6c830f3ab41cb8e691432341c4f0410b800601f428083750dea29a2008c07d0006022443b81651285000e03e80b5002201f40448d9514b2000c199810b110a21c40c382311426052c6fd8fb30cba3dac6dd423186be376a0c3c08910e222146ca8a5900060ccc497866f127d042e0088d9514b201f40018333127a00f452a40db8ae2042a001c08901b62214658887106b224ec5058a4b06be052c70e844b0005036e057808901b6059452440db8112036c05781870252291a0c3c18702be113c1188a0b1c6e292a001c08f0db6000c33e8118846302bc0b24187815e24ec4978e690252053c1cb8d7f127d036e1ba85010dea291a01ec7111b5d004603e80b500fa00f40088187006a365402e808900b2196c32f865d0dce1b1436d8c79046221c406d8aa4846328bc7708aac830f004403e8d95015e02240b284c714ed05960948fda802300446ca86c912b10046057807d011200440948944802301f401e801102ca02246588359128905967ed8946802336540088fdb129500467ed89311292083c0084129808a3f9a06dc05d06ea02962278fbc802306041af814f002238ec36d86e1173a1ab4118403d80fa2214052803d01b606443d882491b2a04a40b28de70cbe1b1463c8aa482cb00f42278d6b0cc6197c32586c518f206d411a8233069a0b3c0b289d513f104a64428e390252222c4b14129889e19044ac40db814a01f44428d9502522a946ca803d058236dc02c86630cb6198432e8b090db62ab4373815f089e0c1402e83750a6a0d7c1e286651d5a0dec3268e850baa0e6c1cc830b066238bc25a84af07722b8c21081870b62183439c80db0dfd0b066ca8958825300f423d833318f21b1436e8ca71d562dc44b040a58a022bd403e8885025202bc1ba85011b2a3ae437a80a512963f647cc8a80826b0d7c5b240a5841e2bec442820f128e25245d18e1e80fb109403e8cc30172021c43880a513223c8452840a58df6109405c807d1986365405282c1010e21c44d5813515390b066ca842500fa330c05c808710e21bec052803d08f60b044d4820f1aaa19fc18642c18df63654212807d198602e40438871014a066c65883d502fe11ec16b820f05a21fbc3f187f105821f9a1f7c20f1df9029601e8983145211ec107824d1cd901f62128a89084a3654546842500fa301c52686fb0d0e01f4280872f010e30e460884251b2a018c4d288a1144a05fc10780a5066212d4219842907de114454985211a3a026c5a2877087df05fc1f7809b0fd1029678885510d82002c007866715ca0292343c07d0a021cbc0438c3907861bec18484251b2a11a43438a0d13221bdc528468788b2066c23d8b4b130a1fda03ec425149a10943978cbf0a02021c61c83c30df636541b6847b00f9073623d81cd13dd01f60b08087061211645458b4b134a061437681ad13d61a1c0b580cb1a3201f43e4472f884a2a242128d95151a1ccc37d84250e5e29340af8037134a35ac32d8a2519a231c2399c425151210946ca8a8d084a058452686fb08f610941b680630e5e2d1c65283311c5e01b44f584bf03823f8a397c425129d1bee21280b918223f0c53446f7829e05fc1b384470d123c1237ac08b00c627347f2835c839b07345f444259b2a02e404386f7084a1bd466188710df6262c7ba89c08df70ccc364899712fe19be1af844b0cdd1b2601e8c79041e3cfc36446f5884a36544d986f7084a1b7c32089928dbf113c4d7466f83021b7a212c6f70a0202e40438c39078636542128cc310e2066c37d8a591ada19bc37a46898d121a1c33e86671b711bd604388711b2a2ab236fcdfd1ded19be01e887100c619bc19884b50772108c37a86df1c3919be2258eab08e63b7c180866e8df7109466180b9010e21c40cd83630dee0ccc45b8e9d0db2199c72d80011d1611cc76f83011ed619bc0bf8185142519be22e87f2884b02e46ca80630faa10943378aa506c614040438c39015e113c51788b302fe390c397814f06623a1425a8ab9085210cc68e809b0eed19be6ca8d6d083a19bc5608733146d028e12680a28cdf3cdc51744259b2a1f5428080b9010e30e41e18063197e1bec5608185089610946a18331096a0ee43374425817232fc6ca87d50df62b042258501010e30e401f836d00c61b6433386e708491bee3ea8d95197e2ab4227836d030a1bec57383311a321a1c71546fb8df61b623eac3630dee1f5445b8a5506c622dc1998e43141d1f561b186f70a0202e40438c39007e0db40318cbf116e3a7436c86670dce1f54530844b08491f5637b8363017214040438c39078632fc74e86e30d1a1b6445b812906660db4031850d0a6a113c45786fb13920584715816b1fc62fe40be8e6708da299c39a8f7e8df7113c37386670172) (ReplayFast.packedGroup 6 0x380c634814f0b1e310473e83230b3a16ac0908563065e0c041668420829f0cc40438cb1197e01a428a836d0a0212fc6e78431085215542af8f7f09c60924180809b07da083c20a814f1026244a0a7ccd7029e23921f6c23711c10a1e0018059002207140438cb1197e01a428a82291dea3ae41ec81e3015e14040ee8b3f098212fc236858f08a20c0422f821b068a37dc21983bf16a60acc2a384711d2e026404d87b901a60a1c16680e107da14a4433890488a3158c22842b98ffe202c04d878705b20b744018811057220a206bc08719620db42808b7b0ac2035a0dfc08719620f7c1f0836d0a02158425c8dc11b8a2d0c0df852a838b071410143ef8ac63d521e3c7351cc20b520dfc5fd037e322a0eec8f7121e0ccc7c141c580b201a4008808719620db40578003038a145411481dd00960e4c2bc85e70bc211645bf83c707c62cd418085c907de215c2fb873110d90fbe1078918878f11645bf83c707c714042b1870517d9077602c8087196201a428a8eb906da000c234834500da37dc5db846f071e1bc419283e316a615e404c85471941071602c8eb900d2021c658836d015e000c28083df08b22dfc16982290a42012c18688ff0ac631a404d81dd038a0f1c0b08b3485a7021c65883df07c23ae41b6850116f6158425c8b4304b635ec2958be105aa026c1f782d28a432dfc22c83df010e08a410d834500da385c6fb8bb7103207044a98325166a1cb404b81611e310fbe0438cb10136158c28085290bfa0fba053c16b014d0c8e1b68323064210c464a8fb90abd1076168880687e70db42808dc1010e32c41ec81e30a4218542aa8f25097e09742c782eb0bfa337c31e40118022080e00180ba81af12e428a82031bb100460018059010e32c400880690a2a08a475c836d015e140406b804b07e63bd469383d91c0610746c083b30242158c2d5859d06020b34210832f062610c464a86e50abd108677a8eb906da13042a38d74883b035c02c808706da012c0578eb907e6349c6348f2d0662004477a88151d46000c65880690a2a08a42808c41097e373c2188f7f0abe0c04124809b0aa210741088267049609fc40043f380b2021c658801100d2000c28a822908b22dfc210856307e510865bf820d10450e4e1b6839281af10840018059010e32c400880690a2a035c59f854716a610cc6e845598452026c2a8cbc9084b0c043be40d78842158c02c8003010e32c400880690a2a08a406b4421800601640438cb1002201a428a80af0a0210840438cb100d214542348425013235ea28ac36d09722f8419785e70c251086751845108e210843e7841d098f0cd471944718a5a2cec75d442184521082228c059010e32c41b680030a0218547bf84bf0d7a17f4295859b0c7610a46e8442580d2021c658836d0a0211a47e48fb0838b1494701844508ae0ecc2d5809b0f021f240e287a487e72f241e3c301101d077602583df07c20f746208fb71b9e07747ee89528737011c0b5809e8023000c00885610452158c02c808719620f7406b40a79d7201a41b680a70735035e22d8301179221ec40740a787be0f841ee8fb7008e32a43dc846d16f9004602c80af061a0db42808dc1010e32c41ef83e10006029c0088473168608a406b84250b4216a42d38c0907722f241e3833907e615744ce43f3868a207c1f98816884b035c02c808719620db42808dc1015e00446458465010e32c41ee836d0a020f7c6ec82ad078215c206bc00300b2021c65883e106da14046e080af07be00445a1822908e60c3405384250b4216a42d38c0907722f243c180d6884b0164001808719620f841b685011b8202bc1ef801116860c341cdceb11915035e0ac89e480230164057830d014e0db42808dc1010e32c41ee80030a560e6c0df8c8b0bfa168c2d28d7d1ba608a40088bc9078e0ce4410880301ae279466b89e8878f2a040b389e6802300bc19a83b908f608340088e2d1375004619a816712f60044502439b8a0201642958147010e32c41ee836d015e000c1f785fd084a08a4180820d10210c361b685011b82021c65883df009623fc18f8fa90a56168c18683b3037e05ac1f740a786da14046e08059010e32c41ef83e107ba02bc001839b0a5a3aec2398b430b4217c46458eb10772029a1cdc059010e02bc00183c70736308c210c09b1f590f1e1e3805906da14046e0808719620f7405780030a5606fc64585fd0b4a374c114809b0c0906fe1b684bf08e206fc6ec43c780b2021c65883dd06da02bc001850101360f1c29483ef0bfa1694210842596f612e412d8c1f17c11086114860487df0db46e083e10c0e322c38284bf08e2178c2ac8027015a04f21e3c059010e026c28080af000614ac1cd8c231f590ee65e48d38814f14046e080af11fe0f7c6458b4308ca156412483b906c6015405386690cd62efc5af865115063d6454043b9933a26844cf83391dda3d621cdc36d0a0215846e08491090a0e666458cb0864f3eac295430d91fe18bc64542c1866e222a118c36d064e02245828e1710e20f541e98c2b11f233f41d38316830f0d1440e41658a0215846e0835d1b8e2c7476f412990e22ab208cc5631215042e1dc842080fb0d8c33386e71d8a372202cc0030179004628a8dbe800701f405a8003149a042c094803700fa022400888711b2a000c02c86630d26))))) (q (q (q (ReplayFast.packedGroup 6 0xd1204cc169125a059c4b3401d803a389c5e640599a56331c25a40558196022c144828319162f1465d8cc703ce14ca008c92b02f61eea001c059010e14041b68cb100aa21c41e980030ac212e45f08b41014e0592001c0110006026402c80550a022fac46c88e90452021c6588f5b180a061a04cc099013a080a055cc331859027602c804b0022000c02a88e90452021c65883d307aa14045f58eb910f230b467e8f5b1dbe380c1808401074e0a4c40040998022000c02c80550a022fac0438871196202647ad809d11d22964522899114a200c419b8c56813b23a411483450f1210742ae898281330044001805900aa23a4114850117d6021c6588f5b01322834168818681330154008800311d208a404c8ccb06021ff204cc02f00b2021c658850100aa2fac7ad8011000623a411483c3013a02642bf858b114a221c255847b05a2202204eca191e7606d404e89e1050203040a881c70cfe04ca04ec17115fd026602c80870a0201545f5806901560274198806d1c2e37dc0e08c95013200a204ec059010e32c4280805517d63d6c008800311d208a406b805900aa14045f58011000623a4114834500d2021c0368e171bee1dfc0e08c95013a00a2055c0031d8e015402c8171010e32c42808beb1eb6004400188e9045202ac06bc3451d720db404385011c2e201c64382dd103d02ae1a2877e80ab016402a8087196202ac28a806901ad02ae2b0836d0a0212e45a0808719620f741ef81bf014f0a941518de880ab000c00888fd002202ac527800311d208a402c8087196201545068155141a3d6c168814e80ab00440558059010e32c41ee8a51014e26441b38055000623a472040a7802202ac02c808719620f7452883df07c2293c44787db06da000c0b08447014e0c34214856308be3f2a053c3dd14a2293c2238a59078629140538dad13ad02ae00180bb015604a403480591842012c75c8011000623a4114808719620db460381c503c60fb41ec84290602026c3be41c580b201a40438cb106da0e4c22c85e70bc20f8c0e2412980b200440e68087196202ac7ad800311d208a4094823104660fb418088051d8e3cea094c011039a02ac00188e9045205d40948c0707da1092119c011039a000c474822904620fb41808345101908c600880ab00b2301c02381cd010e01a400182cd1f9215620e6cc8105822292055c20300b2021c65883dd0022000c474822900d202ac610830d0ac6117c0e2c301088a203a055c3dd11d204a402380a702d602aa094c02f038a04a40e68a6b13c2058422381b50502045c0d888bb038d07360178337152e27c476c81b505023752094c1c5025229ac4f08161088e045c3454129911604a20e2ca6d152a073454e41298e4a2a5a008c059010e004443880af0a020db465883d3025215840e28dc117b23b7a094c20302520164008850117d6021c438800304620c8c47742318252296402c8087196214040088beb1eb63ae40348003015e08a41e983d510e22f2411882870466012c67e831f1dbe11741d383ff1ce20c04615852b1b9e1bc41db8b531026092411b8a1684670ce473b880b0ac60ee2118cf491426061e3fd809b15fd04a602c8011000604a41018229010e14045f588711ef6021c658850117d63ae405783d307aa061c19883330462352c7ba88d6830f021c438850117d6083c6588f5b0572158c08c88df05a20c04402412984060164043850100222fac0c3833902523dd4517418780b2021c658850100222fac7ad8eb9000602bc11483d307aa21c40c3804b19fa30b418f8edf08020e9c180829304660844400418780b2021c658850100222fac7ad8003045221c40c382d30422131c1dcc11906020fcc50f42d3830e01640438cb10a0200445f58f5b10e208ce1068233023228ec6858a0484670c040b88119041628ea0c3c0590022000c1148563046608440c34233810e14045f5887104662a0c7ba8a2084673b7c23983b883bb17b416a4011815e01640ee8cbf00220b4c06b40118406004402c80af03ba32fc0438cb100063d6c1f68301046623cc47688d50bee0b4442788350a4e2132214c087009633f463442338022077402c80af07da021c6588cbf000608a47ad830104662f2450883f385a220121f6ceb900b2021c65883d903c60db428085630c2a11442aa804b19fa12fc6208d8083bb016405781bf000602ec0ee8011000602bc02c88ed11de21cc0438cb11c3e1b6c5df83ed1eea058463688d5072e33fc70143ed800600444768a59015e016470f86db0d86021c65888e7066631dc46780a706473dd446a41dd80b202bc0ee81bf85a606fc06b42d3810e32c403482d30a2907760088a5906722dfc0ee42cd80d201640438cb106da000c2808047014e2e82143c35f17463a72119c44f14b20ce40eecbc9174907161b685010ac212e46e2414f8ef6026c3fd411988962e92008c14f00b20714008800303ba012c65f80d7010e32c41b680af0a0216e47ad8f2d0662046473d88dd119206d412682d11c7a1a6411941198452241410782b919ae04620eec00300b2071465f814f01ae004410d8cbf010e32c41e180af03ba0a1c2b183f2850f0a1c1078cd7111623ea143c8cb11c224640aa8f60829f000c02c80871962071465f80690a2a08a475c83d903c600441b680af0a020a1c0258d271e5a) (q (ReplayFast.packedGroup 6 0xc088836d00c6013428082b3024a02e20a8c36d00c601340018043093e12840eb841b010202e47178df70112289c7988324829f190c21a863c82130db4031804d01162ff402c4099811201a47d78b0480d7038c0f3405981160e6200cc527170a07aa00bc61f0969004600b80030032004405e807f00b2149c0f582bd1e0d016600c8099002e004405e8063010212d42db845f06da38bc2a2854700da000c03f804d02f624ac05c8bb900b22d8c180841700d6082c521405990ca171469482bd05962c8c02c4011803202f403f8017000600440bd80430516053c0b1809901930c043d940118132005c00c80bd0102117c03f85b710ce004455c40998032005c0018cdb06da14042b18dc1013217f42fd8ceb017a010c031807f01020a2c0f78e2f096a163c0128390813314042c8401d8ac6000c66d80bd0086030200cc01702f6140404c801d0a4e000c00c80bd0086005c10e8f0703e2009461c808306da38bc2b1886501923d5421080b8819300741b68003003202f410e8063010638bc2a3804d043221942e280b8803b006400b80c9017a02e40318083096a0db47178003043a08642808089144e04940fe8d2b12560efc084801d088a073c3ca40c9803202640018cdb06da14042fe85fb017a018c0418e2f096a02e410e836d1b82289c092858f077a07f2060c36d01162ff4064401981320db400180c10ac6149c0f58b330bc2006401281ec818302640a8860f002e000c04c80bd00861be40a7816318f6018c04283310181054600b8003017a31ec0318043010a0cc404c86f9029e058c0a882bf0181054600180bd0df20db42808dc1013217f466d85fb0b1e010c0a7801702c6018c042833118f607bc01281bb18721af41c7815118e6167c31a85cf0ab60a6412e80ad03f61eb45bf8a8a82a3058c060c0c1145e27e45528b0314ed053e66d836d011603245c2808b06da140400d8cbb1cca17841e3813d029e0c74794855a819314046e085fd0bf6322c1e385f28133005c0bd809880b3022c4328cdb0a0216b402c40999a0a158c05e8003002e054415f809902ca0c04064416580c6010c0ed81d10106132c25a80f3992a00a2064c0630006010c63d8085002e058c2b180c90f5e1edc3da877d0bee133c55240c9866228d453e89ff16062aaa04ccd050ac60c0400b8151057e34142b1836d017a000c63d80c903b60aec041828f1c5e16ac2a2862701321e5c3c9879b0f220c2c2668a868193005c0a882bf1a0a158c05e80630006010c63d836d010a03cc0b280c912562ee42a5806a81930324495806a82cb158c22f40f386620db40798099082a1514190845f0f9a1da422241519a0a005c05c8151002e24ac2b18301160a3d6c0aa41519256158c65f8128824b0db40a78ef2813b140422c8bd70c2a02b404e406b80d61eb2079ca09150e25c42318aca8193018c1b6854516260cba035c6290f821f7202fc36d0a8a1f7c197401d80d6115a00bc0bd00c6005c00e8177017201560c78ad4803b005c001805510ca02f42b1801d19b60494144836d00c601341798151126e04a477a80b8802f000c43280bd06da018c026801d0512336c280801702ee022c02ccc8b1871005e1b680bd00c6013402a801d00060a0c63d8865002e0db405c8bb90112339c064805e809b16f475740178a02000c4328c7b01e624dc2b1828310ca02e400b821900b1005e056828300c6219402680270192005c1598421040d013604480ad05062194026836d1cca35d4094c4451f9903ce141804d0116032c732816505660ebc787401d803a049400e80f3025205da079c01d017a01540798003009a158c094893705e60c0403f886f004e07c429381558f521e8a079c063000601341b681ef004e009465880f30de22c02094c18f017100762808003009a059405e806318f601542b1830110ca05540bb808b01963f8c732801d01d6059c57a845b030e073c78581291642168c16a8e951d7d061e63d81eb1642111429382d502d1059e00180bd0a0205940aa81770116101461c4059810601620b2c36d1d7216e20a8c0cb1916050a02ac0bd06da140402a8063029e05420a2c853157211345524055800601541b685011b82336c0b2827705120a0c07180f101d214ac2f1804d02ee2cf405c84bb02890596001804d017a018c02a836d0a0237040bb808b01963f8c5f38e65003a059c0b2416990aa211c16d884a82cb05dc0458be7019631ec1b685011b82336c59083c702c9059e02a8177011604e46584165828a168c29541338c86184463f405586da140402a814f024b3bcc05c40558172000c0928277017a0a0c1b685011b82015401380c90566339c78584c11e8901560448003024a0a0c13b836d0a0237040998cc7009a336c0ea8e6500be01540568195126e2f5c5a587ca82670db42808dc119b617a4193852b074a04cc5ae855a824b0594280836d02490596001836d0a02370405e815598f6055410c821d0d7615dc088c063009a04420aac04d051607bc01381bb01e604746644125829e0a6415382a900060494031815195aa02e20a7c2fb05ee156a092c04d045607bc01381248267168c59841118192300408d8e9f022104a675b811081af1e743c5878c81831e1c12887d8814f140401286bc813b0db42aa8321087d017e0268e650566331c600832900be) (ReplayFast.packedGroup 6 0x11cc0e68b7f06b226c41d088ab143a345c55841cd816a3a444d841bf82ca2ab20bccaaf037e2a2c0b28179155a1c6453a417992d225240bc81c7866621820dfc0bd151605940df81c58172055619f804501123d0c1b78155176d06fe6228045015e2ab44ab89b11156022402e83751e860cfc717861f064a06cc0dd8a571c6211645bf883f039e075c66e8e1b1caa209c43141bb841e2b7a0d1cb231c3506861d583a31b0d067e19e84b906da364c629419380960cf443c85d11d1a37dc2438187860603020bdcd0f00c905e64a48015123905965578a8b02ca02ec0bd8d95068205e44d88ab104aa295c11082690d4e1a945ac86f319e613ac08a417993622ac40bc8a7482f73654704847313622874558417988fe28720bbc2550229059600a8a7502ca05ce1b7833d00d20cac25b8b67009603f20b2c16502ce02e20b4c3cb14e9059e00a8a7482cb02f405c8163808a0d0c6ff81a082ab008419241539bc21c5c3578bd282a311e410780350d2905160018ab68267093c44a8bc0825f1174088412980620cd474541259cba18742f3835c82230c04429410b86de01a4305835f08921b640858e010dce09242578b53084e0cba087c8950e35042e1b7806908920d9430586e10db2380438f86e7095e30dc197834d0215042600189b681f3214c42e862b10b1035e1e983f4819b104c5a540c18b7a3032053c36b062502761ec83948133022c7a7407f8b6a0e0a03dc089080101ae1ab851c80c3000c64b405f89ee317202cc06103ed00f60458192802f0b9c5c44011855e0aac12e83068007000c008801710ca0db425c8be10bba15842808b411b82125466d803d062618540f984e90b9a16646678ea50b1d00f62b0836d0a0212e45a08be11b8212545bd8cdb1b1618c42e58633069e04cc10f81f3077a3b2a00bc0110ac2140400184950a550046008801716ae21c200bc003007a010c0088cc3002e0a9415082a3015e289c5fe88a3110e21f442f81a304ba1cf200bc0170022000c180848d199608f405c401796ae0db401e8063009a000c63d80111986336c2808c8718720f541e98c2b1c463b7c73a85311eb6117402f8063002e01641d58ded0b6e16b202cc45d02d205cc0aa84110eea054c4998397066619244b74017839e020c00b403d800600f413d80bc807b00440018cdb06da140402c803d16ae321a01ec0030022140401e8f3880bf0a242d58252807b000c02c8cdb093e30ac01e405985560db428082af1d7209746e6403d99622c1472f4025830a1ada00ec01d133e05fc50f401d830a06044c0401999c60f02008c00319b60db42808011010e32cc11e8cb1007a018c608804d003a32fc1b883d903c605d42388e230b1e39d414485a3003201fc614401d8022000c01e8c11010e32c411e836d003a3e94012401d800630440438cb1047a0db41cd8059003a375c012c30108b6111441b401d86da018c0268cb10bc2007471181d9004a0e3c04084b480b308f404385011cea0fbc296403d800600f424f8011010e32c411e8cb319b601ec05d80691d7201640ba8f5b00be158c291830100d6372a02fc0031d7212840438cb1047a0db4280852f0bc2388c1c78dd0807b00440438cb10006012411e8cb306da140473a852d18d217842b1801918ce2ccc78085411b3207c402f81bb058e30a4280852d0ac60c0405d817502722bd45a9845b0a8e2edc1988837107200f4315883c807b21ec4f98a9b14e1004604c8f85002100761b68063009a010c5fe80291daa32c2008c0990a020db41778bd1019a000c008849f033e02f403180430942336c495817b06021cb417f80b9021e0a5c10e82c503d20214198801d102a029c22c819d013a18cc2aa832103f62a2c5518957007a29d204ec17b1256035a00ec00301720db4031804d093e336c00e8c8b04fa02747e04099817a000c00880c10086033413b849f19b605ec04c81090251026600180b9019a05ec49580bd00220304021849f051e0a740ec82bf01f202e40bd814f003a0262060c0cd017a000c0218011093e336c060810902f20542060c0cd06da02f4031804d0006010c008849f094211cc280892b02f602e40448a27024a030471784b501c612b403f87bf0c6e044422f81448223000c66d814f0bf60e4471140c1817203340bd892b017a004406080f98006289c1b68063009a03e2060c0bd000603340bd80430022336c088852901822c943c74111819a02f4008850101720494001849f029e173c14e810f1d7602740978dca821f010c24f8cdb03ae042404c40e386da018c0268043010a12d40e9810f1e150336066800301c63e141b682830a020bbc17f40e3819a3e14066836d017a000c0218011093e128466d850105de2f440b180430835033608880bd00060044031804303b22dac13b80cd01c604a62b1836d00c601340018937017203e6798812881c7038c0b240cd8022000c088836d01f2033459d8b550bc103360018011017a018c088836d009a09dc02181d901f217ec71180cd02cb2d5c01440f983ca3632012c0630086127c25080cd01f20e2c75b8c8d0652009404181e88223000c05e81110086004424f8cdb02c704240bb4111817a004408881518006336c24f836d00c6013443280590a4a02e45828f5b0f1d044600880bd000612840a88e291dce044413c878e8223))) (q (ReplayFast.packedGroup 6 0x3cac1bb40cd810e012c734833f01aa2c6c2d380631dd60ecc0668e8303ae077c0708cdc819b018c07280eb03a100960e2804b019a0714081801b004a059422580f481ef2fac283836d07ae021c61d8d1717de035a07ac8a70176241c034836f1d72012c0f983810dba2d7c0fb81d500ee044c0e4817117760ea407a80f716320e7c2d4858f08ca0cba0fbc1f3039205e61d4817883932ad44468c248207071408181c5003605940128ab50176072422c81f703e607ec4888d8302c21b8c3e5868d02d63c1447141fb839208547a386e10dc61ab43468aa71c5605f413541f78242309c3b641f3956a0ce448341e78db2199c4838e791369067e0cf8aba83ab2f2447889168393110c553401b8036059401281a586be112c0d240119cd23a0419f801103a906966308e80819b0cf42e884870391006e06681c500360594012844b06be0904741883f0806318470140cd819a006c0e2802502ca0d7c0d2833d0ba23a34239819f1c1e110c0738a55041a2bb438b86af04ce249412789be834b006c066802502ca08a40d28e9109ee0d7c70781e7119611e446341e797921cfc72c89ae834b110c0738a551ab62a92066c1c5003600940b28173045207641988b7f08b21d1441182131669006e05d81c500360594012844b06be0dfc37086ad0dc61a34707847317761b6c5ac804b06de21e475c80cd034a09a4760824916a605f40d6815913f9069661d808707fa380c239848f0a2230ac2b940cd86fe1b6c5ac8745107e026c68d8d6704c5006e01281c516fe0dbc02588791d72059422c80cd0662079c1af837f0e8a1b8435686db16b21b6427b8f9104c63aa441f801b0786026c3e5815905ba3b04500885114722f14697401b8e8a021c41f809b0f96383c7c88473078630e42838509188204843b681a50ff22e9442982090e5a1f0c1768bdd003633820f3c74506be328a0edcd1b08b21d120e2c0b9017a02240f380bd03b600940b281f3017237fc19f80af008a3ae40e2895483e702e422183e5067e0d7c70f86e10db21ab437380fb04920cfc5db8f4301120114133820919ba1164591883f16da075c19241e782c636720edc02502ca387436d865d175101f61b6807c839f32dc5d6415588f239bc35040fb9bee0bc45a940e78886240206ac063071a0e243bc8028804b009454740598c3e224407d402581ce009406a805907520484042875d0eca026c7a6874b0ebe0b7c16c876f0bae1d8a02cc0e71c06035402c8025009602ec75c836f10f2055461d848f185605e409080850eba1d9404d8301081e18e420541799876380c2478c2b0096021c0b8839f19263e8a0aac06906de08a4474815502e20e7c3c3832f08ca129c67885a910520b7c4014155824202143a840d582ca039c01280d4819b3a346fb838907820a7415482ff10a50096073805902ca02d477580cd1d0202d419f80630096021c67b802503ae077c0148cdd0c3e38141bb84b51e55033622c80cd107e05544d3836702f1073623c882482f305e44d340259c9600940cd87ea82ab026c0b087ca81cf02f402c80e7017239a41d0833f1636169c1ac808911263ae468b815481cf01640b280e708b2033419f8063107e1d0c05c8f4302aa2c8c1c4861f00da33740e7822681cf059407381bb83b6253a073c94f1126039c02c8165039a1104022831f08e62a3445081e713d6369c0dd8a25126630ec24783c903022d3c51641e796e6198c32d8b6f15ca145c68385f10f7a28920e6c0e702ca011418f8473063222a44f58081164e24cc5128f05166e024a0ddccf5149a289401a81bb001e13ea073c45902ca0334122883e80b3016408180e6839302ec5b3833d01f9040e0b980ba81ab23f422c804b1512033408186eb0bf2060435980d5144a044c13f8bd482070484434876c818f044c06340e780b202f2042c86911f90166262830902ca01bc1a181cd175e3a3403181e703920f940668459010a088c0f98e8d0ba2021c022810301ce0162042c3e5019a018c022834300de1314184808503e721ac431884906761b3415a41c99b2a2ebc0fb836703e62ed422c8a4f153203340c284f104aa1fe40e48c6b108907ce0fb8343008a2ebc05a85d103e632bc1bb84db19ba021c0c285851c0a20ec16187f483e70d0c74680630ba22ebc0f941f780c6365405a8343175e26444d6836503ee0ddc2578e8683ef3a342e881f3810e011430f8b2300b300a402c858483d3061437541c984aa01141a18ebd0412099c55986a70d4a002c000868f0de60724273853883cf0d0c0f38cdd1cd22c8c1bb84d71c11079e2708e0883b726941b381b8839b37fc0ed81cc810b040c148808483b70d0c58d847317fe253c45489ea839b059406684590485071671881c4837f0e845f7816797be1a6a0b2caaf02ca2a2c0df816714ea071c4d8417989ee09346a782690016191c3534165951605e40b281cd037d07662e88e8d176e119462741cd839a02ec0e681d90662076c0f38b7f1206085460986a916be01dc08981171a7e27da0f3c33107021b843568c131205076e4818d5b14ad076675c80690096021c05785d11d1a37dc5db85810b4e187c19283890782129c0f084a9053a38c42e7845916fe21ac43184d3104507565fd80630b4e12d420c81d380c62c8c64a81d183c233720e6c087015e39a474080b50b4e) (q (ReplayFast.packedGroup 6 0x334c7a884a91d4902761dd828f013904de19c8ab6819f16f4067410d88962aba085c44b12c1036e08587d2813320cc5fd83ad02ce35c202cc1c10b0a3e9a02ac36f00d23ae402a809902ca036c025816b013e0154044818b073e016414e810d075a0a34764404f8276013c09b8d0f06ba0a9c09c85491b4104ee1b7806901122d4c143819d054e0a0c09cc61f078200a41d285e91fc104de687836f00d23ae4044825f0536081414b40278096009c09b813900520d742548519065e31bc70140278096027c013851b005204ec1ae413d82d604f20fccf0103f1013e02785050a0615346b8832f0bd2187c6908028852f0cbc30f86e4829f170c0a7429180062422147c01f065d0a2e27e8c548513110c4814287855a0434141c32f09862d447da4027804e12a47e38ce08317013c1cf83a5078104f65d380cb00d20264027836f09520cbc1cf83a507820aa40c58d2f027909fe14e829b138509f63708e1e84f70e9427f4279889e0fec7a04277800629ea137c7a1105909ae3128565002109761b583411c5e018c7ef40ed867e018c1bb80ed1cd1094e26f8e8084a3083c1408c4d04cd091e2fc86630cc22dbc5848c31183907f61af81fc8487093c4e242338ade000c2b6423186c60d7c48e422794b63f1455a421f866626ca10eca7b06662ada079c329004203ca10cc2a70e05084e0228cad067e39a47408063093a0ecc1c480d506aa0ca2103c2ad044d07f61b18696837309541b484fd112a09bc33481b8835b2b145678a07066631da0cfc1210ed50596025808702d6032c39d83cf1f3a3382067c5bb0659006e1aa84651719004600880cf003629e2019c11713c5006e0198011019e067c0b280bb0036112c70e86e30d1a06b470e86e30d1a1b84356844b04da08547bb8f0504d2092412781fd144506b678288d68037067c01980cf003600440b280bb0896387437086e30d5a1a34469826904922d4c0be81ad02b2278a101c3d706de05bc58b805519c2187c3588df683fb0dd403484b916a60cbc2ab82fb1de107ee5e4881c806700cc05a819f02ca033c00881f78896063e748899a823b05bc1eb8d79081a17fc38a40cd9b62286a019c033033e05941af80cf0036004405c80cd08960dfc36d86e30cba1a345d48f051261033602e8089015e010c1af83d708960dfc36d86e10dc61974356868d1d7203340b68bad01962f140c580f5823a0b82066c36f1752249c1348159153d00ce0fb80b503ee067c067801b0022059412380cd0066112c70e86db0cba2ea44a68931079203d2019c35f031e1e640b680330896023c4a2418f815e01741af844b06fe1b6c370865d0d5a3ae41b781fb0316063c5d4893b1eba05644a58d45124d07ee5d580b2819b0d7c225837f0db619746ca80cd175216320fbc0cf002207dc0cd801d04821faa0fbc0b9007e3df400d419f802229a4067c0cf002a067c4da41c58db2199c0c28fd2833f067c0b2835f08960dfc36c8667030a07120e4c44b0391079e6ca8aba819f033c3eb412f86622182067c19f02ca033c225812e819f079c0cf87d1003600fc0b2835f002a0c140fb8e1d0dc21b6435681fb03b6365406784f71d4e3b044c640cf82de3d2c0678123053220ec2e382c302820bd42f1863c83f7387436d8b5919de26ca0fbc1e7033e05941af80150896387436d8b5903ee36544c98cf9136d07de1738e0e83cf05943e3819e83ab38e4430419f951e05940ea819e83a30d9c1e4814d03a1076e1108ebc83ab061463141d18d123bda081c9d10e1a002c78b40cd824e091c420401b8022006c53c801b154e005400d801102ca03340818df503ce360a081c015003626d40b280cd0886006c0818d9503a2385455d410388b2110c1af87d1030a2ad419981031e6e34446b180811462272c4fd41d1830a1b8c3468e2a839322c470a41c5849a02a20dcc00115ed040e1998862819b2a3c00dc011003629cc08180cd02c901f605a8d951345006e08181650036005403e81b90fae07140e48e1d1b2a1b8477489be83932dfc74841c58f8e26ec27b888110fe0c141af847719de3bec692870d00760f0c1e48b0f12ee30d44c341bb86662a9203fc36d0b7d01f600a8103037201f403f88ed132a0cd4430407f9106240203ec1b9002a040c0b2835f00fa265470e8cc50db2000433386cf1a2a29646ca8a6280fb0d7c23f88b700fa3654225837f1c421b6c36c89bf117a2d6434786c30dce331470685171a3e002c1a684f509e6165421188cd00fd01f64dd844b1c3a06147068a1d0db20d34277807d159106e60818165078a0c141af87071c3d040e0088a6902062a220cfc0151349040e00a89a502ca0c141b383c509ee093436b800b15d100961a086751c5e11b4749401b820625540818025002a006c0b284431a75040e01280bd003605941af8719006e379c78d866308861ab400a8103135e1c2455441039b2a06e44dd4025803605940088025128e033670f86db08860d7c06640f58e82303a066c3c503b500960b2801b002204d4539401b802205940dd801514d1004600d88a7038a009403780b51cd200445d7819f1db626d46418f9a80230cfc58d8e690b4e018c0258087019a33dc7758581002205bc04d81d31e660ddc25a84c28023021c0258e69067e035458d80b500c63a0c0eb81df002200a466e861f1c0a) (ReplayFast.packedGroup 6 0x17bc2bd81ef065e0e2400c8f50804f000c0258493170601a41b78eb90112009c032832f0c3e01646b283a106ba0f043788d0f016501660258069011200a41b78eb91c0607e464780590b09019675c80ab009601a41b7808908da00a40328e031aca041c1ae40658096124c5c1836f1d7202246478ad90e0601660b78164804f009c24982291792000c027845902ce2dfc02c4027892608a45e4800307ca11645bf804f004e01660908c150e9d009e001849300962dfc22c8bc917060cc4034836f1d7202246c288230dc21c7c062832f0c3e00a402c827f055a0a9c0ff8065004e0672027c493009601a41b78eb9011204f402741ef89521c7426181ef0536188a0fcc31f1a4600a205bc02b000601a41b78eb9011202bc64c80bd0096124c05b8c0b0bd232cc11e8139827207e45a98adb18be0f3c6b88174827317a4250836f011232640348eb9027102de05e802b0926000c75c80af179208a405b820515523dbc03584550ada0c0440842059792059c7b78d651c22380a05bc02b017a124c5e48003016e05a609b8be2816f093c1b78089005602f405b806915b60f942498bc91d7202bc0b4820502ea3a0a05bc493179202bc1248f13016d08161b0851f18963c520b4c36106de022464c8eb904f6352c1988f1482cf191452a40b787ca0d84124836f0112326400180691d7235746c28e15066211045db8df7095e08141dd825f0fc236f417c82eb062e310c703863f0f4e297a015c0bb006229e413980af044a00ac05b84fd049e0d84034836f0092021c0b386db0dc22be438f8ecd095e0cbc30f8029036608d20b3ccb31d3600c4539816f1a7a0e047718168816f0d8405b8b3f0436059a05bc4fd0062093c1b08cb3047a01a41b78eb90092021c05b86db0dc22be438f8ecd13b612bc304832f0776186413a816f041600a40d98b8b047509d622f8d2900060de205bc495006232cc74d8a731ede0a8c0b8816f00660c04380812117161d82015c0b7006200ac53c412986c204a444b402b800600c40158a7a84e7000c125c03114f500ae1b080310056225c4a2402b86c20cc45db8945095e00ac15b4225806229e4018800314f61914523420b9ae6392c64a41a1853a012c6b04197954e390c518403180621f5a0b6caf90e6d031e1b081890002065a02bc16f196610ba018c05701760dbc06380bd010e00c41eb835d004611045d84031849e08dc01888da82cf12bc1e641298662226a063c0311f02240204bc44f1201015e1488031817609cc02b833500060b1404b8049196608f47258171006204a456980c70702045c371868d054904a602b8273058a025c659803102e208f40248e4b066a000c063812906be120451f412980ae0b1404b8cb302e208f40248e4b061204a42398a03057d031e503866f13a500c60b88147066a000c01883971aae2afc1c086e30d1a3054152403180620cd470581970d8e1b2c75086770cb2045c6844097858a0dbc75c827300ae0cd404b81a1018e000c56983810dc21b8c356868d02ce277c0ac81170581059e0b38380818f02240188335015e000c0b6817105760c04569835d1d320e047ad83970db61b743478b5f018e082c50a41a1858a3ae41398057015e000c7b782bb14ba083419a81a1044a3a820d0c33506fa059e6c786e0812f059c18480af00ae0b1404b8273066a000c0d0835f1d42299410682258502092c13641a1866a04a41be84730dc209d43568567179209b20b3c309015e015c162809706de3ae40448273000605b40b882bb06ba3d6c0b3835f14ca28fc106814d05a2082c112877a82cf015c1628047015e000c18481a0812f1804034836f1d7202240018f6f1806059c15d816f0ace0d1404b80f2857f01a41b7808900060d1407942758c0231f41ab8275072e382c36286dd1bde110415f840c82cf180475c8f6f1806355c281809b0a66059c2d384aa858b000c1398d9b12b90b0677c81a8818f08346ef80c700ed015e05d827300ae0a260018aa880af0cd45b8844f0dc21b8c356868d00ad09ce01883350a1a0c141b08d850252065c36d86e10d5a1c7c57c8e470b2e13f413983850da109ce57c824f04e63b3413384c9047308e427c86d10a7614e42ed84610da508e62d885b30a79039e14480e682db0f5c0b68eb2825b0b440bf8b9d0cd2357c0058009025a08e213ac6010582180401883350d46104463e844108e609d2160c031066a0afc23983110d8a1b746f784410812026c75d42bf813614ca0d0c1a10ace2e520d0c1710c02021c018833506123ae41b782bb06ba31f42398b1d06221b1436e8def088210440d08465167d0aee0b88ce51ae50ae6001895c856b390c51942ab86c60d844df42a987763562152c14703610a8e3008f71140504962b480110c4a2c54092845d060203e2150c3010ec90a767b7804b00d2022419e8bb50ba23a345db8df7090e0e8423680c1077e00a42ef85eb003e034a06dc0db002105ee75c836f00d230ec0288089197217a46f58d6519360d741e781078f0a0a74154810702f50a5e2258902839f05b40e740e781ce2432147c11713b10a360f1809984f60262143c293074e3e4a141cb7517760cc423988b883170dac617401f9d1a05bc0a08f27180635a46d9801f1be5059e1b7806901122f641dd82e31bed05965a982ad1e1904ee1b0841e8273)))) (q (q (ReplayFast.packedGroup 6 0x19446188c5116a2d9c74388be80cb012c0b98b8280ab005c4608017120a37dc0348c210ba2012c04485811d1a03041b783db06ba2edc00c850d1a6205ec0c9846d01560d6a00bc0bd002e02ea019c8611365005e03f8215174600c400c805500ca005c07b80490a1a019c252807f06723d1c1bd837d08820d1c1a4834b0066304c10186a7143e053416886be8067021c6c48b3f162214fc1a28033033d005e033822900aa01fc19c8215002e006207bc07f00aa3e347a08128802f14340938345002e206a072c36d07a2384c5f883bb1ab2161a02ac05500d2308403f8339042a3ae403280870032039413686a70d521ab45ac8b5f0dc204645d2807706fa1104089811706962b1c69f8bf513ed039603f80550672085400c826d0d4e1aa43568b5916be1b8403b837d022e0d2c56e8511139e276204cc02d0ce601da02ac05500fe01a46108339042a3ae40328087003209b413c86a902322d7c551807703c6045c04c89f480ab01fc00c80551ab6295202ac01900fe01a46108339042a01947a080e5022e04944ec80f71ce60152092c6dd16be1b6c3478215005e055207bc0191e821b6c5ac8bbf067208540728117089e356c57689d9141e11cc6898c3c81cb37e45b8407f80fe019c0188a7680ff01a4610806500fe3ae407280f71876021c0338019145e13dc7ba814d05a22ab45e38e1305522ae2072c01900ce059455240c580d230842e88e8d1c2e061c6fb407f80ca019c00c8bc914b200bc03f806918423ae41b68087113e1a54124847316a6380c1d383a117de345c3788dce80ff0064033850d03b20cc45e4806717c62a92035c64514b1019605d806b00fe01240e18065003214340338569068a086c5ca8bb71ede11ac0ce871d170101fe0bc806586de01ac043806700321434025807f0386049461780c506c2043c1988d850db61b845ac8af90e3e019410a80e480cb0d8401880650031043e025836f00d2021c2e88107976e03cc56c8ada818b019c09b8c15018a2ada03fc0190a1a019c5e481d90662043c03f40e5849e3c5203fc0190a1a019c2b4822900d230840358ab714ba07342338011020e1894569406b817600642868067006215a40358345043637dc5db84af00fe01245ca824b08fa09245a9842d1726218a03fc22903f501ae035806700fe2f2c0728aa9021f2e8c6c240e580ce01ac03f8bcb038600c400c821515920d8409c8d8480ff01fc07283610c2e0062072c06702d101fe0e180670062006410a807f0db61b845ac8af90e3e03941b0806481cb019c55b407f9d362ada035c0190a1a019c2b48229179201ac22c8b7f104501ae0358167155101ae00c850d00ce07641988bc900d601fc1a58361156e2dc45fb8adc80ff2e8c1be406b94ba36140338019179214342b482290e7e297458f8a0f1ce61b745af828f00ed019e05e80bb00620064286806700d601fc1358a7514fa38742fa8f9680d700c4033807f150a131400c80e5038601ac12540e582f201fe0b98067817a02ec0c580e5098a02bc08781c3033a3ae4034808707a20dac1ae84b91dea122403381e300fe029c15983bb17be126414281a70a862d4c04d88ad09350676018801914f60d84035410f815e3ae4034818b010e03941e8836b06ba00c400c810f049612e4394850700fe0eec523820d113e09245a988ad086e2c4424d8557024200cc04d84e50e99062e07280bb02f72d9c0258879034105e6125810f8c8a043a072c0bb00620394539801902cb113c30b813d82c219ea09cc6db0dc22d6457c871f00c904a60188a72821f00c452340e580d2021c1b580190a1a012c0c9833d06322d9c18d832b090e12f40e08029015703944ee406b9d821a9c3528b5915f21bcc032caed04c6164c57e8ecd036e120c70c4059841e04a200cc0190175009e1b18e8712723d8c257805318ca361200cc019004e241a00cc0bd00d20dbc01380af0006043c0258493003205ec0358b8300ca0cbc30f805907420f046878b7680d7000c75c836f003205ec0558287011232641e88f6f00d6359422a8e031a9a0c0428f8c8d02de0b5c6e540198006012c249806906de3ae409e84a10bd232cc11e80190bd201a41b78eb90112326409c413d80062424249813d089e385436d8af91c8e23aa09ec8ed166a04a60da8216821f009c01888f4816f043c0944027804e02ea027c24d048500ae12789b6804f00ac0578eb906de01a401380bd009e02dc37e81f3027a03dc0b2810d02f20e0444686dd16be01dc55782150f5629020b2c02b017a013c05b80af1d7204f40448c3b00d21bf4013818b1c26223409083bb1ab208cc150413d804e00ac05e804f00d202dc37e81f306de3ae45e4813d021a0e0436e8b5f00ee12c4446413d84522f2404480af1ede0f445fa85071c0633c45f88f1d08aa223409082330ea102de01580bd0096013c013836f011202bc05b810d020e2d9c092410783422f24114856900223e7c41140b7805602f402780271ede02dc5b381f30316223455a80c5842a195403b40b7805602f40278027015e06844688bc9045215a45dd80b6809f009c015804f16ce07cc55a82150189013e015802700d2013c37e81f3179203165d1822e816f22340908750809f3de452d402780d20dbc75c802b015e000c05b80bd0096124c0138c0b094217a411e8019809e) (q (ReplayFast.packedGroup 6 0x5c03d80b5000e0314031833f096a0efc05780cf00da3b441598b9b015624a40ad8f0b19ba0b2c1618113089e0db45c68e3b069203543898aed08e63a0206acbc3161206ac65a83f702fa257c2f88b530c2a151c31e40c5802e001c0018d9500f602bc04f80b51722256449e84791c1e005c03d80b5000e02ac0578003013e2e4409e40ab802e001c00180af00f6027c05a8954813f018c19f80cf1b2a0114718801a812f0dd40c88ccd087501fe050807b802e007c00380af00be02e2033c15f17e6392202fc36d171a12fc031833f096a365402280870ba23a3406080d503c62c8c72980e280ab023405c401f800e005c1b68b8d097e365419f8003008a3142008c2cb19b9001e02f8011000e005c6ff80af008a0cfc0318cf706b239a4740802100ce033c1d081df187e02e45fd8e4b06ee021c00f81d28023005c008807f1c1211cc03d80b5157626dc1b1805480f7005c003807b017101fe00d8016804333dc7348e8119ba123c01040118022017e0578017195a001c022833f00c633dc1ac8e691d0231ec03380cf0742122c66a80b9003e008466e8c3f06ee081c0764021867e0114010805f0aa6041414d84c301d9017e031837706521c0c1aa805e80631c5c3578ec08023005c0578007008a0cfc0318cf706b239a474080cf074e0e840188dff17f615a403380b9003e004431283010b92117407c822d0c4208641bb401f810e0dac2f080f306ba17ac00f406781120dbc0838b828063005c0038e691d0202bc00d807b017200c41d0833f00c6033c24b80450482027c203840300fe0434033883e80ff021c1ac8cf700c60cfc022836b171a0ca41ae846d0bd60d6c00f8c9480f73a041ac8cf700c60cfc022808906de3d0c5db816306ba0efc2368c3f097a0d6c66e8c950246306456d4031800e005c7408473003600c405a807b1a5a264a03dc36100a900c600b8e811cd20e8419f8063019e02bc24b847306b233dc02280b901120dbc7a18bb702c60d7423685e506b6388464a84411a5100860108d470ef1006e7408d9d0036340200ccf631c75001e00b8045067e00640038cad1706001c00b8cad18f6006403d8eb500622b144df8ac91aa2298a018c007002e32b463d801900f600c40e489bb00b22652018c017195a2b0402c8a60800f01ec00c8007159a2b0c03f803101b501fe00c807b000e2b3456189bd01723454033866700221b643e9407b8032005c19f804500fe01ec00c800702762d9203dc019002e0cfc022807b00ff32b45c180171cd20e5c63d801900fe07f400b8cad089e0dfc37086ad02c235fc5328f5d159d01fe227801903fa35da03dc019000e005c03d897315a202d470e81c5138d01ee00c8007002e01ec05a803101b625aa03dc019089e02e403380110c4a116c0884019800e0064553800700322aec03d836116c901ee03d8019802e0cfc031836b06520eec0578019019e084c6de80b90112326203dc01700322e441b58b8d095e001c4b9806586c2019202fc29b1c09004e724865d0db6113c1bf83490696017a003c0130172001c00981fd0a1a005c19f85d108e6019c0088b071c1d019e00b833f1d1a1744031856904a613545c78b2306ed00c600b833f176e3d0c031856909ba13540d18b8e8027005c05a800700260d241a588b51d6a113c02f4013802e0cfc00380b5002602dc0038017067e011405a801316ca2b142258dab006237fc5c14013976e12bc00989650216019677f8e1480272edc257844f06fe1b8438f8ecd06fe1b6437386db15f225b427b8e59002603ea003c00706c60d841a58349002e0064032892305561b7c02f4065802e0cfc031836b06520eec5c68089163639a42d38c3f07662e3c07084a908da075c077405f802e0114724815f1615001e00b80190172005c00c836b171a12bc003805f016e2d94554405f89ee017c766871b16b239fc28983e712a9017e2278964800f13dc00b801906d62e34257806306fe1b6c370865d16b22be438f85131d9a257478d812b0126017c00382490da22b6c1f58a38806325045b28a6280330cfc031836b06520eec5c680870ba23a342d38c3f07662e3c07580e104023a0a009c2490025005e00c8031002e23d200ccd9b00310156126810315d9006605d801700aa019c4608eb900d200640258c2100ca01fc04b807b1c620cc41c086db16b2193c61d806918423ae41b78089037e380a04bc017052d01ee00c850d098a0764198807f00ca01a46108eb906de0e0436d8b590112005c00c8aed1f2a098c23988ef0be2380c5dd807b07fa233c2068ddd07ae235203fc07f002e039c1c086db16b200646f0890080ff0cc42e88473002e006448180e706be383a032c065066201fa033c055002e230475c8069011200642868c2100ce025c6868bf50662380c23980ab0882316c1c040ab81123ae40348c2117ea380c1e8836f17e216840724097802e240400c850d098a019c0558331012e0fec1c04097802e025a055c06918423ae404481d9051a0312033c06700ff005c48480191b0a1b8438f86db16b20d84576824f1d9a132478a4067898a005c00c8331021e24241418361012e143c4804055802e015419e890480ab3ae400b80190a1a37dc02a87271c2e21d446181d9009617447468e3108e603044878aed1d462dbc13e891480ab2edc257801700aa) (ReplayFast.packedGroup 6 0x32ac55a401f802600cc00a89b500da007c01e804d00260d8c00b804303b6044c553844f02c23d9471d404f8026079c00b404d80260d8c0198015009a013c05c810d029a028a027c04d0026030c0ac804f155d01360438017008600cc00a80af07a2027c0b880630682076c6ca836b009a033c08d82610cea38bc1ae87011a8a0eec25b850b0936186c22a8f0906020bf204fc0170086004c0198015018605640ed8d9506d62aec130867504aa160c137403d8fa200ca00fc06d003e00f40098363013d02e67a58fcf147900f600b80af007a031402680b8818b00cc0098683032d0136031836b009a021c021816b1ade032c1ee8bc5031a03d205cc01300661d244fd8363002600cc3418dc2807b0dac04383d106ba13bc00980b9018600f45188363029a04b2061c01313f502e600983630066056455a83331d3a370c36d83970cfa2be40988a311af205bc22a856f019101b60098033002a26d4009836300da027e086807d86fe37c4370406d80260d8c00b807d1b2a01b455d825504d21ab43708e3b154d01b61b5801700fa0d0471784af1b2a007c043801307a20d74277806d1576097467d8a3080fb00cc009822680db004c1b180170066001c52d895b1f8a2ad46ca8abb04aa07247278e4d155e05fc55e8a3108aa0472027c44b1fad00ce009800714f1004e009808d0fa2005c009807d000e024c01980b71b2a29ea019c01300fa024c01980071d72005c02e80af013e02e406189e314f62ea432e86db0702013c1988df700da2e6c76881f48187001c2278a731a7a278c53d86b5019a286c331865b0296192c57280071a7a114c53e844f14e61b540be85af143502e60038b730cc619745b786db1c3a29d453b8a7b01720e041bf834b0a22134457d40b9800e2dcc32d8ae50cc6192c220844f08a629cc53e86150daa34a40be85d9143500ce00380170066365453d809f802601f405b809280fb028402a801280cb001c69e404f800e387453a403b800e291a019c013000e291c0a88a768027001c00b80330076007c009804f1b2a02d403284f71c3a1b6c79e807d137e0c146da404f8026013c0198017003e00fc01d8d9503b602d4089809f0e46112c70e8f750dc626343468f4b036205644be409f802e00fc0ed8113016a088404f80ab9e7a387204fc4f11d823b94353898916b201e457c8f4b0a2215d457e897908e60e5c061407b816a005a027c0130066005c00f803b009e01ec00a87231c3a1b6c5ac80df1b2a266203dc00700fa005a027c033003e004c027801500f6387436d8b5919f2264a03dc033003e004c0278007179e3d9a027c04f1c3a1b6c57c8e47000e263c00b404f800e005c05a899e808b09547af403b8066011400a804f007601ec4d98033008a013c3e3803a80f70ccc777837a8077005401d8013138100ee00a81c7007601960b289b880770ccc5a68cef000a00ec3868979161e3d2c6d482d11311013e0228015006608c44ab8f870f8e247a022c0330022005c05a800703ee001c53a4033809e00cc03d8015002e0114227806306d636541a0832b095e3da403289b6808b013c019807b002a005c031836b1b2a0d0419584af135e0114554407b802e01ec227809f016a001c00b8d95068225345db83611c2a12bc77f409f802e113c00380b900c60dac1a0832b095e3a44032807c8067027c00a80ab089e00cc748821e8067005406280328157013c04f801503763e2405588610dbd027e04f8017016a004204fc04f00f6113c04f40c5889e02ae7778380813f001c0c7407b800e29ca027c04f00f6027c00a80af002e004c6ca821f1366021c6c484ef161a3bec5b7803b0dc20e042208b1112e9027e00b8013016a024e003899a80f7013c00880151236005c6ca81d4809f007c0278067002a26dc04383d106d60d7400b800710c20cc410e8e2f096e3a44631850b08822afc0be85e10bd610f2009c24d04d2004c3524067800e29ea027c01700f600541b58067009e0d0471784af0056045403fcec31d81013e10f8d8511721b8423b86ad009e09a203dc007002e02d44cd836b00cf005c02284af025e38ba022c2550e4205da00fc7d10021004e3338b0f1a923792008c945000f004c0228135000e000c00f8011155d007e00b80af000e0114009833f00c612d406783bf003e113c03d8ed11e16337408980668027004400b80070006007c00980b512b501160088017015e001c00180ab011a02e404f8aa68027004403f8017015e001c001805f124100460628013002e06940038003002e01ec00880af013e2a8a008c0c50026005c0038d95015e018c19f84b5077e033c036807b1da20acc00880c50006027c1b68b8d008a2a940498a551e162e6c66e89f50226055c6c8817d15d62d4c2398de281272b841a58daa808b005c00380af00c60cfc03d80c50006027c022844108a62aac30a8d291456024c33186610d5a2f0c5bc82c080230cfc02282c90021031600b807b016a018c19f8007096a0db45c680450156113c06280d50db61b6457c86e70112255c192835f036613dc62c80fa81ab005c03d80b5018a38744ab40c5802e01ec05a80ab089e0314003836d171a12fc031833f019e12d40368d95015e3b441df89591e160acc66e8b9b02260b2c494815b01aa1b6c3718b590d1a2bb40d5847302fa219c6d18b5281ab))) (q (ReplayFast.packedGroup 6 0x35c5ef405f80be36546ce405b89e209541b482691c9e1a9c352818503062d6433386f30a2614dc6798af7061e1cac23a805b0ba61c2c259408582da19a2041c16b019604fc0ee8ec880f705ac03d407f800609aa02fcc1100bd01f61d38bee80f7022c080405180a238c2022c1ed18ea07c201dc007003e011401d807d175900ee12a801f0a6a00ac0b7803b02b20a043d1807b0f3d01f60be8c8280f709941758fd080db0da427e8257036a34d4054403b852616942d58b2a803705fc0a6803b033209ba009c01b002e008c0098255006601b40208cb302de08dc02a406d84d23b743294013817614d4009401b802e006c0118369003e00cc12a820f04d238fc353800b0d1e2bc200dc0bb0096006c00f836910ca008c5968255041e00ac71f815900120942022c369008a0152033c0a705650006000829480cb00040424063800223a2030c001180d0176000886880b3000455040578002222202ac0011449013e00088a080830004547403f8002254201ec001152d00de0008a8a80670004534402b800227aa014c0011521009e0008a28804b0004549402380022a32010c0011539007e0008a4c803b000447e40198002294a00bc0011349004e031803f010e3a0419f8021091e077c0f0871d04160dda008c0011511001e4a780018046000400b801d00ba0dbc0524001800e000400f4007800e000400980030046007475c801700ba00440578341176e12dc25e801900520094020822301fa24d40ed811315622ce45194025803200040148023000e00dc009800313fa2ac40ab835f011d00660088017068200745db84bd096e37dc1b78023000e004c75c805d011202bc1e883bb193600641118cc1032a051c5a98da50492305a00cc0130006000400c8abf003a005c1b78023000e00dc02e89fd0122055c7dd4019802602bc00e836f00463ae4008801706822edc25b80891bee0eec64d808d0031001e00380130006000453d40238002013c00ec027000304cc00040198032005c00882210026159c2e084ec8033004c00880af047e1862000c00106c2004400b8341176e12bc03f8ecc8003000400c801d0dbe008c4d789b11cae3852011c001003a1b7c1b08011002e3854370806306820dac38f8386803b000400e80ab1361007600b80110682018c1b5832b095e004c1e883610002000c00e808706ba13bc0158ece802300440198011007a009402a8333006e008c02b4055802200f40128333006e015401480579aa60e0202ac0110026000c01e802506662d2455f8fa1070100f6008803d009f004c001807b12b900f60088027800204240094025807a004600880b7004900460088025002e02d471c8f6c804b0044000821f1ed9004600c80b70002001c008807b13350076000891a8033024c000c04d002e00640218013000212541108055196608f40f5801d01d2076a00ec019002e0884009849503d6010c0ed82bd009d000601280190026000c003821d00aa08f40008d730736008c6a186db0cfa2be415a80250026000c0988a388003015401380010026007400c8cb3004a004c0018363004e3a7436c86670db61b0c57c8175049a3894054800b030a06b46a084ef0469009e01280328003004c00c8055047a00740038003004a08741b18e9d0db61b6457c86c30cce009c239831100023892013c0170026000c00c804307e201845a8835309de38bc04181ed0366009a00ec013004a007202ac01300062574012c017003200941108013092a010c6228cb3047a07ac0ed82bd01d2013e5b481231d1e041433a4025814201540278363002e009402b81c900b20cc40dd8aad1c760dac370889d1c5d016627e8255060a00640e18363002614346c280c703121b6c370800b00022be4368871f04763a2c1c282710b2e08e202bcf631d11009600b80190086004c0128959047a392c12a8237145d0096012804f8142015402b8f63009d015e02b8011002e006402180a10026000c0038e4b1e5e08dc50d40578032004c11e8010809f001c74d8a72809b028402a403b8ee61f92019c1450025007e14480128033007c00c836300fa008e0098003172d007e00f802300320d8c0148dab0099007e011801906c6004c001801f00520dfc371868d156206140e88f031466015c4fe40298026000c7b940238142015400c83d106c60dac026801f010e0d74277802306fe1b6c57c81b5004f093411a40238026000c22080230f8a28ca00ec00300cd006600e836300322dfc7b1837e8033009c00e83630032295200ec1b9003a095479a8c48804f0dac013401d803a072452b401d802e018c00e8341019e004c05783d106d619d419583bf077612dc236893d010e00fc1ae8c9b00520aec301820b01a6146c0b780231656300c215859d0602216c52f401d803a2964012cf3d1d1100761b180330142004c00180070076013c02c806d00ca0984797801d06021174421401d802e00941a98351000e004c0018f2f04c200fc043834100c6159c3008c9d1eae1244242809b081e007402b8b29076a32bc0688e34803b00740cd87ec80db001c0e4894880b3005c031834100260d8c0508003000e0dac797832b095e1e9a027c00700b229da026c0130006297201ec00704ee004a019c28b0075007e15c8013802600cc00a89b5007a007c0dc804e807b0d8c00f80130066) (q (ReplayFast.packedGroup 6 0xbc12080170e990006001801500660094009801909ee007c025800100fe21940278007042a0084004831f09462e1c26c803d0056009a004c003072e19c4013800d170e00f2003c003005a09b435386a900f22d7c03b80710662002474683970d01000600a8033000600140038023098a085400082b1053e0abc02b8035006205243a6809b0e8d00060028003042a21940008615000e0104025800f0b120f6401f80170036004474680c1008900462be8315077600a4008875d00721d4200dc3d90096000c18d8e030662016c1c4807700c2006c00e80870cad003e001821510ca0004016883317f60e5c02d831b00c20cc404c8009001d008e011801516ce00ca012c01f004a000c0028017060209043ab4025804a00540198003000a010c020801f007608cc5cc8017060201442fa8766803f007c0014043800615ac00f803b8006001400b82a08073077c26d802e806b01bc08f403180de08aa017c06f045100ae020805e8053013c018400d8082003200fc00500b9006e00d8438803b006c21f4019800a00aa008c03900760cba002c00b002a00cc00280550025001601a80bd0022002c00a803307522f945dd8d7302e2011c02780050082014c577801f002200a4027804702e235cc005801500662eec1d48be5000a01040298aef00c62dd41988473003a024c02140058022002c00a803307522f946b98029177600740b88047009e001402c803b00a62bbc03540058016004400a803316ea0cc46b980291776308c00e802f042a0124002801880930ea45f28cbd177635cc0b88029008e013c61d8d3f091e07940eb804d18563c7456b8b25100100be0058011002a00cc0148bbb08e6007401782111cd63552021c6a904d900460058029002a00cc0238049003a013c00980651c0639141cb83a500860f0c01b80110bf205841fc86ef0d5a304c011406588e600dc00e80110bf2008c10a8ed680bf2d5c046405b96ae2fd2000cea300010156393800080a72d5c78f405196ae2eca026cb5701fd012643c8000808b37dc0004015802a0002021cb571a2d01061ba8000807f2d5c1ae403b86de000201cc069000100de0528012800f2d5c0008cbf06e60f740c88b9f16b600540198037000e39a401c80bd165632140a04039800206441b987b1162e02ca01bc001197e00540198727000206445a98001006e02d40c88d6f00ca00045ab83dd006e153c694845f06e60d742a1854d04b2096c05a81911ade04847518097173e2d6c3ae809b1b3e0eec0338d17190a0ba40a74037817a00d60378002806321941b5853f013a2f7a00dc3730001005e0378120801f195403a400d8116001e03e8507011d000e00e80030002001c00f8029001600c400b8001002a00cc02783750752010c513808900a201f418a81bd048a0112003c001016a001c005801b0022392400b8397048e0102001c01d000202d40008007001a0104001800e801b057401a80950cc62dbc349864b006e00d400640378002143400a803308e611e47048022805302d4000401b82ba058401f4017800239a40098003002a00ca009c0310001003627b81b50395000600080168017000400180908003002c000801080173114005804d0142027c01d800d098a016c0198baf0016017c03980328017004c0008011001600a405081c3009a00ea009c01f008231140008049047a004472580550142002c130824d0035003605080128003311404f800106d2028c0068085006e07a4006c0410142028c000800d017605ac04f839b196601ec00f835102d6032c0238c491906192c0be866d01062bdc14c8053193e2dac040846d1c5d00360b580cb013e0f746b78041028605f4659806c8003029c04f800b07ca028412a800d003e08f405d826118f60ec4000882e801b027c015800d0cf2192c624400d82c2027c01c828106d2312434f864b0d7219b41728af70012003406e83e9035d029e0a98040810b09341ee8d6f191205f41678085015101b6167806d003d027e014800b80be0292002c2150016001410b400b849e085413382170d52002c5b04093841a00bc5af86911a6d02460188016810f11045e18d028063021c003800f002a00cc01880b500e700a47608ee50d4e1aac02a8af91786073c6cb802b00ca0b3c0ac81a902fa0502018c00f008200a400880311a65003e0438007011200a40078093009232cc11e8e4b016a05c412780550242019416887530eaa02c4048400f810e001c014809300e6324419885e9094202d400e804f049e32cc0a3823d0112219404f83731932029c0158065005a02ac00780090d3a2bca055c02d0bd20e5c648833101b2026433c82090c9633a466940a7809231040788f52813f02d401b8459169620c405687e9030201541cd812100ca1d6a039c011006600a404380070126093c6598147016a08f40248089013e0dcc0538e7300e5029e090806500021d62039c0550052093c04882d11ca220ac41a80bf1cca01ca04fc011060a13f401b8b4b06ca0f1467686d7013e1ba40078685073a3364015839b00a9024e0148087000e02d400f86450039021e099802880bf01342868093000e021c02f8ed2814b000c02040a38f8a015204fc305188d024e001862d003a36540208023006609343878cee81231c047ad835c811f022c1eb835c811b0f5c1ae850700fa) (ReplayFast.packedGroup 0 0x62ef40058037002a00cc0098055003e000400180051792))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23525 : (runProg 6 (evenMask 217) (s23525,get4 s23525 0) p23525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h30 h38 h44 h56 h72 h80 h85 h94 h99 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u30 (R u24 (R u21 Z1097 21) 24) 30)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u32 := (R u30 (R u24 (R u16 Z1620 16) 24) 30)
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s23525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5341 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),Z7281,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2362,Z3198⟩,⟨⟨(R u72 Z185 72),Z6148,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u30 Z1324 30),Z7755,(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2563,Z3446⟩,⟨⟨(R u91 Z544 91),(R (R Z6863 u44 44) u108 108),(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R (R Z1656 u80 80) u88 88) u94 94),(R u101 Z2729 101),Z3775⟩,⟨⟨(R u16 Z728 16),Z7058,(R u16 Z728 16),(R u16 Z728 16)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),(R u121 Z2936 121),Z5081⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5386 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,Z7358,Z1031,Z1031⟩,Z2403,Z3262⟩,⟨⟨Z300,(R (R (R Z6604 u44 44) u104 104) u108 108),Z300,Z300⟩,⟨(R u91 Z1383 91),(R Z7813 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2586,Z3524⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6898,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u99 Z1799 99),Z2788,Z3825⟩,⟨⟨(R Z775 u80 80),Z7133,(R Z775 u80 80),(R Z775 u80 80)⟩,Z2148,(R u121 Z2977 121),(R Z5104 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5495 u22 22) u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),Z7392,(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,Z2435,Z3314⟩,⟨⟨(R u1 Z411 1),(R (R Z6724 u44 44) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1425 91),Z7833,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u99 Z2639 99),Z3632⟩,⟨⟨Z668,Z6957,Z668,Z668⟩,(R u99 Z1854 99),Z2834,(R (R Z4355 u22 22) u56 56)⟩,⟨⟨(R Z878 u85 85),Z7163,(R Z878 u85 85),(R Z878 u85 85)⟩,(R Z2219 u108 108),Z3089,Z5154⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z7552,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R u57 Z2490 57),Z3376⟩,⟨⟨Z489,Z6775,Z489,Z489⟩,(R (R u30 (R Z1521 u22 22) 30) u32 32),Z2688,Z3694⟩,⟨⟨(R u30 (R u16 Z687 16) 30),Z7022,(R u30 (R u16 Z687 16) 30),(R u30 (R u16 Z687 16) 30)⟩,(R u37 Z1961 37),Z2886,(R Z4991 u32 32)⟩,⟨⟨Z925,(R Z7249 u104 104),Z925,Z925⟩,(R u101 Z2322 101),(R u121 Z3137 121),Z5192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5357,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z7289,Z989,Z989⟩,(R Z2376 u102 102),Z3211⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z6264 u104 104),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1353,(R (R (R Z7797 u44 44) u104 104) u108 108),Z1353,Z1353⟩,Z2571,Z3470⟩,⟨⟨(R u91 Z554 91),(R (R Z6867 u44 44) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1712,(R u101 Z2740 101),Z3786⟩,⟨⟨Z739,Z7063,Z739,Z739⟩,(R u121 Z2093 121),(R u121 Z2942 121),Z5085⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z5413 u56 56),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1038 u88 88),(R Z7373 u104 104),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2409,Z3267⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z6630 u44 44) u108 108),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),(R (R Z7821 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2590,Z3547⟩,⟨⟨Z618,(R (R Z6910 u44 44) u108 108),Z618,Z618⟩,(R u99 (R Z1813 u97 97) 99),Z2797,Z3839⟩,⟨⟨(R (R u16 (R Z798 u8 8) 16) u32 32),(R Z7147 u104 104),(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R u16 (R Z798 u8 8) 16) u32 32)⟩,Z2161,(R u121 Z2981 121),(R Z5127 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5634 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z7525,Z1148,Z1148⟩,Z2443,Z3322⟩,⟨⟨(R u65 Z434 65),Z6742,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1429 91),Z7838,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2651,Z3639⟩,⟨⟨(R u16 Z672 16),Z6996,(R u16 Z672 16),(R u16 Z672 16)⟩,(R u37 Z1879 37),Z2840,(R Z4910 u32 32)⟩,⟨⟨(R Z906 u22 22),Z7174,(R Z906 u22 22),(R Z906 u22 22)⟩,(R u37 Z2291 37),(R Z3099 u108 108),Z5172⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z5783 u56 56),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u32 32) u56 56),(R (R (R Z7741 u44 44) u104 104) u108 108),(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u32 32) u56 56),(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u32 32) u56 56)⟩,(R u121 Z2523 121),Z3384⟩,⟨⟨Z497,(R Z6798 u104 104),Z497,Z497⟩,(R u91 Z1580 91),Z2695,Z3742⟩,⟨⟨(R u30 Z691 30),Z7027,(R u30 Z691 30),(R u30 Z691 30)⟩,(R u37 Z1974 37),(R (R Z2908 u88 88) u104 104),(R Z5011 u32 32)⟩,⟨⟨Z930,Z7256,Z930,Z930⟩,Z2335,(R u121 Z3144 121),(R Z5215 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5369 u32 32) u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1005,Z7314,Z1005,Z1005⟩,(R Z2381 u102 102),Z3239⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z6374 u44 44) u108 108),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1357,(R (R (R Z7801 u44 44) u104 104) u108 108),Z1357,Z1357⟩,Z2578,Z3491⟩,⟨⟨Z560,Z6871,Z560,Z560⟩,(R Z1735 u38 38),(R (R (R Z2776 u22 22) u38 38) u56 56),Z3813⟩,⟨⟨Z765,(R Z7087 u104 104),Z765,Z765⟩,(R u121 Z2106 121),(R u57 Z2950 57),(R Z5092 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5424 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1057 21),(R (R Z7380 u44 44) u108 108),(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z2420,Z3293⟩,⟨⟨(R u72 Z336 72),(R (R Z6639 u44 44) u108 108),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u91 Z1392 91),(R (R Z7825 u44 44) u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2616,Z3572⟩,⟨⟨(R Z642 u5 5),Z6922,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1818,(R Z2804 u102 102),Z3863⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u32 32),(R (R Z7153 u44 44) u108 108),(R (R u16 (R Z803 u8 8) 16) u32 32),(R (R u16 (R Z803 u8 8) 16) u32 32)⟩,(R Z2165 u108 108),(R u57 (R u27 Z3012 27) 57),(R Z5143 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5689 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1155 24),(R Z7541 u104 104),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u16 Z2451 16),Z3351⟩,⟨⟨(R u65 Z450 65),Z6758,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 (R u21 Z1455 21) 30),Z7846,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,Z2663,Z3663⟩,⟨⟨(R u30 Z677 30),(R Z7010 u104 104),(R u30 Z677 30),(R u30 Z677 30)⟩,(R u101 Z1895 101),Z2850,(R Z4948 u56 56)⟩,⟨⟨Z911,Z7182,Z911,Z911⟩,(R u101 Z2304 101),(R Z3103 u108 108),Z5178⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5966,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7747 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2537 u97 97),Z3412⟩,⟨⟨Z504,Z6803,Z504,Z504⟩,(R u91 Z1590 91),(R u37 Z2703 37),Z3749⟩,⟨⟨Z715,Z7033,Z715,Z715⟩,(R u101 Z1998 101),(R u57 Z2921 57),Z5057⟩,⟨⟨Z934,(R Z7268 u104 104),Z934,Z934⟩,Z2345,Z3158,Z5252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5375,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z7354 u104 104),Z1018,Z1018⟩,Z2392,Z3247⟩,⟨⟨(R u72 Z285 72),Z6556,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1379 91),(R Z7806 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2582,Z3517⟩,⟨⟨(R u16 Z577 16),Z6880,(R u16 Z577 16),(R u16 Z577 16)⟩,(R (R Z1760 u97 97) u102 102),Z2780,Z3818⟩,⟨⟨(R Z771 u80 80),Z7093,(R Z771 u80 80),(R Z771 u80 80)⟩,Z2122,(R u121 Z2973 121),(R (R Z5098 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5461 u22 22) u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z7386,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,Z2429,Z3306⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R Z6646 u44 44) u108 108),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1421 91),(R (R Z7829 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u99 Z2626 99),Z3602⟩,⟨⟨Z648,Z6928,Z648,Z648⟩,Z1837,(R Z2829 u56 56),Z3882⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z7158,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z2170,(R u121 (R u91 Z3038 91) 121),Z5148⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5747 u32 32) u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R (R Z7548 u44 44) u108 108),Z1193,Z1193⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3359⟩,⟨⟨Z481,(R Z6771 u104 104),Z481,Z481⟩,(R u30 Z1506 30),Z2676,Z3689⟩,⟨⟨(R u30 (R u16 Z683 16) 30),(R (R Z7018 u44 44) u108 108),(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,(R u101 Z1902 101),Z2855,(R Z4957 u22 22)⟩,⟨⟨Z918,(R (R Z7208 u44 44) u108 108),Z918,Z918⟩,(R u101 Z2313 101),(R u57 Z3112 57),(R Z5187 u56 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z6074 u44 44) u108 108),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7751 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2554,Z3418⟩,⟨⟨Z509,Z6843,Z509,Z509⟩,(R u91 Z1597 91),(R u37 Z2712 37),Z3756⟩,⟨⟨(R Z722 u94 94),Z7048,(R Z722 u94 94),(R Z722 u94 94)⟩,(R (R Z2032 u38 38) u56 56),(R u121 Z2931 121),Z5072⟩,⟨⟨(R u91 Z967 91),(R (R Z7274 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2354 u38 38),(R u30 Z3178 30),(R Z5294 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5348 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z979 91),Z7282,(R u91 Z979 91),(R u91 Z979 91)⟩,Z2368,Z3201⟩,⟨⟨(R u72 Z186 72),Z6238,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1347,Z7759,Z1347,Z1347⟩,Z2565,Z3447⟩,⟨⟨(R u91 Z546 91),(R (R Z6864 u44 44) u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R (R Z1658 u80 80) u88 88) u94 94),(R u101 Z2732 101),Z3776⟩,⟨⟨(R u16 Z732 16),(R Z7060 u104 104),(R u16 Z732 16),(R u16 Z732 16)⟩,(R u57 Z2067 57),(R u121 Z2937 121),Z5082⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5399 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1035,Z7360,Z1035,Z1035⟩,Z2404,Z3263⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z6610 u104 104),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1384 91),(R (R Z7818 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2587,Z3525⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6899,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u99 Z1800 99),Z2790,Z3830⟩,⟨⟨Z776,Z7135,Z776,Z776⟩,Z2150,(R u121 Z2978 121),(R Z5116 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5535 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z7394,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,Z2437,Z3316⟩,⟨⟨(R u1 Z415 1),Z6727,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1426 91),Z7834,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2642,Z3633⟩,⟨⟨Z669,(R Z6993 u104 104),Z669,Z669⟩,Z1860,Z2836,(R Z4658 u56 56)⟩,⟨⟨Z883,Z7165,Z883,Z883⟩,Z2276,Z3091,Z5155⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z5770 u56 56),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R Z1198 u85 85) u88 88),Z7555,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2511,Z3378⟩,⟨⟨Z491,Z6776,Z491,Z491⟩,(R (R u30 (R Z1524 u22 22) 30) u32 32),Z2690,Z3696⟩,⟨⟨(R u30 Z688 30),Z7023,(R u30 Z688 30),(R u30 Z688 30)⟩,(R u37 Z1962 37),Z2887,(R Z4998 u56 56)⟩,⟨⟨Z926,(R (R Z7250 u44 44) u108 108),Z926,Z926⟩,Z2325,(R u121 Z3138 121),Z5196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5359 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z995 24),Z7310,(R u24 Z995 24),(R u24 Z995 24)⟩,(R Z2377 u102 102),Z3219⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z6362,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1354 u94 94),(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2573,Z3472⟩,⟨⟨(R u91 Z555 91),(R (R Z6868 u44 44) u108 108),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1726,(R Z2748 u85 85),Z3787⟩,⟨⟨Z761,Z7064,Z761,Z761⟩,(R u121 Z2096 121),(R u121 Z2943 121),(R Z5089 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5419 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1040 u88 88),(R (R Z7377 u44 44) u108 108),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2414,Z3270⟩,⟨⟨(R u72 Z331 72),(R (R Z6636 u44 44) u108 108),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1389 91),(R (R Z7822 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2591,Z3548⟩,⟨⟨Z628,Z6911,Z628,Z628⟩,(R u99 (R Z1814 u97 97) 99),(R Z2800 u102 102),Z3840⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z7148 u104 104),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,Z2162,(R u121 Z2982 121),(R Z5134 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5656 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z7526,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,(R u16 Z2444 16),Z3326⟩,⟨⟨(R u65 Z437 65),Z6744,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1430 91),Z7839,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2656,Z3641⟩,⟨⟨(R u16 Z673 16),Z6997,(R u16 Z673 16),(R u16 Z673 16)⟩,(R u37 Z1880 37),Z2841,(R Z4917 u56 56)⟩,⟨⟨(R Z908 u22 22),Z7178,(R Z908 u22 22),(R Z908 u22 22)⟩,(R u37 Z2294 37),Z3100,(R Z5174 u56 56)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z5847 u56 56),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R (R u24 (R Z1226 u8 8) 24) u32 32) u56 56),(R Z7742 u104 104),(R (R (R u24 (R Z1226 u8 8) 24) u32 32) u56 56),(R (R (R u24 (R Z1226 u8 8) 24) u32 32) u56 56)⟩,(R u121 Z2525 121),Z3385⟩,⟨⟨Z498,(R (R Z6799 u44 44) u108 108),Z498,Z498⟩,(R u91 Z1584 91),Z2696,Z3743⟩,⟨⟨Z702,Z7028,Z702,Z702⟩,(R u101 (R u99 Z1995 99) 101),(R (R Z2909 u88 88) u104 104),(R Z5017 u56 56)⟩,⟨⟨Z931,(R (R (R Z7265 u44 44) u104 104) u108 108),Z931,Z931⟩,Z2339,(R u121 Z3149 121),(R (R Z5218 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5370 u32 32),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u24 Z1006 24),Z7315,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z2382,Z3240⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z6538 u104 104),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1358 u94 94),(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2579,Z3495⟩,⟨⟨Z565,Z6873,Z565,Z565⟩,(R Z1737 u38 38),(R (R (R Z2777 u22 22) u38 38) u56 56),Z3814⟩,⟨⟨Z766,(R (R Z7088 u44 44) u108 108),Z766,Z766⟩,(R u121 Z2109 121),(R u57 Z2951 57),(R Z5093 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5432 u22 22) u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z7381 u44 44) u108 108),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,Z2421,Z3294⟩,⟨⟨Z352,(R (R Z6640 u44 44) u108 108),Z352,Z352⟩,⟨(R u91 Z1393 91),(R (R Z7826 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2618 u35 35),Z3574⟩,⟨⟨(R Z643 u5 5),(R Z6924 u104 104),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1830,(R Z2805 u102 102),Z3866⟩,⟨⟨Z830,(R (R Z7154 u44 44) u108 108),Z830,Z830⟩,(R Z2166 u108 108),(R u57 (R u27 Z3014 27) 57),(R (R Z5144 u32 32) u56 56)⟩⟩,⟨⟨⟨Z88,(R (R Z5734 u32 32) u56 56),Z88,Z88⟩,⟨(R u24 Z1157 24),(R Z7544 u104 104),(R u24 Z1157 24),(R u24 Z1157 24)⟩,(R u16 Z2455 16),Z3352⟩,⟨⟨Z455,Z6759,Z455,Z455⟩,⟨(R (R Z1494 u85 85) u94 94),Z7848,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,Z2667,Z3666⟩,⟨⟨(R u30 Z679 30),(R Z7012 u104 104),(R u30 Z679 30),(R u30 Z679 30)⟩,(R u101 Z1896 101),Z2852,(R Z4952 u22 22)⟩,⟨⟨Z913,Z7186,Z913,Z913⟩,(R u101 Z2307 101),(R u57 Z3106 57),(R Z5179 u56 56)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5976,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7748 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2541,Z3413⟩,⟨⟨Z506,Z6805,Z506,Z506⟩,(R u91 Z1591 91),(R u37 Z2706 37),Z3750⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z7034,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u101 Z1999 101),(R u57 Z2928 57),Z5059⟩,⟨⟨Z935,(R Z7271 u104 104),Z935,Z935⟩,Z2348,(R u30 Z3167 30),(R Z5261 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R (R Z7355 u44 44) u108 108),Z1019,Z1019⟩,Z2398,Z3253⟩,⟨⟨(R u72 Z287 72),Z6558,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1380 91),(R Z7807 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2583,Z3519⟩,⟨⟨Z593,(R (R Z6894 u44 44) u108 108),Z593,Z593⟩,(R (R Z1761 u97 97) u102 102),Z2783,Z3820⟩,⟨⟨(R Z772 u80 80),(R (R Z7130 u44 44) u108 108),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2134,(R u121 Z2974 121),(R Z5099 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5462 u22 22) u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z7388,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,Z2430,Z3311⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R Z6647 u44 44) u108 108),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1422 91),(R (R Z7830 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2627,Z3603⟩,⟨⟨Z657,Z6949,Z657,Z657⟩,(R Z1841 u35 35),(R Z2830 u56 56),Z3883⟩,⟨⟨(R u65 Z859 65),Z7159,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u99 Z2207 99),(R u121 (R u91 Z3040 91) 121),Z5150⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5748 u32 32) u56 56),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,(R (R Z7549 u44 44) u108 108),Z1194,Z1194⟩,(R (R Z2485 u80 80) u104 104),Z3372⟩,⟨⟨Z483,(R (R Z6772 u44 44) u108 108),Z483,Z483⟩,(R u30 Z1507 30),Z2677,Z3690⟩,⟨⟨(R u16 Z684 16),(R (R Z7019 u44 44) u108 108),(R u16 Z684 16),(R u16 Z684 16)⟩,(R u101 Z1903 101),Z2856,(R Z4959 u22 22)⟩,⟨⟨Z920,Z7210,Z920,Z920⟩,(R u101 Z2316 101),(R u57 Z3117 57),(R Z5188 u56 56)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z6076 u44 44) u108 108),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7752 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2557,Z3441⟩,⟨⟨Z510,Z6847,Z510,Z510⟩,(R u91 Z1598 91),(R u37 Z2714 37),Z3757⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z7049,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R (R Z2033 u8 8) u38 38),(R u121 Z2932 121),Z5076⟩,⟨⟨(R u91 Z970 91),(R (R Z7275 u44 44) u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z2355 u38 38),Z3186,(R Z5315 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5352 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z980 91),Z7283,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2371,(R Z3206 u94 94)⟩,⟨⟨Z191,Z6254,Z191,Z191⟩,⟨Z1348,Z7761,Z1348,Z1348⟩,Z2568,Z3449⟩,⟨⟨(R u91 Z548 91),(R (R Z6865 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u37 (R u1 Z1666 1) 37),(R u101 Z2734 101),Z3780⟩,⟨⟨(R u16 Z733 16),(R (R Z7061 u44 44) u108 108),(R u16 Z733 16),(R u16 Z733 16)⟩,(R u57 Z2070 57),(R u121 Z2939 121),Z5083⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5404 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z7370 u44 44) u104 104) u108 108),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2406,Z3264⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z6614 u104 104),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),(R (R Z7819 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2588,Z3545⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6901,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u99 Z1811 99),Z2792,Z3835⟩,⟨⟨(R u16 Z778 16),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u16 Z778 16),(R u16 Z778 16)⟩,Z2152,(R u121 Z2979 121),Z5120⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5568 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),(R Z7523 u104 104),(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,Z2438,Z3318⟩,⟨⟨(R u1 Z417 1),Z6729,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1427 91),Z7835,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2647,Z3635⟩,⟨⟨Z670,(R (R Z6994 u44 44) u108 108),Z670,Z670⟩,(R (R Z1870 u104 104) u108 108),Z2837,(R Z4659 u56 56)⟩,⟨⟨Z898,Z7168,Z898,Z898⟩,(R u37 Z2278 37),Z3093,Z5165⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5772,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),Z7559,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u121 Z2516 121),Z3380⟩,⟨⟨Z492,Z6778,Z492,Z492⟩,(R (R u30 (R Z1526 u22 22) 30) u32 32),Z2692,Z3713⟩,⟨⟨Z689,Z7025,Z689,Z689⟩,(R u37 Z1972 37),Z2890,(R (R Z5008 u32 32) u56 56)⟩,⟨⟨Z927,Z7251,Z927,Z927⟩,Z2329,(R u121 Z3142 121),(R Z5208 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5363 u32 32),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1001 24),(R Z7312 u104 104),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R Z2379 u102 102),Z3233⟩,⟨⟨Z247,(R Z6370 u104 104),Z247,Z247⟩,⟨(R Z1355 u94 94),(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2574,Z3475⟩,⟨⟨(R u91 Z557 91),Z6869,(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1733 u38 38),Z2753,Z3810⟩,⟨⟨Z763,Z7066,Z763,Z763⟩,(R u121 Z2100 121),(R u121 Z2944 121),(R Z5090 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5420 u22 22) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1041 u88 88),(R (R Z7378 u44 44) u108 108),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2415,Z3276⟩,⟨⟨(R u72 Z334 72),(R (R Z6637 u44 44) u108 108),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1390 91),(R (R Z7823 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2593,Z3550⟩,⟨⟨(R Z639 u5 5),Z6916,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u99 (R Z1815 u97 97) 99),(R Z2802 u102 102),Z3854⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u32 32),(R Z7150 u104 104),(R (R u16 (R Z801 u8 8) 16) u32 32),(R (R u16 (R Z801 u8 8) 16) u32 32)⟩,Z2163,Z2998,(R Z5141 u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5659 u32 32) u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,Z2449,Z3327⟩,⟨⟨(R u65 Z441 65),Z6748,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1446,Z7840,Z1446,Z1446⟩,Z2661,Z3658⟩,⟨⟨(R u30 (R u16 Z674 16) 30),Z6999,(R u30 (R u16 Z674 16) 30),(R u30 (R u16 Z674 16) 30)⟩,(R u37 Z1885 37),Z2845,(R Z4937 u22 22)⟩,⟨⟨(R Z909 u22 22),(R Z7180 u104 104),(R Z909 u22 22),(R Z909 u22 22)⟩,(R u37 Z2296 37),(R Z3101 u108 108),Z5175⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5850,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u32 32) u56 56),(R Z7743 u104 104),(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u32 32) u56 56),(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u32 32) u56 56)⟩,(R u121 Z2529 121),Z3388⟩,⟨⟨Z500,Z6800,Z500,Z500⟩,(R u91 Z1585 91),Z2699,Z3746⟩,⟨⟨Z704,Z7029,Z704,Z704⟩,(R u101 (R u99 Z1996 99) 101),(R (R Z2910 u88 88) u104 104),(R Z5038 u56 56)⟩,⟨⟨Z932,(R Z7266 u104 104),Z932,Z932⟩,Z2341,(R u121 Z3150 121),(R Z5231 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z5372 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u24 Z1008 24),Z7318,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2388,Z3245⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z6550,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u27 Z1377 27),(R Z7803 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2580,Z3496⟩,⟨⟨(R u16 Z566 16),Z6874,(R u16 Z566 16),(R u16 Z566 16)⟩,Z1752,(R (R Z2778 u22 22) u38 38),Z3816⟩,⟨⟨Z768,Z7089,Z768,Z768⟩,(R Z2112 u97 97),(R u57 Z2952 57),(R Z5095 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5443 u22 22) u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z7382 u44 44) u108 108),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,Z2424,Z3302⟩,⟨⟨(R u72 Z380 72),(R (R Z6642 u44 44) u108 108),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1398 27),(R (R Z7827 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2621,Z3598⟩,⟨⟨(R Z644 u5 5),(R (R Z6925 u44 44) u108 108),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1831,Z2806,Z3868⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7155 u44 44) u108 108),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z2167 u108 108),(R u57 (R u27 Z3015 27) 57),(R Z5145 u32 32)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5736 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1158 24),(R (R Z7546 u44 44) u108 108),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2464,Z3353⟩,⟨⟨Z459,Z6765,Z459,Z459⟩,(R (R Z1495 u85 85) u94 94),Z2674,Z3668⟩,⟨⟨(R u30 Z681 30),(R (R Z7016 u44 44) u108 108),(R u30 Z681 30),(R u30 Z681 30)⟩,(R u101 Z1897 101),Z2853,(R Z4954 u22 22)⟩,⟨⟨Z914,Z7205,Z914,Z914⟩,(R u101 Z2310 101),(R u57 Z3110 57),Z5180⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6014,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7749 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2547,Z3415⟩,⟨⟨Z507,(R (R Z6841 u44 44) u108 108),Z507,Z507⟩,(R u91 Z1592 91),(R u37 Z2708 37),Z3754⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R Z7046 u44 44) u108 108),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u101 Z2000 101),(R u57 Z2929 57),Z5065⟩,⟨⟨(R u27 Z941 27),(R (R Z7272 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2351 u38 38),(R u30 Z3173 30),(R (R Z5264 u32 32) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5378 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1029,Z7356,Z1029,Z1029⟩,Z2401,Z3258⟩,⟨⟨Z290,Z6562,Z290,Z290⟩,⟨(R u91 Z1381 91),(R Z7808 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2584,Z3521⟩,⟨⟨Z605,Z6896,Z605,Z605⟩,(R Z1762 u97 97),Z2784,Z3823⟩,⟨⟨(R Z773 u80 80),Z7131,(R Z773 u80 80),(R Z773 u80 80)⟩,Z2135,(R u121 Z2975 121),(R Z5100 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5463 u22 22) u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,Z7389,Z1140,Z1140⟩,Z2432,Z3312⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z6665,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1423 91),(R (R Z7831 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u99 Z2630 99),Z3604⟩,⟨⟨Z665,(R (R Z6952 u44 44) u108 108),Z665,Z665⟩,(R u99 Z1847 99),(R Z2831 u56 56),Z4198⟩,⟨⟨(R u65 Z866 65),Z7160,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u99 Z2211 99),(R u121 (R u91 Z3041 91) 121),Z5151⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5749 u32 32) u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z7550 u44 44) u108 108),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3373⟩,⟨⟨Z484,Z6773,Z484,Z484⟩,(R u30 Z1510 30),Z2680,Z3691⟩,⟨⟨(R u30 (R u16 Z685 16) 30),(R (R Z7020 u44 44) u108 108),(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,(R (R u101 (R Z1904 u97 97) 101) u102 102),Z2857,(R (R Z4962 u22 22) u56 56)⟩,⟨⟨Z921,Z7212,Z921,Z921⟩,(R u101 Z2317 101),(R u121 Z3132 121),Z5190⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z6138 u104 104),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7753 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2558,Z3443⟩,⟨⟨Z511,(R (R (R Z6856 u44 44) u104 104) u108 108),Z511,Z511⟩,Z1603,(R u37 (R u21 Z2716 21) 37),Z3763⟩,⟨⟨Z724,Z7051,Z724,Z724⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),(R u121 Z2933 121),(R Z5077 u32 32)⟩,⟨⟨(R u91 Z971 91),(R (R Z7276 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2356,Z3195,(R (R Z5316 u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5353,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,Z7285,Z985,Z985⟩,Z2374,(R Z3207 u94 94)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z6262 u104 104),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1349,Z7765,Z1349,Z1349⟩,Z2570,Z3469⟩,⟨⟨(R u91 Z550 91),(R (R Z6866 u44 44) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u37 (R u1 Z1678 1) 37),(R u101 Z2738 101),Z3782⟩,⟨⟨(R u16 Z734 16),Z7062,(R u16 Z734 16),(R u16 Z734 16)⟩,(R u57 Z2074 57),(R u121 Z2940 121),(R Z5084 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5412 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1037 u88 88),(R Z7371 u104 104),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2407,Z3265⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z6618 u104 104),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),(R (R Z7820 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2589,Z3546⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6907,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u99 (R Z1812 u97 97) 99),Z2794,Z3837⟩,⟨⟨(R u16 Z784 16),(R Z7146 u104 104),(R u16 Z784 16),(R u16 Z784 16)⟩,Z2160,(R u121 Z2980 121),(R Z5123 u56 56)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5601 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z7524 u44 44) u108 108),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u16 Z2439 16),Z3320⟩,⟨⟨(R u1 Z424 1),Z6734,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1428 91),Z7836,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2649,Z3637⟩,⟨⟨Z671,Z6995,Z671,Z671⟩,(R u37 Z1878 37),Z2839,Z4905⟩,⟨⟨(R Z904 u22 22),Z7170,(R Z904 u22 22),(R Z904 u22 22)⟩,(R u37 Z2285 37),Z3096,Z5171⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5775 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z7560,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,(R u121 Z2519 121),Z3382⟩,⟨⟨Z495,Z6796,Z495,Z495⟩,(R u27 Z1564 27),Z2694,Z3739⟩,⟨⟨(R u30 Z690 30),Z7026,(R u30 Z690 30),(R u30 Z690 30)⟩,(R u37 Z1973 37),Z2896,(R Z5010 u32 32)⟩,⟨⟨Z929,Z7253,Z929,Z929⟩,Z2332,(R u121 Z3143 121),(R Z5210 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5366 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1002 24),(R (R Z7313 u44 44) u108 108),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R Z2380 u102 102),Z3234⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z6372 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1356 u94 94),(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2577,Z3489⟩,⟨⟨(R u91 Z558 91),Z6870,(R u91 Z558 91),(R u91 Z558 91)⟩,(R Z1734 u38 38),(R (R Z2774 u38 38) u56 56),Z3811⟩,⟨⟨Z764,Z7085,Z764,Z764⟩,(R u121 Z2102 121),(R u121 Z2945 121),(R (R Z5091 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5422 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1055 21),(R (R Z7379 u44 44) u108 108),(R u21 Z1055 21),(R u21 Z1055 21)⟩,Z2417,Z3291⟩,⟨⟨(R u72 Z335 72),(R (R Z6638 u44 44) u108 108),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1391 91),(R (R Z7824 u44 44) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2594,Z3551⟩,⟨⟨(R Z640 u5 5),Z6918,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u99 (R Z1817 u97 97) 99),(R Z2803 u102 102),Z3861⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u32 32),(R (R Z7152 u44 44) u108 108),(R (R u16 (R Z802 u8 8) 16) u32 32),(R (R u16 (R Z802 u8 8) 16) u32 32)⟩,(R Z2164 u108 108),(R u57 (R u27 Z3003 27) 57),(R Z5142 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5661 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z7540 u104 104),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,(R u16 Z2450 16),Z3341⟩,⟨⟨(R u65 Z443 65),Z6750,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1447,Z7844,Z1447,Z1447⟩,Z2662,Z3661⟩,⟨⟨(R u16 Z675 16),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u16 Z675 16),(R u16 Z675 16)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z2847,Z4945⟩,⟨⟨Z910,(R (R Z7181 u44 44) u108 108),Z910,Z910⟩,Z2299,(R Z3102 u108 108),Z5177⟩⟩,⟨⟨⟨Z141,(R Z5857 u56 56),Z141,Z141⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7744 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u121 Z2532 121),Z3390⟩,⟨⟨Z501,Z6801,Z501,Z501⟩,(R u91 Z1586 91),Z2700,Z3747⟩,⟨⟨Z706,Z7030,Z706,Z706⟩,(R u101 (R u99 Z1997 99) 101),(R (R Z2911 u88 88) u104 104),(R Z5052 u56 56)⟩,⟨⟨Z933,(R Z7267 u104 104),Z933,Z933⟩,Z2342,Z3155,(R Z5247 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5373,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1013,Z7319,Z1013,Z1013⟩,Z2389,Z3246⟩,⟨⟨(R u72 Z284 72),Z6554,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1378 91),(R Z7804 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2581,Z3508⟩,⟨⟨(R u16 Z576 16),Z6878,(R u16 Z576 16),(R u16 Z576 16)⟩,(R (R Z1759 u97 97) u102 102),(R (R (R Z2779 u22 22) u38 38) u56 56),Z3817⟩,⟨⟨Z770,Z7090,Z770,Z770⟩,Z2117,(R u57 Z2954 57),(R Z5096 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5457 u22 22) u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z7384,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,Z2427,Z3303⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z6645 u44 44) u108 108),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u27 Z1402 27),(R (R Z7828 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u99 Z2623 99),Z3599⟩,⟨⟨Z645,Z6926,Z645,Z645⟩,Z1834,(R Z2827 u56 56),Z3875⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z7156 u44 44) u108 108),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z2169 u108 108),(R u121 (R u91 Z3029 91) 121),(R Z5146 u32 32)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5737 u32 32),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1164 21),(R (R Z7547 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R (R Z2482 u104 104) u108 108),Z3355⟩,⟨⟨Z478,Z6769,Z478,Z478⟩,(R (R Z1498 u85 85) u94 94),Z2675,Z3670⟩,⟨⟨(R u16 Z682 16),(R (R Z7017 u44 44) u108 108),(R u16 Z682 16),(R u16 Z682 16)⟩,(R u101 Z1901 101),Z2854,(R (R Z4955 u22 22) u32 32)⟩,⟨⟨Z916,(R Z7207 u104 104),Z916,Z916⟩,(R u101 Z2311 101),(R u57 Z3111 57),Z5184⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z6070 u104 104),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7750 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2553,Z3417⟩,⟨⟨Z508,Z6842,Z508,Z508⟩,(R u91 Z1596 91),(R u37 (R u21 Z2710 21) 37),Z3755⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z7047,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,Z2016,(R u121 Z2930 121),Z5066⟩,⟨⟨(R u91 Z964 91),(R (R Z7273 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,(R Z2353 u38 38),(R u30 Z3174 30),Z5292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,Z7357,Z1030,Z1030⟩,Z2402,Z3260⟩,⟨⟨(R Z298 u102 102),(R (R (R Z6602 u44 44) u104 104) u108 108),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1382 91),(R Z7811 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2585,Z3522⟩,⟨⟨(R Z612 u80 80),Z6897,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1763 u97 97) u102 102),Z2786,Z3824⟩,⟨⟨(R Z774 u80 80),Z7132,(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z2140 u44 44),(R u121 Z2976 121),Z5102⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5490 u22 22) u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),Z7390,(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,Z2434,Z3313⟩,⟨⟨Z406,Z6717,Z406,Z406⟩,⟨(R u91 Z1424 91),(R (R Z7832 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u99 Z2632 99),Z3613⟩,⟨⟨Z666,Z6954,Z666,Z666⟩,(R u99 Z1848 99),Z2833,(R Z4299 u56 56)⟩,⟨⟨(R u65 Z872 65),Z7161,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u99 Z2214 99),Z3074,(R Z5153 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5754,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z7551 u44 44) u108 108),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3375⟩,⟨⟨Z488,Z6774,Z488,Z488⟩,(R u30 Z1519 30),Z2686,Z3692⟩,⟨⟨(R u16 Z686 16),(R (R Z7021 u44 44) u108 108),(R u16 Z686 16),(R u16 Z686 16)⟩,(R u37 Z1960 37),Z2858,(R Z4987 u56 56)⟩,⟨⟨Z922,Z7213,Z922,Z922⟩,(R u101 Z2320 101),(R u121 Z3136 121),Z5191⟩⟩,⟨⟨⟨(R u72 Z184 72),Z6146,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1307,Z7754,Z1307,Z1307⟩,Z2560,Z3445⟩,⟨⟨(R u91 Z541 91),(R Z6859 u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R (R Z1653 u80 80) u88 88) u94 94),(R u37 (R u21 Z2719 21) 37),Z3773⟩,⟨⟨(R u16 Z726 16),Z7054,(R u16 Z726 16),(R u16 Z726 16)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u121 Z2934 121),Z5078⟩,⟨⟨(R u91 Z973 91),(R (R Z7277 u44 44) u108 108),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2361,Z3196,(R (R Z5323 u22 22) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23525 ok23525)
