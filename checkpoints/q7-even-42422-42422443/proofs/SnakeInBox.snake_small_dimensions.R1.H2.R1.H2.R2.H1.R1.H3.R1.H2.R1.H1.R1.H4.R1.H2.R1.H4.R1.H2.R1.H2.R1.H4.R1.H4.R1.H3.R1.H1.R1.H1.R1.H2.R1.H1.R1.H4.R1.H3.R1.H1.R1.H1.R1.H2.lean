import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s34185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 8707863092075386617892) (lf 57349)) (node (lf 11745435815) (lf 107215269396544) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 136355548954720) (lf 14027399365) (lf 14027399365)) (node (lf 69826438291503) (lf 8191291192222633558024) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1122313) (lf 3285391) (lf 8191291226307494019142) (lf 1122313)) (node (lf 1466531) (lf 131956831969382) (lf 1466531) (lf 1466531)) (node (lf 14027448521) (lf 1071955127001006092) (lf 14027448521) (lf 14027448521)) (node (lf 16980549861) (lf 8707745985290935238668) (lf 16980549861) (lf 16980549861))) (node (node (lf 83417800140907063963435012) (lf 109964249595932) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711688377) (lf 138546787385372) (lf 16711688377) (lf 16711688377)) (node (lf 1827035) (lf 1112497972765573188) (lf 1827035) (lf 1827035)) (node (lf 2089087) (lf 107761669537806) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 126456924831846) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 105564659777600) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079461) (lf 7231763262812585050120) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326217) (lf 130851816718356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138823) (lf 3293509) (lf 1153029265336860714) (lf 1138823)) (node (lf 101166412513444) (lf 109964249792584) (lf 101166412513444) (lf 101166412513444)) (node (lf 1695939) (lf 738665109102297096) (lf 1695939) (lf 1695939)) (node (lf 8855513644349823500462) (lf 6051171644292049518604) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 221195) (lf 3539321) (lf 8781650092559614853200) (lf 221195)) (node (lf 134702859460757) (lf 1144050657881211000) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1112503467102568468) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 129751768203276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2080563219) (lf 86870747512862) (lf 2080563219) (lf 2080563219)) (node (lf 9224227824150620029082) (lf 1144008873956327454) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913170636) (lf 13289021510) (lf 16913170636) (lf 16913170636)) (node (lf 9445881521099734106302) (lf 8707863079980758712334) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966841503) (lf 900827139535339566) (lf 14966841503) (lf 14966841503)) (node (lf 12953559225) (lf 136355549380728) (lf 12953559225) (lf 12953559225)) (node (lf 127008828350631) (lf 81372987424776) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375385) (lf 8707745992987516633114) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 15972810794) (lf 1409392645)) (node (lf 129754989961356) (lf 1135023663659057236) (lf 129754989961356) (lf 129754989961356)) (node (lf 1941709) (lf 9127223304) (lf 1941709) (lf 1941709)) (node (lf 1007715) (lf 8781316788803793485836) (lf 1007715) (lf 1007715))) (node (node (lf 9961593105864873598986) (lf 783709907374686232) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93696104730989123072213014) (lf 86867861291036) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 12013748250) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 693632410759413774) (lf 16980598971) (lf 16980598971))) (node (node (lf 1261038683667202056) (lf 864783496760524840) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 11658900734477227950108) (lf 1080962877890134056) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1144036915530088654) (lf 1071971067906097203) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 14167680482238152835136) (lf 8191093040436098662420) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 1351717) (lf 954870335466537012) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 1080969475765305396) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726115) (lf 7674584199774221926408) (lf 15906726115) (lf 15906726115)) (node (lf 3359011) (lf 129752707727386) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1006706695) (lf 3391845) (lf 108864805060676) (lf 1006706695)) (node (lf 130853629116558) (lf 16107266144) (lf 130853629116558) (lf 130853629116558)) (node (lf 16040730831) (lf 135799081615372) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 9445471633052583362572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 131954482806808) (lf 1812127763) (lf 1812127763)) (node (lf 4362543157) (lf 864786790262095900) (lf 4362543157) (lf 4362543157)) (node (lf 16711868569) (lf 2023466) (lf 16711868569) (lf 16711868569)) (node (lf 17249050875) (lf 8781388847497343172622) (lf 17249050875) (lf 17249050875))) (node (node (lf 85231410240267290920763402) (lf 1116999921246863400) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1135011022429913260) (lf 1080989266169593896) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15772459235) (lf 5460866824533992112136) (lf 15772459235) (lf 15772459235)) (node (lf 3162371) (lf 8707745989688981749780) (lf 3162371) (lf 3162371))) (node (node (lf 125906229502117) (lf 900822189384204346) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 1116998268757999680) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639725) (lf 7305757404690416893960) (lf 139104127639725) (lf 139104127639725)) (node (lf 3326251) (lf 8191237164420267802660) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 90119) (lf 3277117) (lf 140748495257636) (lf 90119)) (node (lf 15503515783) (lf 1035935129564659776) (lf 15503515783) (lf 15503515783)) (node (lf 936859236700815496) (lf 1144050653250650208) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503584176538181550126) (lf 9445669789237164769288) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9740205143286557491204) (lf 3359091) (lf 9445669823322025230406) (lf 9740205143286557491204)) (node (lf 31339638464533) (lf 1135033563021803622) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823360118984) (lf 891811142040076302) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16443547829) (lf 8191246158425383026700) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 16107724828) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 139654083887132) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 999906877402497092) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634747966) (lf 7674737325460087685134) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52228882915343) (lf 136350985707640) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 1144019870012129344) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820260004) (lf 78074452492296) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260685) (lf 7674584209669826576410) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3227975) (lf 1062958370958917674) (lf 1204363)) (node (lf 10994520702000933650442) (lf 1117002668079775816) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1794243) (lf 882780298319126536) (lf 1794243) (lf 1794243)) (node (lf 141303419363565) (lf 7674485122781442850828) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269899) (lf 3391869) (lf 8781713142954398154832) (lf 1269899)) (node (lf 9002857885867424759956) (lf 6198817661073102192664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916693) (lf 16577101844) (lf 14295916693) (lf 14295916693)) (node (lf 16712114361) (lf 6051198666989325418510) (lf 16712114361) (lf 16712114361))) (node (node (lf 14429642899) (lf 131954482855966) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 783720904437121064) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 1153057307581481030) (lf 53332690001951) (lf 53332690001951)) (node (lf 2105473) (lf 140747018862606) (lf 2105473) (lf 2105473))) (node (node (lf 1581215) (lf 107214061436974) (lf 1581215) (lf 1581215)) (node (lf 1153027620231151800) (lf 1144050656337707128) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108012517094375590) (lf 693629112224530440) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3522841) (lf 8191246166121964421146) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 107764756545596) (lf 4630683653)) (node (lf 4228243499) (lf 117660831187030) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 1062924286098300936) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 7674539165976971395084) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574514024582) (lf 837753102903230488) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515671) (lf 837761893560287260) (lf 1515671) (lf 1515671)) (node (lf 14967038163) (lf 891811143516471332) (lf 14967038163) (lf 14967038163)) (node (lf 16846250171) (lf 7674539167076483022862) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253527) (lf 954855489308098600) (lf 1253527) (lf 1253527)) (node (lf 139101174472891) (lf 864783493874843688) (lf 139101174472891) (lf 139101174472891)) (node (lf 1144036915261587614) (lf 1153057308252569680) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 141304358969585) (lf 882786895388819476) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10773348927599102173218) (lf 1026919680415924276) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412670172896167502018) (lf 1080989266974900276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 8781388844198808289288) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 882795691481841700) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3408231) (lf 8191291225207982391364) (lf 4764852231)) (node (lf 4362461225) (lf 138547794247776) (lf 4362461225) (lf 4362461225)) (node (lf 13893165199) (lf 891789700019830796) (lf 13893165199) (lf 13893165199)) (node (lf 8121131093) (lf 999876089398771724) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161191059) (lf 1143997877564981272) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 98962489376796) (lf 4362543145) (lf 4362543145)) (node (lf 16711753881) (lf 140746078707754) (lf 16711753881) (lf 16711753881)) (node (lf 16980598973) (lf 936826793187688462) (lf 16980598973) (lf 16980598973))) (node (node (lf 85232590957989897410068490) (lf 1144021519011135528) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592303) (lf 837765199745728558) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 6936606350433440595976) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8191246162823429537812) (lf 3293443) (lf 3293443))) (node (node (lf 8412490009117514285188) (lf 1035930178205564986) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 1135039060378615872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091565) (lf 7674728314962298044424) (lf 139104396091565) (lf 139104396091565)) (node (lf 3326257) (lf 9445615761434799013924) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 12616957994) (lf 286739)) (node (lf 2751782921) (lf 1116999922857476160) (lf 2751782921) (lf 2751782921)) (node (lf 647179) (lf 1144050660901109880) (lf 647179) (lf 647179)) (node (lf 132507192058031) (lf 129751499767816) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11342520455) (lf 3539315) (lf 129755660517446) (lf 11342520455)) (node (lf 93091568025198314593337380) (lf 136355549569144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 16577052686) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 9445624755439914237964) (lf 974951) (lf 974951))) (node (node (lf 7822230218758660702340) (lf 756691608145297438) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 67624193450027) (lf 6862945487022662680606) (lf 67624193450027) (lf 67624193450027)) (node (lf 16846119067) (lf 16577495108) (lf 16846119067) (lf 16846119067)) (node (lf 141304358985951) (lf 8781541969884674048014) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10671579287) (lf 139649520590974) (lf 10671579287) (lf 10671579287)) (node (lf 8657575999) (lf 131955623821396) (lf 8657575999) (lf 8657575999)) (node (lf 1099008066820014244) (lf 5682263782215928414216) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211535) (lf 10335109146) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3195211) (lf 13959299114) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1144024265844047944) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925259) (lf 891787500996575240) (lf 1925259) (lf 1925259)) (node (lf 140753663541484) (lf 6051198665889813790732) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 147336437276682) (lf 3383707) (lf 130856782774366) (lf 147336437276682)) (node (lf 516153) (lf 131952939302936) (lf 516153) (lf 516153)) (node (lf 2007253) (lf 1153057304226037780) (lf 2007253) (lf 2007253)) (node (lf 8523849851) (lf 7305577264003856629774) (lf 8523849851) (lf 8523849851))) (node (node (lf 7895918115861830975622) (lf 107213927809064) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 900814494748966952) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451359) (lf 1112511167710609488) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023808609) (lf 7305604288900155785236) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 2617548835) (lf 1116988374428614702) (lf 2617548835) (lf 2617548835)) (node (lf 680003) (lf 864786792409727022) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 7674539163777948139528) (lf 8255283307) (lf 8255283307)) (node (lf 3277083) (lf 8191291202118238208026) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221568645) (lf 3162463) (lf 8707755018878469062716) (lf 13221568645)) (node (lf 7449468967) (lf 1117010364661170262) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 1112519958971924488) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 9445426597056309575692) (lf 2007219) (lf 2007219))) (node (node (lf 1171593) (lf 954870333587488792) (lf 1171593) (lf 1171593)) (node (lf 1466519) (lf 98967589650460) (lf 1466519) (lf 1466519)) (node (lf 14430036119) (lf 11006828580) (lf 14430036119) (lf 14430036119)) (node (lf 70926889607277) (lf 9445426598155821203470) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10268876937) (lf 107213658783784) (lf 10268876937) (lf 10268876937)) (node (lf 106115557138605) (lf 9150485872852442087464) (lf 106115557138605) (lf 106115557138605)) (node (lf 193522637217886) (lf 1071978769118249054) (lf 193522637217886) (lf 193522637217886)) (node (lf 141304224751809) (lf 1062930883167993876) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 95119098552483) (lf 131954483036212) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412670172895966150788) (lf 1080969476167958586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 200119438647402) (lf 891787497708011528) (lf 200119438647402) (lf 200119438647402)) (node (lf 3375401) (lf 11006197796) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 9445669822222513602628) (lf 11208302727)) (node (lf 167130062766120) (lf 1035953271707844708) (lf 167130062766120) (lf 167130062766120)) (node (lf 8781650092566125265038) (lf 936825696293617676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566517) (lf 7231970430594467725324) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 95666840125468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 105559559241756) (lf 8120639529) (lf 8120639529)) (node (lf 136353804779672) (lf 891816085010481203) (lf 136353804779672) (lf 136353804779672)) (node (lf 17249050861) (lf 1152999578522697742) (lf 17249050861) (lf 17249050861))) (node (node (lf 981886983751221386) (lf 102266125246522) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228341791) (lf 837768498280611892) (lf 4228341791) (lf 4228341791)) (node (lf 64328208785445) (lf 8190984947447971807240) (lf 64328208785445) (lf 64328208785445)) (node (lf 3514795) (lf 8191291198819703324692) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1116999922454822970) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1144024264971386952) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497500845) (lf 8781532959386884407304) (lf 130307497500845) (lf 130307497500845)) (node (lf 3506485) (lf 8781541981979301953572) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 999906875724562474) (lf 1138821)) (node (lf 10920724715757726105608) (lf 1144021520621748288) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679555) (lf 1112467182413004808) (lf 1679555) (lf 1679555)) (node (lf 140203773452463) (lf 9445795890026731372552) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13490266249) (lf 3424633) (lf 9445795924111591833670) (lf 13490266249)) (node (lf 103916265447573) (lf 139654084452478) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 81367283351572) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 8781587004781436207116) (lf 2023655) (lf 2023655))) (node (node (lf 1677910035) (lf 900806796221415454) (lf 1677910035) (lf 1677910035)) (node (lf 105016045559963) (lf 9150341752166807830558) (lf 105016045559963) (lf 105016045559963)) (node (lf 14631469260) (lf 1153057307447263300) (lf 14631469260) (lf 14631469260)) (node (lf 141304358756543) (lf 8707800029585975410702) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10671546511) (lf 878304193596047406) (lf 10671546511) (lf 10671546511)) (node (lf 11806492703664705601592) (lf 16107536480) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13208400238163494748198) (lf 7231790284410349322248) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490067) (lf 7305793443383040573466) (lf 3490067) (lf 3490067)))) (node (node (node (lf 872488965) (lf 3178833) (lf 14898937898) (lf 872488965)) (node (lf 130304812884109) (lf 1026937276360065108) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906513101) (lf 1112503466297262088) (lf 15906513101) (lf 15906513101)) (node (lf 140753663525072) (lf 7305577262904345001996) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 918828891447050372) (lf 3539327) (lf 140753461313646) (lf 918828891447050372)) (node (lf 417815) (lf 1080989265095852056) (lf 417815) (lf 417815)) (node (lf 16443416725) (lf 936833390257528858) (lf 16443416725) (lf 16443416725)) (node (lf 8523833403) (lf 8707529813608332689422) (lf 8523833403) (lf 8523833403))) (node (node (lf 10330428896601853558792) (lf 810740296400142376) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311901) (lf 6641611585233067819048) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664121374) (lf 16577593424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590849) (lf 738671705568083988) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6644129827) (lf 864790093830291508) (lf 6644129827) (lf 6644129827)) (node (lf 1859779) (lf 1135039059170656302) (lf 1859779) (lf 1859779)) (node (lf 7449960491) (lf 738665108498317320) (lf 7449960491) (lf 7449960491)) (node (lf 3440925) (lf 9445669799132769419290) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 129754989428796) (lf 11074183301)) (node (lf 131403384938639) (lf 1144031966183538774) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 806225706555179020) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 7674584201973245181964) (lf 2056419) (lf 2056419))) (node (node (lf 1712265) (lf 1026904287253135384) (lf 1712265) (lf 1712265)) (node (lf 1368215) (lf 16107536412) (lf 1368215) (lf 1368215)) (node (lf 14430150857) (lf 114354578415658) (lf 14430150857) (lf 14430150857)) (node (lf 14020102025499227619388) (lf 7674584203072756809742) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1269787) (lf 1035935127954047016) (lf 1269787) (lf 1269787)) (node (lf 864795044787683500) (lf 131952670408744) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6778806307) (lf 15973376110) (lf 6778806307) (lf 6778806307)) (node (lf 1157564759124410560) (lf 103364025614356) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 99517413531813) (lf 1135014320561684532) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 1080973874617188416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091627) (lf 1062924286098227208) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162411) (lf 7231970443788607258660) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 129755526299716) (lf 13355835527)) (node (lf 417827) (lf 1117018065000661092) (lf 417827) (lf 417827)) (node (lf 1513262256791076936) (lf 9395658764) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980582645) (lf 7305793435686459179020) (lf 16980582645) (lf 16980582645))) (node (node (lf 29139004497941) (lf 107214866432028) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 117654187327516) (lf 12416622745) (lf 12416622745)) (node (lf 8255168603) (lf 12617932860) (lf 8255168603) (lf 8255168603)) (node (lf 139104664527037) (lf 8781496933888400261134) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537051025421) (lf 116561320181844) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575611) (lf 864793394579767354) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681093) (lf 5682236760618164142088) (lf 130307497681093) (lf 130307497681093)) (node (lf 3424519) (lf 9445669795834234535956) (lf 3424519) (lf 3424519))) (node (node (lf 3154436131) (lf 954868683447631936) (lf 3154436131) (lf 3154436131)) (node (lf 13490512069) (lf 131955757416534) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368015970476) (lf 108860778528776) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3424567) (lf 8707800041680603316260) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 8781650068370359042084) (lf 155653)) (node (lf 15503532199) (lf 1026926277485690944) (lf 15503532199) (lf 15503532199)) (node (lf 114912455598217) (lf 138554572243040) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584176538450182222) (lf 114358336749576) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 40133852209159) (lf 3309935) (lf 114362497499206) (lf 40133852209159)) (node (lf 1466515) (lf 1117019160754192486) (lf 1466515) (lf 1466515)) (node (lf 16174948559) (lf 1153057303689166860) (lf 16174948559) (lf 16174948559)) (node (lf 16980549845) (lf 8781532961585907662860) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980732527781374738436) (lf 13087014940) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416524441) (lf 139646433230876) (lf 12416524441) (lf 12416524441)) (node (lf 1794259) (lf 936856486645727300) (lf 1794259) (lf 1794259)) (node (lf 70927023824991) (lf 8707745986390446866446) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 17044242358287) (lf 16107536523) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 131954281644096) (lf 12819325087) (lf 12819325087)) (node (lf 130307497435301) (lf 7305550239107557474312) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178765) (lf 140747421515796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3342661) (lf 936857579513495594) (lf 1204359)) (node (lf 92919873962120) (lf 1035937874786959432) (lf 92919873962120) (lf 92919873962120)) (node (lf 1794255) (lf 74770213584904) (lf 1794255) (lf 1794255)) (node (lf 9372026984762365821102) (lf 639588115719241740) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 352267) (lf 3187075) (lf 129756331606096) (lf 352267)) (node (lf 134702322458773) (lf 1144052853146370172) (lf 134702322458773) (lf 134702322458773)) (node (lf 1531287650685304852) (lf 9932529684) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1693419988264583224) (lf 130851279847436) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 5838725143) (lf 107212987695134) (lf 5838725143) (lf 5838725143)) (node (lf 1126003273486450842) (lf 1080959578684112926) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 13288529990) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 8781650056275731136526) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122608365592719) (lf 954858787842981934) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197728441) (lf 138554572636284) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407143297191) (lf 8707529810309797806088) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408153) (lf 8781532969282489057306) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3342675) (lf 17180917802) (lf 2483134469)) (node (lf 1062952877763625100) (lf 1135023667417153620) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679501) (lf 12013600776) (lf 1679501) (lf 1679501)) (node (lf 1007699) (lf 693631311247785996) (lf 1007699) (lf 1007699))) (node (node (lf 81605370723245044522893318) (lf 878297595049787416) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515699) (lf 131951998779420) (lf 1515699) (lf 1515699)) (node (lf 52232641470535) (lf 16577151002) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114816747) (lf 6936669404126758780942) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893333) (lf 878307491728326696) (lf 10268893333) (lf 10268893333)) (node (lf 11658900736126696718364) (lf 7379535391378320605224) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1004422578034032798) (lf 1071971072536854608) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 141304359002361) (lf 90169885884436) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 55528088969251) (lf 963869285632622644) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953940559313576148996) (lf 9371846808334429126708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 8191093033839028895752) (lf 16846266603) (lf 16846266603)) (node (lf 3457315) (lf 130852219371546) (lf 3457315) (lf 3457315)))) (node (node (node (lf 4764803079) (lf 3457381) (lf 8707755023276515573828) (lf 4764803079)) (node (lf 130854635823246) (lf 16107724896) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027448463) (lf 1112496869495832588) (lf 14027448463) (lf 14027448463)) (node (lf 2007157) (lf 882782497342308364) (lf 2007157) (lf 2007157))) (node (node (lf 82814444134824463330082835) (lf 1116976279800709144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825639465) (lf 95663954444316) (lf 3825639465) (lf 3825639465)) (node (lf 16711852233) (lf 135805524607018) (lf 16711852233) (lf 16711852233)) (node (lf 141304224768189) (lf 846754799298101262) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 85232590831888008332066826) (lf 1134999474403246120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1135012671898681516) (lf 1144046258022760488) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15772475619) (lf 5682227753418909384712) (lf 15772475619) (lf 15772475619)) (node (lf 3195139) (lf 8781532965983954173972) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436549) (lf 900827140340645946) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023109831) (lf 1135012667535917120) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091621) (lf 103363220307976) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178801) (lf 107763145932836) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155655) (lf 3309885) (lf 9445795905419894161444) (lf 155655)) (node (lf 8486285992611741450374) (lf 131954281373760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647235) (lf 1144052852273938528) (lf 647235) (lf 647235)) (node (lf 140203907735787) (lf 122054918258696) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9740205152082650513412) (lf 3391859) (lf 122059079008326) (lf 9740205152082650513412)) (node (lf 33538661720085) (lf 1144040758518464614) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 936847138313863182) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 108861046964236) (lf 16443416757) (lf 16443416757))) (node (node (lf 810731505810817156) (lf 136348770959388) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638710399003) (lf 1135043453861691420) (lf 34638710399003) (lf 34638710399003)) (node (lf 16846151899) (lf 13153894451) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634616894) (lf 8191246159524894654478) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882882575) (lf 136352529481848) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325151) (lf 109962706288712) (lf 17114325151) (lf 17114325151)) (node (lf 1062975421309026468) (lf 8707502788712033533960) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293453) (lf 90170288537626) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1071965570347876394) (lf 1335435)) (node (lf 10994736874783047434250) (lf 1117002671837872200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1925315) (lf 882780301741817864) (lf 1925315) (lf 1925315)) (node (lf 132507192107217) (lf 78074720927756) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1155085) (lf 3416479) (lf 9445795929609149972560) (lf 1155085)) (node (lf 9002839869819446395028) (lf 7379454317788934766616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916741) (lf 1071938082557026324) (lf 14295916741) (lf 14295916741)) (node (lf 17249018041) (lf 666610812995141646) (lf 17249018041) (lf 17249018041))) (node (node (lf 10671546503) (lf 1116979578335592478) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026781) (lf 810742502201393192) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701855) (lf 999913472794427443) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841401) (lf 9445804900524521013262) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1581209) (lf 1035923581135798318) (lf 1581209) (lf 1581209)) (node (lf 1597507) (lf 1144052855360962684) (lf 1597507) (lf 1597507)) (node (lf 1108016365720617126) (lf 6936669400828223897608) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162395) (lf 108861986488346) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 8781532987974186729532) (lf 4630814725)) (node (lf 3154468879) (lf 1035945571368353878) (lf 3154468879) (lf 3154468879)) (node (lf 6376005711) (lf 1062924286836965384) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 8191048000041778364428) (lf 2056437) (lf 2056437))) (node (node (lf 9597722761) (lf 864774700667502616) (lf 9597722761) (lf 9597722761)) (node (lf 2023609) (lf 900812289282998300) (lf 2023609) (lf 2023609)) (node (lf 14430134471) (lf 936847139790258212) (lf 14430134471) (lf 14430134471)) (node (lf 16846119099) (lf 84671925010446) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268876937) (lf 954870334661230632) (lf 10268876937) (lf 10268876937)) (node (lf 103916399665325) (lf 9298023796645367906344) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371950412022486253726) (lf 14899634270) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358969537) (lf 936830091722571796) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10773348921001831055364) (lf 1026927929504596020) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7822338331541218279556) (lf 1135039059573309492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792478821) (lf 9445471630853560107016) (lf 68726792478821) (lf 68726792478821)) (node (lf 3227941) (lf 891802890870800420) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79187223900077411688054791) (lf 3457383) (lf 114362363281476) (lf 79187223900077411688054791)) (node (lf 167130062766120) (lf 138551552344160) (lf 167130062766120) (lf 167130062766120)) (node (lf 16040845519) (lf 1112497969007476748) (lf 16040845519) (lf 16040845519)) (node (lf 8121131061) (lf 9395585036) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 107213658325020) (lf 10403111059) (lf 10403111059)) (node (lf 4362543129) (lf 131953475354652) (lf 4362543129) (lf 4362543129)) (node (lf 136353804878024) (lf 140754065293354) (lf 136353804878024) (lf 136353804878024)) (node (lf 141304224719085) (lf 999877188910399502) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 837756402512576650) (lf 107214062059566) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592287) (lf 95669055127598) (lf 4362592287) (lf 4362592287)) (node (lf 59930162520133) (lf 7231754255613330292744) (lf 59930162520133) (lf 59930162520133)) (node (lf 3318163) (lf 108861583835156) (lf 3318163) (lf 3318163))) (node (node (lf 8412526037914533249156) (lf 131953878720570) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 1144046259633373248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057627309) (lf 8191237149027105013768) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375413) (lf 7674737337554715590692) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3506497) (lf 1071960072789655594) (lf 548899)) (node (lf 3825541157) (lf 1135012668542779456) (lf 3825541157) (lf 3825541157)) (node (lf 876635) (lf 1144052859924365436) (lf 876635) (lf 876635)) (node (lf 140203907735759) (lf 130851011411976) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 110512261111943) (lf 3252619) (lf 130855172161606) (lf 110512261111943)) (node (lf 93091568025198314593337364) (lf 138554572365948) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698586323) (lf 1112518859862933518) (lf 14698586323) (lf 14698586323)) (node (lf 974935) (lf 8191291194421656813580) (lf 974935) (lf 974935))) (node (node (lf 954862087049461892) (lf 783713205909569566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 67623924883483) (lf 7084306415907579953182) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980336853) (lf 1062957276212330564) (lf 16980336853) (lf 16980336853)) (node (lf 141304358985919) (lf 9445624756539425865742) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10671579279) (lf 139651064365182) (lf 10671579279) (lf 10671579279)) (node (lf 4362575929) (lf 117659287683158) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 6051198663690790535176) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 1071941381091835930) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3260747) (lf 1062963868517138474) (lf 1597603)) (node (lf 103915460010125) (lf 1144024269602144328) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478226382986) (lf 936823494652878856) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507124990160) (lf 666609713483513868) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1206980094170578948) (lf 3408255) (lf 140752387571806) (lf 1206980094170578948)) (node (lf 466967) (lf 1080959578281459736) (lf 466967) (lf 466967)) (node (lf 1745045) (lf 84665818234906) (lf 1745045) (lf 1745045)) (node (lf 8389615707) (lf 7674512145478718750734) (lf 8389615707) (lf 8389615707))) (node (node (lf 1253401) (lf 783718703467708456) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 954857690277511208) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232641437727) (lf 13959299123) (lf 52232641437727) (lf 52232641437727)) (node (lf 70927023808577) (lf 7674539170375017906196) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2885984291) (lf 1135014320159031342) (lf 2885984291) (lf 2885984291)) (node (lf 1614019) (lf 1080969475362652206) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 8191047997842755108872) (lf 7315742763) (lf 7315742763)) (node (lf 3293467) (lf 114359544709146) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 8781541995173441486908) (lf 10000375941)) (node (lf 4228243471) (lf 1135024763170685014) (lf 4228243471) (lf 4228243471)) (node (lf 7449731143) (lf 1153019920025387016) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 6936714439023520940044) (lf 2056439) (lf 2056439))) (node (node (lf 1712271) (lf 963853892469833752) (lf 1712271) (lf 1712271)) (node (lf 1564839) (lf 102266124582940) (lf 1564839) (lf 1564839)) (node (lf 122609976631495) (lf 16577232932) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732019261) (lf 738668407033200654) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12416393353) (lf 1026913083346157608) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472885) (lf 9371846801737359360040) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585337444088922192) (lf 15839158380) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224686273) (lf 1071938082556952596) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 99517145063587) (lf 1116991672963498036) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 9371846811632964010042) (lf 1630279) (lf 1630279)) (node (lf 1639378441399517284) (lf 936823494652805128) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3457321) (lf 1062939679261016100) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 122058944790596) (lf 13355786375)) (node (lf 20401618984) (lf 131956697292900) (lf 20401618984) (lf 20401618984)) (node (lf 1712209) (lf 1112503466565697548) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 7305757406889440149516) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 98965375057948) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 131954280759324) (lf 8120639513) (lf 8120639513)) (node (lf 136353670561944) (lf 891816092325429308) (lf 136353670561944) (lf 136353670561944)) (node (lf 141304224653501) (lf 7231970431693979353102) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8043618172539877081226) (lf 107214867365946) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341883) (lf 864790096044884020) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418382426180) (lf 76974940848136) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3547567) (lf 114359142055956) (lf 3547567) (lf 3547567))) (node (node (lf 2751782947) (lf 1144016569262653498) (lf 2751782947) (lf 2751782947)) (node (lf 40136939708425) (lf 1080989268317077576) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167116) (lf 9445615746041636225032) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522869) (lf 9445624768634053771300) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 13153894442) (lf 1204357)) (node (lf 92919941079177) (lf 954873085252239432) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794253) (lf 806225706286743560) (lf 1794253) (lf 1794253)) (node (lf 140203773255855) (lf 9445804897225986129928) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7379454317793297612932) (lf 3449251) (lf 9445804931310846591046) (lf 7379454317793297612932)) (node (lf 101716973625493) (lf 1135043454868357240) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 98416223141908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 9445669791436188024844) (lf 2023639) (lf 2023639))) (node (node (lf 2080579607) (lf 900827138461597726) (lf 2080579607) (lf 2080579607)) (node (lf 138001528627387) (lf 963864888861179934) (lf 138001528627387) (lf 138001528627387)) (node (lf 16913219796) (lf 936857586157355078) (lf 16913219796) (lf 16913219796)) (node (lf 140204578824415) (lf 8781587005880947834894) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14966579351) (lf 864786795295408174) (lf 14966579351) (lf 14966579351)) (node (lf 12953575613) (lf 138550008840288) (lf 12953575613) (lf 12953575613)) (node (lf 13208400242012120989734) (lf 7305577260705321746440) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195157) (lf 7674728324857902694426) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 1062971565098647594) (lf 1409359877)) (node (lf 103365704188044) (lf 131955623551060) (lf 103365704188044) (lf 103365704188044)) (node (lf 1679557) (lf 999873890375589896) (lf 1679557) (lf 1679557)) (node (lf 1007733) (lf 7674512144379207122956) (lf 1007733) (lf 1007733))) (node (node (lf 1171471) (lf 3309953) (lf 1171471) (lf 1171471)) (node (lf 516135) (lf 1135039057694261272) (lf 516135) (lf 516135)) (node (lf 16443416773) (lf 936847139119169562) (lf 16443416773) (lf 16443416773)) (node (lf 17114833147) (lf 8781316789903305113614) (lf 17114833147) (lf 17114833147))) (node (node (lf 1261021641035644936) (lf 878300894658461736) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723570810909) (lf 6862972514117985091624) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424395685918) (lf 1062963868517138483) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889394241) (lf 6936714443421567451156) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 87650737709102135901454371) (lf 878307492533633076) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1613893) (lf 1144046258425413678) (lf 1613893) (lf 1613893)) (node (lf 7181459499) (lf 6936714436824497684488) (lf 7181459499) (lf 7181459499)) (node (lf 3490077) (lf 122056126218266) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 140750105870396) (lf 13221666949)) (node (lf 131404458745999) (lf 125357412614240) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 806229005090111500) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 8191093036038052151308) (lf 2056403) (lf 2056403))) (node (node (lf 114358739894408) (lf 1026927927625547800) (lf 114358739894408) (lf 114358739894408)) (node (lf 2023591) (lf 136350985551900) (lf 2023591) (lf 2023591)) (node (lf 16711868629) (lf 114361222430762) (lf 16711868629) (lf 16711868629)) (node (lf 14020102025499227553852) (lf 8191093037137563779086) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 32437673631771) (lf 131952670761000) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298023808194401697964) (lf 1116985074618466344) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7181492323) (lf 16577839214) (lf 7181492323) (lf 7181492323)) (node (lf 1157564759124345024) (lf 7305793440084505690132) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 95119098552453) (lf 1144013270727770164) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 9150485886046581620800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057873069) (lf 1071931485487185928) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195179) (lf 103365099356196) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 130855037943876) (lf 13355901063)) (node (lf 417811) (lf 1135032463510175844) (lf 417811) (lf 417811)) (node (lf 184723389923400) (lf 12013633548) (lf 184723389923400) (lf 184723389923400)) (node (lf 16712114405) (lf 7674728317161321299980) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190542357) (lf 105562444922908) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 1144031961552699420) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 1071960072789655603) (lf 6376087579) (lf 6376087579)) (node (lf 16980549821) (lf 7305793436785970806798) (lf 16980549821) (lf 16980549821))) (node (node (lf 33537050976269) (lf 11543863392) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575599) (lf 131953878990906) (lf 12953575599) (lf 12953575599)) (node (lf 130307497681061) (lf 6051171642093026263048) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178761) (lf 122055723565076) (lf 3178761) (lf 3178761))) (node (node (lf 6912532515) (lf 954870336271843392) (lf 6912532515) (lf 6912532515)) (node (lf 14027399367) (lf 1080989269256601686) (lf 14027399367) (lf 14027399367)) (node (lf 9298226494919463764140) (lf 8707754990291166740488) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3473719) (lf 8781587017975575740452) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 129753378816036) (lf 286725)) (node (lf 15503515811) (lf 1026927930309902400) (lf 15503515811) (lf 15503515811)) (node (lf 13490495625) (lf 139654083887200) (lf 13490495625) (lf 13490495625)) (node (lf 13503516619794991923246) (lf 8707800026287440527368) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 40134926082057) (lf 3342703) (lf 8707800060372300988486) (lf 40134926082057)) (node (lf 1482805) (lf 1117019164512288870) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 693632411363393550) (lf 16174948557) (lf 16174948557)) (node (lf 16980549813) (lf 9445615748240659480588) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840614172431630340) (lf 125357412614172) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622825) (lf 131956696973340) (lf 16711622825) (lf 16711622825)) (node (lf 2056411) (lf 1112503470323793988) (lf 2056411) (lf 2056411)) (node (lf 70927023726687) (lf 8781532962685419290638) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52228882915351) (lf 16107536451) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325179) (lf 1116998272247857216) (lf 17114325179) (lf 17114325179)) (node (lf 134705543946405) (lf 7674485120582419595272) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195149) (lf 738675004102967322) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3162439) (lf 999907975236206634) (lf 1335431)) (node (lf 101166412513416) (lf 131954818244680) (lf 101166412513416) (lf 101166412513416)) (node (lf 1925327) (lf 98415417835528) (lf 1925327) (lf 1925327)) (node (lf 9372026984762097385646) (lf 7231763265011608305676) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1155211) (lf 3219847) (lf 130855843250256) (lf 1155211)) (node (lf 6936804533563976614036) (lf 1144052856904466556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1745107) (lf 12013699092) (lf 1745107) (lf 1745107)) (node (lf 1693423836756623416) (lf 140746884644876) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14429659287) (lf 1026907585788018718) (lf 14429659287) (lf 14429659287)) (node (lf 1126004372998078618) (lf 9371846796239801221150) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701915) (lf 16577511494) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881518900173848766) (lf 129751902421006) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140077751713934) (lf 963865987097739310) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559293) (lf 139654084264062) (lf 17248559293) (lf 17248559293)) (node (lf 1108016365720846534) (lf 8781316786604770230280) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424537) (lf 9445615755937240875034) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 1153051255569743914) (lf 4630618117)) (node (lf 1062952877763625100) (lf 1144030862913814612) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480269) (lf 9127780360) (lf 15906480269) (lf 15906480269)) (node (lf 1007667) (lf 7231817308207136849932) (lf 1007667) (lf 1007667))) (node (node (lf 11745353871) (lf 810731505138958360) (lf 11745353871) (lf 11745353871)) (node (lf 1564857) (lf 1144001175226662940) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672278) (lf 1153006175592538138) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114816731) (lf 7231817309306648477710) (lf 17114816731) (lf 17114816731))) (node (node (lf 84122774184073) (lf 900812293779554344) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557187765) (lf 837761896110571560) (lf 106115557187765) (lf 106115557187765)) (node (lf 1144036915530088606) (lf 1071971068510322768) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304359002353) (lf 8707601874500905631764) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 55528894308389) (lf 98965375418420) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940565910645915652) (lf 131953475715124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943843) (lf 90169080578056) (lf 16040943843) (lf 16040943843)) (node (lf 3522851) (lf 140747824168986) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1543626759) (lf 3506533) (lf 8781541999571487998020) (lf 1543626759)) (node (lf 1071961176664227982) (lf 136348770959456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972615) (lf 891789696731340812) (lf 14966972615) (lf 14966972615)) (node (lf 8389599349) (lf 891789696731267084) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 1134990678310223896) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 131953072652316) (lf 3825639449) (lf 3825639449)) (node (lf 14295834777) (lf 130849266098218) (lf 14295834777) (lf 14295834777)) (node (lf 16980599021) (lf 882783596853936142) (lf 16980599021) (lf 16980599021))) (node (node (lf 85232590957989897477251082) (lf 1135014319756378152) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 9298275998224501112872) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 6051162634893771505672) (lf 15504007331) (lf 15504007331)) (node (lf 3227907) (lf 9445615752638705991700) (lf 3227907) (lf 3227907))) (node (node (lf 6641602578041397330052) (lf 963872584167505978) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093634) (lf 1144019866924875840) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507057823949) (lf 8781496930589865377800) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211569) (lf 8707745998485074772004) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 882808885621522474) (lf 286727)) (node (lf 1384489) (lf 131954483134528) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 1135039062794535012) (lf 745551) (lf 745551)) (node (lf 140203907735783) (lf 8707863076682223829000) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9740205152083657170950) (lf 3473779) (lf 8707863110767084290118) (lf 9740205152083657170950)) (node (lf 64325524299797) (lf 1144040762276560998) (lf 64325524299797) (lf 64325524299797)) (node (lf 6107603027) (lf 9529876494) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 8707754992490189996044) (lf 991351) (lf 991351))) (node (node (lf 954846693886673028) (lf 136352529055772) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064422427) (lf 1144050653250650140) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967070875) (lf 13154803780) (lf 14967070875) (lf 14967070875)) (node (lf 115457101795695841518534718) (lf 108861181181966) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399830) (lf 138550008963196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 1117002670294368328) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 8781289765007005958152) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3326221) (lf 882790193923702810) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1153030364848504874) (lf 1597579)) (node (lf 10994736881380318601226) (lf 1135017066589290568) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1925339) (lf 891787497708085256) (lf 1925339) (lf 1925339)) (node (lf 141303419363537) (lf 8781289767206029213708) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1206980094170578948) (lf 3539325) (lf 9445804936808404729936) (lf 1206980094170578948)) (node (lf 9002857884217955877012) (lf 756688306724732952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916693) (lf 1153002877057654804) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315284664) (lf 6936642382528994508814) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429708439) (lf 1144021518340046878) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311931) (lf 837764099965665320) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451415) (lf 999913478498795600) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023841377) (lf 693635709294297108) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 12886196376) (lf 131953073414190) (lf 12886196376) (lf 12886196376)) (node (lf 565315) (lf 1080962878292787246) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 7231817306008113594376) (lf 1925227) (lf 1925227)) (node (lf 3195163) (lf 8707755000186771390490) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3473751) (lf 8191246184813662093372) (lf 10000343173)) (node (lf 7449468971) (lf 131955757768790) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 1112518859460280328) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 84671790792716) (lf 2007267) (lf 2007267))) (node (node (lf 1171597) (lf 900803497686532120) (lf 1171597) (lf 1171597)) (node (lf 1564851) (lf 131952669949980) (lf 1564851) (lf 1564851)) (node (lf 14967038151) (lf 11006271524) (lf 14967038151) (lf 14967038151)) (node (lf 9372081034554964132026) (lf 8707556835206096961550) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12416393365) (lf 963862688562855976) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 7822320299542938452008) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329681) (lf 14899142750) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358904001) (lf 999880487445282836) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10773348927598900822020) (lf 1035926879670681652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 1144046258828066868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639378441399517284) (lf 846751500763217928) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309861) (lf 936838887815594020) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3506535) (lf 8707800059272789360708) (lf 9597689991)) (node (lf 20401471528) (lf 139647305891936) (lf 20401471528) (lf 20401471528)) (node (lf 14966972559) (lf 936825693676134412) (lf 14966972559) (lf 14966972559)) (node (lf 8389566565) (lf 1071933684510441484) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 11543863324) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 102261024309276) (lf 8120705081) (lf 8120705081)) (node (lf 117661972889752) (lf 882808893070671932) (lf 117661972889752) (lf 117661972889752)) (node (lf 17249050869) (lf 9529802766) (lf 17249050869) (lf 17249050869))) (node (node (lf 981871590588432522) (lf 98967590363188) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8523358271) (lf 131953073684526) (lf 8523358271) (lf 8523358271)) (node (lf 64328745918533) (lf 7305541231908302716936) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326211) (lf 8781541973183208931348) (lf 3326211) (lf 3326211))) (node (node (lf 8412526040113556504708) (lf 131954483085370) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 1117002666804510792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590605) (lf 107761266884616) (lf 139104127590605) (lf 139104127590605)) (node (lf 3391797) (lf 108862657576996) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 891820483057057834) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 1135014321366990912) (lf 2751766537) (lf 2751766537)) (node (lf 12175328519692063621130) (lf 806221308240166920) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735727) (lf 140746616209416) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11342651529) (lf 3375481) (lf 140750776959046) (lf 11342651529)) (node (lf 93091568007182266614972436) (lf 138554572824700) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916691) (lf 1071955127135223822) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 114358605185036) (lf 2040055) (lf 2040055))) (node (node (lf 954862087250813060) (lf 810734803673841694) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178124558541550665770) (lf 7379454321087469649950) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980287693) (lf 1112519962998456388) (lf 16980287693) (lf 16980287693)) (node (lf 141304358887647) (lf 8191291195521168441358) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12819095707) (lf 810743599766863918) (lf 12819095707) (lf 12819095707)) (node (lf 8657575997) (lf 131955758039126) (lf 8657575997) (lf 8657575997)) (node (lf 61029808365639) (lf 666607514460258312) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293455) (lf 8191201130125690634266) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 1071971067906097194) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 116557561462868) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432133) (lf 936847137911209992) (lf 14027432133) (lf 14027432133)) (node (lf 1153054011731837136) (lf 6936642381429482881036) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11610988677) (lf 3441023) (lf 130857722298476) (lf 11610988677)) (node (lf 516147) (lf 9371846792941266337816) (lf 516147) (lf 516147)) (node (lf 16443416773) (lf 846761396367941658) (lf 16443416773) (lf 16443416773)) (node (lf 8389615675) (lf 8191020979543525720078) (lf 8389615675) (lf 8389615675))) (node (node (lf 13745439023113) (lf 878297596123529256) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738221977629) (lf 1026915284315570216) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364418591) (lf 13960110160) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023611969) (lf 84672327663636) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6644080675) (lf 837768496066019380) (lf 6644080675) (lf 6644080675)) (node (lf 1630403) (lf 9371846805035894243374) (lf 1630403) (lf 1630403)) (node (lf 7449960547) (lf 84671522357256) (lf 7449960547) (lf 7449960547)) (node (lf 3326235) (lf 8707800036183045177370) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 114361826410556) (lf 11074117765)) (node (lf 7449468943) (lf 1135024766928781398) (lf 7449468943) (lf 7449468943)) (node (lf 5302181903) (lf 1153057303420731400) (lf 5302181903) (lf 5302181903)) (node (lf 2023651) (lf 7231862344203410636812) (lf 2023651) (lf 2023651))) (node (node (lf 1155209) (lf 83572212629528) (lf 1155209) (lf 1155209)) (node (lf 1564823) (lf 105564659515420) (lf 1564823) (lf 1564823)) (node (lf 122609976631447) (lf 103358119960618) (lf 122609976631447) (lf 122609976631447)) (node (lf 70926889492541) (lf 6936714440123032567822) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1253513) (lf 1026927928699289640) (lf 1253513) (lf 1253513)) (node (lf 139101174472877) (lf 9371900844932887904296) (lf 139101174472877) (lf 139101174472877)) (node (lf 1859683) (lf 16577822828) (lf 1859683) (lf 1859683)) (node (lf 1157564759124410608) (lf 1153002877057581076) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 99517413499043) (lf 1116999922052169780) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 131953878368314) (lf 56630687899719) (lf 56630687899719)) (node (lf 200119438647396) (lf 999873890375516168) (lf 200119438647396) (lf 200119438647396)) (node (lf 3506473) (lf 1071946878649974820) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 8707863109667572662340) (lf 10134610055)) (node (lf 434227) (lf 131956697751652) (lf 434227) (lf 434227)) (node (lf 53331750412361) (lf 999897532962947084) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564533) (lf 103363488743436) (lf 7852564533) (lf 7852564533))) (node (node (lf 29138736029715) (lf 107214463729692) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953526453) (lf 1144024264971190300) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 999902477677985843) (lf 1794139) (lf 1794139)) (node (lf 17249050813) (lf 7305757407988951777294) (lf 17249050813) (lf 17249050813))) (node (node (lf 15944730714125) (lf 105564660129856) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228243487) (lf 131953476337716) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418382426148) (lf 9445363544462503018504) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3358983) (lf 8707800032884510294036) (lf 3358983) (lf 3358983))) (node (node (lf 3154452519) (lf 900825487919087680) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453641) (lf 9372062992111659581512) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167084) (lf 7674737322161552801800) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359031) (lf 8191291207615796346916) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1062957271447273514) (lf 1335429)) (node (lf 101716168319113) (lf 963880284506996808) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925325) (lf 693629112828510216) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 5460875833932270125068) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 106507) (lf 3473785) (lf 122059750096976) (lf 106507)) (node (lf 103915996881045) (lf 1135043458626453624) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 936830091722645524) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 122055186694156) (lf 2039929) (lf 2039929))) (node (node (lf 1677910023) (lf 954849991749959710) (lf 1677910023) (lf 1677910023)) (node (lf 855787295844221082) (lf 94568603975710) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16913219788) (lf 999907980940656710) (lf 16913219788) (lf 16913219788)) (node (lf 140203773386943) (lf 9445669792535699652622) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095695) (lf 878307492130979886) (lf 12819095695) (lf 12819095695)) (node (lf 141300197744829) (lf 139649520484448) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407143526599) (lf 7674512142180183867400) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227925) (lf 8191237158922709663770) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 1071978764487606314) (lf 2483101701)) (node (lf 129754989961380) (lf 131955624009812) (lf 129754989961380) (lf 129754989961380)) (node (lf 15906480325) (lf 999897532694511624) (lf 15906480325) (lf 15906480325)) (node (lf 958563) (lf 8191020978444014092300) (lf 958563) (lf 958563))) (node (node (lf 9961593097067773902854) (lf 756688309610414104) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 516119) (lf 1144046256949018648) (lf 516119) (lf 516119)) (node (lf 14295802005) (lf 1112503467505221658) (lf 14295802005) (lf 14295802005)) (node (lf 16980599019) (lf 9445399576558056931342) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261038683667218452) (lf 837761898996252712) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11658630518499585720348) (lf 7084360464600666636328) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 140202699612375) (lf 1062963873282097232) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926620958785) (lf 7231862348601457147924) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11208532131) (lf 900818890849321012) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 837768493180338228) (lf 55531042054213) (lf 55531042054213)) (node (lf 8255266859) (lf 7231862342004387381256) (lf 8255266859) (lf 8255266859)) (node (lf 3359007) (lf 8707863086577828479002) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 7674737355146901635140) (lf 13221798021)) (node (lf 104465350049934) (lf 126453166162016) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448519) (lf 806234502648332300) (lf 14027448519) (lf 14027448519)) (node (lf 1859795) (lf 90169349013516) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1035911486507892760) (lf 1204243) (lf 1204243)) (node (lf 9076653869361316282518) (lf 138550008840220) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150809) (lf 417834) (lf 14430150809) (lf 14430150809)) (node (lf 14020102025498824900668) (lf 90169483231246) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 50031738724379) (lf 131954482937896) (lf 50031738724379) (lf 50031738724379)) (node (lf 1135012671898730676) (lf 1134999473396383784) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6913024035) (lf 1153057310265835630) (lf 6913024035) (lf 6913024035)) (node (lf 1157564758855909568) (lf 7674728321559367811092) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 125905692598437) (lf 864793392365174842) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 9371846814931498893376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639781) (lf 1152996279987814408) (lf 139104127639781) (lf 139104127639781)) (node (lf 3244331) (lf 7305793448880598712356) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 140750642741316) (lf 13356032135)) (node (lf 1482931) (lf 1144039662764933220) (lf 1482931) (lf 1482931)) (node (lf 184724396580942) (lf 9396215820) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712114389) (lf 8191237151226128269324) (lf 16712114389) (lf 16712114389))) (node (node (lf 46732801155093) (lf 107215269134364) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 16106913820) (lf 12953526441) (lf 12953526441)) (node (lf 6107586587) (lf 1112519962461585468) (lf 6107586587) (lf 6107586587)) (node (lf 16980484285) (lf 7674728318260832927758) (lf 16980484285) (lf 16980484285))) (node (node (lf 1279055281468424212) (lf 125355869429860) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953575583) (lf 1135009372222488634) (lf 12953575583) (lf 12953575583)) (node (lf 125909316706469) (lf 639585916695986184) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211529) (lf 8781650059574266019860) (lf 3211529) (lf 3211529))) (node (node (lf 6912598055) (lf 963875882702389312) (lf 6912598055) (lf 6912598055)) (node (lf 114912455614601) (lf 131956696973408) (lf 114912455614601) (lf 114912455614601)) (node (lf 9298240007367613317292) (lf 8781541966586139164680) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3506487) (lf 9445669804630327558180) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 130852890460196) (lf 548869)) (node (lf 15503581351) (lf 1035933476740448320) (lf 15503581351) (lf 15503581351)) (node (lf 14027399305) (lf 1135043453861691488) (lf 14027399305) (lf 14027399305)) (node (lf 13503584176538449985582) (lf 8781587002582412951560) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9740061028098481635332) (lf 3482023) (lf 8781587036667273412678) (lf 9740061028098481635332)) (node (lf 33538930286613) (lf 1135033559263707238) (lf 33538930286613) (lf 33538930286613)) (node (lf 16174948553) (lf 98415820488718) (lf 16174948553) (lf 16174948553)) (node (lf 16443547861) (lf 7674737324360576057356) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980840616371454885892) (lf 16107266076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622809) (lf 138554572242972) (lf 16711622809) (lf 16711622809)) (node (lf 1794203) (lf 999906875724562483) (lf 1794203) (lf 1794203)) (node (lf 70927023595583) (lf 9445615749340171108366) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 34636696870927) (lf 16107724972) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 1135012670757371968) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260036) (lf 8190993954647226564616) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244301) (lf 7231862351899992031258) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3211591) (lf 13288128554) (lf 1597575)) (node (lf 101166412497032) (lf 131954818703432) (lf 101166412497032) (lf 101166412497032)) (node (lf 1695883) (lf 846775145363636232) (lf 1695883) (lf 1695883)) (node (lf 9372022478413690945710) (lf 7305550241306580729868) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1171595) (lf 3375485) (lf 140751448047696) (lf 1171595)) (node (lf 9002857885867424759972) (lf 131951596109848) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 9933086740) (lf 14295916741) (lf 14295916741)) (node (lf 17249018101) (lf 5682263785514463297550) (lf 17249018101) (lf 17249018101))) (node (node (lf 10671546515) (lf 1035914785042776094) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 131951999320094) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 1112519963132674118) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 130851414065166) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302681) (lf 95666840535086) (lf 1302681) (lf 1302681)) (node (lf 17248559289) (lf 1135043457082949752) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365720846502) (lf 6051225685288554807304) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490073) (lf 7674737332057157451802) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 7305793462074738245692) (lf 2483200005)) (node (lf 1433647) (lf 117657073090646) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 16577003528) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 7305604284502109274124) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13892837519) (lf 878300893584719896) (lf 13892837519) (lf 13892837519)) (node (lf 1515687) (lf 94569274605596) (lf 1515687) (lf 1515687)) (node (lf 12618104422856248573974) (lf 90163376373796) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114816699) (lf 7305604285601620901902) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893321) (lf 900827139132686376) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187757) (lf 7379562412976084877352) (lf 106115557187757) (lf 106115557187757)) (node (lf 1144036915530023070) (lf 1153035865829670992) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304359002305) (lf 8781388850795878055956) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10773132748219717271556) (lf 107214464090164) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125908377215173) (lf 1135006070466150452) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846282987) (lf 8707601867903835865096) (lf 16846282987) (lf 16846282987)) (node (lf 3178789) (lf 846766893926006820) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3359079) (lf 9445624786226239815748) (lf 2617368583)) (node (lf 1071961176664227982) (lf 136352529055840) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714439) (lf 891811141905858572) (lf 16040714439) (lf 16040714439)) (node (lf 8121131109) (lf 936825693676060684) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403094675) (lf 1135014318682636312) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 1144009971319816220) (lf 8120639541) (lf 8120639541)) (node (lf 16711852185) (lf 130853897093162) (lf 16711852185) (lf 16711852185)) (node (lf 139105067180221) (lf 891790796242894862) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85232590957988797898440714) (lf 1144006673658003496) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362592315) (lf 9372080988917983051816) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 630578717441228808) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3252619) (lf 7674737328758622568468) (lf 3252619) (lf 3252619))) (node (node (lf 8412526040113757855906) (lf 102263910301754) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7896134315035445444742) (lf 1117024661869101120) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507057823917) (lf 7305793433487435923464) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309873) (lf 8781532974780047196196) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3408193) (lf 891816085010481194) (lf 548871)) (node (lf 2751782949) (lf 1116998270033264704) (lf 2751782949) (lf 2751782949)) (node (lf 876623) (lf 1135043461646352504) (lf 876623) (lf 876623)) (node (lf 132507192058063) (lf 8781650052977196253192) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9740205152083657170948) (lf 3506547) (lf 8781650087062056714310) (lf 9740205152083657170948)) (node (lf 93089501971846011145191444) (lf 136355549110392) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102157552558725185994768402) (lf 12013649934) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1040503) (lf 8781541968785162420236) (lf 1040503) (lf 1040503))) (node (node (lf 954862087250813074) (lf 139651063988252) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638576050203) (lf 1144052852273938460) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569883) (lf 13154312260) (lf 14698569883) (lf 14698569883)) (node (lf 141304358985967) (lf 8707754993589701623822) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10551960982613777367054) (lf 138551552737404) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592317) (lf 1144024268058640456) (lf 4362592317) (lf 4362592317)) (node (lf 9003074083391570215076) (lf 9445372551661757775880) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162383) (lf 936833390257455130) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3162443) (lf 999913472794427434) (lf 1335443)) (node (lf 10994736881380117200906) (lf 1135017070347386952) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1794187) (lf 891811141637423112) (lf 1794187) (lf 1794187)) (node (lf 141303419347153) (lf 9445372553860781031436) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 147335430619140) (lf 3359103) (lf 129757271130206) (lf 147335430619140)) (node (lf 466995) (lf 9150341748868272947224) (lf 466995) (lf 466995)) (node (lf 1745093) (lf 1153019920830693396) (lf 1745093) (lf 1745093)) (node (lf 2056315) (lf 7231790287708884205582) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 94569275416616) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 864785697729937448) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232909938719) (lf 999913474472263760) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023841345) (lf 7231817312605183361044) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1335331) (lf 131954482987054) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 1080966176827719726) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 7305604282303086018568) (lf 7449976939) (lf 7449976939)) (node (lf 3244315) (lf 9445624763136495632410) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 108864268189756) (lf 11074084997)) (node (lf 3154436111) (lf 131955758227542) (lf 3154436111) (lf 3154436111)) (node (lf 5436465167) (lf 1071955126732570632) (lf 5436465167) (lf 5436465167)) (node (lf 2007251) (lf 8781343810401557757964) (lf 2007251) (lf 2007251))) (node (node (lf 14026924173) (lf 900827138058944536) (lf 14026924173) (lf 14026924173)) (node (lf 1466535) (lf 95669054717980) (lf 1466535) (lf 1466535)) (node (lf 14967038103) (lf 12013830180) (lf 14967038103) (lf 14967038103)) (node (lf 2072701) (lf 8781343811501069385742) (lf 2072701) (lf 2072701))) (node (node (lf 1253525) (lf 92368305651752) (lf 1253525) (lf 1253525)) (node (lf 139100906021037) (lf 900812290893873192) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556818512) (lf 16577708126) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304224751857) (lf 9932455956) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10773348927599102173188) (lf 131953476067380) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8412670170696942895236) (lf 864793389479493690) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 200118431989860) (lf 882780298319052808) (lf 200118431989860) (lf 200118431989860)) (node (lf 3326245) (lf 999889283538305060) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3539303) (lf 8781587035567761784900) (lf 10134560903)) (node (lf 20401618990) (lf 139651063988320) (lf 20401618990) (lf 20401618990)) (node (lf 16040714383) (lf 936847138179645452) (lf 16040714383) (lf 16040714383)) (node (lf 8389566549) (lf 1152998479011069964) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 13087637532) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 131953878056988) (lf 3825541145) (lf 3825541145)) (node (lf 136353804877976) (lf 1112496872717058108) (lf 136353804877976) (lf 136353804877976)) (node (lf 141304224719037) (lf 1062927584633110542) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 981886983952621706) (lf 107214464712756) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341807) (lf 1144009974407479342) (lf 4228341807) (lf 4228341807)) (node (lf 59930162274341) (lf 7674476113383164837896) (lf 59930162274341) (lf 59930162274341)) (node (lf 3416479) (lf 9445624759837960749076) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113757855876) (lf 1116994971498381370) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 1135017065582428232) (lf 1646665) (lf 1646665)) (node (lf 139104127590573) (lf 8707745983091911983112) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473717) (lf 8707755005684329529380) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 936856480001851434) (lf 1106053)) (node (lf 3825541129) (lf 1144019867797536832) (lf 3825541129) (lf 3825541129)) (node (lf 1695949) (lf 806222407751811080) (lf 1695949) (lf 1695949)) (node (lf 140203773485231) (lf 8781713103371979554824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13490135177) (lf 3408249) (lf 8781713137456840015942) (lf 13490135177)) (node (lf 103916265447589) (lf 139654083993726) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 1153057303823384590) (lf 14698602707) (lf 14698602707)) (node (lf 2089207) (lf 8707800028486463782924) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 864777999202385950) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 756691605259616286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553096569036) (lf 1153029268759904324) (lf 138553096569036) (lf 138553096569036)) (node (lf 141304358887615) (lf 114358739402766) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966579355) (lf 837765197531136046) (lf 14966579355) (lf 14966579355)) (node (lf 8657575993) (lf 1144031964640034902) (lf 8657575993) (lf 8657575993)) (node (lf 13208400242012121219110) (lf 6936642379230459625480) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3326223) (lf 103364428267546) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3342667) (lf 1153035862406725674) (lf 1089541)) (node (lf 130303739076749) (lf 116561319559252) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712333) (lf 936823497270362120) (lf 1712333) (lf 1712333)) (node (lf 140753663541456) (lf 7231790286609372577804) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13758734477) (lf 3473791) (lf 140753327095916) (lf 13758734477)) (node (lf 417831) (lf 131951596666904) (lf 417831) (lf 417831)) (node (lf 14295802005) (lf 891811142845382682) (lf 14295802005) (lf 14295802005)) (node (lf 8523833435) (lf 81373390077966) (lf 8523833435) (lf 8523833435))) (node (node (lf 31337759285257) (lf 810740301231980584) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311925) (lf 131952939434024) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664186958) (lf 13959618640) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590881) (lf 9445426601454356086804) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 2886000675) (lf 878304193998700596) (lf 2886000675) (lf 2886000675)) (node (lf 1728707) (lf 131953073061934) (lf 1728707) (lf 1728707)) (node (lf 8255299691) (lf 8707556831907562078216) (lf 8255299691) (lf 8255299691)) (node (lf 3391773) (lf 8781587012478017601562) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 122058407919676) (lf 13221601413)) (node (lf 61026049810447) (lf 1144031962425442390) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449862223) (lf 806222408020246540) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 7305649320498383061004) (lf 2023603) (lf 2023603))) (node (node (lf 1712269) (lf 107212585041944) (lf 1712269) (lf 1712269)) (node (lf 2023615) (lf 109962706092060) (lf 2023615) (lf 2023615)) (node (lf 9076798001593970114710) (lf 108863664209962) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619436) (lf 7231862345302922264590) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1515673) (lf 1035920282600914984) (lf 1515673) (lf 1515673)) (node (lf 139100905971885) (lf 1035920280117837864) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 15972810803) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171700928) (lf 7231970434992514236436) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 125906229436579) (lf 1135006071473012788) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848834) (lf 1135009369001033786) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507057873125) (lf 9127149576) (lf 132507057873125) (lf 132507057873125)) (node (lf 3522857) (lf 1153011673150603300) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208351879) (lf 3260781) (lf 8781650085962545086532) (lf 11208351879)) (node (lf 483379) (lf 1117018061242564708) (lf 483379) (lf 483379)) (node (lf 1513262256791076936) (lf 1112511163147206668) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852433461) (lf 8781496932788888633356) (lf 7852433461) (lf 7852433461))) (node (node (lf 46730922074131) (lf 102263909990428) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416622761) (lf 131955623100444) (lf 12416622761) (lf 12416622761)) (node (lf 6376087635) (lf 12616958003) (lf 6376087635) (lf 6376087635)) (node (lf 16980549869) (lf 103363622961166) (lf 16980549869) (lf 16980549869))) (node (node (lf 33537051025429) (lf 107215270019136) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341855) (lf 1135006073687605300) (lf 8523341855) (lf 8523341855)) (node (lf 13134604253569890156580) (lf 5460875831733246869512) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3383707) (lf 8781587009179482718228) (lf 3383707) (lf 3383707))) (node (node (lf 6912548903) (lf 900827140743299136) (lf 6912548903) (lf 6912548903)) (node (lf 44535120437257) (lf 9372081006510169096264) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855504637150434525356) (lf 8191246156226359771144) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3408183) (lf 114360215797796) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1071964470836232234) (lf 1597573)) (node (lf 828755251310133384) (lf 109960491696200) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679499) (lf 806229004821676040) (lf 1679499) (lf 1679499)) (node (lf 9372026984762366017710) (lf 5682236762817187397644) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122891) (lf 3506553) (lf 8707863116264642429008) (lf 122891)) (node (lf 134702859460773) (lf 1144050654123114616) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 936847138716516372) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693423836756623476) (lf 8781650055176219508748) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5838675991) (lf 963877533244899358) (lf 5838675991) (lf 5838675991)) (node (lf 1126004373065261234) (lf 131952939352094) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 138553096569036) (lf 13288128563) (lf 138553096569036) (lf 138553096569036)) (node (lf 9445881521099734106334) (lf 122055320911886) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966579343) (lf 900815592314437678) (lf 14966579343) (lf 14966579343)) (node (lf 17248559295) (lf 131956697563236) (lf 17248559295) (lf 17248559295)) (node (lf 131407143526567) (lf 8191020976244990836744) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277077) (lf 107762474844186) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 15838576682) (lf 4630585349)) (node (lf 129753983254668) (lf 1117009268907638868) (lf 129753983254668) (lf 129753983254668)) (node (lf 13758931085) (lf 999873892053663752) (lf 13758931085) (lf 13758931085)) (node (lf 958515) (lf 81373255860236) (lf 958515) (lf 958515))) (node (node (lf 9961593105863866925062) (lf 94568201674776) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 319511) (lf 963857187447488540) (lf 319511) (lf 319511)) (node (lf 16443416725) (lf 10335182874) (lf 16443416725) (lf 16443416725)) (node (lf 16980599003) (lf 6051225688587089690638) (lf 16980599003) (lf 16980599003))) (node (node (lf 1261038683667218440) (lf 878304193193394216) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11658900736126696767540) (lf 7379508369780556333096) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 140202699579551) (lf 1062963869255565392) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680482238421270592) (lf 7674584206371291693076) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 15235063971) (lf 900827139937992756) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715013) (lf 864790090944610356) (lf 55530236715013) (lf 55530236715013)) (node (lf 16040960235) (lf 7305649318299359805448) (lf 16040960235) (lf 16040960235)) (node (lf 3440927) (lf 8781650062872800903194) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3375461) (lf 8191246189211708604484) (lf 1105927)) (node (lf 130854635823270) (lf 126456924258400) (lf 130854635823270) (lf 130854635823270)) (node (lf 14966989007) (lf 98415686270988) (lf 14966989007) (lf 14966989007)) (node (lf 1859763) (lf 8781388846397831544844) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 131951597019160) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 837765192095219740) (lf 1515577) (lf 1515577)) (node (lf 16711868617) (lf 1466410) (lf 16711868617) (lf 16711868617)) (node (lf 141304224768237) (lf 8707601871202370748430) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 50031738740763) (lf 1116985075893731368) (lf 50031738740763) (lf 50031738740763)) (node (lf 1135012671898730668) (lf 1144006672785342504) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15504023779) (lf 5239505895649074839560) (lf 15504023779) (lf 15504023779)) (node (lf 1157563659344281792) (lf 107762072190996) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 125906229469349) (lf 878307492936286266) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 131954281021504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900350637) (lf 7231970428395444469768) (lf 130307900350637) (lf 130307900350637)) (node (lf 3309867) (lf 7674728330355460833316) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 8781713136357328388164) (lf 7305658333200028598407)) (node (lf 1532083) (lf 131956831510630) (lf 1532083) (lf 1532083)) (node (lf 184724396580936) (lf 16577036300) (lf 184724396580936) (lf 184724396580936)) (node (lf 16712114357) (lf 107761535320076) (lf 16712114357) (lf 16712114357))) (node (node (lf 46732801187861) (lf 109960491499548) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 136347495694364) (lf 12953526425) (lf 12953526425)) (node (lf 8255135771) (lf 891820490371940420) (lf 8255135771) (lf 8255135771)) (node (lf 9445872513900345131196) (lf 8191237152325639897102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1279055281468424204) (lf 125357413204068) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 17114341567) (lf 900825490133680192) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079493) (lf 6936615357632695353352) (lf 134706081079493) (lf 134706081079493)) (node (lf 3227913) (lf 129752305074196) (lf 3227913) (lf 3227913))) (node (node (lf 11342766243) (lf 105562445185088) (lf 11342766243) (lf 11342766243)) (node (lf 13490512009) (lf 131956831207520) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 9445624753240890982408) (lf 1957999) (lf 1957999)) (node (lf 3522871) (lf 122056797306916) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p34185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37e2460c9f5143e1cec39a8a2d144a28c435d87210c2a09a44cf48bd9196239446a873511811e9e45587ec8b231b1c39144c78eee1fd416042df8d2a23243568301058a045c16f84df098d0b7e34a88c90d5a0b7c1838301058a045c010801901361e9c34a86ad05f60c1c0148019022222f44e28a3511aa164450f48bd8d2a1ab418384ed05f60c0416482c50152029c45e88d91372231439a811b13b644e448a48d9803200a434a86ad05f60c1c088830111b227e446589f50b2303f42c848d9803200a434a86ad05f60c1c08882c9058a02a4053873511ba046c46c891d2272291246ec735060e0b1434a88c191be23a435d87210c2a09a446048679162219a46cc11b01fa23642c88a3091b31aec391853f0b222462469c02b00421c8439186150c1a133c89e48c98cfa19e445ec42f083e145a16fc695022e0b1418082df0f4f136c263c9fd148e1cec39a8a4d14a6295c35d87210c2a09a44d242df822e0b7c18082c50d2a131c4fc8a350e761cd451d8a41148a1aec390861504d2268a16fc2fb060e0c0416f82c505861a5405488c51372270c26f89bd138a021439d8735139e275c4ed813f0d761e8419287210eee26d430a860d0fea09dc1b38995139a07d4354c6910581131e014801905f60c1c08884c70d22232407e8ca6898f0c0416382c5022e029c46986a913fa249c26381f5134a099c3088a4c8d53045c45e88c901fa00a400c82fb060e0444180802109be026c354801900420c1c26f809b022e234c45e88c901fa19dc01482fb02220b7c16482c7058a1a5421380a9014e00b446e86590b52169c88b81a511b21cec3d386bb0c1a2a4a46cca1f11b224823d3c73b0e6a1e9c3608aa291a722f4014801905f60c1c08882c9058a02a405388d3034a244246ec2c5058602a41928117117a232407e867705be0b1c05388dd0f4e279c2638a6103ea269c30882668f4f09d439a89f3027a0ca43d382930ee21fc246ec2c5058602a41928695022e1c84306861913d626b40fa84c691930c1c18082c50d2a232c46e88d511ca1cd446f88e90d76183439048bd8052006417d830702220c0416282c3015207dc45e84c71192249e16282c30152279419286c70d82295c3978a529223008400c88dd1496249c07e84df0136288c46cc0852285234e014801905f60c1c088802111a6237452580fd09be026c2c88a2291a700a400c82fb060e044418082c5058602a40fb88bd098e2364464c8d311922394360832491a703f446948d9858a0b0c21784270152279419286c70a81234e18382c5058602a4010801909be026c2c88a1f13c21cd419286c7146122f61838301004200644fe88cb09be03f404d86a993ea16460428da0898f19dc13a83070d520c0416f841f005a00641b3832905821fd43bb87eb05260a4407e81c1038a234c45f88d909be0f2c47285ef0b21045e054895f0d2a256c4a78117128244cc39a867912ce1ab435d82c3058a0b7c18382fb0e461c8419288bd126e148c30a860d127a09d4499895706ce1a440fe84c7129a136c29f8949122203f408d8945827a1ff616090e10f41131e348811f05821ff43b8884f2192131c4a483d509c6251208bc94f12b61a54054802b00420c04356864b0ca2198c33d86790cfa19fc4a98963129224dc396827512ce0dfc3918721064a148c30a860d127a255c10586b50d22155c16e8117099e25348a4c48b1097212c86451478cf21ab28a2c6890555450e05480a71aee367c0c48d90a283055404d513f87e230ba89ec20b05b944ee3b887a6a27314fc0d2513794ca10bc2138a0f22161cec34b9136a18f09fc863513795361aec38f87210716150a89ac27f0d2e1b1c330497d92fa07144b642a784fa0a9a155c27d055544ce4b189410e76253a472c8d511ca1cec465513182a2026a18ac2770629431e36390c6a25f1cec54d512d814e02940aa80daa257219c45887a0a25316cc2e8512791622122131c6bb0e41098613082d304c51e7e440879ea24b141c0b642a584fa0a92891c27f0d820c8a59ec2ed05ce2cf2890c6590b110c7613f831ca23f1a6410285650b4d162e2c5864d0b21303e5f38c0f0e5e304288ec4bd0a31446e3438586a2330c0c1125117899a0f9a88ac8752227224c40e511185fa0894887c2d30751430e02b90c2a21b226c3fc43e9876a0fa2885ca9f14ca1cd4507422384460b1c11351098086441e057910584da440e3c288a50fc908ae051822aa203228c3ec4767815e1e1c3b3881d07851f7e1d6856f00960f0a3b5c76b0fbd43fe2df8432a1fb052c08550fb90421f3642987cca1f3142433047db914a1f6a87bc255017d43d605f90d1a1a21f6a879c50d0865433602190cd015f027405750f1809608541f990ef80c6022a876c5b9049a08aa05fc09f017d43ae262884b8c8e212c874c8ab111520964518824a1cf1f24452877ca1cb16cc2e750e385821fac870c8b10fe9437e3ec88a30f05437603480bea1b7028c05f840f045543663c190d791461e3a0a3c14705b9435645187aaa1a71eb4868c8a50f21433e43c88530f1543360e587870f97224c3e542bd85660af41cc50cb8cde1b6242cc85b10b1432624584c4a18f0e1419250c588de0322861c43f0799430610185a6824b135c09284f2a17f155c2ba50bd8aae165a85dc1d103b600d234fc68d0d3d) (ReplayFast.packedGroup 6 0x10bc20f802d00561c84306835912fa1dda1acc94f0d5a1fcc4bd8277064e02941ac85e9047e07040ee88fb0cce19ac4e447778d761a5c13e86850eee19842f185668eef1aec34b827d0d0a19842b38519095e077c2c54303894a1982133c117129e0b7c13383571311099e08b894f131a283c05386ad04ce26c41b486bb05be0c9c05289d304ea0b8418188cb071644dc528895b0c1a1a4c1ac8a830bd208fc0fe81c103ba29dc33a82910fd61ddc3fa82c1023e069c47143038d5a1a5c08b842f084e107c0d6830302aa089416987230a86137428c498d822e253c16f83551311260e100825c91f723ec469c68d05ce234a4bec42f083e129428c426787121854100826685bf045c16f827d05ee1a14154842f083e25b24bdc9ef13ba1cf44f3496d896614624a7c695060a451a4a6c3890c4125265308a8f0e7a282a49bc2d3058a089216fc2df11b11ab64a4910a8d3b29843988a9685bf1a0c0549123022e0b7c34e86bb0dfe1ab454785e913111ab634b86ac8d3b045c34e910b12571a54356c3050d591a7608b82fd0d3a242e34a86ac8d3b0bf42178427015229944f789d312162a7c19783a906fa24ac2a3852b02b63e5216fc0a505be1aec372869d048225ea34ec0a50e6209044c842df8d060b7c37f894d0d3a1cc449b494d822e250617e891786fe0ea247dc9c50e7a26e216fc9490d761bfc16f869d94c217a44bd4117822e25f44a4869d129e27fc53082691222269a34ec1170e7a25f434e896d129223ec26e88d891f7250417886bb0d2e1a34217842713fa069c47d89170a8614a4091872306ca0e141c489dd133609dc0ad81f5031b06343dfc2c1221a1efa4a4c949129925f60d5869c92db1a7408b81ab06dd1fce1c2895a8ee71dcc3f9429384ea0a4a4b3c6970d761c7a422c8ab1089258e13e835305ea1a1415448038d3223923b7c76f10060c524afca930e72282a3e9c8870fa5256e054827f0d8e0c924abc2c10fea1ddc44a86a292a7029412080a5005600642f381eb0475253650b873d14d9249e408889991362262488c0a712791a7634e88d88fdb44ec44f42ad84fa0ab234ec117096612c449389110dfa1fb40d6869d12931cc439989fe8d3b045c34e894d14da232c4a48a60929b045c34e873d1416285c465894989e222fe24386388fdb0c9c08b868d06a60d54476896d117e03e413a82e70cd61fb249ec61504c124ce35d86fe924f0294493897b127a0dbc4998a60927b02940158019124208ec12081eb0bce2982497c7d3110e2272493c42f083e1cdc39882df1242249c28e80a9224600ac00c89370d761bfc49e892f117e25c44c1896d03ca03e419785e312fa3cea49ec0a50056006411d85ef03d524de0528a9712662642490c27d05ea0aa216fc92105bd249e0528927120e23b4499c5e90481249e052802b00322634549823b0482179c0f549218e621cf450b897514161aec2f486fe8fdb0a4c3f6876f112e1a8a488c42f083e1472469c6a3052213963d3889686df0b7c534873913fd0b7e39b873d14250a3e3d4854f0ee6217208bc11705be0dbc4e982e3085e107c48589110a32147427288e301f2248414787ed0ede1e8c09e8141023e02144698a509243274c07c80a9224627bc1978f5889cb107c217851905be2994213802d004213742728a5107ce28a40d581a7226e442c4958543151e18342948a8307aa422a488c029003223a625981128ee3122c3b888470945234e26c8a2891970e2c490428f864e0b8c13a80a5051e0a4c0e081c50ce2262453b8a9b0bde08fa40ac773102922f60a7810c86df0dbc46c47a58abe161a354c89b0f490dbe16f811714ca2a3c4748a5106de283c885873b15361aec354838911791aa634d88cb0e410dbe08b82df11d2294426e88e305de136451480850d362a3c532868b04fa0bd44888a9b0e5a2a7c1bf88d30d8e27bc490892b023604fc3d087770fea1aa4392860d0c2a2a0c4d8869106dd1aa636389ef124224ac1b882770cb21a6c26684cf0e36169416e8a8303e21aa2490c0a9014e04b489c491185ea1a2c13e891091d30b7c54782df14ca1a2c13e811711d20bd44908a9f0e5a2a6c488c35309660aa21b7c27705de0bd413e81f506de0b043fa87770f422444154892581e604f2490c37f1222247617a83a892230d444c448e98982283c88591371197185445ec26913610b7e08b8427005a008400c869505be130445e88c911b2138c273867d07ce26f4462809b0d5a271404282c70602232c4dc89cd0e6a16ac4e7860d13b5237e426886b910e21aa464c6950cfe0bec35648bd8d2a22f446486ac91bb235409e48bd917a138c46c484990921ddc3d0813c91131ddc444864691b310bc20f851891ab1e9c3d148c1858e0b1439086590b4d22f61838301058e0b1414282df0d26130434a8117084e00b401580210032026c1f388bd023e230404288cb11aa281c47281eb11b2280a46ac085084e008401683e705920b1c162842f0152029c46e88d50a82069446f88e514ba1cd454548e58abe16a246fc285005600640f580a9014e36246da8e0b1b8a06240e2892491bb0a14015801914fe16a42af81eb14e623660e28dc491ab0b1c16282c305c609d405488d514ba1cec09f8a870f421aec3bb83250e421fd44f4861506ce26ac0fa82c091ab18342d548cb87aa)) (q (ReplayFast.packedGroup 6 0x10ec88e504d8d820c7a814c4331fbb0ee43304fad9e1a092c8134f959e12092c8114ec784de10442078eb10ba221e4429878b0162389c1258e649d633c3c125902899ff0a140e74aa385fa0ea254fd10110e12a5e0668a9692b71044206895a952f000c0698a9695373a240bc8fa8952f03448428e87149637d2536ca6d1bfd2a4e8468e89149637da534ca691bf9100e1d9840313a52a2e208840f210a27f47434a459102202240ec80d0f19000e207844f148a000c7878ef50ba221e4429878b10ea224c40e887111461eac227844b1e16102c0cb8ec71516389c54981771d621404221911d0a32035477d849d1b060fdc01f83c09527113c2258f0b032e3b1c0c08411081a05941868ee6951710440bc80b0948312bc28c4003948a06042258411081a067c0c9904d14823ea406680031d112a1e18690249507112c8454a7f8fca09ba3ecc7d911461f8a001c179000529de2598f3094e7005c0128a46948b113c786844d148a112c22380d114ba03348488a4b1d1529b684c8a4b1d2129a684b8a4b1d1d2996280854694bb37dc6fe8dff149b14045054a45948a2934227844b1e1611347888729088e2972530c1ab09e5297622185010a8e146428e871b14af1a0c37f4a4d819a29162078a450ba221e4429878b089e10445268e271dea28a4058817900823b1c7588a5381522942526c40f148a174443c88530f1610440538a4d01a235b46f08a29016205e40208daf1b3629460739124949b029c2078a450ba221dc440880910e622943f2844b089a111c5258e8f1ce63a241ca827304de083410a82471cae03240118017004a01dc03a8a4718d6319c28091250a8e391c38e817705ba38e40ab88e2949700e45144a45889e3c3c8288395019a029c82884471d1a291445287e504de09cc123820d0192008c00b802500da37ec01c8215015e3fbc3c588531016291c0bc91251f59291e1a1828504820792522c0d11475290620785d1211928ee3c28873081e17446fd8e8d146b00e40574a3188fe09cc516c9dd107d28a620789f28ddf1a6c34b854a88eb11d4208840b0a3a146c377849d11e5289620d8417143f1a6c34b8540942f0b3c32f85a68ddf10ec377844b089e41cc20d8417099a150c0cf8f008ddf285c37784410892112c23a844d081e106c20f84170876418c82f906520ce110c73c819f0a8e150c38e84cf143e032406882471bce00e4057878b10a621e43f385d10e7609ba50fccff1a02005c012805f00da01dc6f382dd007202bc3c5878510a6229443c877d0ba2173c04586d50ad2083410a9047143e3f72511c0390115287e14b81ea942f1124227843b1df51bbe21d86ee93cf13740d646ef8dde279c224844d089e106c20b8efb142641923d8c8810f611efe259851a824305940b381210f7e063a509c19f14171c542a346ef93ce11342278a0a8dc71b8c3778660941f09743134a0b8836106420b84cd0a821c545058079222e0fe483d4a0b88763c12503c6ab09e1000e43888791146214c3d5878b000527ce4f980ae93cf10ec4f34a03896e04324ffc14f096e039c02d810c93fb174486780b093f30e7c1d382dc93eb0a0c140803493e7433c2e849ef842a071a4f4c9cf2189279e225907293cb083413949e18d9e17424eec8530fcd276e0cf854291e7011447949d78052006c22280b893a7016c21d84bd0795273e0cc819d05b927360fb90bc9393010405990cf0b9d271642988788a9310fc05c43cf80ba0f3a2a2c549084615124e1c425085a150a305c6130c1610ca2c8c697070a1642391c6970e4526e60288405079d26d6182822492bf257c547497d81121e3e3c788a30ef50dbe4be836f225e29924d8c2c9058a06924d6c2d905a6069241bc837082926ae40d883a934f01140578479134b1e3440688409347232408548f7861a05e447b477f91261dfa4cdc791132b229443949918e5206324c6c74909e1262633e892a862f09dc0ad8316930709dc18b48af916222ba4bec36f141d25ee27d818902c5256e06f8162922b23940574003815a000c0b1481b914a206a47dc16321aa1e0a479c0ad078223963c6880d1045238e259810c91bb20a4449879291a711cc06d48c581fa0a4a400c8b110011a9634686a4917b0e1c12e47f5840616a2356c029003222f21acc37b13050b7e0c49072844f2374149418d822e0634113894f1291089e0c6811705fa089c340890b151e1a7417e8431084e029c01680210d2e1aec1bf872304c6260c310820311ca445c1ff8224844f0b7c0c6811706aa00641a9802b03da0bf4113822084cf1a548a342278862109c16982db0402080c31082630d3a451c547418d85be045c015801906b20bf41aa8353031a18c431b85e303da0364113418d85be0d641a98355022e0bf4218842f084e00b40158019031a1b9c37c85e303da088416782d305b6080410186270ace1c8c33084c90352150a0c6c2df06b20d4c1a4811705fa099c1938431084e18e41cd80d9044608940e081f105b6080410186270d761c8c29181ab03521fd413b818d0d5a23ca3fac9b504ea1ab20c6c2770fea06343568914831b09dc1b8815b03191fd646286ad8cd6234a0c6c68d05e6046c0c64359822e253c356835905a60e2c3fa48cb899a150a3fac1ad22321dde0aa81ac86b3045c4a786ad0d761a5c13382df0862) (ReplayFast.packedGroup 6 0xfc402280ad08f51e06406878096cb130409984ec815b20ec3c280ac95370fd423d4a8ba0ae153482a4a738d021bfa526c3b3087612bc02e83ca83df018c51141e78582191c87487f6803b07bc00e81e690ef140c33047b38ed61eca3ffc2c1102e1ffa3d6c8a50f5906361d984350795000e43b818d0006115477b4a478efa1e16452878492670edc2194411876601741e6418d800621dc0c6845108aa3c7a0c6c12101ae000c22a845310ee10445238121088e10dc2808933147614640cb81a90d063da437f85c70e36150426d8a4d072a06342198a51940228643988a10949b38bc0bc8ed0948f38b40bc817b1d9e3aec43cc0a9032e2942208c12101ae10423d5c5010a311046001845510ee3c94090800308aa114c43b8f27148e06040cb8411081e10dc2808a3b0a321b3c2e8887110f2228c42987ab0f1602c42598e1f12b63872523c447126710dc28089331475282e0c98a5093fb1b143914881a20609ca43bc0d3024121ce5b28b5d0e622d9a404d10304dd1fa638b825b0c451e76826851c864309fc1c183208f1b19642e385a90c4d102e13f832082cb198454383b908650486001844920aa000c090844908aa3c5a090c0cd0006114422481210302067c0c98fb11d2605e4208840d01621e0c45187ab02ca0c34817412180062a6c053845108920344090840b1ade05e40bd8db114a23672205c40b014e1e34749817902f63ec45288f708f1b029c3f484470a0229343778a690f3a1e323f4ce9702f205ec7da8a511ee91e76223840f0daa1744525887b0f3a1f9e40687e88f3b31bc053826f04e6091c1068215019239640118017004a01dc03a816d05ba3924120817703ca0a6c71d478d9d3605e40bd8fb88817111c06883950f3a0ce41ca840b1d26292c84f440b888e293474d8a4b21550486068800308922a6c22881211ade3804702844701a210442078a4d1c121b544fe4121800604842248451213a112454d80a7088e10442058501149a1bbc4048d3d1d2e00e4058878b0f1a214c40687e71016208c1378273048e083410a80c91ff2005c0128a470d9e11d483683f3078615a454548098892029c223840f1416292c2e8887310ee229444087e5101209bc1398247041a08540648a731cb1282e0318449014e111c208840b0d9e1b5474d8d47007202c423a878b0f0a41c442988a507e61f9c3be8767011609bc8788569041a091c7fe8a0b0191048600180a7153603441ca84510892111c090879d9c0229347044121871e0e4c1c684510892104488c8e93213e292c01c80b10d9e0cb43c187850f0e228c45288930f561df43ce81211f62141c28d9125035a127406e80e70266040c7b84121889211446978d2b00c61154208840d024144661ca8449088e10442058501149a1bbc8558e9b1a8e292c01c80b10d9e1e3423a880d20e2208c1f983c1093a146a54dc0a708a611442248e992142067c88c817902f62a6a88cc40f0892114c8548e99088e1144850819f01a2381c01c80af0f16214c43c85cf0ad21e1c449879d0f0a22943be878311461eac3f38a4b014e44641378273048e083410a80c914163fea88ec4910cc1446622884530892018c6a08d4508aa1044206838d07260cb41c78337223204860908211010e04cc0d651199f6e44940d68a9b01ba04cc080488b9116191a886c05301ce044a885cdb1061a374a84cc02503d13ee67bc8a511f712a6e7db8a511eed24ce28c868312651e6e43988a51075000e001904e88eb10ec23a408f914a1e6a046c08f00020232001c0031536422c22c8f0c88eb0ecc23a8516a11b12ec2558a869f5312bc28b4475897612ac54b400388ea10dc53b80029ed318b438a848909b21502787c1071d8f224c3ce4eb18402097a54dc0d308e90c7e13f831e88eb000c367847515363ac48408459019a3c22758c44314752a6e225844f08ea000c3678443147603347854a9788662a1e2e385c50cc111d6001847514ee420c367841108963a24549850715363ea4058878311461eac5438f6909661482543c411081a037c543816695271b3c28e4a778d9e28ee280851c88eb28ec841844d089e10ec20f8447081611d47878e8d212e418c0cf80d1008a29346fd80af21320fdc3c5878d072a214c40687e7104609bc13983c3048e083410a856901923fbc505c017004a2a2a23ac44d089e106c00186cf088e1b5423a8f111e26282c38a81a90a82146c52ec4db0eb111d600186d5089a148c20d841f0d9e111c0cf80d114ba2a4c01c8475015e0ce40bc817b0f16146c42987e704de091c064802302da29da549ce9114163a3a23ac447089a148c00186d5033e297420880b10f1a20344208447033e000c36a86cf08ea293484a4a8b848207a223ac44d0876106c83283f708ea11fa541c3b300a210141e64a3b9506420a001c003209d24ce2808a4d1266151a001ca3b01ae000a536cdf9042a3fb2001c003210529a638e85469477000c54b8a8b01b228ec45287e514d209bc846824b1d6239945258dd094d3000c54b8a8b01b2423476384591526116c5348447072a0cac536862d149a06840cb8241063a2dea763c003152e2a2c06c8a3b114a1f947638003152e2a2c846845b14d20e54536862d21c3090456c508d9e1e389c5258d82951742147438a8b145205e40bd80451f4e3d9c4ff905ca0a3))) (q (q (ReplayFast.packedGroup 6 0xaa28ebc3db048e164c31051658b7206cc8b24cff893a0ef467f810e822b04540e351d590ee19842e18432a3a7132c24d51d180b6280a208c43d082146c622c91b0a39f00bc0f444118b0610428e6c215236f46dc0f748dd87b6237486e4115850a043e08a801b021d472e10a91c9946a291c51151bd888216042bd91bca38f1b9433051c5832603228e1c43d0af215fc1e388770a3e177421951c18a1e19828dfc06300721e0c3c388250efe444c1ed81ef07860f042ab81f70b2e19cc43488350ae924ce37b86e510ee24cc33051bd90ee147428c86e5060546ee1c0880ca30b05d48c251b9a1e246de5238a34a36b1e448d9c785146946c60c480bca26f01742c1913689270f341e584330af215fc249850b0cc146be3758660a35b1bc42f948a98f161e0c3b590d7115146ae02181b30166437c42d51a9a3361e443c280b0a34f1e0c05951a580ba160c1e851a38ebe1d7435d8726a3430e143638726a33f157c2d3519d8aea214c3fc519b849643728ccca69081e08aa8cbc45b04ae29a28cac417084a17da160c86b058145a622d9168a3271ec420a514fa29e0f020a9c4a7096a19820a3c153028d46464128818a31f20941ed518d887a15fc2fd868307a1462e0298112a3131c542a0412b824e04ac01a5187a1ae02f28c2c0df02c5460e07e8086a30306543cec79d02e145fe06190d1045544ce02b8443226545f6106826ca2f715ac47d5179836608aa879c46b21e545de02381cf020e15a424e83d0a2eb01cc01a5173899a0f928b8c24b22de1e4405f516f8fb6027c2d9824b0fee004c11550f5a29e0f0a4e4c24b21ea27228b6c3f3078145ae11587e1106d45a603090f6a2cf2144434516584ae08aa8b1c783016145862c9915f89820f7a8aec1bd006916162be85850cc1456e0c587fea2b319ec8abc55f0b11191e40a8646a2a301648a8511781be059a876c0e702d9432601c80b2a17b10ec826c05b097a0f427b4c4fb1135053603080bc8287050c0a682dc9537119c1f34a6980c202fa509c46900f203224f4c5030a0a15f433049cd815e000405f49c98b6625ee125822c91f706ec16048f38d8e0e1418f48c184aa4372005c1891116002c05e48bb8b5e095430348b18a0211ac2a348ab80c21e0c86b80be915302fc006822a83f306ec3fc41f383f207cc136479d84fe1e723c6c0a713d1194e329878c914b027447948a3813a27223b3c0450ecd049634d81249137010447d489388922a6a448c3ad1ed11fa623787e8911f11bc509488d88d629a2445c0a112f5221e34889cc90fb1a5c460486388ca445a114c0a3045108be051822e90c31a4485e45998d2216622cdc6910b35165e348859687830eb41e04231814608c2116c0a30459216e05190ec878b0eb41e243c3875a0f0a262c6930989205e34990c88d431a3435046a38d1a1a8a385c68f0e151c36347870c8e131a3c38443df875e0f7a0b4c0a102d10586050816082cf02840b343d7875e0f5a1eec3af07b90f6e1d783da82c702840b140c1813e0302148c27505210a5613a82948187027c06140bd813e02f21ecc3af07b102c604e80b081670274059480d84fe41323bac8170ee91f5e40b87d68f53205c3d447c191361f023b1c89b0ec51db6406876c8fc320343f047cf901a1f3a3dac80d0f691e5e40687968fef22943fb4015914a00523e4c8a50f91038e42d80e2909f216c427484790b6211a3ddc85b0f7506ee44381ba90a7221c43148519156222a421c8ab115120d645588608f6f22ac3db477991621de2035c8b100d51ef645887bc9067214c45d480b90a6202a3b2c8930ec920a644988288f87228c3e1476191461d82418c8a310f920be45188508c8f224432347fb911e191a3fcc88d0c8d123e421848e882b20cc20a47f7906210523e2c83508291f0e417841485831fec16047c18ff20b023ccc7f7058106ee3e181ba8ef31f040dd47758f8a06ea071c79901c501ae3ba806a8ec71de403540158ec600523b6c76d00291da63b480148ecb1d9400a47618ec2005286ec455013e43728a5c051079926e61d989b88a9302942a447f58d321fd2131c69704c50f3e1d983ce92831d344a051258152449259ec2f1167905be054816e82d702a40b54171815205c20b9c0a902e50fb61da83ec87cb0ed41f250c5814e4312064c0a701911c7e34b871e864b09fc192432384fe0c8a393c6970e4d1c8634b872082db02a40b6449b876e126a05cc0a501710f2e1d983ca8e4b1a5c39240f1850603c2154c27d055116a634c85a88b4b1a642d250c18d3243022d3c6990b4d16ae34c85aa87d70ed41f543e7876a0f9a2b3c3b90acd0f261d983c887a30ecc1e843cd87660f3226bc69b09ad285e1d9914a8caf195c50b49d38766274a8aac74f129d045e3948116a1870ecc8615153893a146247dc09d02ea037c47d80b2a2a30b740a6829b0215453e40d877ca29b141c520514b80ba10ec25d858507a1451e233843290ef141443b5143876a0fe44e94a4188762902465c4651195282e0538a0aa27b105c2118518a2731b3c28d488390a6220a89bc43b22670ecc25783d0a25f02742d989c8a2331c1430350e988da14044ed4fb980a210ec1d984af080a0f2a7b4c0450ade1d9a717c06f00e20b7270fc5af0c0d387636785690ba934be23585010a8534ae88a85ce815b) (ReplayFast.packedGroup 6 0x10b421193118d321a5c30e530f807a4c36030808aa61705e4058530980f60fa2983c7e50f0a49e2981ccf91982323c6a5930319494c1602c810a8ecf0eb43b3527f84de04844ee927ea607037c0bb9301a3da4bfe869888aa5fb38bc04d43e189ae0f8427952fb88c218b424452f98b5e11343e15187a30e1e0a29dc181098214ea97bc1810a854bd606c8dc4a5e71e0c05752e381a63b72970c0d51b89494e72e923f808a02ba290c3f707e2148289cc0a324a514867f6924b1b89090e21b8441088610ec7fb90051cba3f8c89c8521086e3fdc121900908763f8c2218e5d008a0fdc1f88dc51fda492c7ff8cd18a9a1efe93d847c8a4310dc7fb8419089e112c2248edd1ffe3fb403c923f19a1090e21b8ff70836090c225844d08923ffc80392f51fd9090e220843b1fc6401421b8ff70836105c66883ef07ee0fc46e28fed00e6492c12183e707d23ffc37a87bf0a363d0c258852125c220ec23e4cd188763f8c2218e5d0882401421b91391fed333626d83e695bb1e1c88983c115b7127428d45a1889e0532121c4431cba10ec7f18fdb086e3fdc97185a11fda0fc412146d380d20f6a2d0c4431cba3f6c971843b1fc6011480280af0f0a20ec3c58883086e3fdc20c841719a6333c039886307d20f9c7ff85930996112c23e854d20120554369851b09e61b8437686ab0ea219843bb859d0b42273c8038edd0b5e095430246d3886e3fdc802843b1fc6110c72e80451fb602bc3c2883b089611f42a68787222620741d6809d19a2333424e851509b60f142b5856d15ba172c369883709ee214444b85fd048a2b6a56ec24515b94b86239854d25c24022290c3ad0f0a148428e844324f23972290ccd3199e108c27a850710ee0fa47c5859d01424bcc803451b8a36106c29052f5899a4622979c5af0fed4bc61258fd0a5df10047f143d980d20f62976c50d032e150a975c30d106e1f8411652e9934a11f28c0d18102d90a6614c810aa5cf1e2c3ca80af000202f2972c5b3045d4b8e0bd81791e86482c7c552e18dea0e9428d84db0eb21d7c3068632a2730114057878510761e1c889841b078211ec24e913914514b7e022927aa5bb018c1ec52db93560f023fcc04501651f4e3e987f8a5b307dc10c52d7919207922fec6670d3d17d62fa841d0bf94b5609f85530f531ea442e52d38a1a05ba968c11b027d1af635e86bf0865485e02d83f9242d4b3e126822ca59b0fc423c52cb88861462964c66b0d454b1e3588708918b19bc175833711894b1639792c386da0e62960c36b07314afe08d92bd81fa04f295dc36b124f1ce417686a1124e0e6295cc40f107a11ea95bc44f08f64a1c05f52b58b7e17e2959c6bb0e454ac621c8488a4d7027c0c484fb24d602f2957c501255b11ac21952ab90ee1b9428b52a9808602ba953c47b081e173a952d28111254a8e1c58726a543146429084f50d9e1f0c43885d0a53f10944e1c9c30a820e2c390529da2ce221a3f7c7d30fdd48f691e90eca25704f48958886a53710b42fb52998a0e146294bc42d0a314a5602980b8a527129425891e2a523141c0b8414982ae052416e518988d64622947d1870ef505763ed8785013a16cc3fb80b1015e0574002822ea3c317f42fb86bd23c1477628691dca51b170c2e08152a51712ac330528983660052943c79710811f3e3e7887aa50b1e0442052838de2145a0e5c1b303954a06414883ca4ff20fc23d527da19e02ba93dc9a5015d49e602080aea4ef435c3f152758496435c88090f724e700349264a97876a2a5a938c023013549be0f0810ea4db11544e4526b8f2e20da92ac68924a949a61e1882110461f343c0926783964996006808aa327464c0b350f587e600fc87a52638ad2430a87dd0fb039546468c883c2a1eb43c42b790f4a4c3012c2b783c4a4bf16cc3e1525d80d2115405e525b89a20f9a92cc8c909dd495e280896ca4ab078415352538b661fda918c4b724612a5e2338a96a4a30954060524f849649362d9822aa3fb05c48fe816ca49701cc1da83ff10c543de22d90f6a4930b9c350524784ae4372922c2d904bd490e28e85190d061af433052418d8e0e14390523f87de218a91ec38302e148ee288850f247315e42bf866083cf0dd40fe859503cd48de302923591061e52919c4af24630fe41e5522f8ade48b62d785cea457140422085190a3a12c425290298dca478c81452298d02162217cc2f90551489e1de8a04a44b039c0b8522388da10ca910c43302e21b2418f4ad78a02145a121c24315ad075e0eb8034a43f0f6c1ee84510989487603a807705b9486e27e84ff0946486642387faa42f10f490ac4b70795484e01281eaa1e72a1c87952118b6608bc86f80b0a41f434406051f1876a47c2898c04d2261483603e82dc92b7256c05e520b81ce4826026920789660544086520587060c7a901c4c9093548062df90f3815243ca8ffc51f02e247f61c1880ca3f7160c85e51f980c202228fbd1e7016547d612581b321b50c3e187831303cd03d60d981c701ea1d928f9c445046e015405c51f18b7e451a8f7c189113547968f290dca3db11640c480c083a702a4073810b03a600d28f5c10b0d160432190c6c1064147a605791e791ca0f0a8f2c7910f0a02ba8f1c5c323c3170433051df8d120ab28eec19702d9476e06f8175111547660f281e90b02)) (q (ReplayFast.packedGroup 6 0x4e828afc59322be150aa25c255221151260399140a40f0544903530184aa4c02a23c83921ae20ec3ed824b24e749cc9df47dd8f961f72a22ca470119510e26690e8a88310cc7eec3b71fb947fe22180e70a0e47fc876543f846e17ea9d4d3a9112550f601e943b842a4f1aa1cc7b10ef550de03c8862a34b10f48d25233887648ca873d0e7038d43ee87d83c2a86b0854030803d2376022aa19c21527910f661f983d8a863015c2579394a85f133427651f588b202f28ddc77b21ae1df43ed91f4a1b7092c86d5183a306073a312c34f2375187e31284250c3d1396a1084e5249150b622280b8a327028418685b9232550ae073816aa2bb0ed403e915c8c37133c2a146178c2e186c21942f98d6a1b620a0c52902810426345810905f10bc633382f10d4150a640888990d49509e17686a4a84b12cc15451238692448aa11c12d03492006273810a8fd720043f547698f9a1da2a10c66b0521507e17a941d8d0a0a9a4c1c6b51305506e1c48724a8331cbc385c6b10e150e061c08622a82f02a41a79122922706244895415a20243541168229082600440b3520f88b6483c8b253d588b64f52472c045015e239493049278cca249aa09c20d07de026aa08c6f50a39280e00c802914052a3e35c870a8d3b1a7454749a5a62a26940585407a80e058aa07c06500ce1f028ccc78321ae1e2c3b59198a81b1ff409f411d85f60aa2070c11d01c1502e17d867f054d1ec622a87b0a8130d5c28f4a4582f20c3405983410f1329143c440e182360384a03c40d0179501645787d0a8071dfc04354018dfa17e248bc24b277e0304006815b04511d2e180874b122d440e13791030165222e38c81a10a8d030e0c4888b21a6030a903c04d24e2481a9ffca2d04dd4ff613682e904dd4fee0d9885a94bb1bd452e9342a7f31bec33053f78a02117c2a353f5842a09ca070c0e10236058a9f9c07900694fc628e851908661bec37484ad1fb94fbe26885a305b94fb68b4825527c94fae1958329020d4fa69df933fa1ae4cfa9b0c45926c14f9e12593bf27cb49dc13653dd80aa4f729f1c661150e0ee495753e1849609b29efc42b0c4d4f7611980b8a59f16e496753db8dc219829e3c06307ea4f1c44940f5814603d229cc079107e14e444184130c0545ce2329172a7ab4f5405f5385899a4e124a2ca6903ea018405e80390112046c1ba8944a7b310ac01a528fa51e02229ebc37f08da1c925edc73517b5426600b9098a7ab1e544418606a7a7009488f83e8a7a3114c9ce53cf8fc222121fec45d07fa4f3603983e8a797157c2d253c9889e018423d93c7a50a022a882c255220a02c29e2c0eb032205b29e1c3a506c54f0610d81bd03c94efe12580bea77b16042bd86608a7311a441f8839110620bc29c85370302130406483ed048e164c30453bb874a18da9dcc44d089641da94dc41b25354ede0fb93b58aae16629d9c46f00f216741f453b1889a11f297bc45525ed4ebe21c86fd0bf64eb628e85810af621da2dbc5af0b6e46728ebc5bf08824abc4fe8432916b22d438547b180d2435c41291d7017d105605085b3061a10543e287b10ed6059c00892e4a757175c2ef8b36a7531e6c2e753a7807e0fdc1e053a5808a0f029d1c5570b62459c43052f7904a435c03483d9017a130497b53a1886e12229cfc441085a176428f539d80c60f6a2e6c6cf0b994e6e87188c490c70ed41fc8862a7330ed443153978a024a0e2209282a57b0b9495e41418246205a09dc141056604ea906c07b24194e5621f83caa72701040599391934a4c529c7c2d904494e3622e845f09ad2de61868b78a71714045205389a1464e1e1f89090a70b14042328540928b0bbc4a2538382f2002a9c0c05707a14dfe943847c824b0494275537d80c60fcc044537b8916128a3f7c7ef0529451e1da914692af08444ab537980f211a41f3537787ee38429bac1eb04794dce1fc83c8a6e3005c909536f889a11ea9b6c43b07a14a06940847aa6d7141c965520582e248140b6536980b204449b3c02f03d54d96260936388aa0f629b0c18902994d7e0bd80b2a6bb10ec1e4535b8dee1bb485b53598dfa1bec2c353578cd21a829aacedd1e0215bc7924b73888602e256ac58515a701741e84ad195a62dcc568832915a92dce569832b065e2dca9a9c061251e022a9a8c09d089e1f0c2d98f91207247bc7a7532f84fa0a0c4744b7181be0104997816695a72b4c5b8833516f14d0662d8c750312315a5bec27f04fa4d025bbd351170e2ddc1948b7ca6a34d445bc833116e54d46196833716e14d3e69c83f11a494d3678681891f554d2e25e805b02254d261fb803f01114d1e22780be92fb01844be80bea68b310c1fb8d0ca31709f4141918aa6871bd428d5341874a1bd41ae533f907211ea99ec83908f94cee2b78e7e8017435486b845900154ce63c29337907611ea99ac62925694cce03080691ad947de02291f6a66304a401a532f8f621e24059532d8d321a5c313532b9ee60fc47b553299cba15bc75053278dda1a1c28d5325915e215205ac0b5048a013c06d5323889e0302061c06908aa030a990c9ab08f54c7e02483c095db11ec02492da95d32ba4576833116014c766d08f5f07ee3dca98dc42d083618a42f952498cd6492298ccf9f1e0239fc83991ef1ebd4c5e022891507814c56224847aa627) (q (ReplayFast.packedGroup 6 0x20ec41c899510361fdc41285d1274e1234359929d2739526614e9368a92f08340f454958ce642fe85f886110ce217a922c2d52489524e438800529234404926519389f6464a497c92f0431523e13e828103d5425e2268449212d523613e82810ca2197c2c381ea828b01340a280e50219522e10e821b05b95226872885b0ad206bca43c1e903d60a7412054838b5e0ad28c7c8390002463a95cc7df009615bc88992b91a5533962dc8ce4a8d700bc0f25467853a043a64cc4691931518e4e290e4a8b700fc10a856f0395513e7fb922f2149502614e9054a73f16bc44189dd138a09342e886070c0a09b413793fd151e501496c51ff87e23a2a8eac24d0c0d473e84283f31c09443688684430a0e51e4a0491fe99ef33dc37086ed06064daa8e0c4b323fd2a7e2d98a9ea1bf4be441c4a9f953e33d2787c2b510712a7e54f91789b23039c9824cfb8a0e05ba67bc44319710ad605082b499eb15bc2e74cf1a48610ca672c24d0c09337684183f31c053366221946a99ab32e428c86fb10ed32fe65c86ed10ed32e628e851b096221da65ac5072449078e053806d009e27d20ebc1e303ad32ce00d91ce995b09f414081ec9957106c21685f899331a6434d807907d932360c9816e984311042fa939f0bf527be0bc817b1b21229e22684491bf91ee6224844b1bed1e860228763a4f611ea36bc69907d9191622091d48c7f4e64705434d888217cc1a0c42d0a2d0cfe20b944e867b114c96e42b988960ad627d87c2855f0a0c13f817080d701ac64641cd87e211ea035c0d300d6110413d8277008a02bc3c587830ed643540e69055193232e40bc8167082632d20e6c045015e1e2c40581cd19ee1bc4367827704ea32ac1a0833f02f60e545058cac839b0114057878321aa110413d8277039a437c2098cf728ca32fc0bc8166839b0114057827b0f0643543c5880b0882337415c8645056a18fc13b82750b92073466a8341067a0e5436b88a70f7a51941578cb2856f0fc498a42af82ce058427d818e839b0114057844119aa05e4a328add01a20fdc60e406b8dfa0d3411a83270882337413d827704f201141d6809d015e1e2c3c1876b21aa1d8402f89ef21be08a4a368413048e331c0e6806b02ce32fa0e6c27b04ee350465c90c5030205a2035c045075a027413c827b015e1e0c3b082b9055e0adc56e83f707e21d8c03587b90f4204fc6108045015e2b7412383ad013a09e413d87830ec2017c3c38ec721aa09dc13a81cd077a04140be81690a3a060421180c893df0114057878b0f9a03444f74cc78dfa1104a3249ef998e27bc611434d869a32323c4c0b30f120cf21a6c0d3069a34ca662c511238130860688c20869b0d341fb80d118810d361a685690ecd245648a83c4869b0114a438441069a4154057878b0ed6202c64c8cab0bf616b465ad46719b132665058c9d28b605ec787434da90e1104022834d193202bc3c587850ed6202c41d8cab0bf616b42df946719ca4dbc1fb80d1184532ae13b82750d9e1bc41a0833f02f20e546624c9984f609e402283ad013a32d491f878b0f061dac86a876100be326466a827704f2216c114948319f5326613d82770302067c0b484fb19e90d36220827704ea01142838193141605b4018834d015e1e2c3b5880b193205eca318f0e993311040538c9928ce51b42d68cab08de10ca1a6c507032605b4018948708820d340538045247e1e1c889851d0a32176424e8433078211a41f88cf0a90f110437e85fb085a1472a42c3c1135726ac23f5483848e431286fc27704f2011486f80aea8df106c21685fa99d30fbc9cc434d869a17d4367827704f209d402284410de217dc2d680af0f161dac405822f19aa51bc674434d8bea09dc13a8b75069a2dea420c7e11081520697480b2a8ff0de440642a78d120a9aa3ec64b0cb21632a34c44128431bf451d511988ae44629afc04507e251a498a4c8d99ba323287dc04b21f549ae22c926a939b113c4e6520f84ae483a8f7c4fb23dd2dc60ba8b70a57f0b9495f52bb8cca4aea936c06924d927be01e89ee87b311541ec44e585ce13923bcc04926bd038e13d80e28eeb09e43ba41bb84f206ea247c2790ef10ec61d8848ea8330b9ca1053c1809e4f02547c36d28311b4e22a86d286e70dcc54752c985ce4b22901c509240551ee2219256a463016c9184d2b9a560f0a0d1c46d03460e24064547988864a52a3bc44327b9507e1a9941ea72b015c9ca5381887e4e02a3ac67b1255513e21285f899bb513c66e41cd808a0732a39d46908f550062209400a8e31d843bd808aa8df0e5419f546d8b72519aa35c507228d437e86f822ea8d326ac1e1546784ee09e411754658a0e1472a31c49d06821b3c28f545b8a0e454a787c04504f609d478787f8a89f0114a2d90df015d07fe37e944e839b02bc3c587cd0399074e03983ff22620ed402680a901ce00d40ff81d2a8c31d943c9545f832a50ac1bc81ac929b1a242c341d3809a039c0a5809b02160bdc0e982208533253430e414382860a62a2ec3ff2261073613c827500860732a2dc27704f2092c1144f0f9e1e1e1aa2cd1532749515e1d688a4a42b016c90a476d889e0eb404f827b04f201841fb803f08f61db4420454980ae15224f7c27904ea27baa2ac5052471514e0319348a8a311241fa939ca89f141c28f544d88be) (ReplayFast.packedGroup 6 0x38c3fd41f984f207e23e9c07507e64c5c24e804500c602249ed882521aa1864055809d075a3ddc84f849f01ee04d407d81af1a8235142b4820d1a7640d400d94d31f6e0c3c94e816689ef009430c80d10b6e01d402280af0f162714703922f186e30cc1d68df50f06027427b41bb83f606ea27bc5af08a6530491685d10d6615b42b58dd3110627741268ce5273e09b49fe92d909ee1f4a012c02500ea16dc068861910c934fe0a7851b035a507c08743db8a0e3232012cd3f004a053c2ff86190006420a08cc0e509ad000e03a8045015e1e1c3bf8783104a016407980ab013a0eb41f9806327b61d9c98b8089041a085c2b4849d26d2521c14e81af00061d841ed81192255238e0a788e2804b034430c91cf1c0601d402280af0f0e017c01280170efe034430c80ab19ba1d9c98b8a230ad212741068d3aa39f01d402280af0f0e1dfc0688619239e0834701908327b70fcc0f751cf81a2186466e86191ee6473c12380750b6e4c5c24e87670ad615b42b480451a7e186424f93daa94b0d540d653db815e1e1c3bf878b0ed602ac8418d371a6640c403181ef0b6649341168089042e08440d781351a760c3c00d94d31f65473e03a846f0c32536c06491bf8302064c7fc509fa94a02227fccf73213a3da47d94d3f81a218647014d3b83d207ac12083570a35219666e93db0ecd1fa622882b48b6f034430c8075239e381484287e92152011422991b91a7e34ec04e83ad146a4c5c43287830f0e127c250882522264f4419e83c30aae13042db857521d21f0c42f909f09f22222432c045237228d498b87830f0e209488993d1067a0f0c2ab86730aea1dc63b888648fd342148dc8ff900c6011404e83ad0bfe02bc98b87830f0e1274412877f222607bc04483c3237e083410881330ad219cc2288003217e0f74245811f098a213442985750ab21d8407b87e8a9db49f491654eb8f16220c67254e9877206fc01a549984fa04429edc56f1fed0a5e14b82dca6ef226c7d3531d840e16aa635c61921451fa6a4c8f748c3301d463583f707de011404e83bb075a0344a74807908d20fa49cc859326ee02bc3c587830f0a220c86a883b0c321fa28c2c6cf22511fa67098e0b089a16bc97c93db2761186623483ef00f20f9c268939907d2326470585a3268a112c23e854d1c2a27e48c286190c221fa43ae518587de11a403c83e90b464e647058c9914261e340c08193034e1aac6da84f309f64614259931ca6ef03449bb54e998d60fdc1f880d11bf1539e22694d6a9c70fc41fb8df8a7b71494301537b82a2519a93dc151096613ca84bd27b26291fa626584d108d201e426f86ab0d4e0fa454385a30fd20b72635c07518d6011456dc0af0f0a20ec98b847b14521b3c56d4fef865a09ba635c07501a24dec9ed8c6b212e01142ff8e11015e1e0c3c388250efe444c9d283c30ce6538c7f7537b80ea4dec63593daa9cb3dfc0ba8fc0a7b701149ed4c6b88d201e43d0844b18d642ba9bdc07526f6425e84b87a0a6f701d40688e110bfe070402280af262e1e0c3c388250efe444c1e1867326f64242a71d1b9212152b617a82dca7b702bc3c2883b29594d6e9ad93da80eb033403a54e188ae0ad2a6fc5011119537618692cea9b711b40cf80c880eb01d474a54d78b5e181215cc0a10b660ae203ac0cd00e9534634d86970a8952d612685b9036645aa03ac07507ee5342a51c7f710fd526e03c8c6aa4bf028c92f548380c6528a635c4cd033e15141f68619019101d6a688ea129ae01d403b807929061134224844b00063a247478c6b18ce067c280888d29b5520e02f847b1072008ca698079075a52d4a4d9482a96b00fc23d883b10360f0c2b593a70ce620fc44189dd0fb6265441c83ad293652d47478c690c8e3992a5ac47b107a1dfc01f883b10360f0c2b593a70ce620e4412883f110627743ed8995075a4b74a5184c10d26191c8748e68a937534c2ff949aa94700fca5a808aa93700fc23d883b10360f0c63e8c791d163934a5180a12935535ea6b844d0892112ca6e8e9f28863a3aa6ec44b0892111c74e819f21d2140437780c9099a133c44682590006319ca6dc14905ba0e840d654d993f206b2a6bc47b1076206c9d3849d132a39aca629128a96b4b741ed9453023e52d22dac5b50b6d53563a38262a9a7064c89254d181a235caa67c689055153361bd83a898ef1a542784c7598ee31d44e754cb809238faa41ce4d29063a8aa64d41d021d531e1bd825e8ba70f0c88a85d2a53b103427f929d07b55316367851aa987216c3ec94a6a98316bc22987c2a4cb16bc22987f6a1f700fc3ef856f042a208c87d878124c952de1bf8724895312a4a5b54678966519a4f0c4430a0e278428f53e38dc21bb49f154bf8dea08f2a5ec6c9064552ee28b84db0ea952e62d183ec8c8f51b432354b781d2480aa5ac81711be221aa59c357021d3fbe9bd8feea96306fc2b354a380c6528aa57cce50b260fa2a56d36f216952ae2649188a6f71124031939d0116084485f5219891648649bd54a98b5e1742a53c24d04dd529607b8760a947112401f883b107220f440d88250efe4e9c1e1939d25ba022c33981f709164e8aa50c2f1293f21ac44e46478b5e028c12692cf0f86174413793fd0c0e1ad4196848d0c8e4b12a4ec0a10571526e2b5856d007e0eb44498449278e))))) (q (q (q (ReplayFast.packedGroup 6 0x553a0b5c43d07660a0414180a7006a01e402f806d059e0b3416182d1019a30546338c5f07ea00f410a83af0146022c3be87c9039605ac2b4904d18b105ae16782cd05860b440b58c5b18be037c94455638496337aaadd55b00a255020b5c27f0506064c0b5555f84fe09f437e8360aab7354caad955eaac30a2c595555f80ae31ea3ecc7d904d9557610a824d1651556e02e8037015e1e1c3bf955d2ab607be6908ccf042a07baaadc3f92ab555761f7955b80ba00dc057878b0f9a10f425783c9199e15a410a81cb19bd01b6053806caab34adc0008d4495bb011456e80aeaaaf029c23982cf059a0b0c168945b1a4234341fa806d251d49de93b826aaaab01849df555387e24ae2aa8c24b153d3326617821519915526aa48cceaa9f08940f5554980ae08dcaa4518b897a462aaa6c27f050605aaaa5c83927615526140827d0b0607b2aa3c057246544fe1fb913eaa8b11048f855438e2a1d6aaa0c2cf059a0b0c168928ea2eb0a0414183b522e9549e259954080db01b4a935541809a0544a4c553f8ce20be2a16c239285954f628382aea19f433c91640098012003c97c553b80ba48caa9cc6890cc154de196822ca323464496e502980720ec2254c4b309522b5c37b9028aa6b0fbc52649c3884a13244e1553380720224523927889f313e42625531907620f43c2881b0efe43249d380fb28a554be378844125270d3494985f28b9b15a42e654558a065152a96c3f520d554ae8f194f4aa5315a40e55527876601444fa5525808602ca3d9c7b3222d3c3e2dc8f0eaa4725bc0e2897eaa43010c0208f3caa3f0fc48494c618caa163262fcc6118be0b728ffd1ff1d295476226844b1d3d546e277850309ad546634d84eeaa2f1404a88c4412a215456378875aaa2712cc94155118de21472a87c5b9052d4fe637493f895e32bc4580872f160503a625680e90219365e220851893df27bc6d581751b2d543637e80e2a8b310dc8d3881928b1542e28088ca8633065418c8cfaaa1312cc9a15507886e141c4b64c2187860f042b4849d184154169259090a59b112496655039036540607d83c0a9ff01cc1ff809b125613caa56c45d295953f6186822ea34f117c8d3422f881a103c0b3c167002208ba4d3c54d134d53ee2268f22a9f301146a24c9d8b723272a7bc0e7021526ae4d583c2a9eb1bf422085faa8bb1bf461048df80e651720a0c6d326c6497486e81fd10c2237c0a054f386fe188aa4cc283293132760228c9ca9e309f414081e4a9df060492e54c188ba5302a64c563086553061fd93a0a95b0fec244548984fa52b2a43d48721120fcc704548787e20fdc6ff545b9a6a0fc4690544f87f60fa2a22c6d52951510ea738883281320fc9b753ef88961e8223bc54d08ed4e7e70a936987e6425296dc197119535066a085d4a53b01cc1f5528f988e310c16e527d886e1472939d05b02f63e0a90dc061251d47a634b861ea39f3b240ba8eb2a1bf437c9b751bf829e12cca6480e2a2a3039c8a851a78a024bda8b3ca35148e47e2895c56923d143ee1f88fec9b231a5434b875c9a8b113c3b14d41808a49f269dc4670ebe1d6c3558717241a0f9c9f783e89a6f48349cc4cff89c61d7a64ec45b18d7095c454c8a9015d2196057878b0f061dac86b9272908b1adc8b3480da5b611ea3fdc80d11e61d6a3e9d2a303591e8e1868179282a469a323c81b28b1186628b830389620c0a2dbc68f0d22180a299c29d1b210ec62268762822b003408a429782ea53848d34259842a511495440eb861a505203ac2011369000e03a804518d602bc3c589c504b216bc2ff80eb0ed627743c180030c3202ac1d6944f1ee6016414b824704da08342db429780f2284ca6d8193213a53847d9425998d601d402280af0c32034400180eb1c061e2c3b587cd193201e41da80a71a6a42947b9814f0762091c12d8259206216cca2d822d04563fdc0d78059006a039407382dd1f660c3482a83a1052e06b21d8c045015e1e1c8898469214a526c84e814f1a6a1e0c86a878b0f9a01e40538a130302064c7d984fb07623fdc02c82970b4645741f483ed01ba13640b49031021e0c34a0443b1a1f6498410a8cfe852f053c64c89cf05360616259810e81d701d40228c6b015e1e2c4ee80eb0c32000c44185af138a17443678185048e09bc1c685ff0c66510c84e84572232181c85387010eb50616079864681d718648528c6b00ea0114057861901a2000c70180f30f161f3464c84690c8e091c12d82592062516c7fb949b237e427402280af0f161dac2d9822d061208ac0dc81b7002234cc69b8d3501e627744e2881d0f060eb42e785d104de4ff42b686cf065a0e3482a80eb1f663fe415a84fb0a660614187849f076103ae0b5835d01d60a5a323c0791426536c8df45b7a91240c227bc4b307c1038e259851a804b0de41a4880c8007186484184f700ea01142db80af0f0e1dfc3c18619004a0fcc87a806327b61d9c98b8089042e15b409980e301e6191c22980031ff5191e41292dd03f3122c08f813d0f46211425140e38b6e01d427b83f30ece15ac2b68045015e1e1c3bf93db0422085c98b90f50f06186401283ad01c61f4c7fd40e3815e1e1c3bf806301121e0c412878b0ed6220c4ee89c5013a16bc22994c10ba24f4419e848d0d661a4408f864703f2427c3b08c9d2436) (ReplayFast.packedGroup 6 0x90c6698ccf095e1bc428b94550791267e257899f2a5d4b8e9af83f71fc6455e1f79430a11b32ac28e499f8afe15e443b92828ac3157c1f445218ac21622249c99f1cba124c8028ce701ae03347fb8edd211a03546e280d71fee124c1f7852107ea3f8c7f69395218612d48ab9172a297157c0a94fd186124b3a4cfc99f1b8a3f4489fc0d11db93f464cf8dc5227e3fdc9718fe300a2090c978955907de0f2c7e89279097a3d0a7e8c493200a44fc7fb92e31fc6267c6e2824325e255641f7914b0ad21e2c4e290e51fa14b8e67380450a421d8a89fc99f25e921961258864933f124c0558081227e3f8c4cf928d8006036a89fc99f146a1e1441d808101563fdc06d8893286e3fb24cfca350f06435c67380d31dba018489f449389264b8c9a08493933e1e1441d8ff7092616fc803928d1fc614849b7528d892610b41218cd3199e4d1494683c90bba145a9a2c3ef092616fc8038ff7133e1e1441d936e89273fdc9a28fe327d23fb41fc93e91fda11941218cd3199e218c1d980170042124a9f4d3e907ea35429f4c99f0f0a20ec9afcce708f54d161219345076a11949af850108654d7e05280a72496036a9a2cff7133e1e1441d8ce7039a3fb29a0cfd1133e1e0c86b8ce701b255546e24231a1a208c24cfd34126be3f8c9a2935f1fc60ecc0008005048602944cf8fd1200e216c3b5879521ee4f8e0668edca6bf01140248e5d28f63d0a9a2ce5d007235429a0c24319a6333c0578e5d014a033406a8a3b1dba371437286f10dfa1bdc7ee90091fb6267c1ca900704aa45a499ad2a50f294c0e06b8e5ca54b27741375247897a1eaa909c78321ae45a28fac50123121c5426493e3297544fe9df8fd0a1fb053ca17508d88f63c3ea238fd09d4f42346444d519f72371268ec2390de64cd2673cd511cba090c6738edd089e3fdc22c8fff08b6401c68e8447091203643158dc5200a29dc5254d5199ce3b7422780d71fed34766738edd08aa3fb422783fb1fed33ce0698ff699cf034c7fb84470892112c2268fed1ffe526c8034565840a15942d44cd7852605f43dd87f0999b0b9407e8294999305e40bd8ea6996f016414e81ec993717042b34c9589c63332644c3b308764aba640d0f7250e11fa63ac04f2426026a633c58300ba07a262fc4410de24cd262ec17901651f8624c812901e11ed603091f482cf1ed43f0816698af4a94a28415d8f0a02bc003815c8ef301e423483e8830b053c0c241638f5a058a0b5c2cf058608943bc406d80da05ac6864c3da6de20ec3b187db185f001442d49bd859e0b0c112877918f5267e2df92ae91d31bf428d426b84fa0a0c029810a82d705ac6a9806d0cbe194413588e90b1a23a42b482cf059a0b0c1688059268a4a3c1128c5d0ef2233463d935f1a4123a616782c311d208944de48f1848e536a474cccf009623a49a28c7b0ec6425c6a280af081e112c3c5876b11e2091c4cf8c8f1836352a4cfc99f1a3a332461794db00be4722478d17911e2309260dc19f142523a613e828300a623a24dec28104fa01640f54779850209f402a823703c909ae0b5806d0ef2306c89f82cf059a0b0c168826b187a26f46408c5f18ce315c62cd36f250e491a135c16b00da354c3bc8c1b227e03341358c7a9837306c0669345137b26f41d68c59189e30949b7844d014616e441d88390f86206c27a83c1093a4b2a62ccc75192a31646734c75875a11349b7883b1072206c86b83c1093a45a464380a30b721f0c27a92ca9837306c61e8c81182a315c62dc3f726de4a1c8b44c3d987a0fdc62e4c3d989e309464e8c16983726f41d682cf059a01e412f8a1329b6064c62d83f7183630546278c25187a543c60f4c5b98b602bc3c2883b08f64dbc2258d5098b7064c1d682cf059a0b0c1688c812a3a317c63a8c5b1e1e4dba3bcc16b1aa61de4aa083f718f6033462eccdf191e31662278b3980c24fa24dec03f0092306a4cfcc2f19924f246444919894242fa3bcc779227e09ae02280af0ec6351484b878b0f06112c6448cd70ed6435468e819f2a9a51a41354779808a55041fb93ef1a8a323c233877891e3085488448cd814e0a0414183b527e51de6a4d8d4a82d711cc0b58037009a034464787791a8a516c652924b1a9647bca9e8cc0914b16fc22092ae8ef3035463d416b82d60344647426b99e632dc0bc94fc82d709f414190fd1aa603540b58c7b03de0b3c161822129f211cc1f7944928b507be11a955e82d703540b58c7b194a558c67c87790f06435c86e8d2082d705ac16780bb059a097406a83ad05a209f48ba80a903de09ac1ff924b02aa26f40d288cd01fa246407c88a5268109ae1258c9a83df45d41ff899e82d702ec239945b19be45d4125924b01524c0a036cd532ab601b40b580bb08e6036c66f82cf01760b0c0f781c1043e0b3412e954100c2113c13f827d049608549df8b2916762ce43ca823913ba33e4194826a83df333c16782c3044a31620b5d55b02d6333c208809918b105ae06a8c7b059e01b422780bb2ab60b34954878b0f061dac86b816b1a4245d4054825d19be3304125891711e105ae8cd8cde80db323caad83b305020a0c053806d006a017c03c8d5302d65504aab91c9041a316466483f5007202bc3c3877f03dd3166140827d0b0607aa0b5c16b2a9205ac140806d059e0b0c13e8c5d0b06)) (q (ReplayFast.packedGroup 6 0x9fc13e8c4318f634d466f8d0d007228d42d9878513e620ec36788931a42233402e805b2b1a08fc1218ca506e22cac145838d06b633e2ac7c5b319bd56369f29540ab170154a475589889e334aac3c44f10c9561627a8a40ab0700e43b155819916092c66d557f8f1624544e2957d893a5316a6285d48a7f14fc1c5812d0e46196c26b500987ee4022abdc7370d49245602289148baf106428e45218bae1482abcc6cd1fb955de1a09400aaeb19a434f557386fe1c8aab8c6c521f1552e027954aaadf11942045009889e40229ecc43127b155b62178429006955ae283850301e155a68ff8e7eaa97086caa555678fc203c424a84eaaacb106421585fa92030fdc3d04371910202ba18bc371062d1c2e29583770e1523fe47f890100694f7e21093deaabf22bc1b9555b8e6e1cb4586516b801a45aaaabc4170836151a545ca8b20b52c3e3988b0e96032bfc580872b160552e603e84672971553e1da83b30811552e0de81e8aa931064214851898d7116c2d78c6a868310741a0553f9ae60fdc74a552da53a0f9c233911eaa433e7c82481791cfd543e34a86970ea92b1666e8ac52a5a418257dc3b315f3178c2c34ac599ba37b2560c379063d2afe55f8ac115f214d45814ac18a5614a457d4abf95822afc2938ac484cb080406282648edf1dbc3cc49458f0e1dfc3c190d712891da60d98769039553f630a825ea9f311549b188dd098210b48c454598a025162a71c5072839479e01f91e71469537e227944708f911e622788192226435c412883d24ba4d8c2948478a993076436d54bb8cce1a82a4dc6c30e3d51c631794aca8ab18ac95850ff814e11bc87f54498de2146a94bc41d252d073e01e80868393073c00281c8a883406c1868f9ea84b3f647c3830d1f9144863259120978f2f1c1948be2a83b0ed422e8432a7e7416c7e2830d20854fbe0e28242a5f30b4c162821ea5b706249a947cf83961f3c87252958dca176437b94408337066c0d0948aa4b34be4aa5510d896644328e1c423238543ae46484f2828b0614259814501d2135c92c50d3a3b6434c9b0450d8a1a4b6a644ca871911431622f84889b8b118c9d04d51823e43aa5cbc4b115ad096e12d90c48dbb111411c92948db70bdca0e463b8db618ec36e4b9385f65092590c1d928152c763a48f0e96372c6c5c98b1d0a6a2e7258dcb971636149c5904b978a5214ac5cb4c0f9b8a303c6a88beaa7d30ebc03183f528e143be01e821521dd491e21d9246a7cb085412153e38ade090a6e2c7011b8933ce3998cf2a75f0cc4a9f47e9875e1fa291ec465293534fe2598d3e99bb538c66e4cd98152336245dc45b117544fe2bd913e819f033c0014ccd81ce48f233bc677199934762228d1ca7470114a90535f8342537a0ddc55d037534f60368d3ca4ff172493f49578d1a255a9a2c56d274548860549220861f09dc18751c38766470a8b5c0a322d514e622b8538a68308d49d75243885a490a993c6c308654c3e2008a4ca6072edca0d8c04a5df1e0c3fc52e18f0a4aa2866c21500724aa48668787001a500a061c257018549de28092caa4a7435c412814091bb01a438a846b0c461874123859311b9494602283f1212d459e01e8215011544fe0df859d193543ee10a930ea01311ec94291f8a00f19742c45005846e17da7ffc29904b9109621285f29fdb18bc9584fe387e61ec24f2c38d13c9100e02d84029fb7116c9284f8b880250c27a1c03922cd3c3e30a83890e413b7699d8e549cbb4d348454dc5981e35446e24265870e09926a8c7331aa137163958be89aa31ce46094cf38e561cc45f14ce785fa5332669d3e5017d333e1bc8aa29147092c249d277277d090e4518ff704864c0a201c401096e0632121c8a31fee090c022804100723f8c7a184031b89090e6798edd11463fdc2498fff19ce090c6698ccf1cba35447f18f0f1b8a01847ed80bd26c206047c580a90a0e449467d927d0a32008c01880ef0d061b0424e8661015e1e1c88993a507e63fb422e94c907d13f6e78791b51b893c3e45180d91fed35466a88cf31dba124c7ff8fdb26c23c3a7edccf31dba39744e98f4309263ffc3c887ad23b63c3e8a68f8a9cbb228c7fb92ef07de090c72e9153262d39764518ff701b237146798edd09263ffc2838f8b236a4d82679ccf31147228c6e28fb91fc639747c585070152124c7ff8ce70486334c667851d0a321b3c24e84b1096612947a18f0f0f161e1c3c289c5222620ec98f90fb152e401ca5490050de24022787cfb91fc603549294e5d9e1e39744518dc50926055489f817502f23d0c7ed804d11c612cc0c2934301d2039415088c929fe135c277513f914637147dc8fe31e1e39742498fff0ff21e0c005913e9e1f4b84451d327200a228c41d878526823b746738f0ea68303349a05327914620ec3c29327268328d472e5327a64e3f8c1fb803f114620ec40d83c1093a20e486b84931ffe4dac7c5936127c54c9e1218cd3199e12bc9c0857f0af221dc97ad3810a9217bc28f509f8076427a451c4931ffe339c4519009a0124bc62a6847ca5c748e486148a3a6be0fdc7f1824307ea3fb49188f4307de4b8c72e92f1200a228c803846707ee3f8c12183f51fda0fbc25792330792005c1f4855f264e1622451c2430b5e12bc1e493430ad23f6c0bd88a2a5e34d7c1fb8fe307de) (ReplayFast.packedGroup 6 0x3c3c361922281ff03fc07d88c6920b23ac47a81c5120956f644b92c8a4471d3430a94b7127a18d42f5922304c156e6a4f859692a7020411144858bd61472241c37f0e9a2504adb89532b7a1b1436186bb2b72120c24295be890757042418636ab731aec36186c50c2656e4ae0c5d7086556fe2f586348fdb4b243f6813cab7b0dfc3a695bd0e4656e42f48a3aab7b1d34addc24101ae18e2adcc0b70bd60902adbc2f506a20ea266bc0f90ce20cec66b42078c3a081c31155b5887a0f2a25fc5650b520ee401a44ad993a40b20b2c4ad097e05924b6c43712d948de8b4825508b648daa61c395298521961258865045716cc0028001045643449df55b38496406aad8c24b04aa407a5d4c4370a2d2e1e5c38ba8ab5f135c9c68546931313b44c484f098ef1a6c63b558f8f164aa29e1c6f3053a08d49e1557d846a17d24f4d0bd20a2285c4f4552b846a54aaa72c5050d7a147a974c19f0359436622787bea05316cc4f94fbd9802300c39c8bde945312bc28d45898b1205d46da865502ea28a47d94cc187fe16749e64a298caa05d40208a291982000c7de8ecb2b0e3e427dec17514523f027cbc56f2afa4982678d2e9255133562a693b0998305d46604cd18c1a1d62661c44b19a128a60bd8175145233067dc8f9e945328a47cb4add893a563a514d4691f761bf42e4806d088201042258add07de0fc46618fab1972147421193cd0b2616747e194eb1f2119562c4817501b236d2007d0d70b5e1f0c00790f68b1305d432a858901a63b2a2c4c58902ea3eca32ac58902ea3ecc0ba817b1f2e05d40208fbd086e03cc5148cc119aa195467894e51f56115486c4cd5998629de65c8cd5094a4fe2514c4372052117460494ad06b63ef46788175008203cca7290d908b228a453b8fbaa1b321947c850299f7a4c3c1f7806102ea54cc07d93171f3d3ef61218175042a3e44125910899e31bf49a0842d24f9302e43b8cf098131a6c34c83e494971bf437a86308df702bc86c90f68b1305d40bd8f9702ea3024257851b0dfa1b3c52085010b1201043b1844b14963ef22c4cc0907de0fd421d8175148212bc52684230796146c9ae80170dfa1bec2c485611f5530260ba8c0902ea302c7cf8add8dfa2b72605c473010202ac0ba804101b611cc0019029212e1d8c7d18f99089648f47ce4c0987ee3e7a5f2cc0918161ce45f253af8b3a52c25d5c737275d2e9e2ee85ed08652e1e5d38b870e562e125d3c7330e5e2e9a5d4cbab17121ce45d451c7a93221dc22080e9238e147aabbc6fd2aed56b617a82fd03d556ae19c9128ab531be411a9564ab4f1b7c3758fdc8df31b9c37c8fdca88f113ca23847aa4d30fdc01f9268ab4b1a1415455a3842a00f49984a578d7a295aad0c4fd222d44ae02286fd225617ca94ec4c7112a1a92493c369124d48b638291190c12104c2c9853709824a7243dc43507911da606f8768903b48b4438887b21ae207487b8001015d567e10a93eca39b0fd48e6559d90824dba990c44f07ee4c82acdc2fd0402087a49ec45f090a10ca062c0c51279058e9b0818909f6037c0b18790961b117c2848432892f125c9de4b038802104257fcb03161a1cd457f4b038e661cf458152f3808a4bcaaccc45904aa1c1430445a380fa168c1f454eda1fe14142819239226551469b790bf28a153aea7580aea5e71ec497947d98fb24fea998c061261a1e3c87b47e784aa21c443d89c5001220c43f3883f117609bc39a93b0a2fb09548be4c2f8ad253b246acc2f015d1dce13a836b21c61dca456c0f9027a1fb492444a3867603fc25148478602242a3f7c37f13f91dce3388337052119de33b88d5257919fe28585408273021409c411d8cfe0472337c67f05f60aaa097c12f2661190e33a81c50fde0862251c66f05261fc43b98847115a128c32186d8ab2f526c4b385f8ab2b113c2268e2cab1f15a448a556387e64e72a78c5af08b620daa04c257008622a29ecd0d90f694a3e16782c3044a5232140c35b0cbe0b3c14082d1050616a403f93d90c41433e01c89f29ab311b40cf8a64948f291ca544cdfab1e090a455c8ab1469291e4e2940886b7558c069835a937b00e452380ae87fb433c51a435b87fa558c1ad82cf059a0b0c1689595137a18bc6ac8c8f251e354c12a845b22d2018466987910f2a56343c2899513ba09bc51a8c7b2b1601542b48cdf29e217544e48233065a33e24ded563090e323caca8c432b2a01841ad8d590c624f6cac68cdf082226f464e8d0cab2b0364ab143fdaac60d6c16782c3041a195c11283fd1ab2323c6528d20a7b7095422d8cd2948f291c9ed45b787ee4f22004c44d0b5e21c441885b710f61f9c86b8255117643dc060826f27fa0db40048531281e1adc45a5591872a09baab1c35b1a6a01b42e48632a85350a41cc5179838208f2652c06908aa0954669435b994a354c8bc835b059e0b0c1129591188634d40668c8f00c2113caca958d2ac6334aacad58b19be15a4ac9d0e513364efaac8c0d706b5563e2b78d0ca2f303541adc35b191e45e463d8cdf1a6a092c036844f0b6621940028001045655068689346a2f30364315835b1aa6323caa08c7b146a1e2c3c189c52b1e435c2e886cf086e54f466093611476352a1adc35b194b172431588cd80da34d21b8c7db22f10d6e6a980d301a20b0c16782250006))) (q (q (ReplayFast.packedGroup 6 0x106400f927d0d8214643418fdd11c632c22eec01f0062238c79b44eb999a1e72206c8fd13be0ccc50a43eb887612bc9b943c5a7ca4f1a146c0a90a0e55120b0c7a90275030e2c180c30af64d6463f858118f60584143c3030a35079e0cb92d282c331fc63d887703cd030e63f8c7b0af6160443b80c302c2079e22086e50a3905860779204818731fc2bd858118f621dc73a8af51c7e160c2b48e4d01be05dc5c780c30cb61b94146881921aa05840c08287226a079a146ce7f1c7e11041e24287a1aa209488b84fb1d3a29946ac93f70a8a119471584c11d1655a49b141e781861b942e186af1cea39345c78af51c7e05dc06f8c7f0af6160463d88770882160c73f804918fa31e42b486cd0e020f144108819103e220c86a879f222e0584ad0840d082613ec0c08e9d0e36145c751849d0206041ca8586030c0e046c146828703ce3a2a1e2c049078a127428b40c39cea39345c78af51c7e05dc06f8c7f0af6160463d88770882160c2b48fdd277a39ac19183eb09d6030c2ee927c89d731fc2bd858118f621dc22085ef094a145a061c4eb1d3a25c4a0e84331d16118c2308e2b01863a8a275c97116190fae63d8c7f1fba38fc06f887716f2206486a911702c213ec0c08e9d08820c0ca8583eb09922b5c0148545114a203c27584ef02aa10225c7c30d1cd52de673f8049078a0f0c24e83ef2a7e55a4941849702aa53fa5a9c79110360f12592d47525ad2bd62c0857b18fe01644c1c14f0966471a077c28301de4ef223bc44b08ed14f610388030c39126e1f991e6892f005c00d84cb0936108c1f344818a164ef212dc17b1ec905ae0b586e500b2013c02a801f0032006c2bd85830bba17b42f1856904b6140486292af0866119456284810a7a102e9de83eb8606480a12dcb2502d61b942bd85dd0bda1a042f185c907d61a6412d840b07c6119c32b8b788817007c00c84330912233443b425b87d6125c12d804f00aa15ec2ee85e30b524f2c103846101b50fae592849702d61b9437886fd04b601640278055003e00642bd85830bba17b42f785e30ad22d4c1f5840b0866122430e85030a7a12049de440b80b2013c02a898300b2013c02a803715ea47dc205927295eb31ec63f8d731d162bd42608b79860613aa1f5cb5302d61b940278055002e160c2b483e907d6117434d853d09964ef25a9c16b0dca005c2e48b5307d20fac22e869b099623349de4b53892e1b9402c804f00aa15ec2c185ed16a6260e6888d0d0606260a5a9c04f164a1bc412d85ef0bc6102c9cf4b258de21a5413382c323792bd62239190930739fc6f6929913051a8ead88f04892f05ac00f80190bba17b42f185c91b8a1a8c21988cd0a2615ec340849710ee201e34a84ea8d47178c0b58dc50dca016402780550af6160c2b4846f08d22b1429e913d09020c0a29ec5c900da1a8a240cac5188e344469c8c7f1952356c692953126dd102e5d08ba50e622e620b5c5ed0bba160c00c801f00aa013c0b585070866102c24080da8817118c234840882d7006c2b485ef0b06013c0b5853d08160b5c8de453d8dca15ec340869509c64ef443b84df0935102e37e86e5081617bc2b48583009e05ac378853d07520b2c8de453d8dfa17bc2f186f10a7a416c5d08b830e7a2e6229ec53d27e62dea29ec395170505ae1f786f10dfa09fc16182cd2a7a05ac1d48c2718a6309460f839516f1096e12d86f1059a1aec00f80190e462294131425b84b61aec34b804f003e00642bd85830bba17b434093bd0a7a201c43b86be93073c048398f5f21a63e7a35fc433228e1184204453d8d2e55c4586956f0865096e378853d0d7615ec2ee85ed0d021c8c166825a8a7b1aec0278055003e006400b857b0b0617742f686810ad217244c1846b0e3a1c54a2a84330d7e14f40368c6f1a060f9c61a8cdd23cd260e2ee85ed003e006435d8697009e015400b86f104c60b340d193bd161a036a407c74304ce0b14131425b84b6201e378896684b7013c02a87f10de21aec00b86bf0716096c06d47f188c2515235fd2b3003e006434b87212ae24ab20b5c08102d631ec8f38d0c8d4730d463791e71a05125e34d86bf092d19d688f919f03d5190e9ed82550002441a15fc3ad106d0a5635d86790e861bfa004c009295104f607c833505261fc43d3913b101e0af409e413985ca19d40e282950c861fc415f913b027119a633486a2844f0b9407c86710676089a148c751108d04fe5ee813f17862e3c148898312222bd45a9832b100d2ad6225890093072fdc19c8af485232fc45ee8bf5027e2f0c14888a1102a1cf4176839906d20d9c5da8bd3171e0d2c312875920b50a465ee8bf10e7a509a09fcbf517e22f7439e924917ea2f745f8813f156a260c39e82ed1142205496081a7164904fe4c1866b0e7a0bb49248897113e22843d3913b102a0a4415e81c1027e020410a822316a5260e19a8af492230d5ca64480784d22f4c3128bb48f774ce4058417d82fa260a241c7bb100d02de24180b70e9a1fbc1aa841b1475231e10a8061089e4f9a242c67d108d02de05b8911118d02de3a6848306aa06a42eb80b707421214911927d01b5488e3a6837f0d2e0d6c90e861327ad02de11c80d7016e18d2242c74d09060d5406c84850c71487690e80c8816f029405b860a82fb201c3dd817c918f1d3424183550bae) (ReplayFast.packedGroup 6 0x29ba504c98f13b2179c11a93ef14f5264e0a083b31a22343437c839520911ce63998739132526766ef82151fb12606550872f15391ce639c8733154a17a454c46a38716098a249c06d1a0505ce0b98493130226741c686a2933b050460f8dc512b9260624981730766343468881410df241241ca86a392ba0bf4506449387663434688814109261a8c37c85e920920e544bb46a389261a8cab28981133351d468b4981828205cc4c08965142a0c143c6ca9d0e7a29aa351c49302e628242e481410bce1a8c18282f7150a266454e8a7b13b219ac2ab878c933305cc24986a3060a05044c0c94112d728444acc7371401250639c873b14cd1e362b988352b791a8e0a089430f1a2592249c17302820c0417e8961092625943958969016e05cc17e8930892717a4498417394120ecc6868d110282124c37c9049072a05cc2f4893112ee26046a38ce7128241ec4b58601132505ce0a083b31a1a344437c9049072a28341d99049085200c41d4837d06f205cca2089ec892705042498c5317ed124e1d986a312b218ac835899d13320e341d983b520c211245c38f0100d2406cad98492970f009c2108b25835203224cec6a312b218ac1d98141164a18544ce839520922e1c4d9898f046a088cad98f6581a23c025c3c6a312b218ac5928615076626741da906120d611240a0873b170e3c040348f2bab66334a5c3c3b3076a034468c8ac5144126761d983b5133a56cc78080d11a322b144fb4b2587661a8c4ac862b20d628249ef899984020894068824707660ed483084491e0201a466949598766343468881410c6e25647b289991e560e5482482352b522c945c34f658c6e03641114999876610a40188f6519ce41241d4911106fa0de4068817318aa51044cc4f6587663434688842b26813cae0a08a8d943228543968a0092b32a341d9907b0c6e3cac4ac89b3049a406a795c94128d252da694d1a920352a361c48eb092b30ecc4ac825501a63c024acc141133a1cec4d446a38282259435189430f1b1cec4a846a394120504351878d0c2a3cac4b4478d876634346888033004e24d4105878d2b663c02351ca090d4605044ac89690e42192c4858d2892b33cac0a046a392b20ecc013842106f60dfc1be893512d24f7c06486010d4528261dc83b50fea25741dc83b50fea28244b285a50b2605043068a8d1e571cb44a84a098b260ecc6868d1102821be470c9049072a282270dc60d0b4938661dc83b50d3216a437c8b8f858e443a546c3b9076a2a343fa896894130ee41da8b8f141137161828c529ab71a5c35d8fdc9a8f339c4a093de9a53258439b89509a330ecc1da80990811345e1dc83b30066007c96b8cb18cf61632657c3b31a1932a61d98d10964b00cc00f8b2498ab41ec80d82571e01314e215841904ce242c33d85f28ca30b0c328890a950b2a2454287391411309e4ae81c513a1307e54a8a910e7228325fbca63152a1cdc5484bf595321cbc54a4bdd808a2f4e12591e497871154432497d807225f25c7c7f512852bd634281ea941f277c47e840d065e53244dd496fa44e27ea4a3c977065a263a40fc977065225ba3d4c69905ae0b6c34b8a0e8f3f52844434141876a05043d48af5103e1e7c4a380cd1e51251e57a8ea4903f521c06a8e9b07e23a423cfcaf51d4a1ea440f80d5128e1e7c70a803f26420f0c2b48243007e00cc00f8237292e16da3cfc0d5103e1e7c70c94471bb91e7e5c787a9103e1e7c01f93c90edb084410b803f26420f041e18069089e224c3b68c57256e20e441e8691110e094c86b88250efe520c437915b0299251e06a81c102820ecc1da8e1508124f9411189468f3f05043cf916921ae20e49b790a68f3f116c57a87a902821e7c46090d71072073470480d51d352ed600881c695eb2ed457a8b8f02822f0c8d49036978705045da8d471a9210641dc8bc314ee41525e1cbb50282007c018817b11c63de25dacb8f0f5210a420c8b79a2a60fc498b4af58f5201140a0801f00620ed45bc8af51fe63c4c95480d10f161e1ca438dff0f9a1dfc98b821504b2459c24e8133001a071c14280fd02223dba57acb790f5205041da8f2901a2000ca4385c9176a3ff457a8dca976b05043d48f2901a246e49288e0896f3207c7948b79171f0ed484a4b7982821ea400183b502821ea406894871c2a17240e08af5a47e1d9c98b89bd0f061e143398211104a20eca28481f8282429a3cfc3b51d2203546ff465583660abe10a93e88283195406987a9055e03640a0879f07de385485c842908323ca48b486470f211e7e06c82af0f52034c0a08045076a207c57a806307e61e7c3be8827011204cc27684c126c60cf47954af59e26426c4b8d213015d207e0228dff1b1e386c12a91e4828317fc1da881f273e0ed450d8a210f3e1e4441390951e5205043b3481f87de121c2158421076a42549798f288f3f1e1491f479da36a45a2157c2af0cab035c75242af893a0ecc83e8031003e238c32a905b055e1e7a32ac42924fa207c06c83b9076e0ed432a93f91a5231541f993168cab10a493e881f01b254f46298caf0caa1e7240fc3b907660edc68b8d1927f1203e1f994568f3f0114059878722261e7c9d247a9876641f23cfc0d9076a4e7a3cec3b526d2515a301c6810b0d17760229187015d0abe018842902f605e42ee8171055e)) (q (ReplayFast.packedGroup 6 0xe24a7e42df86fe0b7a586c03f26f92a3611c945c95130edc5864a85888a50fa535c0732a59299e21c947094bf1a2c5c9470b8e5a1c2a52ac467198119a6179866894871174a274a19886e1eaa148c6790521168e23385a293b30dfca6a49c38d9e05ca4e0c47324fd26ce6c88d3a92af085c4ab40f58f9603d246ec45511b90a5e02082969353115c8c94999883632fa4bcc5af268925ae05194b49283196c4e14931883a490a056c4490159239e21d92f4918b547c8524849aa7a33da3fec3af24c91e361dc83b50fe914fea91893082eb05d451b4139810a04e21a2c37905ea0d141d4410b82821c04085894085bf10ac21482d706f255e2085c14102162a543968a628217042c16f84e909c6239c26f8a6b1192290c52a89d90a4e047c07e82e51092205a16fc95902160b7c517410b92b205043968a5b0852106408584e30a2d042e0a0872d021614fc2428a368a7f050439680b9077a2882085c70102160502183c141071a0c1c380810a860f286429f830712b22a52183c14114ce14fc552830715121a4446489d904ea0b8416f8a2f09c6290c3c6892b09be13a43258a5511ce2c7408f89b3257a0da40fe87fc8f1b276453d8033003e25940f593ee85bf232453d80b90066007c1de8a430cfa24ac0f582de8a7f050439d8a190a7e1e345338f0f0c9624ac4b5453f943223140a0873b01720ee41da878d135214fc1b48a490d2625e4a3a88c912561fd452d89c70cfa297c13a82e1146e07f41de8a2109d2235c08f939a92f305044b58a66918b28640a0873b14ce26a449188c512d725ac52d895992b226624b5c56912a200cc00f88c903d64fbc4e348c586d2050439d80b907720ed4a3a88c912561fd452d89c70cfa297c13a82e1146e1a440fe83bd144213a446b88c50236438a4acc5e712d5243e4bf83bd12f1089e08f822682eb0ef452d411394ea0ef451e40ff81fe270407c88d0817305040ba8b870172042e3c68a8c8173044c5428b8712b21a54487817502160504214841907720ecc019801f076e00c433c8bf71fba4fe4360817117ea02e44c9915512d64dd24c9c99314192fde1ad899317ed2fd65fa85891ce205dc7224bf59eae3cbc0bc8e3690033d847a48f5d29be3aba089ca8512b2007c018880102252e1e0b989590cf219463288d5a950b23244ac4a67970e2a52528c66f27ba04724acc14112b21ce44ac8a5114ce0502528c959150a256450cc739028125660ba8141142225640ba8a19142128265048a5092b3256450a4a19950a05040ba8bf717ea28643988a0097ef0d6c5064bf58d761a5c214841917e92a160a083b90e7a55245048a630d2e1aec1ad830294cf10a420c8a0914ce1a5c35d8a8506b62fd67ee86830a3125361dc83b3129925ae1dc83b312d52e1e39d8a6295eb298c542c73d152128265048a6f0e66299a504c73d0e6a2a824c9ca990e6a298a4c0ca5b0e7a29e21eac3d5150125de344858e92d719ec2c3492987720ecc2c3490f82ea23f40a0890f121a1cf4481490f82ea23f40b9810b02820ee41db869512061cd4484890f06b64fe414a47ed925223845488a3d13a2046c17380fd0fd923be3988a90918700cc00f868115e90dee1bd94f28df306ac04d467786f609722ebc11b0ced0c1e1dc83b51c350c061dc83b50fea351c318417582160ecc1da8175060e56ec2eb86f901aa0c0237cc175060e042c12045d782ea0c1c08583b32b7624240188429035205b406b9520860f05d408584290062261c31c81a901ae05b41d9952111dd0c062048ac5144d0b7e4b28a7b27de27620bac42b085210641d9801f005a10840188d111a1a06a40b68f9f05be02e473f88ef02ea4fc47af42df885210641aa851c8217042c1d98d0d1a221be40b9c4290bad042e0a083b3060e05cc0d588c30852007c0189049299a06a418082f5021605b47af8f9f02ee242448689030c2a1cc4487417387660ed4830830702e60834214801f004e10840188b871e0206a40d5816d1f3e25ac835897701360fbc98a883921ae4bdc16f925c92ef37b406d91f327c925ae0b9830711860ecc686842b08320ee421083b50c5603643108ded1c3216a49f285f9046a2e3a461c30702e60ecc83d896b12ee3c0412a89af0c6e0ecc0d5848701b2230c5fa89a092ef25ac5c3830692d70ecc6868d11060e05cc215841906f6098412f8b8f0df203446f693e5046a17e40698636928325044b58a6f0e5629aa4b5c7310e6e2a924a0ca9d15421cb45334307928225dc11a830702e605041d98d111a1a090c37c896b1376071450285e71302307a4b5c307076634344a08d110df225aa4bbc30712ed25061838977060e25044c9896b942a0504464896a93270c1c2f48a0c92830c1c0b9820d0066007c4a081eb0bce28324a0c23b060e28341838173132625044dd49938bce281411b93ee92830c1c2f48a15046e0504a05896a8f1b2a14552873514d50c1e0a08993060e1ce64a0878c860f1ce41d98141072a41240b98269132623244c08a090e760c1a4c0c42b08320ee41d985f90be608d4658430791920c1c4c089c6860f0c1c4d4890b0c963c3a4c0c8c902e608341d9801f004e2604271809b1442235c5fac0851bd926061d9801f006204447af8a3701fa235a39cc141072a0ecc824817313262fd439c898111922824542c73b0e5e) (q (ReplayFast.packedGroup 6 0x42a2fec0990449042e08481410bfa042c243870a8bfb05040848033003e108418292b10bd2178c8aa88c925ae1d22182c4870609163613f86c10f190c16148899282130ecc1da83050212161e06a840882130c14aa484e30b1a0c140848429083217f43ef814128220c1408487df02821bc404c95490d0600cc00f8031241200b416585872b4a07ac12087488fbf1f7c504402d885610641dc802d084224cc7ee86e1028222fc38545fd81320fbc2fe47df8e521c2c1ad88bf085610641dc802d084224cc37e87a785960b5c1d4458daa9e0c12149c2930fd60c5a2c3c68107720ecc019801f0b0e163437985ef23b11e3634a86791fb919a640f8972865719a447a832b136d19a619a832911f119466e28a108ba7309c53a410980621a5c35d8113060a0ecc1da8409012e007c1f78d19081a17f467b81111fba230c08486cf048619a4001865127c61f7c2e98a3911b6272c40c859301fa20947b586d31d6d19a634b86bb0dee3f72328c031003e04447bf80ff1209174e121804b27c6174c51c8a7912aa236c53885af0ab619a40fb95b88bfb0ecc00f8d3500da172495c948d0485103633c87430ca10c161da80c5060219e4182945b1ab50c1606283b519ba17f4180842b003e009c21080d502aa026c8aa878d060a187418086790d2a031436783b5121647fc46295a7008a4e242d789f286cf28544dd833b11f90c061dc83b306020d9c57c840c8eab25844b2893b129623ac59e84a2881b03141b383b502161034317934f06b610641dc8cb8881b0ecc18083b9021602dc88d840c86cf042c05b875502160c04062841907720ecc21083b50d02161c3d383672b4d1e9e1d983b906021a042c68587117222cc0628033003e009c1da82cb119e476489887a6919f0b6c165869b044a025427848b986020ee41d988b90d0217bc2c348b9816e1d5408548b3821602dc3aa810b06020ee41d986810de6161a085c0b702821c2c18080b702160db63408afa86030c0406c836c913f095439cc04523c90db618084190842122405b836d0282282408580c5076a1e9c39c8e3686db0d6c062836d08320ee41da87a706061b8465c47a79a4a0fcc62347498a7e090a39cc1410e1610a41dc83b708420ed41ad93f90352151c26b82c905aa0ea2363caf50eba0502180c36d02e61a0c06280b707720edc1da945b269e19841808a7d14f21b8452d873102810c061b681730d060ed4062945b07720edc9a78661016e10ac20c8033003e00b421086c7096624cc370938902824f8c504892103d60c04385c8ef15311b1e1da945b07720edc9fc46b1853a4c12332d05507e2413a31dc63b14de2964496463b8c76248c293891e8c7714ac29a8a48881b29843ac436d816e0edc1da8125085210842a381a709e502de05b817282270ee41db8d46816f103405b80c506da33dc08945fd818a0ed4a2d440d82e604241b6c0b7018a106421083b506cf1224a2d42e7874a1d7a05bc2e706ce0d6c08480b71386263a1b3c2e7138602dc4c782e7016e0d6c0628cf7121d0c1e930911519e90b9e062835b05ce0db40a0874502e50be61b3839885cf0d6c06282e7142a33dc084896e85cf28040628a110d9e199439b82e7140a17f444b87a710860c1c4ef840d05f10c1e50283bd13f61cdc1dc83b70d8e44d41c2868b13761ac4a0c856f0c750b9e50087370cca1b3c34b83b9076e1a7c44b8843060e1b1c89a8c1f0d0e26ec4fd82e7094623f2358c327063d0c1e50a8665060e1ca44ef86b105f238644a346b193762eac4ef420b8416051a1b6c7391ab633dc3408981077a28dc39e8a3e82131a046ad40c5944e0d6c70d836d018a1d246818306818b386c513836d13ee2884515873d05da05043a28a2f018a1ac4abd88a1102a1c2c48d92c1064e0cdc08489be8e17386c513836d034e0312358ca2b13ee0bb4510873d14364d5c44f885914420edc1da85510a460492062c4f313ee2884515873d02821d1451783b9076e031419b832d137e278c3459134818b288451589f70e7a05043a28a2f2576249c48d80c513410db64fb8a2114661cd41b681410d6228ac3ac82ed2852288451986b106b61c2caa483270066007c0138031021223fc19a89be8e170ee4019801f076e009c01884f30d0631dc33086c113c60cac47f46b18e6a0504019801f004e00c43a78a2f0d620ce447f46b18e6a05043a78a2f0e1622e440a88b310861ac48658a1b258a0bac27388ce8e172a3c38585230a4e246c5528a1c9c37386c78781ab144e0d6c6ad86830cf213ca787ce1b144228cc513875302821cc41488a2a9c6f06ac2784e1b938628ba70cc5e712ed3716486833513a92bee1dc8afa9a8f09f434286609a771a54a8c4d17940a1cd453e4af595ea2832477c8ef14c5340e33c8d5a99ef1a0c6ad4817a24e205a673c9d5038a29e2660c3b9076a314c2d24af98d022be265fca990c022a02658c2db059e569a4bbc1e112ed2e1e5c3896498a710ac00f802d004e108401883b5040e12fc30e497787720ecc4bb4c1f87720edc13e95388eaf1a5434b875697ef09541268ee897270b249c74aa5876e0ed409684d68cc72a74a5d8a7a860f0c1c4e18a148217270c0858aa48b1f0ee41d986630cda19942c78a7894b314a452c4b8792760cdc4a149418a06250258ec42d253d02b604e80ac8713) (ReplayFast.packedGroup 6 0x26544ee85d10baa09b42d8888710ce21ac44a88b729761c2455041f1804e00b405c8729152229d44c385570cce1a7c44a889d10ce214c44388610aee25740fe81c1013224444d7959b0c4a07c2105c6cf052e082c01383ef148d0a5e0b885c9005a02e439483b3152229d44c385570cce0a5c4ae8d0d05e2227442985770382174ca0f86851ab61b1a14bc667005a02e4394891113a2492444e885322f215da062c027018a09020f8c32b141d05c60f88170846700b421583b308424c4468a41f1805a1bd405c4171864e009c01680b90e5205c41198141052e0a7c13282f90756009c0a081c10b9200b405c872905da0b7c44a889710ce22bc421830512aa259449a886103e20aec1c492c712d10c1601680b90e5207dc443859714f618f432086d885f305c4119829f052e009c0a08327005a02e43948a7912c228444c588870426339c437834b102a0be44f84265860a09944b04305805a02e43948305075728143cf8942860b07f401680b90e5209a417689552976527c43042df805a02e439486630b1e1a8214fc233004e121c2e485ff0c650a5e2c98233052b00b405c874d071a009c24385c907de10ac1d98421076a4184319906b0c4e112412393ff08f508ce01682e7017105c61218171130e08cc01383ef005a0ecc1da90611cfe0a541068099236e37b214ac02d017200cc00f81eb06a21d7a0b8c2430066009c0a0859302e2121c2e4801f03d60a7c319835b005a02e421583b30842189c3878d111fb905c6013814106b600b42158429076600cc00f8031048e090c0f481eb053a08cc1a8829f069605c414a82970c2a3444abc4297804e121c1f7802d07660ed48328f631d0641bc2c49392852b009c1f785af052e113414a936e852f009c243835b005a02e4215842907660eac6828f5d1cf63e6c7ee82970d9a1c448344295805a02e441f88831c3e1c043ac4281805a02e437983b319da33bcad3426584d22842112c5af0fce173a105c02d076641ac01680b9076618b406c80d301ae41ec6f68f010f3a39fa013c3b3005a3444013835b0852106428e82952a91032601680b90852544205bc02d01721ca4aba86a505e62342013c225005a02e40ba8265016e0c143538fdd004e1c4c16f875a804f0ee41da822502ea1064210848904ca00b405c83050d4e3f7414085a5144e13a41d98ac5004e103429f8711041613b455280c918aa26ba105c033004e0254105440d844a05d420c84210912099401680b9060a1a9c7ee8281076a0ecc5138ac5003e009c20681471d62026a206c419084212241da83b3144e2b1400f802704024502182c02d0172089413280b709e606ac3af4265805a32ba0bac69b100d02de20c84210912289c11283b3076a02dc3c6830509e502de1db841908421224513822508520ecc00f8027076a1aec2068ac518a633040ba84ed013613a429f8265016d14fe65f89ae89d300b41d9907a82eb0ed41d9802d09c205d4830440d844a13cc0d586c6844b089451343d5805a0ecc83943bf805a0ecc1da9060844b00b41da83b320c210641d98421076a0894244830582aa2b12112c419076610841da8489158a089400f8027013612c41d9802d1a1a3f74106802d07660a0483d8ca51ec90c0601683b320d50a5601680b90d061b847ee4281805a02e43878c52844b00b4654417587aa293a0a0c4871a31043601f9008821700fc406402d805a05ca084c2f3115903161d983b501ae161a05bc547248a135a016c01f006204240628301090e00b413e86851ab61b1c4b180b70356043205bc109018a0c04243802d0d0a09f46ad86c707de127426c9317085210842a080d7035218ec74e402d8212031418084070216121c05b814102ea00b4363822519ed00b634183b3003e1d1c17e82230bfa4a3c16d802c82eb031418081410d06042424380b7027200cc00f81eb048614fc0ba8d5b052a1b1a0a0c0c502120c0408580b70272101c019801f02820a040f582430a7e0a561aa80d704810a063a38429076e0ed45c981ab09de06a4ad7422585860b3c1124175821203141808407016e0ed46908d5321ea310a0a0c109018a0c0424386c7016e042c09c84070766007c3768d5b05860b3c94782252b1a25549f18d5282730ee41d98602821704240628301090e050457a80b702160d544c3410b82821c2c35d86ff0d065522062c291081a042c0a08993018a1a541dc83b706b64fe2085c0c50d2a02dc08483b9076e1d3c37182cf0586106421084890766007c2038225251e56344ae40c58b1a19e405b81090832108414a80c50e9e122449484e309be13a454c8cc10d1e298c4f68a75147a23845278a8104ee1ae43398557023e149c8a440c5816e050414a858d02121b3c4c9830522aa2564062810b1a2e0efc0ba80d70066007c0f58241027214fc3348fc7205241620bac01f0062238c08e41398066007c0f582410a7e19a4729410b821202dc14a8141060a03144c9895922aa25440ba8a5b09ce297c46b89c7120603e409c40b782161034375814102161aec34b8113021202dc2438af506fe27641408cf7035606a43f64281803e10841da82cf01a6036412e82808dd7042c35d86970226042420c83b9076e10843a287470dd61bcc65895a7091244d4203801f0586089467c86690bde523cac6893f12860ca449d410b8de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110c3f580cf08920ebc3c681651b160adc41d8995227244a427a8a9282cb1fac22180cf0756201c3c693dd071e511c1258e1700da41646db816902ca38323c6c3bb08e61e346d48069071e376c15b883921ae209492e91b126c6205e0c08dd5098234ba403cdc71af6511c6dc43ab809650ec06a95530fd6033c0798c491896362c1d58dd88fdb406c12194351e011fae02991f3285a470422180cd0fbf495c3eccd3f136246fa322d4471f1916f6966803f264219122ddd4471bad15c68dd90f08757466c1b8804b0f221e4c2dd85bd0756206c4148571078248649b147c59b1601d476f479fa78a45423cecd812aa635ea3c6cd7d0006373a3a4c46b0e911d56285843284f70d9c034838f04f6373a1b3cd8106ce35f23a9d5a304163b9214fc03f18ae4f1c10a829e8ea3466c73542f7807e0bda3a6d19b1f211d2628585c708650a7e01f83f508924f1c0fb829e8e8f39fc7dc8d728e870d9c73542a7814a0a9a1b8c371233505962358501143e110c05284e90b8e059494b47138b7e46b2387c4d709d91c2e0018f248e133d142c78f40852b00fc14a93c68dd70fbc93146df81423b0236cc6f12a1e54ba1b3c44906cd1b362e0858c8d8f3bb49fd8f268d7f140423684328d7b382c7dc90728d73406c7dc8dd68d43384c7dc907a8c7b18f48b3469f9b123ee478046998dee2e5a343c6fd047250b401b8c208cd3110ca10466385ea0a921b8c24b06e21e421ebc6910d260f5a272c0e7199a1392328c46b2626287a322d3a7078601d4929877a8c83006c938463da50a11fa31dc46b262243e4219401f803e1afa312c01f174d187600f94e48c2f007c605460b803e295a301c01f127904ae00f812a825f007c09745d3803e43fa2d2c01f2401163e00f88a483af007c0eb41e3803e078a2c6c01f0c89161e00f86168aef007c8eb453f803e27d227cc01f0d7913a600f92ae89cb007c91044a3803e43ca243c01f0c1510ce00f84328493007c85d4035803e00d20bec405082105763ed89952252057492692e5049205f2241c5650c4d114697f91b08857092c0b4438f889e0e3a214ccb913321b84210c3030a31106612a92b6881b1534ac88393945a11f20b4c30d09f606248f687910f5a1f6c1c9816887ab16e412a809f29ba1dac88087db0f2a1f143f1887f1fb643dc8f684ff04de4ff43038187281e0e5445a43bf92f22782116c22d0826445a1dcc39517010ede41d88390fb6435c42d800d21ed0ed622483b3a67e466a1d5c44907e2012ca394393802208a21c7c8c1250e07321c4c01f087e53b2191c6cb06450db604787c922ed0d9e9fd884103990d2e12685af26de270441d89950fb654dca54432b8d3247a20e1c03d107620e441e881b0efe0f0c1e0808b0386427a18bc17702c50c1637a8a2886030dfc3a392b285f310c420e91f485ef11241fa83af1126315ca39880d278e20ec41c883d0aae15b44439139104a1dfc434886d091a4b745868851109e047c27c42f18a024622176d479097a49bc85e42e98c52267a16fc39504e50aee89b8242854f274c25e90bd2386239a14fd473292a203214bc21128a10a5622483f5056e51cc4068c57107220f4339855703ee20943bf8575217e0cf4586885f023e205a140c44b25b509ee12b954122c9099636f91ae846713642a2420b849a08543ec42098b720934102d4a32231080e479875c83e309e413d876083d30c9c1918ad082e7080c401417184ae4c8a0adcfb91dfd0506345892082731a1c88e41138b5e48da088c01f248222942c840ff85ee077c15340c582b605fc24183168173007c10282090069025e00f89fd264e1c8a03ac3f521dd00ce02080318b1202ca016c43508024bea013ccd10ebd007e018802d0172007c0b987510e9e283200fc02d076634340b9838d003e00b405c80310d2a0ee41db95a70dc6031200fc097006200b405c874f0d2a10ac20c83b9076e17dc07f86e3006200b405c87430e9e314c6608097004e0ecc019801f022207a404c80750a7e41ea088c031005a16341d9940b0cd2412207fc02d0766007c6898cad19be25fa04bc0310cf2163434a802d017224a436f82810bde044c3344031804e025c203803081932f0c80d40318062025c01683b3016f035c73f4031877e00c41d9802d1bd900c6013803107de00b405c84290766018c51a8783104a4e749e883dd08a213041ea918920f5025e18080970062009c1f7802d07660efc2248e7f262a463c84b4097805a0ecc1da9061004e0ecc1da8409089200c401383ef005a0ecc0658f0125021b4a018c031076600b406490788063164c01383b907660ed42e481710272121c0a0836d0b1610244a6911b0382020404b829500622e1c0fb83670ca20ba449780b68063164c09c8171004e0db401680b90b920ecc1dc911b0062253400f83b5090e102404b8111052a162c0e081410e521d540f88f5f09ca03fc47a41f1805a02e43948a9d1422275451f890d05d2128a09cc5c902e22a444c3897713a200b405c8729076604e42c58a950382139419d890882e305cc0b8802d076641241058593004e00b405c842b076610840f8848704661d1c30e907a846708cc50686c70d76044c4e88335121107c610586cf02e2172401383ef005a02e439483b5060207c40a087450ea6099409089c108f60e4c1c7883b107e) (ReplayFast.packedGroup 6 0x112423d883b132a20e41d781cd1afa16cc894949d0d9e28ec6c341cd889211ec41c882521ae01a4a23841924ba4d8c8d888171bb506d6224807508f620f43bf80d5019e06d40e6806304f251dc066827b0076022c11686451d8908b662b869107a608b46428ec11d860d2c17b422d80c608b213dc1651e5d09e6031844908f620f43bf85c908e621b4001803f114a022c116c4190ed907360da80750b9203542398dad0006070e6bc94471b5106d603a80cf036a06ec0b280cd1e920ed475741bba87a13fc0dd41b5889201d42e480d50886033c1d781b508f620ec40d8995107216cc44a9129293a13d4367851f1476367c24e931f1bd506d63c68dce80eb01d47e081b100ea3f0406681b523e601d413d8ecb038650d40fc8f868387027c03183af1f1a3e141c781c30b7906d603a83568363152489985ef145104160bb845080eb0734066807523e6201c79291f328ee41640bb81050496466c18687910f5a1f6c1164105a3e640fa03ac0cd0776035408280cf0362037c05081b5007601d476f86551ddd06d61d78dc71bb2362c02381b3233601a4a3041b18f1e3ae2082c0cd05e20d9c08283710485041606f8057285a110c0828ed31dc605dc1b64105877601d6121803b01be02842248075042a0abcad1877d0ef64d4c13c81b50362023c3e48825030e060c36986910b2e21a443788350ffe0a2409b81c9020a19cc2b94367819a03541b38d8901be02841d7806923361e44435824286cf03546eb42f181aa03340678da11e9e0bc41b38ea904163aea1b3d43518b23d1a178c0cf1e9e015ca1680a51d6e50d4125870902d23cea0e6c443014a0734a3b91f3019a41641788f03203a466c868881e85e31ff40e691f3019a037c0dbd03f036e3c920e6c0cd039a1ff406f80a101aa0bc46f7901d10ce3c0a178c04905e2149c32a821506ce4cc477745279fa607e476f436780c601241d78655038616f477742f18f1a06dc6c541cd819a073214acdeb28d2377a0e6c7fd01be028406a8449075e0bc42938eed06ce35ec76b8ee10b72073441c94e105290d9e023865506ce3632293c2f10ffa037c05080d5075e01a4336824b233606dc3c887930fb61dfc414936310d636f47f3803b011616e4a6e8c8127aa267429386691fc119b63368fd5071e3f22336c7eb203e1d4c6e742f18ffa035405282f11dda090c06f80a101aa011c32a8d8885e3163c121806901be02841d7804705e2011c22487eb203219b46e747eb80d202841d787eb1bad1ff606a80cf0ffa07048f980cd1b4621047b047fd819a09ee067827b1d6d19b610a92da84f70354067878f0cda1ff413d8f3d03f2364a13dc7fd286a09ec6d247fd9e920e3c7a9478f9b463d14a1a8f508cdb035406780a50b1e19b48cd87930efe213c6d0807503f119b60348f491b2a3ce4421878f21e113fe01d80630b66028422483af1126225441d8839107a315c9d484fb09fe13f44ca882503e21dfc348855722524b74044866d1aa106ee01d806301be028422483af112620ec41c883d18ae0054412877f25ba022408f81ba8eeb00ec0d98896898b0ab459543718076037c050865486db08541b6807483f7011c1d7806906e2104c3d741bb8aba07ec05083af03761dd4426886f0b2e16bc3fe94e109fa1312456c0cf1e9d229675f943d1af122760688eca912f085403a828b21cd1a263449380912b44e499b4887a87a36021b6c28b06da1df2436cdad287a3e1a435c0472511219ea1a8fe490a7511c7a4484f9e7a01d46cc48439e5a46c47a648419d7207e47a84807819e3dfa3d7c17701be02840d9830d0eca1ebc88b47eb83860ada228c06908a10eae0678eb686af03546da41b780920e3c034809f075e466c3c8879310360054414931f078606cc0db89190da50bc68cd81b328c1033e1e980cf07de110c02992570966053c47184ed023303a408c42eda8f2110c15ac18501c60d5c3ef429781aa03346c040cfa21a0a5c22487eb112620e441292dd098220ec4ca943d0756033c22180cd100e4f741768449075e0f4c7628ee51de616cc1a591290daa0ad47828f0705e23bfa403ced7217a15a42ea86cf01c51fae03683ab052e033c3f580cd1e06324c85e856913d2020476f87c5042a1df43e481c9050a06121d5c29700c6033c22483ab288e224c95b883921ae209492e92dd0302130469f82ed0176191462a93611a5e40621d5c0cf0fd6110c052806d07564f7482c880723361e443ed881f05db053c176481f84963e84186816929ba25ec83a907f0b5a13a2403d01d19c627a21d5c297019e1faca3c83ab286a466c11e8fe521ae12f492388392686400423b900a87570a5c03180cf0fd651e480e84bd248e3f4c81d83ab09d7153431e43ab847a4d0c8224297819e1fac22483af052e03540668d791b163604923847b1b0e20ec27d91391af90a5e224829708f620e441293630982435c92e818100d24adc12a9447019e03541d58da9236237521d5d2471a5e37c214bc0cf052e092c3f5947901aa37bc6db92471c1a05a482c818506ae038a14bc7eb01aa37620fcc03f2642466c9d383c30f26435c339877f105220e414b930c819f03cc0678165807e018c2248893278e2034a398839107a085c33988250efe4b740fc9348819f03541d587eb019e110c40393dd02ca141c07384ea82cb)) (q (ReplayFast.packedGroup 6 0x544087459786e241e41b8806d0216013c1e9844120f616fc0688f010b2e41240aa86531ebe191492b811911c5194e03a817b1a51165e68884410dfa4eb413c453397ba40fa25fc14b0a650dc6928807486af1c2c83c42b78dfa55f20ffc44103fd0a7e9de8279846a53d20ddc71b0ca5054e0a9871b0cfd01d613c835700ea06ec15b883921ae49740c083f1104a4d8c2608d2f288e005473483f1056e20e441293630d26435c92e81810da620ec03492b7049e027c00a8449075e46c4261852f0fee31e4726897914a6532ca394075802a3a8413c85ff00ea0a7c0ddc1bb002a39fa03ac37107e201d415b883908820d5c034801521ae165c92e919b23620604721850719f6331c28e947f0eed0d5e1ab85c90376005423984be871f029c2c78e9c86af0d5c00a81bb04f217fc1c74655888218a4389464581c6061425986f10dee0a6c48584ee8b7b285c02e936d29624a2a2cbc279002a435c412925d23364d8c0c084c11a5e39a20ddc5bd0b2e005463d914d07ea042c00a8c7f1c9a27a40dd8e3e8b7b0eec1b845978216005489b8ea0897f38ac0018e7e871f0a7c73f435786ae01d213cc0151d4609e40858015097e38ac034838f2a6a106225fc473002a000c7508e7f0b5e1d1c00a8449075e0fd44498839104a4b7426090e91d3a53848a68e4c84f309e425f859700c60fd400a84191c55165e2cb838f802a38ac1c78e7e8b2f042c00a8583078a35ca2b9c01b26cd15762e187548a4f1704a5844bf897e0054751801508e60f4c0858081226e39fc204803f07ea11249b7880d107220f424e88250efe4b745b2945289ff16e48ea44bf81a201d21d9c3b3261902e605c84be8947163c4c88ad688f320ec3ed93fb1c450f1621e8a82877f110425992990fbd0ed691c904c8767083408b43ab81be05dc083410581be04121b8c0150e8d0db68af862086cf3bdca348f1e8697045c2c7410b8216090a157c0df08a1042e1a5810b07e24ae41578015053e35cc08582b71072435c15780150ea20d9a16fc20d05bd0d9e1578357802a0344715434b802a042c157874285ef11243d042f188e61c2a157c449021605b61f887a08217042c121816d25521e0c86b88c10f161dac9fd91cd1bae0344776416d8216090c8e6816d0d410a5e90584412a1a03443ef4279802a3a8a0fcc0410ec505b608581f9048605b478091cd01a237b20fcc10b02da090c7dc84af0876010c22491cd0d3e311c62181f91c22174c282850324724d741f7876283f34aa43c584af00861d8c1f7935d0ad2518c35c41b788920fd4ac1416d8486042c8e692a90f06435c8cd86b88217090c00a8747007a0f1206ec78308d601a486b8825017e497412381810c42458469740cf8086436203ac0151ae500ee05d80da802b035400a83f107ea455c6f6401581aa110c03a80dd23e600ec00a85070892033406785190a3a1274367827915da3c0a06ec0dd00ea042c2838443014a11cc1e980cd02da11c421985070886331c28e85e113ae47f2085c03b019a042a06ec0dd00ea032c0fc91f30076005422483ab1e4a032c23d883b132a3c04576849d13c216cc77640dd819a07e401d801500ea47cc067844328ee141c22485190a3a127436791fd01ba09e40db8f0284f311ec576883b1dca05964ca9128819f033c75781651aed07e606a80cd0076042c00a80cf0bfe172422180750a0e07e428c8cc7093a11247768aed052e3b5c3ba8ef283f33abc14f8d768217005403a85070886033c0fc915302163c0c3e28049229d042e22482790f3a042c76b41f99aee50f4754416d8a0e544422180a5147649dca3481970dca05bc0888ac113ce151200ac0d5007605b400a91f30b9211241d981f9071e0a7c6ed41f9a03e3f24ad18dce82db005401d807500d247cc06a84430b4a17fc2e4816d03f2466c3c990d70efe20e415b82ae83f3406414f8dd482db01d428391f32a220354034816d23361e4c86b877f10720adc23f854d03f105b6034844900ea141ca8880d5088616942ff85c905e2153423f883921ae209405e80bf0da60604123859302da05bc4eb85910c3e17a428e42f1a0420a7c6ee42af9bd6459c7f041f99be6459c7f441b58f2a092c952401581aa02ec01d82af002a06d417881c120f207e481f41b5819e06d46d1401580760bdc03480750a0e1124a2392b708f6093c41d8839132a206c86b8825017a1b4c0c0869102da037400a8dcf184601241e083c3093a127c1df42f78076033c42980cf288e05946ca42f19bde0e3c70b8c4d00ea54f428384430a32127425284b1263e128c23c8e0c802b1124034847b1072435c05e882526c6048c369883d0efe20ec95b824f04a6511c1d7943d00290abe03a8507089201a423d883921ae02f40c0816d00362dcc0b784430a3a0d3c11e403ba29a01d200ac691013e00ec8fc81f1002a04dc2ae88fa84f70fc47b24279aaa6221a116c5c5060507362e28a7683873a9c93b41b58382033c7b08eb903f222b203ac449075e01d40da80cd03860734760958511290736224847b038620e486b874c8387070c066844900ea11ec41d89951072110c06783af0376073475585b3225252743678a3b1d69073603a81c30376112423d8839104a4b74260806321ae033ca23841924ba06044218d2f1ea5070e066807501aa070c06680d50886) (ReplayFast.packedGroup 6 0x71c14280fd021e3dea3b4c44b00861d8a3aac061239514de26085368ea3038406d46bd803e420a070c0d101c10c2e1ff8a9a81c3035407042979df6411c80a8f990856417a070c75101c2492c14682971d2a040678b909d1f6606247fc40e18ea217240368441061603843a8828d0882172403680731f72492c1ff8a550fbe2a6c26884cb020238ac3a193a31e523c7c2a6844b290103863a884410b9201b4070830b88ce0ffc52a8c0914ed03863a8828d08823ee404086b124961f7c18593a30d7a01ac121923f0f161e0c3c3878513ba435c86a8ec710761d4c3aa90571a9a3eec0708f7a8eab113c97847539f8a09940bc905a8d7b3e7c35e84fb26310c2e73a8e4d1d4a3a7471f81770ea509967e2800b216504062338c090b4618a44fc8265136503861ca828b02f6037c13987890202084c107830b01c250323a9c44f0a9a002c99e4751803e420c00f8fb91d16418400f84410ea251a437e851b2a1a331c28e849d09ea4c5c995908b1f564d3444d4751808a48fc3c589dd1e1a413c3589095072a4364139854d041a0d2c8454555851605ec2aa474d803e3a2a3a3c44b089e3c2a253c051080a129cada40ef81de12da251c441094519263248c608e4751f408587230a791d0e2c48cc91d5912de22084b68e2700842c7466d8882141c2e94555976a041a25bc50723010aee02180411e7d032e27d8554803f007c8f980ca8363053c336416d8882495a065c2bb02d9007e15d801507a611040d880cb0a0e174c71484b7003d1a2e22082ad0d161bdc28f40cb8196090a384cac508122d0a065c5bf08820aec0d880cb02da02942748015019a11041d78d851d923c547748063007a085405084fb0e12543411c94f51d6615a43b447099d9241543ef87af1d65032e0d882bb002a05b40658f168d7306041848cfa83630aec00a83d303621ae40b6801f8532088c28380a9088216fc1da92cb229a331c28e84b1003e2b1482a82ad167e2b2c19a832f168e00945a141b1817611042df8709036213a40fdc0a501b506c6384806908aa00541d783d3076a06c47008ff51ee200f42cb902e83631c2415d83d3002a0ed40b681b108122b1414c822300d21154598823919a6415412581fb202d1c2615d86b9802a191606a8e948ae308e4a0041fb80d200542b891b10f261dfc0fd842b1f9907ee00a90f11b3a07ec6e9457180d200546d88f890ae23e3a1fac58902f23cca08cc8e30232191215dc6b9057600547dc906b07ea057235cc0d105751ac611d8c5e83ff110437e81ff15ba17ca15dc2bb002a1ac48dc8e028d63005470180630576010c00a83d3076a1ac4257914d11d2415435c83ef22ce1df43c290c918ba05ec79946b9802a12bc22085bf02ea0f241e585790afe006427484411a6a42747d98f7310ee434c2e98f168577005415d8e0287bb038c0c2814f09661bc487542bb857617fc1ee86b90156036a35cc3f3088200542e984f50a0e3dcc2c49457093a23a482a8fb3206215561868b7087bb0fcc03185c901e612cc0718185029e365c37b827d1a7621dc91f89bd23ce4c5c2aa8783042219cc41290bf0aea1dc41ee42bb85761ac600a906a876b110425980e3030a053c6cb8d3b0dca1bc413e8503119213cc1da84088d4325144de466d846a1ac40178cb68cd306844464597842a4efc8dd85970f25194e24f84a110a118ee3a4863a8b2f03d404344b781a2035471443f5802a2f7481841b5836a4efa1b8c0d11e2d025604c809513110d5e05480e700690cce7ff862085a702a491d843285334f9470141b7a7ca35ca0b6c0151d29057600a8f1682170b4c401829880eb053c02e843b097a03a45018d3b227a187456a401580ea06dc085816d2a6a4e44085816d00ba01d4224815d0f7600540efca17097a42f4520932f029e15f469d8876802b05b400a8075229a27ba0aec1df00ea0ccc93c815d053a042a0aec01500ea112498a883b02ba3652199c9a500e9077e0b6801500ea0ccc05881df20b205ec0bc8da313fe36d2199c01500ea042c0ef92791b460a7614e818483bf05b403a810b0b0610f493c904d002a36820b6c16d03be0fd49c841df82da28d403a416d86e237b400ac075002a49440b6810b0892549c0ef88652036285c21d90bd097a274c2b4857d07de4c5441d89950baa1b3c28f8ce110ed077e0b6814b00ea494408581df1ec905460a8927b01c60a440d641df880a12dc8e886531372077c320415d8f0a02bc00287db132a44a4972833302b905b67dc801500ea11240b6886506e2406a17bc7850fb623520fcc39b035905b613d807508921e840fc8f5e802b3ee400a816d08e6165c9b7883921ae23041ab416d87e241e200ac2f7021602b48fd801502da0fc49bd920b2a4105b622480750b2e30f408580ad23f605b480d42f78b2e19a408580ad23f6020403a81c108920ebc80d809d0b720934058878b0f061e144ee88830ed61f0c41d826d27fa09bc6728607259e4ec496c87350a4a557c3e8416d85ee01d2056c0ad02da01d4020810b08220fbc84b416d821602b420883ef0b2e01d42248c3d1e9d02b603a80ad02da05ec2c4866d198e4122336c0750b12141c2208b78815b01d4056804100ea02cc3c190d70b2e19a44608f64815b01d40568f5e82db01d4224816d1ebd19a605680748b2f3ee42cb4653896e))) (q (q (ReplayFast.packedGroup 6 0x7ee2e488cd0a9603840fd82370fbe110489f85d30dee32e22e9c0e10fbe110489f85d283f703842df87df088244fc23385f70bf60d6c49980a703f51f7e16b87ec8a9703842c08441227e16fc2e487df046e23342a585d390ee174c06d47df8fbe1fac16b80e1227e160416688772a8a00ac00c82c5130624dc8ec47eb8fd61fb623385bf05b6326412e932c8fd7172446691bd01c11f7e07081ef28ee160489f86fd0882147443b8c9901b51ee6027879d80e60ffc8a0470980e6188c1ff87088f1f119c03986230b46051c04d44818a1212023c6c4670b4630243844775919224ac00e47718d16429a3a6ce510b123cda399cc0518061cbc5ef4709a41a496c16e46d7a3e6038235ec01b28d50cc65e88bc106622fa209cc13920a91ac63f08034870323cc1c0831c8d1741f41fb8e148cdb2c04aad8b0f1615043e25c810e8c932f946798c070e5e2f82311c69b0dad152e2338c990f510cde19b8bc717ad0cde2a5833706622f3a2a5cbbd065a2efa275c20704ba188a1c3c38b070e188a09cc1391bc50d866028c010e662f7a12cc4cd0a9504e61fb904881c3038409c86bc81c30964052844523e214142df8cd901c21b7411c86fd29ea058e0b1832502c60b141bc914506c5058e1b0835f05ea4512070c13901c2096414c82230b7e3364052858f088a47c482a81631b6238043a68d850312374c191910b1622092c59d88bd070e508ca5c42a7a3160a9a0b1c13901c209642df8cd9014a163c22291f10e9a0c8c82a81630c9213aa0b1d0550532088c3248ac91f660c347748f4b02c640ba324c4450fbd13ae7d984c582ee3dca1c4d18d098903c6078803485031ac47c74139848604e412c80a50b1e038400f85bf050208e45b994f5006e015c2b48ac507121ee4a398de6871316fc11c94f50ad22dcc02b80371a3a02942c780cd0e8e1e34a398efb09d6419a140c13901c2007c6fc801f04b204e4052858f05020e24827908b1f563c3421590268713007c09c8259014a163c140874701c2141c01e8223209e3c3403082152382409c7b5868b051624e42cb428184b211142e9866d0646038400f8139044617240368d25209e409c7d58389061a085438441398486038412c85c900da029422291f10a0a16fc2c782810ee208e468e8b730dfa53d400b803700ae15a432481391c1638546f6854d13551dc612c80a50b7e33640708281019a163c3ba43679b5a10ac6e7428184b2172403680a5088a47c428285bf0ee20c9c11c8b730dfa53d400b80570ad2192406682810273119c1f783e91536146c2ce8138850300f42df8cd9014a163c10a83671e0241cc1408f9e86cf16dca39844b06cd1dc62df846704b21724036874d014a11148f88cd90f52140c28287eb07de0fdc3b8878f0f3a4b8c824842b20351fae12c80a5088a47c42df8cd901c21724036874d0646119c3d4803d0446140c282858f0ffe08543f587ed247219543fe47ff84b200f43a6821501c2088c2df8cd9014a11148f8858f064649a42b486550fd61ff63fe8eed1f220a0481c47fd842a50d478f8ecb1e5215341868b448fd73bdca1a90108d971b2c18f47c5a6c23e123d7cedb04963f3a3d6c44f00c23caa3c6d05f07ee4094a1a8f0a8eeb378c3b6cd891c1636d42158dd68ed3068438e854485d30ba45a444eb80c213aa3aac39503691d4601e8f0120363d7c03085968e9b033412c447787164aca12cc25904850a160d9824b2331096612c801f2106096474a80e101b6010c05780e104b2010c23b8299050a110437e85bf0f161f343a6835b19b654a42f9474d8882174c281850519321db2358cee9001640ba31fc56907d511de12c804301c20a6412c90550d620a3412c8fb3214e31741ca888085d32d743978b5e850f01e48e2428584b241ac12c8e9501c20a1412c8e02850b038406d82591a7234d422084670b7e029c2e98505050a0fbc9d98933050d0a16070825925521e1c889877f0f161f3414c804b274a288c046849d001a04cc0e3828501fa043c7b942598486038400f82591bf2038412c82e91ae50e3e1ca854d14610ba6146825901c211dc17480431b1236d48f7838f2a1a3682174c0a708ce0ba41f78c090b9201b422085bf0f1911de07082e904b20fbc70587130c7d0ba607082e901b50e3e05787831b1236d49c18de285d3038412c80a70b1e1da4705425985d209643a642e988ce09642e4806d05d20fbc1fb8c091cfe0fac91984af0afe15e400c84970b190ba607080db04b20ba464c84410ba6141428185c900da1db473f42e985d209649f2844b007a49a42b486551d4a153423b880d0c7a20ec41e849d001a1f243bf81c7011a0a1407e8133021e38fa174c751071e096612c84410b9201b4070801f0eaa0fbc1fb8ac513a634941748f6b095e128c9ae908b0afe15e443b85d31e1a434c8a68faa8eab1dd43aa42e9a0c2349417490948eab096400f87ad0eaa3c323d6c01f014e163c845425981c2096406d479d8a0614143b68f9e8f1f140c282876d1e011dc623384410b7e10cc2c785050a061dc212cc467014e172403684410b7e326412c877507de1e369d98933193232e23bac44b007a1d8a12ccc99014e163c22085d30a0a140c9f282590b9201b43b8d0730edb48e41f54259814e163c1fb803d255209648e5878b262e04cc00687cd093a) (ReplayFast.packedGroup 6 0x25403786e501c216fc2bd85e32622102a00ec5c9003e078c04a806f0dfa1b9405c80e12ae603b45c780930bd2036c00e82fd07520b5c2fe80e103c6172400f809500de17a406d801d009e1b9414885bf01e2183ca58811982aa0c0c27940f18b92007c0f1809500de03840f683dd12c5007600e8cb32412258a049c5c9003e078c04a806f0dfa02e422080e101da1b94ab982910b7e17dc84a80250232013c2a58447084e04fc1ac81d903a22a8c30f82d506fa1fd467d865d09ae0a34049818501e104fe027814107de04fa0a0c38d0df23c34813805f0369046684a87df027d03b62e4801f03c6025403786e5017255cc37e85e30ced02e605c85c9003e078c04a806f0b1e264484a40b981c247cc07091370b92007c0f1809500de02e44a7811901c2051c84a81410bd203444a787df081224dc95980ec828f03842e4801f03c6025403780b9028e17a406d894f212a25240ed81d10122026412488170519051e00f81e30232172404a806f0172253c84a8141888216fc2fb80e10b92007c0f1809500de1bf482783b9028e0e5434b86130c1a25d4a588932817304642e4801f03c6025403780e10b7e02e42f4801d0282319c2b286e50dfa42f42de82cb2b49050607091f30281051e1ca8b850e622e220a0c0e1028204642e4801f03c6025403780b90bd20074464909501a21f7c2048b8b171a1cf45bf414183c6007c07081190b92025403780b90bd2036c84a813f07de051a05cc11901c216fc0a080b9226e03820a0c445200902e600f81e3017204c606887fc817304640f180e1003e036c05c82350262425209fd083211641847458747134d04c68279083211615341ca8bde8173013c2df91950bee32cc84c841f2a9602e419941198b92007c0f1809500de03842df857b0b02178c2f6811908d618ec053813102e618841008332826303842e4801f03c60254037816b0bde16fc2f185ed0af6160408c863b005607944648949212903b609f80ed06c104660f185c9003e025403785ef0bc6420c84590950a9a2e62076c73517b102560368d1a80df078c2df806f08d608dc04a86290e2a0dec29e931b111e13aa04ac0950282026417d409581c216fc076809500de08dc2fd823502324d7c551411981c205040378237009e1c4c37c40ed8282034404a8141046e01bc23581e3003e16fc09890950f5203842c0857b03c616fc08b846b043605cc1ac81bb0c4e1c740764095828203440708119083e0504027823700de11ac0f180950bd6106c23580e1144a19a417a819b03ad0bd6aa5801d291206a430d40958b7e0dec2fa95b7046a2a8c04a41d78c36522a08cc41f01c2050411b806f03c616043ff85f1108e1a5c38e871b277a075c068811883af0bd40d58e2f03ae125424c84ee846f01bc11b86292a8508de11b85bf00de11ac3d482fb028203840cd877681db03b433042fb83c6007c84a834b00dd051e0279099228104c6070806f08d6078c00f85bf0866349424040ed843a086ca45819b1c5e051c26a80ed026105060a08237814e163c037414181c216fc0a08a8501b505060a085e501c201bc23585bf01b6029421987a9090105060708141046e036a0a0d2b5088a036a04ad3710ae607ac05c81bd066501be03780950ca904a608e82fb02964bf204ac06f01c202542bd85f10c52543c2144119a782200a04acc5f00df1b5c06a806f01a21b5a037c01f03c61cbc0708235209e16fc220909500de0e3436b804f0a3a06aca3284230a0a140c3f783230f524ef409487ed012a19b408c833a8253146c22094650232050419d8ae880df038489b8441066e519400f81e30fda03843978235151601bc1f780e3025101be19b85bf003e03840f186d70e5e207c11a8a8b0fda11041ca809506de17cc0378613090e15dc28182d509ae0a360aa84f082530cec05886150f064204784800b1f4d01be1b7804f051a201c0aa84f309e2129426b812905920b54037824925f90256220823511920554071809518ea15cc1f784b7067602c43c589dd04de3e5430ac7470f750256027809103a224ac04a864f0cfa135c094956d0a2d0cee19d8e891cca389c2158e46867705e40bd8f30866f11042df801f01c2078c397881f0be608d48278395066e192430a839503c6007c7d68bb0866f232419b859111922f8c5df833b15e1207e11a858103c2179c0ee9095103e2a2c1ca833117d216443968bea903f42547de890b058e0b145ac8bdf04ba09a45db472f8b7e11042fd80e10b0215ec22081e3003e1474692887689072e745c0872f173507b62df81ed06b2120a198c3950661200e40185bf082e17941994677971e200c33b861e902f12640974807a69e34023ffc5bf082e179429e46d7803e078c07091370dae1ff68418e8b1bf2422c55a90608fdb3a242a68e868fc3138c8d247df87de1044562428d827e0a346798bda851b2fc45f7872b17d904be09784d683f723244238b7683c7078c92581fa83c703840fd804f051a17243ef82d1059a0b3c03681e322ea34b465d8c8b2b02069412e89128fbf119c0fd80730c461f8437b80e1227e1b943ef86f1009e44b418194fe8fd70ffc4d947e18fbe1104217851c8fbf03840fd846700e6188c22085bf227e24cc8a385050a064ef42fd828d0f72092404c8a9b01c61f822e9d5ad26be0ea22a5c37b09d5)) (q (ReplayFast.packedGroup 6 0x3c548348c9d205d077609f8729003a07740ff8705051a41541ca826117ee083e5dd94b7176507fe0ee813f0e5200746a1906f01223fec00e8f1b08b207fc82a839501aa381c81a8061042a228a0ffc04b003a3c6c22c83ad0dba03547bb8e0700c2165c81a41dd827e07fc382845703ba08a41078212820f194c083421397ee03bc774420f827e07fc0ee822908ae1c1412a820f1cce03be2dc80ef27f5083e12a84570e0a01ac954944b0e721e2c3c18213041e277444190d704de56643038fdb07221a442ad859903160b02114c7290452322c0488ed8845308a472c8c9d1f9908a60488c6f193a336a0eec1ff08ae1c1409f87290b92124c77e809103ba3f7a0ffc13f0e5200746a1906f1e363a64048804508b23fec954878321ae07fc82a903525521e0c86b878b0ed606cc12587a30452030435c8fb683ff1164022801d206a092c45491ed0b5a07fc7db413f8e5200742e4806d012204fc12e80d5051a415c16b839505523bfc76d8d8707ee08541398a2d26dd0aa612a82f518b6370cac887e50fb60aa217acfe12b3e37aa16bd07720063c8c707804b07ee50ca154d3fb1ba9097609f87290b9201b4048854d0896097406a828d05520b5c1ca847d107e2774a538ed304e608546be42d79daa35fc1058ee285530a34382844b0a9a0954154847d107e277444186070b72564406a8dcc85534dfc8b4428d888a1bf411c908c84bb112c2a6813f0e5217240368091003a035412e8f051dc2363402583f7042a5214a39849d0ad22a341c78ef884bb007406a828d05520b5c2a683bf04ba36946f2828b072a2f143318bde85af1724036801d047215c4abb825d0b8617046288302855303542258df100c208549f3901e851b112c2a68fe71b920fdc030847f1072435c9df8fd4827f04fc74e87290b9201b4048813f003a42c41468edb25521e2c3b593fb1dd50a362268729003a095414692a919e21e2c4ee959104de2a2c39d86fd04c22ee2146c2a91fc105fe404923e827f1ca42e4806d012200742a6844b051a04fc0bf82d685c33014a5b8bde85af33c423c847c82ff15342258cf104aa0054206847d107e20e444190d72b32446487b91ed0ab6019c2cc88690f6e05fc165c26115c904fe00e87290b9201b4048828d089615341658e2101b6095423e8015107e20e472b8883105e04fa165c44b0a9a11f441d82f71da6112c2a6847d1072435c41d878504aa2732146c44b0a9a0b2c146854d019e3a8a098c131093a0d02165ce5f1fce3b8402290d8855332747e7413f87fe04fa146ccf11c5909762a683f700c218f2100d3d9146907ee00e90a483bb405c2dc825722ca03be9e78606812347cc07786f70dfa1b94220809101b6013c7dc815503ba0ffc3ce94ff18ee253c28984a50cc24ef48f091e3051a52c41f184330152505c9f989ea82973014593853517f1046656c8b75065e2dea04ccaa715862bdc2eb8aea8123036c048811901320f7208cc09101b6013c0a580e901de1bdc37e86e5003a04645c787a723c64ef433094b1009e1e742d5411984ba03bc37b892b119207ea048c0ef0dfa1b9406d801d12ce08041548099012208dc01281a90f4e2a8c67d869d05aa013c08c956729d10aa607786f70dfa1b9422080db009e00741548b8f0f4e258c33a814110ee1082154c20104bb00740778967046f0d8411b873d0e6a304211bc36117d61cc45f3420181de1bf408e894f03f7036c07786950dee013c00e8267058e26443ce867508e2050443b813d0c4a17843ba41e38cf21dd20edd08705c241ba077d1f30882076c00e80ef0b0610448d281e50956285c2f983ef23c6526c3d38c0f192e320c6a48d5d19d6113c61e40ef8882076c07787a70a3a110421685050a064ef42f940ef81de07740fd80ef03b6416c22080db00e608dc10081e30be6188c2e185c107fe046211bc4410bea32ac2fc857b0b02170c15441fb81de08dc0eed095002a3a6c81b8f1d17ba41c2077c01d01de303c4af86970e3e196c32586590b1a11c4220801d181e565ca4d825d0be503be22081db003a1a5411b847101de4a4c34a84410af616040ee85df10ee045c21940ef803a07b422085f50bf2160407781fa846f0074165823701b50b2e220833f0bea32ac2fc857b0b0210c42e182f481df170c18f94bd05ae03ba154c0e328ca145ca5e830316ee0b2c15442f58d2a2324495858d0d7a0c0c8e942e19d323c6c5ee903485b7005484a4291a15a3c7481b8e9b193a41c20fdc1fb20b62a2c241425d8402036a124c6cb063a02a421942378402078c3dc892b07fe193486093cc8403013c0ee879c83db1c9438f82c50c96242a0f2c7e10821078e20b842483b708d465584410a39069626481a483af52f41c041d1814621aa0ddd3e51c25069623689da82e7006c40b416b88921d1a0a3c4410d3104463f98110828315ec293413f88ae48b209ec4411265003e04f800e82631104895412b86b64a5207ac66712ad03c602380f481db0b9409e40e185c21dca05cc69112f102561728cd68127027ca78402b85b600aa037c74721021164784402b85ae0974195401f8256069200ec1e3003a172400f80950de201ba00ec0e123e6038489b81e3003e0074053858f026100762e4801f03c6025403786fd0172038400e858f003200ac2e9858f005211ac2e4801f03c6) (q (ReplayFast.packedGroup 6 0x45a2060d16f04961e44060433781262302197c337001d0ad6a45879c83bf0cbc0ef82b506970054848432faa8e3ee40ef8ea103be384401c903f015e1e2c3e6923307d601742b4832f0396090a1a0c75d23460e2c0d6433f90264b0a197d3e51c21077e0ef82b5052644cc225943107de0f1c23d879b065e4e0219dc4f511290cde45d85311fb50cc600a8e8a83bf3ee40ef432b9c56537c73541df856a077c19583311aea398410a803d002a3a441f585690f9e39ba198c2b503be005484a832b03be0cc46e592a90f1627141f5856921ca3772198ca350f16271425783eb065f387428d432b83be3a9415a81df05260054225953b1bfe00e4a9a8762864733343cf430584822e620efc2b505260c140ef8223002a12bc9a1824514da2cda182c293056a077c111914d095e450c9a18245166e4f940db89ef15b1077ea9d805d229a293418283ef03be112c00a847b10761e147458a3513de02c217fc24b20650b965e99032856b428c15a82e5087e44cc2be90a71a6a34e421442e59d2a0bfc15a832b05ca30d403a832285cb12bc51a878b138a01749b6856905c90cae18290a68647367482a817b21c10b568d0835c856b0bfc16a843f0532088c8538b37019a45341828acd056a3ecc262905485ab0bfc14c822305a90bfe14980d51d2a034478b845905fb219481842e78dea0b9a17dc64f200d0bd658f852b17490b061608e3a85cb439481842e18d9e519208ac13302290b5e3ca80c085833acc7a582a988b22192037c06f10ca408a0b9c02f02e50a4e85782c105520a4c84e42c1858242ba16ac23f166d0b06154909d0582382c0668f1f089e018481c94470dd6564a160c2c1213a0054a9d908a85830aa411190b31c164f9459b830504890aa606a909d215e3a740688228852741cc705800307ee3c7ca23903884bb0ffc37a87eb07460e743c642299e3e113c4329038844b08343ce42138ade0892107c25529cd07ee7f083f71b8501962d7825508b6207432190f7117623047ed93fd0c0a07dc9db806506ee0b020f2c76b13ba16cc09f824b1fde25ea0ddc26116d9052e7ed80938f2e024a09fc5b32252092ca4989f281eb03d40488729003a06ec382813f12ce44dc7dc822305322d8a09fc01d0e5204fc048843d02961c7c3628fa8837703d40fd414b8e52304c39d873717d6083c60841319fe2414c1458f6c81eb00742a6813f0e0a1c1c381868f002a1ca40988967012206ec7dc87290296079460082370af206a40d5911117fa2c9c55b8b590236355c07a8e1283cb1ca40a58c01046e06a40d58b8f22222c9c55b85a716b2046c1798bff03ee166c6ab82c08377172403687290dce06ec34a814b094e48e41e241bb864e300411b8353069206a40d58afd178a2f545938ab701f20b943358292829707944a781bb16b104c62a68091003a10f43948c03027e04c43958701035230040a58485108e137c2bf83c8841f1214423857f069904fe394813e82631ca409887328413093417b8a7e83ff00fc1fb947283db526c38f86c50865077623480790e0a112c2a68839045214e441782470b26284c29d83ec827f3014a5b8967026307b47de4091827e4274220813f0122007409880cd14160774a8e8e7d1c7a082494c849d15d907760488131141600741ed8cc7027e415c283839503ba113412e821283bb11047be817b15e6009428e4131827e024400e813103fe083c068905703ba03347258e691ae253741fb959c841f033473e41ff819a547473e8e9f03fe39a401f83f7041651cc72d8569056d04c609f8091003a04c482b8395002a084c91f878b13ba09bc123820f089a0976480825c841f3efc847817900f211a45928af2826304fc048801d042604c4226820f04bb03447054131808a02bc3c391130262034470741318dfa0fdc09893a6842700549dc90772032417c61e82f700f211a41f7887f295d083e02286fd07ee04c44064209819a0fdc0ffc0d11ae107760668e9e827f077409f81ff0e0a0244394801d019a282c1ed92411612331c82a8395041e2fac1a2837907522f3417f8209157a03e471d4209a0aa05ec7a541dd84260eb409f81ff012207740668e491cce028427d820883bb084c1d6813f03fe115c3828729003a01141549055072a083c00e8729088241540ee809d1f1e13ec0bc80b30f061f0c2d6825d0e4a4684a5b8967058a0cc492a85f284bb41547c781791611083e126820f28362fac5c7825c8553084c1d6844103fe04fc0488729003a1bf415482d50e4a526ca0d80d1033a17cc5098dd30ad2126c81142d583fe04fc2208213075a0aa43828b090b1254347a542a9813a115c3828729003a093410480ef03ba13ec11a8f88851b093407742778146082212ec24d298e2eea104c4570411094617b887e842741ac0ffc13f0e0a0244394801d0a9a07fc39291a10e3e506c16a8365033a196c3578a1309ae084a114c46900f2153422b8705107e20e429c8883105e164c88c83ed082614da109c72905c22f545db8b2717f20e541cb8277049a094434981230edd07fe09f854d0e0a30120eed597174904fe0fd8091003a112c2a6813f0a9a112c0ee80cd1d45077696f847c827f0334741847d10761e1451a80d11be1024609f81dd0e5234b40488ff5003a42840ff8e9301aa3804105902e83ff04fc0ee801d2142) (ReplayFast.packedGroup 6 0x2a6c52a84cb075100ae038814b024e0a4c01a81df2a7a0054027844b00563a1463182271cf100ae25f83190a0e4f14a9e802b24f23d244328eae805700540a8804f0f161e144ee883b08f60fbc0158c55037b0894136402b809e00aca45878e82a33bec432901480e3077c01a812702960a4c068801500e206f4120807307fe06ec2338a551536132c0a88bf515b105460aa8c7702a206a41d441bd9cf23bec823804b1f3101c6027953d0a0e4f141208377163e06540d48b83037600aca458b3704d22db445e82c700e206f49e0954b06ae533a0ddcc550375052e06880d5024e00d40ef82930436052c7838e851fd2010cac3902082971bd41d282e7047e0d8c071866e812b13ec0c4814a801309d419a80951de60024825421b8436395499d83648437091410d8ad90fb22fd210dc24506ee2b6458f81a90436416c905825a843709145c1821b1fb23bcc02195872019086e56c920b06f9049e0ef803520d5012e9c18783261500d601a870b05fa00d402582930896384481f83f71671042601f85b6809700d438582fd006a34f402590b70696013c3ce821d0212035475090b5193a40fa084c3ff02aa31dc0398a5515361e34265839f0211012e17e8293006a077c69e804b216d04269ad87ea809703541a58073089635541218ea100964aa43b1878b0f060fbc4ee90d702aa042485a825d1536168c122836509a20ef44fc8b910fd61454168410984aa3f6c8f68181070a3f0201ac2fd052600d408481270886112c00183ad027200fc1fb880d1dda127405185b3254104e60018d88824f042417e81df024e1dc4a239042824f0bf401a8109024e015400181df251e110c10d93dd04ca04e41fb8c5b288e410209cc5bb0272384c620876d05c20022132c05516e6110c0528467005610a432e864d037e17142ce8567152e0ccc0f082d922ba0614ab5421b802a3374a239026824f0a4c17e81090896049c9f181ff1c29049e0ef80350212088c2c593e3069a2d84ac6812726860e9417386f5088633fc25989b30eb6294416a4127a7c608f45cf410981aa00d2076c0151cc900d617e829303be00d4076928d00063ca40c58e2b002a013c1d286f50eae2df49a1877709663c340c08eb70f3a3da41ac8eca81db00d417e8293000603b4715844b12023622076c03505fa000c0ef829301da3ca40018e2b008a02bc3c589c508961d8c1f783ad0212049c3a1844b113a3bdc27d84151dd9049e0719185072d03b679480ed06f23882076c045015e1e2c4ee844b0ec60fbc12280ed0fb21d0c56c40ed82aa0914905838515b206a45c1837906fa3b5201ad28d01da0bf4149833f006a0054225937b1d4a011405787630f060fbc09382650b123e0a093c15518ee013ca9e8507278a0c64a45879d212900d61d286f50eae1d6c9a18b7d05ce013c0aa937b19fe1ddc26d86ab07164bf4717948b04360d64093839d066229ac384842700690e761d680452b0e02bc7c8878309f64d4219fc0ed05fa0a4c19f839d1d4a011405787530f050e76027839d07460cc43ce820d074e09b41258e6a87531ddca1182cd12620e1a1d3c7e31c9a39d471f817700150e8e0aa80152a4e038c07484b30d9e1bb43708d3b0cc23a2c63c8a5500123a8a1cec44b008a561c05787630f161e0c1f789c5072e3e440c48f6927063d621cbc15518ee013ca9380e311c612cc90386cf01ca054494b913d291652a41c39040867f03b417e829308960cfa1c2d125035a2794320433f82123a940aa8507278a54f402780450ec60fbc63b82d7030206542ee948b00be026a16bc155224a33ec3bb8ccf0c81089e1ac879c821304248928195252206a43fd4109802a04241f783ff08f620ec3c2923f1d1504260aa953d18ee0d6432040ed85fa0a4c00181df251a0e14076822701da0c9c040844b02aa042411f8ad915622c7c0d48b83067e1d3427d80c105ae3f5a19fc2eb01e6038c09d847722760cfc5d2439181c612cca5942278dea0e943ad823f218e0d7a0c5c2e70dea4d0c0aa84b309b6162c9f1866f15722fec6068b05044e2f22076c24501da416c0848b1f136206a48df82a515b22e0c19a8b74821306247e240ed82aa2ac40848b1f136206a48df8ad917060a941be8b7501f203b471a856d0ce23502084cb990302062c2958d3f174a05545588ad90eee0e9c3a582a5174204245ba438588960e041c8920b02aa0e1411f8ad915620b5c7308fd7008a561a16bc56f05ae3d5473780fb12290e4611f8376870b0b9c37a815902aa482c2c593e30cde303455c8b05012a2f221c0c37904850df619c833517462dd437682ac86f315bc1b24377830233ec1bb8591174a14ac5cc4377830233ec892953d01522e64294852b172a2e940b9838523421ddc1ff83a70f190bf617e90a284071b8467d8203004a139c0d642d78496518c16b432d9e9649b47b342039582080a168c07314aa119c311842880ff0b44167807f0a7d0bf617e81df05260ddc00183791e2e116474a9477065a41521bdd59310e20034a48432d9c0640c40308165aaaa27240da8791065a05921bcc2230b160a649f18b6086ef02ac94643658b1609145cf43618182399a1acc21b0a0e4f14a4589f9032a1dda17ec0031e2e0a4c22c80d505fa3a520aec15d1e110d4e00090f6869b162c9f18ac508122fca049c3ad0126))))) (q (q (q (ReplayFast.packedGroup 6 0x66c18a41619ee238ec7ae8f671e660eb448a80690b9649aa082c10502c205f47248e93031213ec22c836082fb1ca42c48afd160e2b641aa94a515e611dc39a8b08820b41540be82271c923a4c0828e86844f41540be80bb24f204fc1fa82810f0505f67b88e3b00963cca037c14502fa1b3c0378e7b20ba2f0c80b406f82c23a5428d849d0176055493c93170f161e0c1f789dd21ae0e140c0925d00dd05f674a813f2061058605d82c11ee100963948afd004a2c1c39d872d15e62c240d4859119f50096394802520aa0c649598b090e6a2bcc0d4834919f500961ca8af30352009467d4145806a1ca40268155028902b674b906d0137421402282e4806b035401a405184f63c3201ac161015a00d400e822704ca014400a80d102aa492c0be84051d223c4c84d809b1fe50996068924b002a007484d8e9120ce12b4789425d87aa399204dc255255244243c1820d21ae026c02f90f6844f02b4a8b80348443031480a40359f7200d20cdc8050d524b4201ac161015a08840b080ad01a2492c11380ad2496058400a8e8b02c20054056924b01a200d40c5cefb089e054201ac0ad02aa09741d28d910a022df49a182e7006a062c0d684e30d56222c027819b25f909760b08015015a492c06881211e1a096e4329026844f0054113423d87420e6c16e42279d223c4c22788652059088600a95048437113c432420387ce4f4c358416181aa058405680d12a2e3ee400e829083a700740ed419383ce21e4184832c82c3074c056924b02aa034429180811d2a058419382610326080c1d2821a82c302b492580d1214a058478c9085113e3ee48364161815a03449259055214a05542918f1704aa05840bd82ca82c302040b08179044223047b3920b1f4d088612a87910f2a26544ee94a9067209ba10dcbf7176e2ecc559855305d6217496a88150579080e85490871e362f0c81a416195fa058455341df9eee3d9c759889f1eb9074e056924b01a211ac328819303a61c549af82f909d5075ea558a8683a7346c69e8c8b18de2f0c66d4193a156422474d903717863c720b0c1610aa5043e150810e82b70c343d9411d89f625aa056c0d50159040622794fa818b095422d85b905ee22a43c88352815b3ee40568ea50012034400e907d21723ca464e9042815b02b400480c507fe055400e84410de204741ee946501a200747518e9d1c56393471f81591ce9031600480ad003a031400480ad0202172403683ff02aa007404084410de20f7436c946501a215a40c9849d122a2fd4058878b0f061e144ee90d7107606ec9d881d302b634246838f9d0aa2095487b8fdb0306215c13793fd00ce0dac3e041d381621e0c86a8f5f0d3e476c7cf41bb9e0a41dc7b191ef1f45064e378844107fe31dc28b84f3084610bc28186a7279a157c2c6410182023a520acc0df02ee4c02080d06b07fe055400e84410de204741ee946520aa03441fa804501661e2c3b58783003a04041408c9d29ba3b22080cf1b1f6e4e0c85040c5874a1bcc3af875b0d4e1aac8d080c5074a055446f93c301a2074c11089ad035902b605682db020102b60048101015a1bcc1d2875f0d561a9c00e875b234203141d28155278603440d680150302409c8498f0d241e090a056c0ad024f005483040ad803a172403686d90ad21104378946501c60eb409391ff02b202b47448e391ce6391c06f817713523992056c5c9015905667208e771d3e393c02484fb02ee0f0c40c90d5222e0c3473641278b921104378946501c602b47d5908b1ed647bc0688f0c8203002408090a6823b1104a0883a50a0a1f4ca8a41019d2a1104378946501c6034408040c586ba0d7c11a82aa818301cc1854035882e108ca084033aafe48fa004c1df006a002483c402b8b8a2122004c033019a049c149844b006600d40ef80090056030419384430156504437a83a505ce14143ad811d18aa098495191a117722b945d78b230d6a031208ec443282214141d286f50e2e0c941ae80e314a100ae004812703be00d4149844b005603067d28f0709f6062406090208057002409381df005600d41498033023a05640c98c5504c22edc78080612b124adc9a380850f2a2acc44181a71646062429588bb1f45064e00a829700aa4a3c13241599b020d9c6ef411d802a112c11e829728f206ec4c2846703ae2deca1287511bd900260938033088600ac01a81df0a0e0024a3b94111fd240846f988c71e0d002609381df005600d4149844b001237cc783905b00c2059481040098a0e54f40ac81270066110c052802b006a077c94c94650dda080c8e084a5034e06a46c8819318aa09841a08ae515662ecc08e80091759064e00a8a971df64054562944680e30fbc2c987788067049c149844b005600d40ef8071032600cc6f98e850072086a019d34305ce00cc00a8e7908d201e464a4033889600540198de7043b00e4562876284371a2c3b141938326077c01a82412a422b620c9c0710526141c6468193048223cc17a83048297411c0bd8f5a80e300ac06d406593ba220c86b8064806701e49a182e708d23252015c0d501a201c40a58293024e00d40ef802b002a112c0198e251c8a13ec0c480c11cc500ce027815126f61e74106821b0fca1f8c3c287db21ae00cc0588f491e5e245c757421b82aa0ffc63b807304e609b41c68c5508ce) (ReplayFast.packedGroup 6 0x52c782413b80660124067901b018a41ea067c01d20f2406c10d8f00809341ac019c0d5004a03440198e95009203e431986f10882519412195951cd638ac1d68ea318fa31e4726896b07aa13d4a088e74809300741218e6b1c56554475040338066012401280f90c661bc42209465019e090c02280af0f06435c3c5876b27f63f0c793824b23da492c85840cf84864aa43c190d71dda41047c88fdb04aa47b40c0950b207100ce09f804901aa009400e823f0066090c02280af0f06435c233801d02761c2c92583ff019e092c85793cd26461834308852b16dd00ce81f93e3006504fe068813f0289052e9fd876b2b1d051681890a5193a3c5a09fc01d20623fdc851813b8ade518cac7412785fe3c62024c043024e41aa021c0d500860cc474a404381a201140218015204e3c3464e95870696007484940438092007402141299f023f0c8ed90b082330eb41f880512a3e19942278d231a3e409c1ea8faa821f113c88294130f7504161109064818301940574027874a01cc2338623009e0d6c1ff8a5501821e749e684cb09a2009ca4540ad802a02b474640ff8496095473640f98c72007431b40658f1601943c1404da47e1e2c4ee826d27c22fdc81a4043806a428a013c6e3004e1a9c330831b06ba07641af40358086420a012cfb9009a009401a924b012103761ca817e816b1b1c121404d9f720132058c04102f6440a026c025003a00d404880b101aa51a40688015009a389c7888ef5072a0824773404d802a110406a94690e52113c02680b51cf20eb406e8197253233ec088823305ad03766348c651ce6097472340b584aa0054a3480c502da403c1ca817f04de4c1c7ad404d802a0354a348e8f20a641941ca804d02fd02c601a8025012251a482a839501aa034400e80b11c523c6c1048ee8816300d4012809128d241541ca80d501a2074c12a80b50162417205ac255266a2302058c17f1d0d013612a824b205501260ae906b2106227c85240259f720092021cf17178640c2012c0d50092009401a8043009e013400a906324961e7483a80d1041a112c2a68f0308fa20fc4ee93e1203902669c387a0808701240128035009a3a047f2801520c6492c0219074809b01247508025009200d4385834b2496011486c854d215d012602480991cfd01260aa8025002a02640248035009a02c405a924b01a23bfc661804128ce3aba05ac0d11df502c600a90612496034476b8eff0087010c661404d8132012401280350e5202ec22788650162492c02690190a9a330c0208800816300540a840998132000c01280350162492c74e854d065502c604c8003004a02b68ff80150162389a04cc025000600d40228cc30132492c1144099802a3c34037c44f04b5012604c8e7f0132012403780d11de501be0248025013200d41ca806f009e049c925879d01a2083477f8273089615341c94049804a005404c80350e5202b4823924b1516436402080491ead02b6012844f013200d4394839500de013c093924b07fe1e7410682730fca27743c2883f25ce4c2c23e81810a9a0b5c7ce406f806a1b541ca8025002a026412280ad00de482c0a58ad88163511c73240ad848a2e8c5c1941f2246046204cc003004a0e0402780991c560cc43ce820d006a1ca4024924b1cea3a741ca827300de0e9a04cc025006a0e040278003002a48fc3c589dd01323c3477b82df0f390266012923f0f16277400a8045006a0e04027958721b21534813924b0f3a0b7c82b402581aa0092037c3ff02aa31dca9e80d100dd01261ff88df01c6061493d80ff0db624440f1402586e2428c024924b013e02ec01a8025013231bc6398e7b1d260eb422c80ad1c9213ec05886cf0a36129405a8e9904aa16bc10240b587fe492c0398467153629542d183a909a208f2058d24b1d26392427d8104815b026473d8c7318de141c18c93c51cce092c54f8e59009e0ad204cd24b20620aa484e4025804a3a52037c507278a0ffc01a872905ae06540d48b83016a0ad41224025806a415436a806f0092492c7b9822702f60092037c06f009101360aa810f009a12cca7f406f806a0ffc3948185119249ea024c0ad1d2a026407c803500920554040806f0d9e28ec28d8417083a02c40be80bb1eba3d9c0ef923f08aa0372058c155032e064c976927909b21e2c4ee838480df02c493c804100de1e0c4f981ad21ae104c0c0819724ba4dda058c13f1e95026674a8035009203e482a83950daa148c040809907ea02c43c589c513ba202c41994450ba21754139826f068616c40e281f504a60b8c10c87d10faa1f5c457885911421c342a792c90e81026601a90550daa04fc024872901f214040aa819702de06b41a2901705ae0fbc82a81551ee6224498b817b093a026207cc0490a46055404080f301f20e445588b99051e04ea082ce6724be21c489440f9809a00d43949055072a549c92b80e3030a105c51286850dfe1aec33f8a650342247411b8b831642137c0944049828a012474b8f7500820b94842406f80de0d544b18ab115b203e45ba406f95762e8c58380f906a22f2a024c14502aa00d4040806f020a1b3c36a90550a3612740b0817d1c9239ec7498e87075a01240c4806924d649742e58b5282fb1b4436a92790b121e2c5538afd15b2277439d8af304de09cc0d483470496094c1778ac315de)) (q (ReplayFast.packedGroup 6 0x286046844d01620524a3b800d075a0284077814502ba16e4126844d075a13ec4b582bf1af61e5c8f640ef801a375a058c08d23e6113400683ad029205140b080b10a0e544408e812901de05646bf4129825233546e54159849a11341d6840d01de363a08ec44d1afa37346ee8255081902c60ac80b11b7604746d540b1849a02c40ae41599afa36546e681591b5105868f983be82bb35e46d380ef849a25ac0778531241d05160468473003a17240368145001a382a0a8cc3b20ae30fc6d983d51ba90526066808c825335ec1db8db8822b0034709408d88e60074006808d1c2502c62dc8150814732746eb409b872a02c2046c00d1ae611cc06d8045089a003404683ef0ef2164ca758dd6811b01141d8400d825200340468473003a005484991f3002a00fc1fb85c9075a11349b781ff101a20ec41f8569093a220c54692772892028c8078fcb204a40b410a838e811b0fdc239801d002a3a3c9b7883f110611340ff883b007e20342e483ad01463992006c3f708e60074220815d0292003434386fd222628ec41e809b08f50036239801d02ba058404d8149011a00fc1fb91f3022a11ec406883b107e20e441e849d0f92277486b877f2892059c87d800c822b05248f9815d011a00fc1fb8473003a11ec406883b107220f424e87c921ae1dfc08a81679dc255547ea4161829217240368473003a051622080a508ca140421985c10aba544458e8a1f02890576066814982520524046c15d23e605841fb936f10761f6c62d8473003a02d2006c21522ce09cc046800d038e03f475683951d790586066815c822b08548b381150119057622681ff07ee4dbc41f8883107600fc40681290b920eb40518e6a829311cc0a440a38fb64fec33980a30b72057424687f682bb1f6c051824d28da0582094c01508e600740948167212504a609483f7007e35140b381688253059c2e4806d193211cc00e81291202112c0ae416988e60074793416787ee00fc1d8416182c216d43fb86070c0a1adc2ab919c82c31a3c348860882bb11cc00e90b0814302840518da882b7113c2258d8682ab141c272414b8a0211049c2950b2a2612cc0a54153888628ec93b86830a02029423584e9143e075c3054151814613ec975414b8d462b5a0a4c01d1d450516269893080df01bc101413f946a1e1441d878b138a274c85e83ef0ad24a9a09dc2ad09761a22094c44108d2029c280855d086617042668303272e2c72093c43b097a42f42e6851e823305d453b913d0ac1043e257923307f20fac24b85790afe12bc21e8175255648e2082c05d15aa161426c83cc820318cc004401f870e007a039c0151bf9013e0278072819f16e4a04406f981210f42bf806e815b0c7c364824880e70fe42328863099a45cc604801700fa467c2d383cd0cb2106c465854103421c8469b8149140d01be8f182d2809f11ac02783f91811013e1fc85a308ce13348b987690b3a05240a9942e809b0fe443190c322e601f48cf404987f24e54861843f014a45cc3a4914a808741846749072806b48bc4cd8fda806705dca6e84fb02b5009e3cb94ee804b019493c40139f72034406a80350066009407c8043002a004c73c8e25004e3a0c31982550882012437882611cc639c4a328e4502d20c3473e850108ca222c18e8b69132e176c2194027802a00d406a8e7900e6318c01280f90066013c1ad801d20f2398ca2383ef153613343ce80271cfa0d64738842b1c89004e021802501f200d4019804f002618cc22080490de23154a32804d1dca3bcc762817901d6458a026c015009a01cc06a81552496038c5fa810f037501360828efa8027010c01280f9006a00cc00e9079009a01cc2338623013a013c1ad924b0f3a009c1ac806f1dca3bfc7798ec50b66112c27d8179061a059c41b8013242101be10d900d2032012c7c6404d806a007483c8043002a062a021d06b006b034402680350066035401280f90086012431980270159010e01280f9006a00cc06a804300de18cc3788e2b0882519406a924b00a101be039802501f203541ad84670c4638ac02780d524961e741ac80519cd639d474e842b1c99013601a864480930074037403581a201340248035008a00cc0278051008a02bc3c589dd0f3a083404c826c8137112c08040999dda09347934051802a01441d88f10809b012401a8033009e009407c86330de21104a32806f009a01146a280af07de1e2c3c189dd21aa492c1ee879d22fa04a2037c4410de20d6c11a9469277650441af91a10a0a140ca3787590d2a4ef2026c025009218cc07c86f10882519401a804502323512024c035008a00740578783009200540198f0d00e6119c31180151e1a009407c804f06b6492c3ce83590e160eb47768f1f05722272024c033006a013400e802501f2009c024404d808a0074057878b13ba00941ad80f9009201cc2338623009e492c3ce820d06b24f848088f91009640e2024c44f002a01bc04c4035808a00cc012803504c201247748f1b17ee03e431986f10882519476487a320aa08d49e191cf159d012601a80330092013c112804c809300d406a81db193a40c201acf17003a009401a80f90066009c0279055247e1e2c4ee8049024e06f2024d23f0f16079481840359e2e007401a809a806700cc02480d51cfd012606880330092033c09d8ee51dae) (q (ReplayFast.packedGroup 6 0xfe49cc804f2186017c612856901190126026802b182e30640244043805603346b9402b801a0054037906108e6010c06d802b193211a400d800d013200e403785c908e6343405090730896330c3b1907d00120fbc9bc87790b461344265861114260a1c0c089cf034e3e7c7b486ab09ee3d7a050d23d0057003400d806f0b9211cc319907b013200e4037802b076102660378043001a39fa04ac50b020901be0378043002a006c2e48e8b007204fc2578f6b2716422c2258cc30ec642541f79343149a4d74122904f04464f9412191df2ac101be021847301b6006c0378095007228d43b1878b081e271431f85ce812b10ec03780790086006c2e48c7b095e0fac1fc8119149a091411193e5166101be1f78a4d00f201bc1f7877926f2006c2e493e5048644241238a13183606640d384af07d6132c8ac83e080df0fbc4e9843b0086006c2e48c7b1c7e12bc1f58a4d0232477c11193e5048639d412295608087003400a809920c2026489985690086005400d8d251a420334037816b0129026604c844f00c2551c006801b014251dc80d816520910286aa38099001a4f943d64099819a551c0068f00811b006c22795928087003400a804320c2010c066808d002a006c2e48473226651dc2b48121012b3c3481380612b25023600a808d27ca4fb4786404388e6006c2e4800d0c660334aa38043012a51dc1308c5515ca003400d844d1e02342c824901b00c21f9cad581b4812b006c2e4822327ca162c5b093ed26a9010eaa38094805701e40068015003617242398ce9008600ac0044095801a41ea046c0151e223fc4030844f042a4f9c8154055802e536a015c44d03ba4bc200dc015003637e400a801b2122003400a801b08e60074015805520ca349c02b91f3054e50b47f8813b02620854899822316824eac2f3838880ab0154015c473003a005400d90930036023489b802a811b00342268015003611cc10e8e7880ab47cc00d802b8486005410590268037006c015954700a900ae01588d280e337c4036c0c51b9d00d623e93b1089e3632015c02b00363842015c03500da11cc00e802b003601560068dec806b006c0368e11021e11cc00e800d1ad637c46e782510069006e00d954700a901be05281c280ab0154469406781320954125904080ab033400d953b003610ec0378055193201b4239806701f20fe49d9842880df015400d84730c6654ec033c23f27ca088c59b402b80ae00aa02ac01b00da043a015c3f926f2132c90b843d00f211a4053806f0799006e006801b005647cc83c402b88e6036c006802b20f100d62268c3d00e23392015c00d08e6007483d800d006a015422683ef0ef200ac73f4055801a113461e8e7e806b003480d402b8b2600e4a75401b801a41e40068473003a090c83d820b20350036239800d006a015400a801b1bf63374a238dd08037015401a80a100ce006ca3b8dd72aa2090a00dc01b00ce028402a8035001a0eec2398c471886375c6f194df288e054c705842b0a9a36d43b8802b19b1019e00680351c21006e01a801b1c250156006803508e604e201ac03526424e9c24e844f001a11cc001801507ee006c046847b1072435c0a680a100aa4dac72e4055889e0fdc23d883921ae05340c08061268e4efc41e877f021a04cc0848215041a00fc99083c30ad24e9c24e809f08e6000c1d681ad1a764dac965851b252e140c04a80b12b160154033896303d606bc84f8f4e81631f143d74095889e0fdc23d883921ae40f49b08f92811b00d404a9321274e1274227800d07ee49dc046944708f620e486b814d0302542c076408da6424e9c24e9277012a00540468e8c812b113c480408da6424e9c24e92772a1606042d0879123663a8201ac00d08e6000c01f83f7003600d4046809501620eb4406849d25960cec776409580360fdc01f800d08e6000c01a808d012a02c62258f1e812b1d8c715408d88e6000c01f83f71e4e023456d8e2a811b1404052844324ee13a428e849d0b5a1b3c9d38821138a1742033c443014a119c176818505464ebc30b4035801a0bc200dc0ef0162028409484430036519436794a910e21f9c93a8c22803704a400d80ef016202841d6808d006a51dc6d5809520ad00d601a8067003603bc05883bb075a07ec04a8da6811b04a412a801b001a11cc058844d0bfe0eb41938151023a040201ac01b01de02c41098035183a062461d406781de0954058944728861a446118066803703bc05880a1088649dc51d849d0d9e04a408a801507de02348ee8023273230b400d408d8252028493b849d022a0fbc00a80ef0b5e0c1c058844d075a05146168c311b5e36fca3b808d1bc105169cc917300be164c87b9235041d04a60068473000602c46c4411d8bfe11cc394854d0e0a18d49814115889a1064000880c81df003470880b1814200341fb803f089a203424e936f08e6000c41c8c5b01624b2c27a8507089a0eb486f925f0dbd02c624e800324ee3c84058936b1d9902c61d694e10b723bba033c255013e005422683ad26de106486f9443107e0004033888328e6203445d856d0ad64ed4246884481430034239928c80371f9ca54400d801a005400d8df8811b0f546e8401b803611cc00e81148037023400680b1285a51dc00d81490142449494881810612375c6c482430b72095c0b881b30461) (ReplayFast.packedGroup 6 0x20408380af0f06435c7bd8459040221940c0825305a5041e04082c1005600fc1d68061013e02bc3c587830f0e1f3486b90d503e21dfc1718d4f1a9a352c16d822d038216247dd80df12b61d8481c80e1815e1e2c4ee81f30306061c06f87871d8e1e0c86a876b04962194117902903724ff4137831301c2041c3cc42e388b2434c10088650302094c7c842db807e4f8c9f2824323062452129d54d19c208b2040c02b015602041604123807e02bc3c3877f0f06209486b8061013e11545e1873924ba0f64129824f024600fc1d681f1104a0fcc8dc89bd23ce4c5c1eb909f042e45ea15dc0d71c7d00ae01580d718f631fc1168e9d057639aa015c2c103ea00ac02781450886018422c81390462040423382db02d613ec8b88120805702040a282e3005605aa171c3f308aa00fc06f9361031211443c89503243500ae1f98455007e0eb4030809f26d600ac24e86cf0782208440c89c521ae20940f880bf2ac60f6412784c30ba202e42ea408181024a32116c43708c202a4a329299057e13e411642c185ea0b046f642db857e4dac2e3822c85830bd416082e31bf22f746eb41cd88c24bdc1f782f082a7110c0a981cd05b50be61f787b085eb036400942f188c2431420d841d00d2115486b882524ba43740c0824706d90bbe0e58e3285830b8c16f82ef1c220b04010c3fb2732008421b94c1270a140424342ef81b20b7a172c0d71ad50b8e16f82e181b2035c6b942bb849616cc1d682bb1c990b7e00981488217376c0d9924e812f14f4085809685bb0c042a542db814a110c27440eb849603aa0a1c0170046050c90642d988aa0ebc04f87c30b5a1ec216bc01303ad0b5624e856910f50aa680d82a920e50b4e7bd93611e690b4697b842d1fc50b2e21b84e88583375c1548e0a839706cc0e587dd249d009e31684610e2a009a15fc0a90a0e10ca0b9c01d08c20a642df82bd0e4608d40b942bd8a7a042c9594155886e11840aa42bb88b213ec8b5926a85731f9413642b58152538a156d08b1d3a2f0c81c402791ba53e4216882d004e151a12bc83100dd08ae22d8257045631aa067c243019e375a155c50f0a224ef494d4291852201046cc42819a1e0a02082c69b020901be22d806e8093110402440cf88b6033a07ac52301e909ee36e91c0834b14240d2417384f64ad2014c02902e50a9e3f8801c854309ec2d242998c56007214bc0410aa9003e22d800e84cb0ebc19b84f504c909264b3871f0d8a145a062c0c5049203040ef4293913e3742148cc29185603046f742758c8e209a012c0af0f161e0c44190d708b622ec0378fdb0e0209d4012428f993a04c2143d3e526610a0668580c120f109ee21c801c84eb06049fb40db8366530c06d416782ce53740cd40438086150a139d1690f2a220c049852d117509962d7825500d223049ea87930e0220a49b28540800f001c1fa425d800e0a6212dc00705750946003854e8493001c619423d800e30d211bc007215108ce00390a48463001c69a4229800e30e2113c0071979089600390548443001c636421d800e3a6210dc00718e1084e0038e96841f001c696420d800e346a104c007193d08160038cda8407001c6a141ff800e35ba0fdc0071ccd07d60038f7283d7001c69841e5800e154a0f1c0072145077e0038e0483bb001c81941db800e3dd20ecc0071d25075e0038e0083a7001c6f441c5800e41720e1c00720d106f600390708377001c83541af800e3d720cdc0071e9506560038f708327001c7bb418b800e36720bfc007194105f6003906e82eb001c8504171800e381a0b7c007215905ae0038fb282d3001c7cd4167800e3cca0b2c0071f1d05860038fb482bb001c7db415b800e32ea0acc0071f6105460038db0829b001c7d34149800e380a0a2c007213904fe00390a68277001c6994139800e34e2098c0071ba504ae00390228253001c80b4127800e40ba090c007206104760039034822b001c843410f800e4202086c0071be904260038fea8203001c84140ef800e3a1a076c0072111036e0038e08818b001c61b40b1800e3f7a050c0071b8102660038f3e812b001c7fd408d800e332a039c0071cf5013e0038e94809b001c78b40498152141c095946480871a8c2a0403585160eaa015c44328c9006e0fe87c0802b555c0244007800e11cc009400d8e0a0402003c007001a00ac6f64007805600546fc8007003617241fc846724660fac526801707d216749148a28800f00d40218015003600ac0038c2d186201cc6c1806504aa4aa4aac95351b7d001e021801b000e48cc1f58037185d009661f8d87187600946cf4007800e00ac00d85c908e6313c027804c806b001c00a802b00361724239808d271600d46fb408d803617241fc877907d62934514855f2451013670780358a9a0402003c02b000e00d4226844b114e50dc7074035ab0a0232003c043003602740158035107620e43c2899521ae49e40578001000e025492c8d8d089e013204ac41309ea025487b81271aed02560938da4809b006c015803510761e140578007013a0132046c01b008611f441d87bf000e0274015804da4b244e46ed40498a8e151428480948087010c00a802b1bf1010e015801b008601240ad95471abe0fac2b4804d1acd01be86b832e809b092c1bd90e4809300ac0218049182a013a024c0490056)))) (q (q (ReplayFast.packedGroup 6 0x9043ba402b804200ec01580bb01130fec153808080a354f4116402b803a00ac0558013251900ee02890610056014401d8299019241e2028c03b0532008405d8081020200ec028802101760a64040405180760a6401585ff00262b140f1806908aa01141d6809f015e4c5c3b387390f0619cc2b5824f104a07c41eb93630da6122c43080b910d227cc3e186b310a100ee01d801d08c216fc05d8051059e197c2d4833280a300ec00e802100a600ec00e8461004216fc98880bb029e061425980e32a1a5124356896d119204f41df850309de06fc02c812e807700ec830802b00760bd40288def00722f4c80e40518056032401dc02b00420bd401d80510a664242040c4b300a610dc040929901121f62040c14f00a6519c05b405180a212cc0298437253202ec6fc908b1cba0802028c461015648fc3c190d7104a04dc92e805105b24d8c29782ac80a306041f783f30912382c20d818921da36d201dc02b015600ea015c02100560144029c4b31431014601580d901ae11840408051036e014c7408d6b1caa16fc14c8439054e00f4a5683ef261a50e473c405380a200ac06c80d7036e118402985bf053210e415394ad07de35cc01f930d0ef63f8c74540538056035c0408ea080a30084040802b01b2035c230815f053210e4a5680bd029e02ec0288059015201fc14c85bf26220164073945f00a653dc8f580ad05560a6c92a8cc52856075464d859f0322454205ec1b1278605ca040c02b01b2035c2e4808101ca35ac05e82451caa08542c582231dba2cd2072c0810b9200ac06c80d7017a09142c58223265206dc59a40bd810217240158021017602de02c8461029e0614259843702aa038c47182a3252e236430e86ff005e18b416e801f03590206010802b010202260a78185096625b469f95091192140c27784f3025a0fec26b4081853a0082029d311064648944798206805700ac027947b004100ae01080bb0026009c25984432532053c1358053014a0614259947908860bb447180e9054644f469d929703c2185c07294b10b3a10243874027802600ea010c0271ebe008405b8081054216240408021003a10e414c80b7295a43141f782a1011200ac0139469017a405482390c901d61e0a05ed1a70f064322040c021003a035c04040b7804e008400e80d7010202dc7af802b0042007421c84610b7e434c15f8088816f009c8394089804e3e7a040c0271cfd00ae010802b0542148c013801d0872118414c85bf218a52b41f784071bce36646d687b10f06035c6b5804118ba0a52015c0270042007401580d91b3100ae0138021003a10e423082990b7e00ac15f94c1017a36b42c48de7055e37aa015c0270042007406c82e4804f008405b8027003a10e423082990b7e52b4083802b1fc63daa015c7831469009e010802b016e009c15085890ff21e1c3bf85bf003a118414c87831fc600fc0308439218a0fbc8fb9457011215a424e80fd0be61b3c00e8439053252b415094692a2e128c816905b148a3eba013c021005602dc00e829901ae10e4a5685bf05963a2c00e8439053243141f7803f0102009c3bd83b31d4900ae0a9802b0042007421c8299054e52b41f7801d08c20a642df92f31ed5054e0158021020f0aec00e402b816e041c010801d0872118414c85bf057e5304015908b21a63eaa083c0b7007e008400e84390532035c15394ad07de3a2c00e8461053216fc3d8877b261a3a7400e843908c216fc15f829927ca39340618317056e39d205bc0b70042041c00e843908c20a642df80d9054e52b41f792f31b35041e010801d01b2035c6b040bd880e4e8205bc021016e0a8405e8589003a10e414c90c507de11842df87f90f061ec4a2b849d01b2545c00e8439053252b42518dfe817b0b8400e40b7804202dc00e843908c20a642df93a1057e0fbc06c85890ff21e0c3d883fb1bee002c6d740b7875a008400e8461053216fc21c82bf01b2035c6b18d7101be0624a6084591ada4ccc05e84510f2205dc6b49401046a359c0e88d648057007421c8461053216fc9d082bf07de16243d892ee804300ac83c80b7020e00ac0dd80210192418209bc46b039a0bc421682f8820f00ac15480b7820e00ac05b4107837600ae0a9810700560b040af813700425164848415f81ae3a8209bc021026d054e0158f7f020e00ac16080d71d4242bc8698d551aa608b47e0413787e64242083c02b03c503861f98459007e01844108819104620cc86b88250f021ed405f83d9261a14a429a82690e7d020623583f305a100ae070802b01020b0415d810700423daa083c03f08aa0fcc0578ca3194e1a82070c1f501030204015810705820084070846b007e0184280843728b2287c3238d211a4608b4813877d015e16247d58f4304964c5c8f38a230f0604d409b94150942127c2b58211061d03861f98d1f1a4a3484691822d0b123eac0709026820f0b04040802b007e01840918101015e1434a8587830b1205ac0c090d721aa256a040c10700560b0401080d702a600fc0308c7f1d1631ec63e822d08aa393473585b324da092c8b8815f19a645fc27e8d2b2436084410b81b90ada04d4040415387e6035c7454107805611ac2808a1f009e08c40a940e1807e02bc3c38061013e0eb406f87650f06435c86a9407050a0382040c30f24d900ae160803f0056) (ReplayFast.packedGroup 6 0xc0c5d440bd8de21bf405bc45b00c200047358ea50eaa39d2057c27b05d9028e58e85410a161b0c21940a180023a8203dc0011d4901be0008e9c808709548b491ed00260542007c87121ae20c4007806f22d223047ed88bb09ea0b5c08681810e02010a038c1ff249603ba036c12b29ba0532032c00100163a8a02bc0011d15008e0008d72803339fc000c02305ea00646d080af0002028c17a816d00d9010e232825880030004011c03912e2008a000c2f50032368416f802305ea01b429184030086000402290f7185630a46f787910f2a01944ca89dd1106015a021c02305ea02f2011c00b00460bd470940238046010c00c80a120f5008e03880191f020bd4036804307f64e6400b8023099a053c278807b14ce268a03dc2f500da010c1fd939900fa45cc266814f09e2467c87e849d08be30241dd80ab0cae26d403d90b511ca090a03dc4cd029e13c49cc807b00fa02dc9b881a129b22322038c039003203040388f6c8183010c057c2f500a601b2051c01903e9015e12a845b0c864aa4a5494d703ee4ff410c940500ad02862018f8080ff4c3c121406d80da00e403086fb00fd01b60368131003201b40c581d700fe02840c4815113fe028a050c22b03be00640c5920f014247ec051cc9d03a501b603680a300fd01b6057807f080601b205ece111882311406040af8032368203fc0bd001601fc0ba811d08b202ba03fc00b216202f4005807f2a0e116451a82010f06062486b95551f2502be12588aa80ff00647c0407197a63d4a033c62f0db100968cb81dc8033009403080410df60064021c00b0465008651a87871d8e1e2c3e68215051601c200cc021015e117c00c944d086e019c03f800b017628641308c551476140452580c90e8a031426e80428193151c2a0819703520c8426d858915c22b7c5738ae315fe0dcc9928250818b1d144ec86a303590066a268501086e12bc987935d031a2b5c00c86810a42180a033c0210016019c21b94ad08ba302405780b986b6542c8b99385014a068443e8d3680cf01fc00580250082019c0628bd3017240f2062c00b212502e61f99458815f01fc005806721610296a859385099a069c4c6407f814a54f4033807e814b019c057407f8a4610dc00580250082141ca329299229a1b3c9e2849d09621294062807f198e1bc4372871f019205ec052878321ae1ed40c0912501722afa064c43719fa412c82d91e3056a414c070916c818b10dc94c8507278a519422c85230016009493c88650f06435c3da818119f644948d086c101722afc58d817b069e404a05cc023094a10dc34d938d00520c0c15f8563148502be01290d300163f0a03fc00b2169019e020897100490086200807f00ce0104010828120f501fe033802500fe0eec01090b502460fec849407f87de116c03f406780ce00941f7845b015e01fe12a807e815f019c1fd840108720fbc01280411a2241846869169050e1e4c90988290da6164c0a08a77209202960bd90c880cf0fec200800b20f6002c1f780250176424c22a806700ff0104534897d0f221e1440d95010ff1009616f80d9004901c614b82d5039100960528025004201c2012c02505be002c58180cf1c2500960128041001601fa012c0b90016029401280d91be2100402080af0f161dac526810b1b9102e601280d90171009605280f301b20a44200804101e602ec01280a51bde45342c48a4d1b8e46ac6ec40bd8016384a05cc00b1c2d029617a80a50776008402080f3017602e42e4802500fd02e60528c9d04aa0bd422d80b9018a0a3c53383fb1bba03746e680bd0ff21e2c3c1888321ae02fc02f8a432732164cacc8dd4818b029464e82f5052502f666385888173029464e82f51bb1029605283bb0042036411940a5877600847094089802605c203fc013018a05c202dc44108da067c2808d5914761bbca888263059a1104053846d0a0212a202bc26f151e387a01dc76b1fa100ae10a803d0efe1f2c933400b807600ac00580210802035c153823f086a1184200848906b60a9c0168403229a12bc9ae801f031a012c89082fb002e055c0d5914503d2146c82c8267006f0464092401f886a007a015c00b004200dc015404b8802063443d84f309da005c17d867b121645641648a4309ad00de20084af26ba06342b48037015e1e2c4e294c480770084987800a805f21cc5b38b5d090a1cd45a5402b8016008420080d701b2100c257930f26ba063411181b70ad200dc0158061005e0bbc718402f895e4d742b482a714521b3c11f85d516662b1c43a80fb280500ae0058021080212bc0c6803726ba15a406b80d9261e06dc6b281cb1acd002e010938b0015007e25787aa80170084257843b005602ec005805b029e48c4828851b030a238ca4c8a031a76108c216802f005227a42778d3f11921d3c00f400b807600ac005822502d6012c0a2400b805600ec0108fb900fe015c257843b14521ba4520850315aa05ac12d81f50b1202cc3c1800b028901fe114822703d6434c0bf40578412083c8f7815a807700ec9c580208077013c05d8021087e015c0528013003a12bc919936d227a4b2c2a492970c3a146c03f8503007652fc07c82bc80771ea42c2402ba29a008605d80210056022401d402b805606ea05bd24b00b24a3c266814f21fa45cc9cc84f11a6e12e43d281430d56)) (q (ReplayFast.packedGroup 6 0xf400181c500c6031201ec00f00aa356492080d1014e51a4220805b044a08ec05e8721058a0dfc97c82a5165e2cac1948b2c802b015428090e9098200540588109012a000c1f9844104ea0cf200acd590e02015400a8003038a05f42298a35004f1e2c44184ff0251005687484c1001e01546ac924107b600e4068946900b6089400390c90f161e0c3c3876b104a1dfc889801502de04540ae817d032604741ca8b0d22da0c3407e8788802b01b43ef833c801f009c00a827f04fa003c066823b047e0e94379835c804f005416182cf001e034410f82cd00aa097c0698203047a0234aae820480371a4400d4015a1d2005426d84cd099e1374069800f033e5344394805501a2148c12e8223019e091ca6d80770b5627e401381e5162e2d6c5ab8aad06ea1a3417981fd023604ec94e402790ae215444c87bd007a009c159811b0d4a2aba01ecaa916262c6417586a4804f0dd40444015a1d21334069800f0e5203440cf8523002a009c12e822308122b145a88b15169e2d340f2885710aa22643de935705620acc0444027a1d21334069800f033e015401e80272aad00f6069800f01a2005487484cd04ba03541f780cd020205240318243007a013c04592e10ef903562799395079204cc2b48149009e43341214015a1d21334069800f033e534439480d108da148c26f86ab09c2097411180cd01aa2b1406d888b08360f2c00b88f10029036e12e846d243a091c00a40d5962a2aac5a78b4d0236079442b88550d521ef495f8089167e0ac4492866e819f033406980d1001e097400ac2432212013a007c0d32a2e033c00790e900aa12d42668491033e53442368231002a1c4438c81050b0a198420e94b1263a16ac163921c801f43a4260819f29a20154068846d01aa06942668149046200543888ad50b0a10fc1e783ef020208cc19e800f104d03569cb80cf800606ea02ac0a70b1e034c00181bb019e067ca6881a5014e1404458843b01aa161c02a40d588da029c28084af191211d4340936c819f030c11840c98e5203e459b40c5946a1e2c3c389dd0efe08549fa81cf071a04cc9744041808209343d1404381a6010a061c0d30069030606c80428057485482683ef0ad200aa05fc46d08be008a05ec46d0ab9026604c819b0416064a05dc0cd016902e6126805e816b035c01140af81b2008a051c0a70d7d027e0b381928003000405a409380024d52047c0011da10226000818e80fb000475e407b80023b02038c0011d9d01be0008eca80d30004648406780023b8a032c0011d6d01860008ef680bf0004776405780023c32026c0011de1011e0008f26808700046c4403f80023c0201ac001191d00be0008c86804f1c04119810104860484229828c80470004026400f8f0a28d4027400d800238aa005c0011e49001678f800180160004007800d000a3a8a006c0430a02003422f8a1f00160fec05c94c0800b003c02b800f05ea0014021800d08be00bc013826507e6008a006c2f5008600140178027001e00340058001043a086c110803503fe16bc12a93d521ee00fc04981130e021adc3c88793270a206c3bf882901de0fcc58683d90b2a0f041e1811f091615b44254043801e0034037402f801e003400580011f7200bc0ec8e9f1ae24c3cacf8e5a805f003c000801f009d009e0008e7f001f035c01780270886035451d86cf000a16bc00785d0805f002c06b8232804f003406b81448033028c219400d8032035c006802f01c5003600c80d7000a1724291800b008e009c0068005117622143cb8042804f001400580470032009c044815d00c24d843c88793062e265440d877f044a51dc04a91671f2e0fbca18817c808f00642219465005f1b3c0028459001600bc08e80892252266caaa402f800a52a412b887080330004027801900ca000412a845905ea4ccc05f879310523a2c00280011ae6567c121930f1cfe09cc1ec401980160004751800505ea000400c8593022635ca00cc255000a16bc00585c9298218c41ad83fb08ba302422c809f0176290c1f29309002e017c03e923327aa43dc4fc87010f22297400c83ad0fee1494120826116d5009e0fa80d7000238fa012c42d0b82170c2ec8618800b001406b8024800b0004750800b00023a8c01280d9000235cc12a802501b200140e08223000206dc01384390dfa1474217842311d251a400595a322d20fbc3ca8fed13ba01ec0f68271005e0e3439d82e8804f00140e080bb004a03640058001036e088c07f826104762ca2012c025004d00d6000806100d201c2012c005004a11140e08035044a1bf436e8239198e1474282816328dd00d600581c1017600d4044811d015e018401e82150366064c14581c70f8e435c88090da806b02ec0e080af01aa111401a959f01b604c201ac6f1289228eca32849d006a1e440334035811e1f6c9fd816702ca011c01a4067a2d2010c0eb40258016001411b81dd004a1e443ed93fa804b03540ef800b004a08da002c0670486000405e821328ee0894005823708b6110c06a81df00c245a40ee87910b72023c3ed897b29ba216c1848161000a004465a929903b612749f581b4817b47cc013406780ce090a050c9411511019e06b80a101b2019a05bc65d0c9a15eca954067800235cc000800b1d46000406180bd18f631fc03380b7046a09e4a3785c10b86) (q (ReplayFast.packedGroup 6 0x13c0b5802b028a032c0904007801a0004003400d801606ea003c00b00050006000800b0271000600580010a0e02ec010801d053200340178011044a001c864878b0ed6027c00085070022089401f801d0532004c0a24011805e00042818505003a0d6c0128299053e00d437e851b093a28a4017801d06b6000428280250a060a7c0dd8507017600842c48039003a0a641d687f928ae1e2c3c3876b1d8e048400a81030022037c42d815c802b021404180f100320252009c03304650006a8884410a3a00741ad80250882000401f82990dfa17a44b38225003a0d6c0128441000200b400980bb0532006c58d803a8027110400e835b004a0004009928301f1004ea88802f007e110400e835b004a00b400b8299095e127401484c1088e000405d8021007200dc0098031007a0fcc01181bd02fa05a42c48705004e3174a928225002a02c201ec4410002007401680170532071408a80ed029a0eb427d8277025500c6018803d038900c605d80210072110496e88270f0a191c01880228027004c08781c30b12203a01fc01d06b6110401f8501008e0092019c121006605aa01ec0bb262e0086005804e803b002c025801d009a1bf4220803d001e0b9c9a1941109ce14143ad80210e4d00f61d2804c8077003c02481d9002605d4093803902f6010405981590f1600ec01e404d809a1104005801d01760894119804f005651940b580410241013600586f1009704fc07a800f028900be17a802e806b003404c4005806a0012012c41d004900560f78014804300840fc4007801a001a024c00f05ad011e05f8a1e805700340fa4023801a06ba009c195001b008c00680bb01de004c017820d008e000c0e28a3500ea10ec3c3802b0211011e00983b48047450c25981bb000600740a594490045011611983fd03c5002607c8008801b003402281bb0006011c2599448808b011403a40478776000c007802381f2024409f400d87a600340dd80030882003c259814f030a34fca8685190046502ca8d400d8176004c017806313a60fbc12e800c808b0a0c13e934a8087000c0dd401f8176013a000c01f000100fe0518000800b001404b403d87b60002001c003000100dea698000806b11bc000402d800a10ca011c199000100860ce80008037031c000401788d2000200ac441007900368e4804e8017034c0004005814e0006000802301b2035c071802f001a1b3c00285c9010200540234005800a00040c284b31192512400540058002008c4b68503029e003c25984ef09e60fec01484d711c604b402c8d3e8003003c0008005004610dc061930f005a12bc200935d031a0a9c025912105f6005c0ab8a2904ce00dc5394005800a000400d80570002008c20084af031a005c9ae8f8b001a3ee401780c3086e0464030802100c9006e03f8022800b00040118401008e0004007806500463e2c006914d0b123ee4257935d005e4c3c1218569013a018c01c8453075e008c21b82152a4a1e2c3c1878713ba1f3441281f10efe07240438289051604cc09a80fd09da13cc26083df27ea09b41b48601003620441cc8729049251d45aa4001807e0004021800b006a008c02283ad001e10dc0248a35008e1e0c2d789f3000a1b3ca70946500dd01260248022806b0004021800b001e00d4032404981b200ba01ac0af005e00d451a8783000a01a4011805100de3da42c4843700be16cc065912f0fd201842b48093269a29dc2e293ae808702d40064001815e00bc03280b5001a01ac022809d0b920eb4000806307e646e451a89bd2a664c5c8f3878b0f06084410b813501ee127c250876b104a1d842ac857510be449c247921f0d2242fc263888906224b3a000c0af00ca003c02b802308ba02d4006802f146a1e2c3b58437018652b41fd8a670532302402380490086018453b80b70001010e05a800d0086023c85980cb0099010e05a800d0172026a01ec0b714ed00be0218148803f029c231843280330934033400f807a003c00c80d700190066007803d018200f400f8019001e00fa00cca350f0e444c01e8019093a286200cc0390032003c8b693a507de513405280568033003c00c800d01ae00f200cc03d01b2006402a8501001e49f4367801f1322016c814804c80334e2c01e845f086e140421980190b8a1d2402a8a1f001e036402d927d14321b3c1819029005d006601e843700a601b422f8501003213643d5406d88be18c4244406785ee0ae202dc045007237b202ac053001e002a029c06d28d2003c0298067007a01540f3807b02f2140493e89070bd223b2029c03d08be140450f805b007a51a4280805300e6416a029c03d001e51a402a81e700a601c414c8077011e0c344f54077807a1404039c99124f901c647b807080db00f422f8501143e016e2c7805a80ab10dc22f8111015a0e0c9fb4053807a17fca34845f0a02287c00780c301b2014c0a3805500b601b4047807d0082416a036c117132224ac888836e80b7051c061843708be140421980a10d9901562808a1f015248aa01ec023001f034c00740158b5e433a007d38b002a3564380805501a20334874821d03fe01cc260800f01de114c1f9833d105607ec44184fe801f35640078055014e01e40d180030e42110405e40159ab2003c02a819f002a01e40d187210a16232a00ac0d10292005410a81c10156) (ReplayFast.packedGroup 2 0x16000421d8002800300040214003805e002c00f8001000602ec002800d0376017425783d10ad20112002c00b000e02ec257843b001e002439480f9001a01745699233252e0012006c001001200bc9f28953047e0322004c001001600340078008801b001c00584af268608948a6800f0176)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34185 : (runProg 6 (evenMask 217) (s34185,get4 s34185 0) p34185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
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
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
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
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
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
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h24 h38 h46 h52 h56 h72 h78 h80 h85 h108 h110 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z7558,(R u1 Z3 1)⟩,⟨(R u91 Z967 91),(R Z4528 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1855 108),(R (R Z5847 u56 56) u112 112),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2824,Z6858,Z2824,Z2824⟩⟩,⟨⟨Z141,Z3823,Z7771,Z141⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4696 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u72 Z2044 72),Z6094,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u121 Z2977 121),Z6998,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z480,(R Z4152 u78 78),Z480,Z480⟩,⟨(R u91 Z1427 91),(R (R Z5176 u78 78) u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6536,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3211,(R (R Z7133 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z724,(R Z4352 u22 22),Z724,Z724⟩,⟨(R u91 Z1590 91),(R (R Z5457 u22 22) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,Z6738,Z2585,Z2585⟩,⟨Z3359,(R (R Z7288 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7596 u85 85),(R u65 Z24 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4564 u112 112),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1894 101),Z5973,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2855,Z6887,Z2855,Z2855⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3864,Z7810,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1352,Z4728,Z1352,Z1352⟩,⟨Z2137,Z6204,Z2137,Z2137⟩,⟨(R Z3074 u52 52),(R (R Z7031 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4226 u112 112),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1496,(R Z5221 u22 22),Z1496,Z1496⟩,⟨(R (R u110 (R Z2381 u78 78) 110) u112 112),(R (R Z6586 u52 52) u116 116),(R (R u110 (R Z2381 u78 78) 110) u112 112),(R (R u110 (R Z2381 u78 78) 110) u112 112)⟩,⟨Z3259,Z7164,Z3259,Z3259⟩⟩,⟨⟨(R u80 Z760 80),Z4384,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1644 80),(R (R Z5503 u22 22) u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2636,(R (R Z6760 u52 52) u116 116),Z2636,Z2636⟩,⟨Z3432,Z7359,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R (R (R Z7628 u52 52) u85 85) u116 116),(R u1 Z40 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4614,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u110 (R u101 Z1939 101) 110),(R (R Z6013 u52 52) u116 116),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u57 Z2923 57),Z6915,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z324 u8 8),Z4066,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1377 27),(R (R Z5066 u78 78) u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,(R (R Z6278 u52 52) u116 116),Z2170,Z2170⟩,⟨(R u121 Z3138 121),(R Z7055 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4270,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1525 u22 22),(R Z5348 u56 56),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2429 u112 112),Z6621,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨(R Z3289 u56 56),Z7210,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z883,Z4436,Z883,Z883⟩,⟨(R Z1734 u38 38),(R Z5604 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2732 101),Z6798,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3477,(R (R Z7392 u52 52) u116 116),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3776,(R (R Z7737 u52 52) u116 116),(R u1 Z89 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z4658 u56 56) u112 112),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1987 101),(R Z6052 u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2945 121),Z6958,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4108 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1395 27),(R Z5104 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2259 108),(R (R (R Z6436 u52 52) u85 85) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u110 Z3187 110),Z7093,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z639,Z4304,Z639,Z639⟩,⟨(R Z1551 u78 78),(R Z5404 u56 56),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 Z2519 121),Z6714,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3317,Z7254,Z3317,Z3317⟩⟩,⟨⟨Z927,Z4474,Z927,Z927⟩,⟨Z1799,(R Z5735 u112 112),Z1799,Z1799⟩,⟨Z2788,Z6830,Z2788,Z2788⟩,⟨Z3525,Z7526,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R (R Z7563 u52 52) u116 116),(R u1 Z8 1)⟩,⟨(R u91 Z982 91),Z4536,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1867 u116 116),(R Z5851 u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2831 u56 56),Z6862,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z163 u8 8),Z3833,Z7775,(R Z163 u8 8)⟩,⟨Z1321,Z4704,Z1321,Z1321⟩,⟨(R Z2058 u112 112),Z6134,(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u121 Z2981 121),Z7004,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z501,(R (R Z4176 u56 56) u78 78),Z501,Z501⟩,⟨Z1447,(R (R Z5189 u56 56) u78 78),Z1447,Z1447⟩,⟨(R u101 Z2313 101),Z6551,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3233,Z7137,Z3233,Z3233⟩⟩,⟨⟨Z739,(R Z4358 u22 22),Z739,Z739⟩,⟨(R u91 Z1597 91),(R Z5463 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2589 u116 116),(R (R Z6744 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3376,Z7312,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7602 u85 85),(R u65 Z28 65)⟩,⟨(R Z1063 u22 22),Z4578,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z1898 101),Z5989,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2887,Z6893,Z2887,Z2887⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3874,Z7815,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1356,Z4921,Z1356,Z1356⟩,⟨(R u108 Z2147 108),(R (R Z6220 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u108 Z3094 108),Z7039,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4240 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1501,(R Z5313 u22 22),Z1501,Z1501⟩,⟨Z2389,Z6600,Z2389,Z2389⟩,⟨Z3264,(R (R Z7169 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4396 u112 112),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1654 u88 88),(R Z5507 u22 22),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2644 u116 116),(R Z6766 u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3439,Z7365,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R (R Z7693 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u24 Z1150 24),(R Z4624 u112 112),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u37 Z1959 37),Z6017,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2930 121),Z6924,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z352,Z4074,Z352,Z352⟩,⟨(R u91 Z1381 91),(R Z5076 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2197 108),Z6366,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3149 121),Z7060,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4278,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1530,(R Z5366 u112 112),Z1530,Z1530⟩,⟨(R Z2433 u112 112),Z6628,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3295,(R Z7217 u85 85),Z3295,Z3295⟩⟩,⟨⟨(R Z905 u22 22),Z4446,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1759,(R Z5639 u56 56),Z1759,Z1759⟩,⟨Z2753,Z6804,Z2753,Z2753⟩,⟨Z3489,(R Z7491 u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3786,Z7743,(R u1 Z101 1)⟩,⟨(R u24 Z1206 24),(R Z4666 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z1997 101),Z6067,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2949 57),(R Z6966 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1399 27),(R (R Z5120 u78 78) u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2269 108),(R Z6445 u85 85),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u110 Z3194 110),(R Z7099 u85 85),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z644,Z4312,Z644,Z644⟩,⟨(R u27 Z1558 27),(R Z5419 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,Z6720,Z2541,Z2541⟩,⟨Z3325,Z7260,Z3325,Z3325⟩⟩,⟨⟨Z932,Z4494,Z932,Z932⟩,⟨Z1814,(R Z5748 u56 56),Z1814,Z1814⟩,⟨Z2794,Z6840,Z2794,Z2794⟩,⟨Z3551,Z7530,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R (R (R Z7584 u52 52) u85 85) u116 116),(R u1 Z15 1)⟩,⟨(R u24 Z995 24),Z4544,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1881 37),(R Z5870 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2839,(R (R Z6878 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u72 Z173 72),Z3841,(R (R Z7791 u52 52) u116 116),(R u72 Z173 72)⟩,⟨Z1329,(R Z4712 u56 56),Z1329,Z1329⟩,⟨(R u121 Z2093 121),(R (R Z6156 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7008,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z509,Z4190,Z509,Z509⟩,⟨Z1462,Z5196,Z1462,Z1462⟩,⟨(R u101 Z2322 101),(R (R Z6556 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3240,Z7143,Z3240,Z3240⟩⟩,⟨⟨(R u80 Z751 80),(R Z4366 u22 22),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u24 Z1615 24),(R (R Z5477 u22 22) u56 56),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R Z2593 u116 116),Z6748,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3384,(R (R (R Z7328 u52 52) u85 85) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R (R (R Z7608 u52 52) u85 85) u116 116),(R u65 Z32 65)⟩,⟨Z1068,Z4586,Z1068,Z1068⟩,⟨(R u101 Z1903 101),Z5995,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6903,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3881,(R (R Z7844 u52 52) u116 116),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1363 27),(R (R Z4962 u22 22) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6232,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 Z3106 57),Z7044,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z560,(R Z4256 u22 22),Z560,Z560⟩,⟨Z1507,(R Z5317 u22 22),Z1507,Z1507⟩,⟨Z2398,Z6612,Z2398,Z2398⟩,⟨Z3270,Z7179,Z3270,Z3270⟩⟩,⟨⟨(R u1 Z833 1),Z4410,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5535 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 Z2708 37),Z6771,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3446,Z7372,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,Z7702,(R u65 Z65 65)⟩,⟨(R u24 Z1155 24),Z4638,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u37 Z1969 37),Z6024,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2934 121),Z6931,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4088,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1385 91),(R (R Z5089 u22 22) u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2205 108),(R (R Z6387 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3160,Z7067,Z3160,Z3160⟩⟩,⟨⟨(R u108 Z606 108),(R Z4288 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1537,Z5379,Z1537,Z1537⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z6682,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3303,(R Z7224 u85 85),Z3303,Z3303⟩⟩,⟨⟨Z910,(R Z4456 u56 56),Z910,Z910⟩,⟨Z1763,(R Z5659 u56 56),Z1763,Z1763⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z6809 u85 85),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3508,(R (R (R Z7497 u52 52) u85 85) u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,Z7747,(R u65 Z117 65)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4676,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2009,Z6071,Z2009,Z2009⟩,⟨(R u57 Z2953 57),Z6982,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z455,(R Z4134 u78 78),Z455,Z455⟩,⟨(R u27 Z1403 27),(R (R Z5141 u78 78) u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2274 108) u112 112),Z6497,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u110 Z3198 110),(R Z7106 u85 85),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4322 u22 22),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u27 Z1565 27),(R Z5431 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2561,Z6726,Z2561,Z2561⟩,⟨Z3337,Z7267,Z3337,Z3337⟩⟩,⟨⟨Z936,Z4504,Z936,Z936⟩,⟨Z1819,(R Z5773 u112 112),Z1819,Z1819⟩,⟨Z2798,Z6846,Z2798,Z2798⟩,⟨Z3569,Z7537,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7592 u85 85),(R u65 Z20 65)⟩,⟨(R Z1013 u52 52),Z4552,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1890 101),Z5960,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2850,Z6882,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z186 72),Z3860,Z7795,(R u72 Z186 72)⟩,⟨Z1345,(R Z4720 u56 56),Z1345,Z1345⟩,⟨(R u121 Z2106 121),(R Z6181 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7014,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4214,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1476,Z5205,Z1476,Z1476⟩,⟨(R (R u110 (R Z2377 u78 78) 110) u112 112),Z6568,(R (R u110 (R Z2377 u78 78) 110) u112 112),(R (R u110 (R Z2377 u78 78) 110) u112 112)⟩,⟨Z3247,Z7149,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z755 80),Z4376,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1629 u16 16),(R (R (R Z5490 u22 22) u56 56) u112 112),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2618 u52 52),Z6754,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3408,Z7353,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R (R (R Z7623 u52 52) u85 85) u116 116),(R u1 Z36 1)⟩,⟨Z1141,Z4600,Z1141,Z1141⟩,⟨(R u101 Z1934 101),Z6000,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2911 u88 88) u116 116),Z6908,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R (R Z7851 u52 52) u116 116),(R Z298 u78 78)⟩,⟨(R u27 Z1369 27),(R Z5043 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2159 108),Z6261,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3118 57),Z7050,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z586 u16 16),Z4263,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1516,Z5327,Z1516,Z1516⟩,⟨Z2406,(R (R Z6616 u52 52) u116 116),Z2406,Z2406⟩,⟨Z3277,(R Z7202 u85 85),Z3277,Z3277⟩⟩,⟨⟨(R u1 Z849 1),Z4426,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5582 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2716 37),(R Z6793 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3454,Z7376,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R (R Z7727 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z1193,Z4648,Z1193,Z1193⟩,⟨(R u37 Z1973 37),Z6034,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),Z6951,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4098,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1390 91),(R (R (R Z5098 u22 22) u56 56) u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2251 108),(R Z6417 u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R Z3181 u46 46),Z7087,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z618,Z4296,Z618,Z618⟩,⟨(R Z1547 u78 78),(R (R Z5399 u56 56) u112 112),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u57 Z2497 57),(R (R Z6694 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R Z3313 u112 112),(R (R Z7244 u52 52) u116 116),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z920,Z4464,Z920,Z920⟩,⟨Z1787,(R Z5713 u56 56),Z1787,Z1787⟩,⟨Z2781,(R Z6815 u85 85),Z2781,Z2781⟩,⟨Z3517,Z7512,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R (R Z7763 u52 52) u116 116),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4684,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6085 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2973 121),Z6992,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z471,(R Z4144 u78 78),Z471,Z471⟩,⟨(R u91 Z1423 91),(R (R Z5165 u78 78) u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2290 37),(R (R Z6518 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3202,Z7126,Z3202,Z3202⟩⟩,⟨⟨Z679,(R Z4336 u22 22),Z679,Z679⟩,⟨(R u91 Z1580 91),(R Z5443 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2573,Z6732,Z2573,Z2573⟩,⟨Z3343,Z7271,Z3343,Z3343⟩⟩,⟨⟨(R u27 Z947 27),Z4518,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u108 Z1846 108),(R (R Z5819 u56 56) u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2803,(R (R Z6852 u52 52) u116 116),Z2803,Z2803⟩,⟨Z3575,Z7543,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7559,(R u1 Z5 1)⟩,⟨(R u91 Z971 91),Z4530,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1857,(R (R Z5848 u56 56) u112 112),Z1857,Z1857⟩,⟨(R Z2827 u56 56),(R (R Z6859 u52 52) u116 116),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z150,Z3824,(R (R Z7772 u52 52) u116 116),Z150⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4698,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u72 Z2047 72),Z6100,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u121 Z2978 121),Z6999,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z481,(R (R Z4164 u78 78) u112 112),Z481,Z481⟩,⟨(R u91 Z1428 91),(R (R Z5177 u78 78) u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6538,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3214,Z7134,Z3214,Z3214⟩⟩,⟨⟨Z735,(R (R Z4354 u22 22) u56 56),Z735,Z735⟩,⟨(R u91 Z1591 91),(R (R Z5460 u22 22) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2586,Z6739,Z2586,Z2586⟩,⟨Z3372,(R (R Z7289 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,(R Z7597 u85 85),(R u65 Z25 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4570,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z1895 101),(R Z5977 u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2856,(R Z6888 u85 85),Z2856,Z2856⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3866,(R (R Z7812 u52 52) u116 116),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1353,Z4730,Z1353,Z1353⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z6217 u52 52) u116 116),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7032 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4228 u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1498 u85 85),(R Z5231 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2382,(R (R Z6587 u52 52) u116 116),Z2382,Z2382⟩,⟨Z3260,Z7165,Z3260,Z3260⟩⟩,⟨⟨Z770,Z4386,Z770,Z770⟩,⟨Z1645,(R (R Z5504 u22 22) u56 56),Z1645,Z1645⟩,⟨Z2639,Z6761,Z2639,Z2639⟩,⟨Z3433,Z7360,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3706,(R (R (R Z7629 u52 52) u85 85) u116 116),(R u1 Z41 1)⟩,⟨(R Z1146 u85 85),Z4616,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u110 (R u101 Z1940 101) 110),(R (R Z6014 u52 52) u116 116),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u57 Z2924 57),(R Z6919 u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z326,Z4068,Z326,Z326⟩,⟨(R u91 Z1378 91),(R (R Z5069 u56 56) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2181,(R (R Z6280 u52 52) u116 116),Z2181,Z2181⟩,⟨(R u121 Z3142 121),Z7057,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4272,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1526 u22 22),Z5353,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2430 u112 112),Z6622,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3291,(R (R Z7211 u52 52) u116 116),Z3291,Z3291⟩⟩,⟨⟨Z887,Z4438,Z887,Z887⟩,⟨(R Z1735 u38 38),Z5616,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2734 101),Z6801,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3483,(R (R Z7393 u52 52) u116 116),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3780,Z7738,(R u1 Z92 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z4660 u56 56) u112 112),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1988 101),Z6064,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2946,(R Z6961 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z429,Z4110,Z429,Z429⟩,⟨(R u27 Z1396 27),(R (R Z5108 u78 78) u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2263 108),(R Z6440 u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3188,(R Z7096 u85 85),Z3188,Z3188⟩⟩,⟨⟨Z640,Z4306,Z640,Z640⟩,⟨(R Z1552 u78 78),(R Z5414 u56 56),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u121 Z2525 121),Z6715,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3319,Z7255,Z3319,Z3319⟩⟩,⟨⟨Z929,Z4476,Z929,Z929⟩,⟨Z1808,(R Z5736 u112 112),Z1808,Z1808⟩,⟨Z2790,(R (R Z6835 u52 52) u116 116),Z2790,Z2790⟩,⟨Z3545,(R (R Z7527 u52 52) u116 116),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3603,Z7565,(R u1 Z9 1)⟩,⟨Z985,(R Z4538 u56 56),Z985,Z985⟩,⟨(R u37 Z1878 37),(R Z5852 u112 112),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2834,(R (R Z6874 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R Z164 u8 8),Z3835,(R (R Z7787 u52 52) u116 116),(R Z164 u8 8)⟩,⟨Z1324,Z4706,Z1324,Z1324⟩,⟨(R u57 Z2067 57),Z6138,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2982 121),(R (R Z7005 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4178 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1450,(R Z5190 u78 78),Z1450,Z1450⟩,⟨(R u101 Z2316 101),(R (R Z6553 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3234,Z7140,Z3234,Z3234⟩⟩,⟨⟨Z742,(R Z4360 u22 22),Z742,Z742⟩,⟨(R u91 Z1598 91),(R (R Z5466 u22 22) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2590 u116 116),Z6745,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3378,(R (R Z7316 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7603 u85 85),(R u65 Z29 65)⟩,⟨(R Z1065 u22 22),Z4580,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1899 101),Z5991,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2888,(R (R Z6897 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z247,Z3875,Z7816,Z247⟩,⟨Z1357,Z4942,Z1357,Z1357⟩,⟨(R u110 Z2148 110),Z6225,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u108 Z3097 108),(R Z7040 u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u91 Z555 91),Z4242,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1503,(R Z5314 u22 22),Z1503,Z1503⟩,⟨Z2392,Z6609,Z2392,Z2392⟩,⟨Z3265,Z7172,Z3265,Z3265⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4402,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1659,(R Z5508 u22 22),Z1659,Z1659⟩,⟨(R Z2645 u116 116),Z6768,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3441,(R (R Z7366 u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z7695,(R u1 Z45 1)⟩,⟨(R u24 Z1151 24),Z4630,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u37 Z1960 37),Z6019,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2931 121),Z6927,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u72 Z380 72),Z4078,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1382 91),(R Z5078 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2198 108),Z6370,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3150 121),(R (R Z7064 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4280,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1531,Z5371,Z1531,Z1531⟩,⟨Z2434,(R (R Z6674 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3297,(R Z7219 u85 85),Z3297,Z3297⟩⟩,⟨⟨(R Z906 u22 22),Z4448,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1760,(R Z5648 u56 56),Z1760,Z1760⟩,⟨Z2758,Z6805,Z2758,Z2758⟩,⟨Z3491,(R Z7492 u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z113,Z3789,(R (R Z7744 u52 52) u116 116),Z113⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z4668 u112 112),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u101 Z1998 101),Z6068,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2950 57),(R (R (R Z6967 u52 52) u85 85) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4128 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1400 27),(R (R Z5123 u56 56) u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u108 Z2270 108) u112 112),(R Z6448 u85 85),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3195,(R Z7102 u85 85),Z3195,Z3195⟩⟩,⟨⟨(R Z665 u78 78),(R Z4316 u22 22),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u27 Z1559 27),(R (R Z5424 u22 22) u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2547,Z6721,Z2547,Z2547⟩,⟨Z3326,(R (R Z7261 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z933,(R Z4498 u56 56),Z933,Z933⟩,⟨Z1815,(R Z5749 u56 56),Z1815,Z1815⟩,⟨Z2795,Z6843,Z2795,Z2795⟩,⟨Z3563,Z7531,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3618,(R Z7586 u85 85),(R u1 Z17 1)⟩,⟨(R u24 Z1000 24),Z4546,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 Z1885 37),(R Z5871 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2840,(R (R Z6879 u52 52) u116 116),Z2840,Z2840⟩⟩,⟨⟨Z177,Z3854,(R (R Z7792 u52 52) u116 116),Z177⟩,⟨Z1330,(R Z4714 u56 56),Z1330,Z1330⟩,⟨(R u121 Z2096 121),Z6160,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7011,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z510 u78 78),Z4198,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1467,Z5197,Z1467,Z1467⟩,⟨(R u110 Z2361 110),Z6558,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3241,Z7144,Z3241,Z3241⟩⟩,⟨⟨(R u80 Z752 80),(R Z4368 u22 22),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u24 Z1617 24),(R (R Z5481 u22 22) u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2594,Z6750,Z2594,Z2594⟩,⟨Z3385,(R Z7330 u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,(R Z7609 u85 85),(R u65 Z33 65)⟩,⟨Z1138,Z4588,Z1138,Z1138⟩,⟨(R u101 Z1904 101),Z5997,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6904 u85 85),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3882,(R (R Z7845 u52 52) u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨(R u27 Z1365 27),(R Z4975 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z6241 u85 85),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u57 Z3111 57),Z7045,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z565,Z4258,Z565,Z565⟩,⟨Z1510,(R Z5318 u22 22),Z1510,Z1510⟩,⟨Z2400,(R (R Z6613 u52 52) u116 116),Z2400,Z2400⟩,⟨Z3271,Z7180,Z3271,Z3271⟩⟩,⟨⟨(R u1 Z836 1),Z4416,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5538 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2710 37),Z6774,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3447,(R (R Z7373 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7703,(R u65 Z66 65)⟩,⟨(R u24 Z1156 24),Z4642,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u37 Z1970 37),Z6026,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2935 121),Z6948,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4090,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1387 91),(R (R Z5090 u22 22) u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2207,(R (R Z6388 u52 52) u116 116),Z2207,Z2207⟩,⟨Z3167,(R Z7082 u85 85),Z3167,Z3167⟩⟩,⟨⟨(R u80 Z608 80),Z4290,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1539,Z5381,Z1539,Z1539⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6690 u52 52) u116 116),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3305,(R Z7225 u85 85),Z3305,Z3305⟩⟩,⟨⟨Z911,Z4458,Z911,Z911⟩,⟨Z1765,Z5671,Z1765,Z1765⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6810 u85 85),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3512,(R Z7498 u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R (R Z7759 u52 52) u116 116),(R u65 Z118 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z4678 u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2011,Z6072,Z2011,Z2011⟩,⟨(R u57 Z2954 57),Z6983,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z459,(R Z4138 u78 78),Z459,Z459⟩,⟨(R u27 Z1404 27),(R (R Z5144 u56 56) u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2275 108) u112 112),Z6498,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3199,Z7118,Z3199,Z3199⟩⟩,⟨⟨Z670,(R Z4324 u22 22),Z670,Z670⟩,⟨(R u27 Z1566 27),(R Z5432 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2562 u52 52),(R (R Z6727 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3339,(R (R Z7268 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u27 Z938 27),Z4510,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1822,(R Z5775 u56 56),Z1822,Z1822⟩,⟨Z2800,Z6847,Z2800,Z2800⟩,⟨Z3570,Z7538,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R (R (R Z7593 u52 52) u85 85) u116 116),(R u65 Z21 65)⟩,⟨Z1018,Z4556,Z1018,Z1018⟩,⟨(R u101 Z1891 101),Z5962,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2852,Z6883,Z2852,Z2852⟩⟩,⟨⟨Z191,Z3861,Z7796,Z191⟩,⟨Z1347,Z4722,Z1347,Z1347⟩,⟨Z2112,(R Z6182 u85 85),Z2112,Z2112⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7015,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4216,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1477,(R Z5214 u22 22),Z1477,Z1477⟩,⟨(R (R u110 (R Z2378 u78 78) 110) u112 112),Z6570,(R (R u110 (R Z2378 u78 78) 110) u112 112),(R (R u110 (R Z2378 u78 78) 110) u112 112)⟩,⟨Z3251,Z7150,Z3251,Z3251⟩⟩,⟨⟨(R u80 Z757 80),Z4378,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1635 80),(R (R Z5492 u22 22) u112 112),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2619 u52 52),Z6755,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3413,Z7354,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R Z7624 u85 85),(R u1 Z37 1)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4606 u56 56),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6009,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 Z2915 57),Z6909,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z300,Z3891,Z300,Z300⟩,⟨(R u27 Z1371 27),(R Z5052 u56 56),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u110 Z2160 110),Z6262,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z3132 121),Z7051,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4264,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1519,Z5328,Z1519,Z1519⟩,⟨Z2407,Z6617,Z2407,Z2407⟩,⟨Z3280,Z7204,Z3280,Z3280⟩⟩,⟨⟨Z852,Z4428,Z852,Z852⟩,⟨Z1712,(R Z5583 u56 56),Z1712,Z1712⟩,⟨(R u37 Z2719 37),Z6795,(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3456,(R (R Z7388 u52 52) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R (R Z7729 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z1194,(R Z4652 u112 112),Z1194,Z1194⟩,⟨(R u37 Z1974 37),Z6038,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),Z6954,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4100,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1391 91),(R (R Z5099 u22 22) u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2252 108),(R Z6418 u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3182 u46 46),Z7090,(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z621,(R Z4298 u56 56),Z621,Z621⟩,⟨Z1548,(R Z5400 u112 112),Z1548,Z1548⟩,⟨(R u57 Z2499 57),(R (R Z6696 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3314 u112 112),Z7248,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨Z921,Z4466,Z921,Z921⟩,⟨Z1788,Z5714,Z1788,Z1788⟩,⟨Z2783,(R Z6816 u85 85),Z2783,Z2783⟩,⟨Z3519,(R (R Z7518 u52 52) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R (R Z7764 u52 52) u116 116),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4688,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6086 u52 52) u116 116),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2974 121),Z6993,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z472,(R Z4146 u78 78),Z472,Z472⟩,⟨(R u91 Z1424 91),(R Z5171 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2291 37),Z6525,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u110 Z3203 110),Z7128,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z688,(R (R Z4342 u22 22) u112 112),Z688,Z688⟩,⟨(R u91 Z1584 91),(R (R Z5450 u22 22) u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2574,Z6734,Z2574,Z2574⟩,⟨Z3351,(R (R Z7283 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u27 Z951 27),Z4520,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u108 Z1849 108),(R Z5824 u56 56),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2804,Z6853,Z2804,Z2804⟩,⟨Z3577,Z7544,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R (R Z7561 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u91 Z977 91),Z4532,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1859 108),(R (R Z5849 u56 56) u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2829 u56 56),Z6860,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z161,Z3825,Z7773,Z161⟩,⟨Z1307,Z4700,Z1307,Z1307⟩,⟨(R u72 Z2053 72),Z6105,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u121 Z2979 121),Z7000,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z483,(R Z4168 u78 78),Z483,Z483⟩,⟨(R u91 Z1429 91),(R (R Z5179 u56 56) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6540,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3219,Z7135,Z3219,Z3219⟩⟩,⟨⟨Z737,(R (R Z4355 u22 22) u56 56),Z737,Z737⟩,⟨(R u91 Z1592 91),(R Z5461 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2587,Z6740,Z2587,Z2587⟩,⟨Z3373,(R Z7307 u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7600 u85 85),(R u65 Z26 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4574 u56 56),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1896 101),(R Z5978 u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2857,Z6891,Z2857,Z2857⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3868,(R (R Z7813 u52 52) u116 116),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1354,Z4732,Z1354,Z1354⟩,⟨(R u110 (R u108 Z2144 108) 110),(R (R Z6218 u52 52) u116 116),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7033 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u91 Z548 91),Z4230,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1499 u85 85),Z5276,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2385,(R (R Z6588 u52 52) u116 116),Z2385,Z2385⟩,⟨Z3262,(R (R Z7167 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨Z776,Z4390,Z776,Z776⟩,⟨(R u80 Z1648 80),(R (R Z5505 u22 22) u56 56),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2641 u116 116),Z6762,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3434,Z7361,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R Z7631 u85 85),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),Z4618,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u101 Z1941 101),(R (R Z6015 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2925 57),Z6922,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u72 Z334 72),Z4070,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1379 91),(R Z5072 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2193 u44 44),Z6289,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3143 121),Z7058,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z593,Z4274,Z593,Z593⟩,⟨Z1527,(R Z5356 u112 112),Z1527,Z1527⟩,⟨(R Z2431 u112 112),Z6623,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3292,Z7212,Z3292,Z3292⟩⟩,⟨⟨Z898,(R Z4442 u112 112),Z898,Z898⟩,⟨(R Z1737 u38 38),(R (R Z5634 u56 56) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z6802 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3486,(R (R Z7394 u52 52) u116 116),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3782,Z7739,(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),(R Z4662 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z1995 101),Z6065,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2947 57),(R Z6962 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4114,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1397 27),(R (R Z5111 u56 56) u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2264 108),(R Z6441 u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u110 Z3192 110),(R Z7097 u85 85),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z642,Z4308,Z642,Z642⟩,⟨Z1553,Z5415,Z1553,Z1553⟩,⟨(R u121 Z2529 121),Z6717,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3321,Z7256,Z3321,Z3321⟩⟩,⟨⟨Z930,Z4482,Z930,Z930⟩,⟨Z1812,(R Z5737 u112 112),Z1812,Z1812⟩,⟨Z2791,Z6837,Z2791,Z2791⟩,⟨Z3546,Z7528,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,(R Z7578 u85 85),(R u1 Z10 1)⟩,⟨Z989,(R Z4540 u56 56),Z989,Z989⟩,⟨(R u37 Z1879 37),(R Z5858 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2837,Z6875,Z2837,Z2837⟩⟩,⟨⟨(R Z166 u8 8),Z3839,Z7788,(R Z166 u8 8)⟩,⟨Z1326,Z4708,Z1326,Z1326⟩,⟨(R u57 Z2070 57),(R (R Z6153 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7006,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4180 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1455,(R Z5191 u78 78),Z1455,Z1455⟩,⟨(R u101 Z2317 101),(R (R Z6554 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3237,(R (R Z7141 u52 52) u116 116),Z3237,Z3237⟩⟩,⟨⟨(R Z747 u16 16),(R Z4362 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R Z5470 u22 22),Z1606,Z1606⟩,⟨(R Z2591 u116 116),Z6746,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3380,(R Z7322 u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7604 u85 85),(R u65 Z30 65)⟩,⟨(R Z1066 u22 22),Z4582,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1901 101),Z5993,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2893,Z6899,Z2893,Z2893⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3879,Z7817,(R (R Z269 u8 8) u38 38)⟩,⟨Z1358,(R Z4945 u112 112),Z1358,Z1358⟩,⟨(R u110 Z2150 110),Z6229,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R Z3100 u116 116),Z7042,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u91 Z557 91),Z4252,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1504,(R Z5315 u22 22),Z1504,Z1504⟩,⟨Z2394,Z6610,Z2394,Z2394⟩,⟨Z3267,(R Z7175 u85 85),Z3267,Z3267⟩⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u112 112),(R Z4406 u56 56),(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5517 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2700,Z6769,Z2700,Z2700⟩,⟨Z3443,Z7367,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,Z7700,(R u65 Z63 65)⟩,⟨(R u24 Z1152 24),(R Z4634 u56 56),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u37 Z1961 37),Z6020,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2932 121),(R (R Z6928 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4082,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1383 91),(R (R Z5084 u56 56) u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2201 108),(R (R Z6385 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3155,Z7065,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z603 80),Z4282,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1533,Z5373,Z1533,Z1533⟩,⟨Z2443,(R (R Z6675 u52 52) u116 116),Z2443,Z2443⟩,⟨Z3299,(R Z7222 u85 85),Z3299,Z3299⟩⟩,⟨⟨(R Z908 u22 22),Z4450,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1761,(R Z5649 u56 56),Z1761,Z1761⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6807 u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3495,(R Z7493 u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3791,Z7745,(R u65 Z115 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z4670 u112 112),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z1999 101),Z6069,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2951 57),(R Z6969 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4130 u22 22) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1401 27),(R (R Z5131 u78 78) u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6494,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R u110 Z3196 110),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4318 u22 22),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u27 Z1560 27),(R (R Z5427 u22 22) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2558,Z6722,Z2558,Z2558⟩,⟨Z3327,Z7263,Z3327,Z3327⟩⟩,⟨⟨Z934,(R Z4500 u56 56),Z934,Z934⟩,⟨Z1817,(R Z5771 u112 112),Z1817,Z1817⟩,⟨Z2796,(R (R Z6844 u52 52) u116 116),Z2796,Z2796⟩,⟨Z3564,(R (R Z7535 u52 52) u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7588 u85 85),(R u1 Z18 1)⟩,⟨(R u24 Z1001 24),Z4548,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5954,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2841,(R (R Z6880 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z184 72),Z3858,(R (R Z7793 u52 52) u116 116),(R u72 Z184 72)⟩,⟨Z1331,(R Z4716 u56 56),Z1331,Z1331⟩,⟨(R u121 Z2100 121),Z6162,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7012 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z511 u78 78),Z4202,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1469,Z5198,Z1469,Z1469⟩,⟨(R u110 Z2372 110),Z6564,(R u110 Z2372 110),(R u110 Z2372 110)⟩,⟨Z3245,Z7147,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z753 80),Z4370,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u24 Z1621 24),(R (R Z5484 u22 22) u56 56),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2606,(R Z6751 u85 85),Z2606,Z2606⟩,⟨Z3388,Z7348,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R Z7610 u85 85),(R u65 Z34 65)⟩,⟨Z1139,(R Z4594 u112 112),Z1139,Z1139⟩,⟨(R u101 Z1932 101),Z5998,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2909 u88 88),Z6906,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u72 Z285 72),Z3883,(R (R Z7849 u52 52) u116 116),(R u72 Z285 72)⟩,⟨(R u27 Z1367 27),Z5020,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2157 108),Z6249,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z3112 57),Z7048,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z567,Z4260,Z567,Z567⟩,⟨Z1512,(R Z5321 u22 22),Z1512,Z1512⟩,⟨Z2401,(R (R Z6614 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3274,(R (R Z7184 u52 52) u116 116),Z3274,Z3274⟩⟩,⟨⟨(R u1 Z840 1),Z4422,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5550,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2712 37),(R (R Z6775 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3449,Z7374,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R (R Z7708 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R u24 Z1158 24),Z4644,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1971 37),Z6028,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2936 121),Z6949,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4094 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1388 91),(R (R Z5091 u22 22) u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2209,(R Z6405 u85 85),Z2209,Z2209⟩,⟨Z3173,Z7084,Z3173,Z3173⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4292,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1541,Z5389,Z1541,Z1541⟩,⟨Z2488,(R (R Z6692 u52 52) u116 116),Z2488,Z2488⟩,⟨(R Z3311 u112 112),(R Z7226 u85 85),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z914,Z4460,Z914,Z914⟩,⟨Z1773,(R (R Z5689 u56 56) u112 112),Z1773,Z1773⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6813 u85 85),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3514,(R Z7499 u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,Z7760,(R u65 Z125 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4680 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2016,Z6082,Z2016,Z2016⟩,⟨(R u57 Z2955 57),(R (R Z6988 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z462,(R Z4140 u78 78),Z462,Z462⟩,⟨(R u91 Z1421 91),(R Z5156 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2276,Z6513,Z2276,Z2276⟩,⟨(R u110 Z3200 110),Z7119,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z676,(R Z4326 u22 22),Z676,Z676⟩,⟨(R u27 Z1570 27),(R (R Z5439 u22 22) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2563 u52 52),Z6730,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3340,Z7269,Z3340,Z3340⟩⟩,⟨⟨(R u27 Z941 27),Z4514,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1825,Z5787,Z1825,Z1825⟩,⟨Z2801,Z6848,Z2801,Z2801⟩,⟨Z3572,Z7541,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7594 u85 85),(R u65 Z22 65)⟩,⟨Z1029,Z4560,Z1029,Z1029⟩,⟨(R u101 Z1892 101),Z5965,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,Z6884,Z2853,Z2853⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3862,(R (R Z7808 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1350,Z4724,Z1350,Z1350⟩,⟨Z2117,Z6201,Z2117,Z2117⟩,⟨Z3052,(R (R Z7027 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u27 Z520 27),Z4218,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R Z1494 u85 85),(R (R Z5215 u22 22) u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R u110 (R Z2379 u78 78) 110) u112 112),Z6582,(R (R u110 (R Z2379 u78 78) 110) u112 112),(R (R u110 (R Z2379 u78 78) 110) u112 112)⟩,⟨Z3257,Z7151,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z758 80),Z4380,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1636,(R (R Z5493 u22 22) u112 112),Z1636,Z1636⟩,⟨Z2632,Z6756,Z2632,Z2632⟩,⟨Z3415,Z7357,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R Z7625 u85 85),(R u1 Z38 1)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4608 u56 56),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1937 101),Z6010,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2916 57),Z6912,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z322 u8 8),Z4058,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1372 27),(R Z5053 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u110 Z2161 110),Z6264,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z3136 121),Z7052,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4266,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1521 u22 22),Z5341,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2420,Z6618,Z2420,Z2420⟩,⟨Z3283,Z7205,Z3283,Z3283⟩⟩,⟨⟨(R u65 Z859 65),Z4430,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1726,(R Z5591 u112 112),Z1726,Z1726⟩,⟨(R u37 Z2720 37),Z6796,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3460,Z7389,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,Z7733,(R u65 Z71 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4654 u112 112),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1985 101),Z6046,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2942 121),(R (R Z6955 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z406,Z4102,Z406,Z406⟩,⟨(R u91 Z1393 91),(R (R Z5100 u22 22) u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2253 108),(R (R (R Z6433 u52 52) u85 85) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3184 u46 46),(R (R Z7091 u52 52) u116 116),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z628,(R Z4300 u56 56),Z628,Z628⟩,⟨(R Z1549 u78 78),(R Z5401 u112 112),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u57 Z2503 57),Z6712,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R Z3315 u112 112),Z7249,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z922,Z4470,Z922,Z922⟩,⟨Z1789,Z5716,Z1789,Z1789⟩,⟨Z2784,(R Z6817 u85 85),Z2784,Z2784⟩,⟨Z3521,Z7522,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R (R Z7765 u52 52) u116 116),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4692,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6087 u52 52) u116 116),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2975 121),Z6996,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z475,(R Z4148 u78 78),Z475,Z475⟩,⟨(R u91 Z1425 91),(R (R (R Z5174 u56 56) u78 78) u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2294 37),Z6528,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u110 Z3204 110),Z7129,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4346 u22 22),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u91 Z1585 91),(R Z5452 u22 22),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2577,(R Z6735 u85 85),Z2577,Z2577⟩,⟨Z3352,Z7285,Z3352,Z3352⟩⟩,⟨⟨(R u27 Z954 27),Z4522,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1851,(R (R Z5839 u56 56) u112 112),Z1851,Z1851⟩,⟨Z2805,Z6854,Z2805,Z2805⟩,⟨Z3578,Z7545,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R (R Z7562 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u91 Z980 91),Z4534,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1862 108),(R Z5850 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2830 u56 56),Z6861,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z162 u8 8),Z3830,Z7774,(R Z162 u8 8)⟩,⟨Z1319,Z4702,Z1319,Z1319⟩,⟨(R u72 Z2056 72),(R Z6118 u85 85),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2980 121),Z7001,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z484,(R (R Z4174 u56 56) u78 78),Z484,Z484⟩,⟨(R u91 Z1430 91),(R (R Z5188 u56 56) u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6549,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3221,Z7136,Z3221,Z3221⟩⟩,⟨⟨Z738,(R (R Z4356 u22 22) u56 56),Z738,Z738⟩,⟨(R u91 Z1596 91),(R Z5462 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2588 u116 116),Z6743,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3375,Z7310,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R (R (R Z7601 u52 52) u85 85) u116 116),(R u65 Z27 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4576 u56 56),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u101 Z1897 101),Z5986,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2858,Z6892,Z2858,Z2858⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3873,(R (R Z7814 u52 52) u116 116),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1355,(R (R Z4917 u56 56) u78 78),Z1355,Z1355⟩,⟨(R u108 Z2145 108),(R (R Z6219 u52 52) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u108 Z3090 108),Z7037,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u91 Z550 91),Z4234,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1500,(R (R Z5294 u56 56) u112 112),Z1500,Z1500⟩,⟨Z2388,Z6596,Z2388,Z2388⟩,⟨Z3263,(R (R Z7168 u52 52) u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4394 u112 112),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u80 Z1651 80),(R Z5506 u22 22),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2642 u116 116),Z6765,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3437,Z7362,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,Z7688,(R u1 Z43 1)⟩,⟨Z1148,(R Z4622 u112 112),Z1148,Z1148⟩,⟨Z1958,(R (R Z6016 u52 52) u116 116),Z1958,Z1958⟩,⟨(R u57 Z2929 57),Z6923,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u72 Z335 72),Z4072,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1380 91),(R (R Z5073 u22 22) u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2195 u44 44),(R Z6349 u85 85),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3144 121),Z7059,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4276,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1528,Z5363,Z1528,Z1528⟩,⟨(R Z2432 u112 112),Z6626,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3294,Z7213,Z3294,Z3294⟩⟩,⟨⟨(R Z904 u22 22),(R Z4444 u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1752,(R Z5636 u112 112),Z1752,Z1752⟩,⟨(R u101 Z2740 101),Z6803,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3488,(R Z7490 u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3784,Z7740,(R u1 Z100 1)⟩,⟨(R Z1200 u85 85),(R Z4664 u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1996 101),Z6066,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2948 57),(R Z6963 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1398 27),(R Z5114 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2265 108),(R Z6442 u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3193,(R Z7098 u85 85),Z3193,Z3193⟩⟩,⟨⟨Z643,Z4310,Z643,Z643⟩,⟨(R u27 Z1554 27),Z5417,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2537,(R Z6718 u85 85),Z2537,Z2537⟩,⟨Z3322,Z7257,Z3322,Z3322⟩⟩,⟨⟨Z931,(R Z4486 u112 112),Z931,Z931⟩,⟨Z1813,(R Z5747 u56 56),Z1813,Z1813⟩,⟨Z2792,Z6839,Z2792,Z2792⟩,⟨Z3550,Z7529,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R Z7579 u85 85),(R u1 Z11 1)⟩,⟨(R u24 Z990 24),Z4542,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u37 Z1880 37),(R Z5869 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2838,Z6876,Z2838,Z2838⟩⟩,⟨⟨(R Z167 u8 8),Z3840,Z7789,(R Z167 u8 8)⟩,⟨Z1328,(R Z4710 u56 56),Z1328,Z1328⟩,⟨Z2086,(R (R Z6154 u52 52) u116 116),Z2086,Z2086⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7007,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4188 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1461,(R Z5192 u78 78),Z1461,Z1461⟩,⟨(R u101 Z2320 101),(R (R Z6555 u52 52) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3239,Z7142,Z3239,Z3239⟩⟩,⟨⟨(R Z749 u16 16),(R Z4364 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u24 Z1608 24),(R Z5472 u22 22),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2592,Z6747,Z2592,Z2592⟩,⟨Z3382,(R Z7324 u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R Z7607 u85 85),(R u65 Z31 65)⟩,⟨(R Z1067 u22 22),Z4584,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z1902 101),Z5994,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2899,Z6900,Z2899,Z2899⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3880,(R (R Z7843 u52 52) u116 116),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1362 27),Z4949,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6230,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨Z3105,Z7043,Z3105,Z3105⟩⟩,⟨⟨(R u91 Z558 91),(R Z4254 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1506,(R Z5316 u22 22),Z1506,Z1506⟩,⟨Z2395,Z6611,Z2395,Z2395⟩,⟨Z3268,Z7178,Z3268,Z3268⟩⟩,⟨⟨Z830,(R Z4408 u56 56),Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5528 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2703 37),Z6770,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3445,Z7369,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R (R Z7701 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u24 Z1154 24),(R Z4636 u56 56),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u37 Z1962 37),Z6022,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2933 121),Z6930,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u72 Z383 72),Z4084,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1384 91),(R (R Z5088 u22 22) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2203 108),(R (R Z6386 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3158,Z7066,Z3158,Z3158⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4286 u112 112),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1535,(R Z5375 u112 112),Z1535,Z1535⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z6676 u52 52) u116 116),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3301,(R (R (R Z7223 u52 52) u85 85) u116 116),Z3301,Z3301⟩⟩,⟨⟨(R Z909 u22 22),(R Z4454 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1762,(R Z5656 u112 112),Z1762,Z1762⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z6808 u85 85),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3496,(R Z7496 u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3792,Z7746,(R u65 Z116 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z4672 u112 112),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2000 101),Z6070,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2952 57),(R Z6970 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4132 u22 22) u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1402 27),(R (R Z5134 u56 56) u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2272 108) u112 112),Z6496,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3197,(R Z7104 u85 85),Z3197,Z3197⟩⟩,⟨⟨(R Z668 u78 78),(R Z4320 u22 22),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u27 Z1564 27),(R Z5430 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2560,Z6723,Z2560,Z2560⟩,⟨Z3331,Z7264,Z3331,Z3331⟩⟩,⟨⟨Z935,Z4502,Z935,Z935⟩,⟨Z1818,(R Z5772 u112 112),Z1818,Z1818⟩,⟨Z2797,Z6845,Z2797,Z2797⟩,⟨Z3568,Z7536,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7589 u85 85),(R u65 Z19 65)⟩,⟨(R u24 Z1006 24),Z4550,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1889 101),Z5958,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2847,Z6881,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z185 72),Z3859,Z7794,(R u72 Z185 72)⟩,⟨Z1344,(R Z4718 u56 56),Z1344,Z1344⟩,⟨(R u121 Z2102 121),Z6168,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7013,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z512,Z4210,Z512,Z512⟩,⟨Z1470,(R Z5201 u112 112),Z1470,Z1470⟩,⟨(R (R u110 Z2376 110) u112 112),Z6566,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,⟨Z3246,(R (R Z7148 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨(R u80 Z754 80),Z4374,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u24 Z1624 24),(R Z5487 u22 22),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2616 u52 52),Z6753,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3390,(R (R Z7349 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7611 u85 85),Z35⟩,⟨Z1140,(R Z4596 u112 112),Z1140,Z1140⟩,⟨(R u110 (R u101 Z1933 101) 110),Z5999,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6907,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u72 Z289 72),Z3884,(R (R Z7850 u52 52) u116 116),(R u72 Z289 72)⟩,⟨(R u27 Z1368 27),(R (R Z5038 u56 56) u112 112),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2158 108),Z6258,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z3117 57),(R (R Z7049 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z579,Z4262,Z579,Z579⟩,⟨Z1513,(R (R Z5323 u22 22) u56 56),Z1513,Z1513⟩,⟨Z2403,(R (R Z6615 u52 52) u116 116),Z2403,Z2403⟩,⟨Z3276,Z7187,Z3276,Z3276⟩⟩,⟨⟨(R u1 Z842 1),Z4424,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5568 u56 56) u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2714 37),Z6776,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3452,Z7375,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R (R Z7723 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z1164,Z4646,Z1164,Z1164⟩,⟨(R u37 Z1972 37),Z6030,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2938 121),Z6950,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4096 u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1389 91),(R (R Z5092 u22 22) u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,(R Z6414 u85 85),Z2222,Z2222⟩,⟨(R Z3179 u46 46),Z7085,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4294,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1544,(R Z5398 u112 112),Z1544,Z1544⟩,⟨(R u57 Z2490 57),(R (R Z6693 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3312,Z7238,Z3312,Z3312⟩⟩,⟨⟨Z918,Z4462,Z918,Z918⟩,⟨Z1786,(R Z5691 u112 112),Z1786,Z1786⟩,⟨Z2780,(R (R (R Z6814 u52 52) u85 85) u116 116),Z2780,Z2780⟩,⟨Z3515,(R Z7500 u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,Z7761,(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4682,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6084,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2956 57),Z6990,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z463,(R Z4142 u78 78),Z463,Z463⟩,⟨(R u91 Z1422 91),(R (R Z5161 u56 56) u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2287 37),(R (R Z6517 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u110 Z3201 110),(R (R Z7124 u52 52) u116 116),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z677,(R Z4328 u22 22),Z677,Z677⟩,⟨(R u27 Z1572 27),(R Z5441 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2565 u52 52),Z6731,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3341,Z7270,Z3341,Z3341⟩⟩,⟨⟨(R u27 Z945 27),Z4516,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1831,Z5788,Z1831,Z1831⟩,⟨Z2802,Z6851,Z2802,Z2802⟩,⟨Z3574,(R (R Z7542 u52 52) u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7595 u85 85),(R u65 Z23 65)⟩,⟨(R Z1036 u88 88),(R Z4562 u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1893 101),Z5966,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2854,Z6885,Z2854,Z2854⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3863,Z7809,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1351,Z4726,Z1351,Z1351⟩,⟨Z2126,Z6202,Z2126,Z2126⟩,⟨(R (R Z3073 u44 44) u52 52),Z7029,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u27 Z522 27),Z4224,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1495 u85 85),(R (R Z5218 u22 22) u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 (R Z2380 u78 78) 110),(R (R Z6585 u52 52) u116 116),(R u110 (R Z2380 u78 78) 110),(R u110 (R Z2380 u78 78) 110)⟩,⟨Z3258,(R (R Z7163 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u80 Z759 80),Z4382,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1642 80),(R (R Z5495 u22 22) u56 56),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2633,Z6759,Z2633,Z2633⟩,⟨Z3417,(R (R Z7358 u52 52) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R (R (R Z7627 u52 52) u85 85) u116 116),(R u1 Z39 1)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4612,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1938 101),Z6011,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2918 57),(R (R Z6913 u52 52) u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4062 u22 22),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1374 27),(R Z5065 u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u110 Z2162 110),(R (R Z6277 u52 52) u116 116),(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u121 Z3137 121),Z7054,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4268,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1522 u22 22),Z5342,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2427,Z6619,Z2427,Z2427⟩,⟨(R Z3288 u56 56),Z7207,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u65 Z866 65),Z4432,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1728,(R Z5601 u112 112),Z1728,Z1728⟩,⟨(R u101 Z2729 101),Z6797,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3463,Z7390,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3775,Z7736,Z88⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4656 u112 112),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1986 101),(R Z6050 u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2943 121),Z6957,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4106 u56 56),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,(R Z5103 u78 78),Z1394,Z1394⟩,⟨(R u108 Z2257 108),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3186,Z7092,Z3186,Z3186⟩⟩,⟨⟨Z634,Z4302,Z634,Z634⟩,⟨(R Z1550 u78 78),(R Z5402 u112 112),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u121 Z2516 121),Z6713,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3316 u112 112),(R (R Z7253 u52 52) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z924,Z4472,Z924,Z924⟩,⟨Z1791,(R (R Z5734 u56 56) u112 112),Z1791,Z1791⟩,⟨Z2786,Z6829,Z2786,Z2786⟩,⟨Z3524,Z7523,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3820,Z7766,Z139⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4694 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6088 u52 52) u116 116),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2976 121),(R (R Z6997 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z478,(R Z4150 u78 78),Z478,Z478⟩,⟨(R u91 Z1426 91),(R (R Z5175 u78 78) u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2296 37),Z6534,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3206,Z7132,Z3206,Z3206⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4348 u22 22),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u91 Z1586 91),(R Z5454 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2584,Z6737,Z2584,Z2584⟩,⟨Z3353,(R (R Z7287 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u91 Z964 91),(R Z4526 u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1853 108),(R (R Z5843 u56 56) u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2806,Z6855,Z2806,Z2806⟩,⟨Z3579,(R (R Z7557 u52 52) u116 116),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34185 ok34185)
