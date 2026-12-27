import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s20522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878300895061114926) (lf 57349) (lf 57349)) (node (lf 8560118009301034123428) (lf 8264979110216524578862) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 16376365269) (lf 7852433461)) (node (node (lf 774704907479523460) (lf 131956697751652) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318524493969) (lf 1144050660901109880) (lf 97318524493969) (lf 97318524493969)) (lf 69825498701855) (lf 141304358887647)) (node (node (lf 51129505521677) (lf 131956428898400) (lf 51129505521677) (lf 51129505521677)) (node (lf 1532059) (lf 1261594) (lf 1532059) (lf 1532059)) (lf 1892455) (lf 3457327)) (node (node (lf 15235063971) (lf 7895990175650529263644) (lf 15235063971) (lf 15235063971)) (node (lf 17248559289) (lf 8191345248612301635616) (lf 17248559289) (lf 17248559289)) (lf 132507057823949) (lf 16107307075))) (node (node (node (lf 1597587) (lf 1116999922052169780) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 8265105217603160948794) (lf 59926672416781) (lf 59926672416781)) (lf 6510272597) (lf 141303956185273)) (node (node (lf 792721505079361672) (lf 1008889889079164952) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8855301943827497287824) (lf 8191047997842755108872) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 140202699514015) (lf 70927023611969)) (node (node (lf 86441664369572614550798358) (lf 7822122132363240767512) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953428125) (lf 127554355527716) (lf 12953428125) (lf 12953428125)) (lf 1908841) (lf 3440955)) (node (node (lf 125906229469349) (lf 8486511165991677591580) (lf 125906229469349) (lf 125906229469349)) (node (lf 56079858286598) (lf 122057602613296) (lf 56079858286598) (lf 56079858286598)) (lf 69826438291503) (lf 1035935126880305176))) (node (node (node (lf 581639) (lf 131954280783936) (lf 581639) (lf 581639)) (node (lf 11879686285) (lf 1144030867007455316) (lf 11879686285) (lf 11879686285)) (lf 14967087323) (lf 17114816699)) (node (node (lf 10671546503) (lf 131952939237420) (lf 10671546503) (lf 10671546503)) (node (lf 1564823) (lf 1146892) (lf 1564823) (lf 1564823)) (lf 1056865) (lf 141304358904001)) (node (node (lf 35736342749213) (lf 9297942723055982067736) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 122059079008326) (lf 4362592287) (lf 4362592287)) (lf 136904835899593) (lf 3539303)) (node (node (lf 15503532199) (lf 8264979101420431556638) (lf 15503532199) (lf 15503532199)) (node (lf 7114276930) (lf 127558247841886) (lf 7114276930) (lf 7114276930)) (lf 132507192107185) (lf 109964250300446))) (node (node (node (lf 110511187435657) (lf 1035944475614822484) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468655) (lf 1144050658216755320) (lf 16040468655) (lf 16040468655)) (lf 558499136593936412) (lf 141304224719069)) (node (node (lf 32437673631771) (lf 1144019868133081152) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 96766418878476) (lf 12416622745) (lf 12416622745)) (lf 8634112179769926238370) (lf 3547567)) (node (node (lf 123705863938201) (lf 9150539907251877609496) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325167) (lf 122056126218266) (lf 17114325167) (lf 17114325167)) (lf 16846266603) (lf 3441023)) (node (node (lf 89464347826477860678565896) (lf 1117002670025932840) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14966972615) (lf 1666398940121808978) (lf 131954482937896)))) (node (node (node (node (lf 155655) (lf 1026927929101942830) (lf 155655) (lf 155655)) (node (lf 11745468579) (lf 1144024268192858158) (lf 11745468579) (lf 11745468579)) (lf 5839052823) (lf 16712114357)) (node (node (lf 918828892453707908) (lf 131956831969382) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132503030849681) (lf 76974940848136) (lf 132503030849681) (lf 132503030849681)) (lf 567506335982895190) (lf 140203773386943)) (node (node (lf 10537361549) (lf 1117018061578109028) (lf 10537361549) (lf 10537361549)) (node (lf 12953542829) (lf 129752707727386) (lf 12953542829) (lf 12953542829)) (lf 61029808136231) (lf 3424565)) (node (node (lf 29140078370853) (lf 8264952078723155656732) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288670369) (lf 96768029491236) (lf 106115288670369) (lf 106115288670369)) (lf 132507057627309) (lf 139651064135806))) (node (node (node (lf 872488965) (lf 963877535123947578) (lf 872488965) (lf 872488965)) (node (lf 1450157) (lf 9298167921729048674362) (lf 1450157) (lf 1450157)) (lf 6510272537) (lf 136905574121656)) (node (node (lf 14161240211) (lf 131951865495580) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460663054372) (lf 96766150443016) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 9371954918371161129118) (lf 70926620958785)) (node (node (lf 122606352326807) (lf 9150287705672744402968) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980025517) (lf 127555160834096) (lf 16980025517) (lf 16980025517)) (lf 66527500738601) (lf 3408193)) (node (node (lf 6641602578041397330052) (lf 9150611967044938924060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 8191345257408394657840) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132507192058031) (lf 878296495806578716))) (node (node (node (lf 13355786375) (lf 1144021520621748288) (lf 13355786375) (lf 13355786375)) (node (lf 15906218149) (lf 131956429357152) (lf 15906218149) (lf 15906218149)) (lf 14967070931) (lf 70926889607277)) (node (node (lf 1253401) (lf 131953073455150) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 127552744914956) (lf 4362543157) (lf 4362543157)) (lf 123710025212065) (lf 141304224686305)) (node (node (lf 53328528777241) (lf 7822257240352062128152) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341883) (lf 130856648556636) (lf 8523341883) (lf 8523341883)) (lf 136905372803241) (lf 3375481)) (node (node (lf 1384489) (lf 8265105202209998159902) (lf 1384489) (lf 1384489)) (node (lf 1925325) (lf 130857722298476) (lf 1925325) (lf 1925325)) (lf 141303419347177) (lf 131954482855966))) (node (node (node (lf 7379382255801213173892) (lf 1026938375871692886) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176731410598) (lf 1080987070099095636) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 139103322218709) (lf 17249050845)) (node (node (lf 405355854314037266) (lf 16107765904) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 16711688377) (lf 120955675049996) (lf 16711688377) (lf 16711688377)) (lf 107598678076773038304280612) (lf 3408153)) (node (node (lf 123705863905425) (lf 1080987066072563736) (lf 123705863905425) (lf 123705863905425)) (node (lf 11806208975238511067168) (lf 140747824168986) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 2056427) (lf 107212988088350)) (node (node (lf 97318121824393) (lf 1080989266169593896) (lf 97318121824393) (lf 97318121824393)) (lf 14295916691) (lf 2056419) (lf 878297596391964716)))) (node (node (node (node (lf 1106053) (lf 1135014320159031342) (lf 1106053) (lf 1106053)) (node (lf 102266259734690) (lf 9150422829054728552500) (lf 102266259734690) (lf 102266259734690)) (lf 122609976631447) (lf 16443547861)) (node (node (lf 88520417976457) (lf 136355549569144) (lf 88520417976457) (lf 88520417976457)) (node (lf 132504104607917) (lf 96766150443016) (lf 132504104607917) (lf 132504104607917)) (lf 123710025162911) (lf 1153061708313116862)) (node (node (lf 121506840682637) (lf 1135043455203901560) (lf 121506840682637) (lf 121506840682637)) (node (lf 12550840477) (lf 1310752) (lf 12550840477) (lf 12550840477)) (lf 131407277777063) (lf 3359031)) (node (node (lf 3689583026114474057762) (lf 9150422815860589019164) (lf 3689583026114474057762) (lf 3689583026114474057762)) (node (lf 1597507) (lf 120957285662756) (lf 1597507) (lf 1597507)) (lf 8855504637150434525356) (lf 878296495538143256))) (node (node (node (lf 11074084997) (lf 131954483085370) (lf 11074084997) (lf 11074084997)) (node (lf 11611185293) (lf 8412724209487914467392) (lf 11611185293) (lf 11611185293)) (lf 8120868889) (lf 8389615675)) (node (node (lf 5838675991) (lf 1008893187614048286) (lf 5838675991) (lf 5838675991)) (node (lf 16443154597) (lf 127552476479496) (lf 16443154597) (lf 16443154597)) (lf 6510338141) (lf 141304359002361)) (node (node (lf 855771900802187414) (lf 6641539518842936737816) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1135012671697354924) (lf 1622086) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 136904835916005) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 1080958479172468766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147913) (lf 129755660517446) (lf 128106595147913) (lf 128106595147913)) (lf 9372026984762366017742) (lf 954870333855924252))) (node (node (node (lf 13194743562244) (lf 125357748936804) (lf 13194743562244) (lf 13194743562244)) (node (lf 3288719399) (lf 131956697792612) (lf 3288719399) (lf 3288719399)) (lf 16846119067) (lf 14020102025499227619420)) (node (node (lf 88520954929289) (lf 131953878761530) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543145) (lf 84671790792716) (lf 4362543145) (lf 4362543145)) (lf 123709958095008) (lf 141303956119745)) (node (node (lf 123705863954589) (lf 9150422813661565763608) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575611) (lf 140753058660456) (lf 12953575611) (lf 12953575611)) (lf 9150634525732254580904) (lf 3473785)) (node (node (lf 57727649128485) (lf 6862972514117985091624) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794243) (lf 9445777922907221852254) (lf 1794243) (lf 1794243)) (lf 1153054011731837160) (lf 878304193193394216))) (node (node (node (lf 7379454317793767399556) (lf 1026943873429831776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416622121) (lf 1117024664016584800) (lf 35737416622121) (lf 35737416622121)) (lf 8265136760400524181660) (lf 9445872513900345131228)) (node (node (lf 981871590655615122) (lf 963886878154211412) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9150449853405299277976) (lf 130851279847436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 134706081112293) (lf 3440927)) (node (node (lf 8264866511433774596240) (lf 6641539521041959993372) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 96718788228421268019740704) (lf 90170691190816) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 68726792429613) (lf 107214867136570)) (node (node (lf 128104984289445) (lf 1144024268058640428) (lf 128104984289445) (lf 128104984289445)) (lf 8043744303020015894674) (lf 2007157) (lf 1008913530458210348)))) (node (node (node (node (lf 1204359) (lf 1008913530995081268) (lf 1204359) (lf 1204359)) (node (lf 128655344124066) (lf 9298276004821570879540) (lf 128655344124066) (lf 128655344124066)) (lf 122060220809366) (lf 2039929)) (node (node (lf 87970662154376) (lf 1144050657881211000) (lf 87970662154376) (lf 87970662154376)) (node (lf 7084346957107568115856) (lf 127552476479496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 122610245099679) (lf 70927023841377)) (node (node (lf 1302559) (lf 6198808653873847435288) (lf 1302559) (lf 1302559)) (node (lf 16980074653) (lf 1343524) (lf 16980074653) (lf 16980074653)) (lf 1071984270166999238) (lf 3506487)) (node (node (lf 125905424130211) (lf 8265105201110486532124) (lf 125905424130211) (lf 125905424130211)) (node (lf 1859779) (lf 140748495257636) (lf 1859779) (lf 1859779)) (lf 1957999) (lf 109964250251288))) (node (node (node (lf 73735) (lf 963877535526600768) (lf 73735) (lf 73735)) (node (lf 15906218125) (lf 9371954901322555981888) (lf 15906218125) (lf 15906218125)) (lf 1794139) (lf 16980599003)) (node (node (lf 10268893319) (lf 1008898685172187176) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 8560289124092278980616) (lf 1564857) (lf 1564857)) (lf 794717) (lf 141304358969585)) (node (node (lf 999903581619609750) (lf 9150296712871999160344) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1135012671294636188) (lf 1933420) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 136904835915977) (lf 3359079)) (node (node (lf 6912548903) (lf 7896017198347805163550) (lf 6912548903) (lf 6912548903)) (node (lf 127556839325832) (lf 127558113624156) (lf 127556839325832) (lf 127556839325832)) (lf 9372026984762097385646) (lf 1116999920441557020))) (node (node (node (lf 110510650499205) (lf 138551888470140) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449600047) (lf 1117019164847833190) (lf 7449600047) (lf 7449600047)) (lf 53332555767837) (lf 17249050875)) (node (node (lf 101165338640520) (lf 1008911879311720512) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120639529) (lf 90169349013516) (lf 8120639529) (lf 8120639529)) (lf 6913040483) (lf 9482770506747171569856)) (node (node (lf 106113677910161) (lf 1117002668952191000) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325103) (lf 7305649328194964455450) (lf 12819325103) (lf 12819325103)) (lf 7315742819) (lf 3539325)) (node (node (lf 89462576903014139050622984) (lf 8486340035802906968104) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15906611405) (lf 1153054011731804336) (lf 1008913530189774888))) (node (node (node (lf 2953019405) (lf 1117015865977405536) (lf 2953019405) (lf 2953019405)) (node (lf 35187660783656) (lf 9372063005305799114848) (lf 35187660783656) (lf 35187660783656)) (lf 9298167940976408625308) (lf 14093889002893577273406)) (node (node (lf 1286173) (lf 1117009265485086804) (lf 1286173) (lf 1286173)) (node (lf 1414197357364863002) (lf 9445723834631716569100) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 1062977070778040484) (lf 3457321)) (node (node (lf 8265006124671490523280) (lf 6641584557038233780252) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115691323553) (lf 122056528871456) (lf 106115691323553) (lf 106115691323553)) (lf 139104396091627) (lf 117660831580246)) (node (node (lf 101716705222793) (lf 1135039059036438572) (lf 101716705222793) (lf 101716705222793)) (lf 14765695186) (lf 8389566565) (lf 131954482970668))))) (node (node (node (node (node (lf 155653) (lf 878307492130979886) (lf 155653) (lf 155653)) (node (lf 8560081976655523119240) (lf 8412553062806469427246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1761367) (lf 16980582645)) (node (node (lf 918820095555379332) (lf 1117018065000661092) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132503030849705) (lf 1144052859924365436) (lf 132503030849705) (lf 132503030849705)) (lf 69825364451415) (lf 141304358887615)) (node (node (lf 1279072873855819802) (lf 1117015862554853472) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 2056379) (lf 108861986488346) (lf 2056379) (lf 2056379)) (lf 61029942616135) (lf 3506479)) (node (node (lf 1368227) (lf 8264925057125391384604) (lf 1368227) (lf 1368227)) (node (lf 12953460897) (lf 8560280130087163756576) (lf 12953460897) (lf 12953460897)) (lf 132507057823917) (lf 16107724944))) (node (node (node (lf 1597603) (lf 1135014320561684532) (lf 1597603) (lf 1597603)) (node (lf 59926403915789) (lf 9150548933142830039098) (lf 59926403915789) (lf 59926403915789)) (lf 8120885333) (lf 140754200461544)) (node (node (lf 1234031379621265427) (lf 864776900026302492) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 8855301943827363070096) (lf 8781343808202534502408) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 9371954918371161194702) (lf 70926889590881)) (node (node (lf 88521357615255) (lf 7895909108658213191704) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980123821) (lf 129753378816036) (lf 16980123821) (lf 16980123821)) (lf 66527500755045) (lf 3506491)) (node (node (lf 125905424130181) (lf 9150593952646429409308) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 127555160834096) (lf 127008023060679) (lf 127008023060679)) (lf 69276682502190) (lf 131954482806808))) (node (node (node (lf 4764917767) (lf 131954483134528) (lf 4764917767) (lf 4764917767)) (node (lf 15906250925) (lf 1008923977697722454) (lf 15906250925) (lf 15906250925)) (lf 14832853203) (lf 16846119099)) (node (node (lf 14429708439) (lf 1116987275252531244) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 108861046964236) (lf 1368215) (lf 1368215)) (lf 794657) (lf 141304358772929)) (node (node (lf 35736342749209) (lf 6862999526919656341528) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 140750776959046) (lf 8523358271) (lf 8523358271)) (lf 136904835899561) (lf 3482023)) (node (node (lf 15503515811) (lf 8486340030305348829214) (lf 15503515811) (lf 15503515811)) (node (lf 1695949) (lf 129757271130206) (lf 1695949) (lf 1695949)) (lf 141303419363561) (lf 954870333990141982))) (node (node (node (lf 110512261177481) (lf 131955624009812) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403519221927) (lf 1144052857240010876) (lf 131403519221927) (lf 131403519221927)) (lf 139103053766869) (lf 17249050869)) (node (node (lf 50029859659795) (lf 116561655496788) (lf 50029859659795) (lf 50029859659795)) (node (lf 16711622837) (lf 8117360102938608271372) (lf 16711622837) (lf 16711622837)) (lf 1876069) (lf 3383707)) (node (node (lf 106113677893777) (lf 8265105198911463276568) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325151) (lf 127553684439066) (lf 17114325151) (lf 17114325151)) (lf 1941739) (lf 3539327)) (node (node (lf 97318121824421) (lf 1144024267790204968) (lf 97318121824421) (lf 97318121824421)) (lf 16040714439) (lf 2056437) (lf 1116999921246863400)))) (node (node (node (node (lf 286727) (lf 1035935128356700206) (lf 286727) (lf 286727)) (node (lf 12550791341) (lf 7822257255745224917044) (lf 12550791341) (lf 12550791341)) (lf 52232641470535) (lf 16980549861)) (node (node (lf 245766) (lf 1117019164512288870) (lf 245766) (lf 245766)) (node (lf 97318390276241) (lf 7305541231908302716936) (lf 97318390276241) (lf 97318390276241)) (lf 567506335982895134) (lf 1153061709118554334)) (node (node (lf 121506572230797) (lf 136355549151352) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953542813) (lf 130852219371546) (lf 12953542813) (lf 12953542813)) (lf 13208364209916567371814) (lf 3473717)) (node (node (lf 55528357437477) (lf 8412526031313100505116) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197695649) (lf 8117360116132747804708) (lf 141300197695649) (lf 141300197695649)) (lf 139104127590605) (lf 878287699444989976))) (node (node (node (lf 2483101701) (lf 1008913531397734458) (lf 2483101701) (lf 2483101701)) (node (lf 11879686285) (lf 9150620990736868098106) (lf 11879686285) (lf 11879686285)) (lf 8120885273) (lf 140754200363192)) (node (node (lf 115459056910483) (lf 1116978479159509020) (lf 115459056910483) (lf 115459056910483)) (node (lf 169332575764533) (lf 7305703361494888349704) (lf 169332575764533) (lf 169332575764533)) (lf 9371954918370892693662) (lf 581033629485826144)) (node (node (lf 122608365609119) (lf 9297861658262689251352) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980025501) (lf 129754184122416) (lf 16980025501) (lf 16980025501)) (lf 57731206381608) (lf 3440961)) (node (node (lf 8412526040113757855906) (lf 9150620974244193681436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 8707854091473201627184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203907735759) (lf 878300893853155356))) (node (node (node (lf 13355901063) (lf 116561655914580) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 1117015866312949856) (lf 130303739076749) (lf 130303739076749)) (lf 16846151899) (lf 70926889492573)) (node (node (lf 1677910025) (lf 109963243552820) (lf 1677910025) (lf 1677910025)) (node (lf 3825639465) (lf 129751768203276) (lf 3825639465) (lf 3825639465)) (lf 141302345490593) (lf 141304224686273)) (node (node (lf 53330676293661) (lf 7896044216647034552344) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228243487) (lf 140752253354076) (lf 4228243487) (lf 4228243487)) (lf 132506789159081) (lf 3408249)) (node (node (lf 22542605918217) (lf 9298122870339612098590) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695939) (lf 140753461313646) (lf 1695939) (lf 1695939)) (lf 132507057856689) (lf 878296496611885096))) (node (node (node (lf 7379454313395251101828) (lf 1035945575126450262) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1450033) (lf 9150593983432754987092) (lf 1450033) (lf 1450033)) (lf 123709890928797) (lf 16980549869)) (node (node (lf 102815008792731) (lf 136352864796792) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 122055186694156) (lf 12416524441) (lf 12416524441)) (lf 13134604255219359170596) (lf 3490073)) (node (node (lf 123708011454617) (lf 9150593950447406153752) (lf 123708011454617) (lf 123708011454617)) (node (lf 11806492703664705568816) (lf 8560280126788628873242) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1941613) (lf 107213659177000)) (node (node (lf 128104447402121) (lf 1117024660258488360) (lf 128104447402121) (lf 128104447402121)) (lf 14698602707) (lf 2056403) (lf 878300894926897196)))) (node (node (node (node (lf 1204357) (lf 878307492533633076) (lf 1204357) (lf 1204357)) (node (lf 128654538801314) (lf 9297996781644673400884) (lf 128654538801314) (lf 128654538801314)) (lf 118211661586583) (lf 16443547829)) (node (node (lf 97316510998665) (lf 138554572824700) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030833297) (lf 1114120) (lf 132503030833297) (lf 132503030833297)) (lf 140202833862863) (lf 1148555359906676926)) (node (node (lf 14832378013) (lf 1144050654458658936) (lf 14832378013) (lf 14832378013)) (node (lf 16980074677) (lf 120957017227296) (lf 16980074677) (lf 16980074677)) (lf 128108608413863) (lf 3408183)) (node (node (lf 3689546995118230487044) (lf 1144024266984898588) (lf 3689546995118230487044) (lf 3689546995118230487044)) (node (lf 581699) (lf 122056797306916) (lf 581699) (lf 581699)) (lf 9298240007368015970476) (lf 878297595049787416))) (node (node (node (lf 11074117765) (lf 1116999922454822970) (lf 11074117765) (lf 11074117765)) (node (lf 15906218149) (lf 1080987068756918336) (lf 15906218149) (lf 15906218149)) (lf 8120967193) (lf 8523833403)) (node (node (lf 5838725143) (lf 131951999713310) (lf 5838725143) (lf 5838725143)) (node (lf 134152768102564) (lf 130851011411976) (lf 134152768102564) (lf 134152768102564)) (lf 794719) (lf 141304359002353)) (node (node (lf 999887088878043286) (lf 6862900447727854010392) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1135012671697354908) (lf 1802332) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 128108608659657) (lf 3375461)) (node (node (lf 8412526040113757855876) (lf 7895990176750040891422) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15570903238) (lf 130855172161606) (lf 15570903238) (lf 15570903238)) (lf 9372026984762366017710) (lf 1008913529384468508))) (node (node (node (lf 21990836584452) (lf 126457260564582) (lf 21990836584452) (lf 21990836584452)) (node (lf 4228259887) (lf 1117018065336205412) (lf 4228259887) (lf 4228259887)) (lf 9224371956933029675162) (lf 14020102025499227553884)) (node (node (lf 101715631349897) (lf 1116994971833925690) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543129) (lf 9445426597056309575692) (lf 4362543129) (lf 4362543129)) (lf 1153045214564941984) (lf 141303419248833)) (node (node (lf 88521357598865) (lf 9297996766251510611992) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575599) (lf 130857722298476) (lf 12953575599) (lf 12953575599)) (lf 9150666052578913616040) (lf 3539321)) (node (node (lf 31338833158153) (lf 6862999535715749363752) (lf 31338833158153) (lf 31338833158153)) (lf 1925315) (lf 9445818464107210014896) (lf 878307491728326696))) (node (node (node (lf 1155085) (lf 1035951072684589152) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 1135039062526099552) (lf 35737416605737) (lf 35737416605737)) (lf 9298167940976811344028) (lf 2089087)) (node (node (lf 981886983952629915) (lf 1008922874427998292) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1531963) (lf 140746884644876) (lf 1531963) (lf 1531963)) (lf 130307766132901) (lf 3490079)) (node (node (lf 8265006124671624773784) (lf 7895918118056491204636) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11806492703664302850080) (lf 96767761055776) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 59930498072620) (lf 107215269789760)) (node (node (lf 101716168319113) (lf 8412724198492798189612) (lf 101716168319113) (lf 101716168319113)) (lf 1744981) (lf 8389599349) (lf 1026927928967725100)))) (node (node (node (node (lf 1335431) (lf 1026927929504596020) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1008916280176803898) (lf 1417261) (lf 1417261)) (lf 118211594469526) (lf 8658034793)) (node (node (lf 96766755176584) (lf 1144052856904466556) (lf 96766755176584) (lf 96766755176584)) (node (lf 8855301943827497320616) (lf 129751499767816) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 140202699612319) (lf 70927023841345)) (node (node (lf 2214846491) (lf 6420169582758764707864) (lf 2214846491) (lf 2214846491)) (node (lf 12953493677) (lf 108862657576996) (lf 12953493677) (lf 12953493677)) (lf 1071984270166999206) (lf 3522871)) (node (node (lf 125906229436579) (lf 8486466129995403804700) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 8707854084876131860516) (lf 1630279) (lf 1630279)) (lf 69826438324327) (lf 954870333587488792))) (node (node (node (lf 4764803079) (lf 1008913531800387648) (lf 4764803079) (lf 4764803079)) (node (lf 11879686309) (lf 1117024661869101120) (lf 11879686309) (lf 11879686309)) (lf 6376104027) (lf 16980598971)) (node (node (lf 14429659287) (lf 131952670801960) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 84671790792716) (lf 1515687) (lf 1515687)) (lf 6510321697) (lf 141304358969569)) (node (node (lf 999903581552459926) (lf 9297870665461944008728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 1949806) (lf 1564735) (lf 1564735)) (lf 136905372803301) (lf 3408231)) (node (node (lf 6912598055) (lf 8264952079822667284510) (lf 6912598055) (lf 6912598055)) (node (lf 127556839325832) (lf 129757136912476) (lf 127556839325832) (lf 127556839325832)) (lf 9372022478413690945710) (lf 1135014318951071772))) (node (node (node (lf 92919001325701) (lf 139651400097918) (lf 92919001325701) (lf 92919001325701)) (node (lf 11142328850567662002214) (lf 1144040762612105318) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 68725987057693) (lf 16980599021)) (node (node (lf 828750302635278472) (lf 131954281414720) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639513) (lf 8117306059743079727116) (lf 8120639513) (lf 8120639513)) (lf 7181492323) (lf 9482770506746634698944)) (node (node (lf 123705863954577) (lf 1144024266716463128) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819325087) (lf 96767358402586) (lf 12819325087) (lf 12819325087)) (lf 8255283307) (lf 3359103)) (node (node (lf 89464347826477860678582308) (lf 1026930677478359080) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14832738445) (lf 1153054011597586608) (lf 1026927928699289640))) (node (node (node (lf 95117487743109) (lf 1135030264486920288) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751783085) (lf 9372081019704308629600) (lf 106114751783085) (lf 106114751783085)) (lf 1826911) (lf 14093884496544365527102)) (node (node (lf 18143888236557) (lf 1135023663994601556) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564859) (lf 8560289126291302236172) (lf 1564859) (lf 1564859)) (lf 1099005867797004452) (lf 3522857)) (node (node (lf 1335331) (lf 8264898035527627112476) (lf 1335331) (lf 1335331)) (node (lf 141300197744801) (lf 127554087092256) (lf 141300197744801) (lf 141300197744801)) (lf 132507057873069) (lf 123158389719136)) (node (node (lf 128104984289417) (lf 1144046258291195948) (lf 128104984289417) (lf 128104984289417)) (lf 134155184283858) (lf 8389566549) (lf 1116999921515298860))))) (node (node (node (node (node (lf 286725) (lf 109964250431534) (lf 286725) (lf 286725)) (node (lf 8560118009301034123400) (lf 8486340039101441851438) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5839151175) (lf 16712114405)) (node (node (lf 918828891648401540) (lf 1135032463510175844) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751783057) (lf 76974940848136) (lf 106114751783057) (lf 106114751783057)) (lf 69825364451359) (lf 141304358756543)) (node (node (lf 10805813403) (lf 1135030261064368224) (lf 10805813403) (lf 10805813403)) (node (lf 16845856923) (lf 120956614574106) (lf 16845856923) (lf 16845856923)) (lf 57731273252903) (lf 3375413)) (node (node (lf 1859747) (lf 9150368772665060474908) (lf 1859747) (lf 1859747)) (node (lf 17248559281) (lf 9445723845626832846880) (lf 17248559281) (lf 17248559281)) (lf 139104396091597) (lf 136352529252472))) (node (node (node (lf 873787397950718084) (lf 1144021519816441908) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351139265060642852) (lf 8486511182484352008250) (lf 1351139265060642852) (lf 1351139265060642852)) (lf 5839167513) (lf 1153058410180968632)) (node (node (lf 10403111059) (lf 954848892573876252) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 9445426594857286320136) (lf 1482805) (lf 1482805)) (lf 8265145767599913156766) (lf 70926889590849)) (node (node (lf 105014166282395) (lf 8264843990133075312664) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980123805) (lf 130852890460196) (lf 16980123805) (lf 16980123805)) (lf 57731273498665) (lf 3522875)) (node (node (lf 125906229502117) (lf 9298167905236374257692) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 129754184122416) (lf 127008023044231) (lf 127008023044231)) (lf 140203907735787) (lf 1116999920173121560))) (node (node (node (lf 10134560903) (lf 1116999922857476160) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577741) (lf 1117010368754810966) (lf 130304007577741) (lf 130304007577741)) (lf 16846135515) (lf 9372081034554964132026)) (node (node (lf 14429642887) (lf 109962840899630) (lf 14429642887) (lf 14429642887)) (node (lf 104465954029718) (lf 120955675049996) (lf 104465954029718) (lf 104465954029718)) (lf 8657838113) (lf 141304224751857)) (node (node (lf 53330676293663) (lf 9297969744653746339864) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341807) (lf 122060555403356) (lf 4228341807) (lf 4228341807)) (lf 128108474212521) (lf 3391859)) (node (node (lf 15503581351) (lf 9150422816960100646942) (lf 15503581351) (lf 15503581351)) (node (lf 1679555) (lf 130857453863016) (lf 1679555) (lf 1679555)) (lf 132507192074417) (lf 1008913529518686238))) (node (node (node (lf 110512261243017) (lf 1135023667417153620) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458762415) (lf 8265105231896812109908) (lf 131404458762415) (lf 131404458762415)) (lf 121510733455517) (lf 141304224653533)) (node (node (lf 405340461017030674) (lf 123158725263456) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 12953526441) (lf 8560081960708442816524) (lf 12953526441) (lf 12953526441)) (lf 59930430971941) (lf 3424531)) (node (node (lf 123705863938193) (lf 9150548914451132366872) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 129752707727386) (lf 1581121) (lf 1581121)) (lf 1958123) (lf 107212585435160)) (node (node (lf 92919941079177) (lf 8412724196293774934056) (lf 92919941079177) (lf 92919941079177)) (lf 16040845519) (lf 2007267) (lf 1135014319756378152)))) (node (node (node (node (lf 548871) (lf 131954482987054) (lf 548871) (lf 548871)) (node (lf 15772016813) (lf 8264979113515059462196) (lf 15772016813) (lf 15772016813)) (lf 52232641372183) (lf 16980549845)) (node (node (lf 376838) (lf 1135033563021803622) (lf 376838) (lf 376838)) (node (lf 132503030833321) (lf 84671522357256) (lf 132503030833321) (lf 132503030833321)) (lf 140202833862875) (lf 1153061709118554302)) (node (node (lf 14832345243) (lf 138554572406908) (lf 14832345243) (lf 14832345243)) (node (lf 16980123835) (lf 140747824168986) (lf 16980123835) (lf 16980123835)) (lf 128108608643271) (lf 3506485)) (node (node (lf 55528894308389) (lf 8486313007608072929308) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197630113) (lf 8191147092427720228900) (lf 141300197630113) (lf 141300197630113)) (lf 9298240007368016167116) (lf 878288798956634136))) (node (node (node (lf 2483134469) (lf 1026927929907249210) (lf 2483134469) (lf 2483134469)) (node (lf 15906250925) (lf 9298276008120105762874) (lf 15906250925) (lf 15906250925)) (lf 8120967253) (lf 2056315)) (node (node (lf 1237015) (lf 1134992877669023772) (lf 1237015) (lf 1237015)) (node (lf 1387172460663054372) (lf 108860778528776) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 9371950412022486253726) (lf 581033629485629504)) (node (node (lf 122606218076311) (lf 6198817661073102192664) (lf 122606218076311) (lf 122606218076311)) (node (lf 16979959965) (lf 130853695766576) (lf 16979959965) (lf 16979959965)) (lf 65977744916520) (lf 3522881)) (node (node (lf 8412490009117514285188) (lf 9372062967922403770396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 120959567364166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203907735727) (lf 878304192388087836))) (node (node (node (lf 13356032135) (lf 117661167542358) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 1144037464077221984) (lf 15906218125) (lf 15906218125)) (lf 14967070875) (lf 114852675792889672658419804)) (node (node (lf 2214797321) (lf 954865385248292922) (lf 2214797321) (lf 2214797321)) (node (lf 3825639449) (lf 130851279847436) (lf 3825639449) (lf 3825639449)) (lf 141302345474209) (lf 141303956250849)) (node (node (lf 53330676293657) (lf 8264979098121896673304) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341871) (lf 129757271130206) (lf 8523341871) (lf 8523341871)) (lf 136904835670185) (lf 3424633)) (node (node (lf 31339370061861) (lf 8486511167091189219358) (lf 31339370061861) (lf 31339370061861)) (node (lf 1794255) (lf 9445777909713082318918) (lf 1794255) (lf 1794255)) (lf 141303419347121) (lf 878297596123529256))) (node (node (node (lf 7379454317793297612932) (lf 131955758227542) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189365801) (lf 9150593984532266614870) (lf 26941189365801) (lf 26941189365801)) (lf 139103053717661) (lf 16980549853)) (node (node (lf 102814874558611) (lf 138551888052348) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622825) (lf 127552744914956) (lf 16711622825) (lf 16711622825)) (lf 130307766132963) (lf 3490077)) (node (node (lf 123708011454609) (lf 9298167903037351002136) (lf 123708011454609) (lf 123708011454609)) (node (lf 11806492703664705568800) (lf 9445723842328297963546) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 68726792478821) (lf 107213927612460)) (node (node (lf 101716705222821) (lf 1135039058768003112) (lf 101716705222821) (lf 101716705222821)) (lf 14430134419) (lf 1859795) (lf 878307491996762156)))) (node (node (node (node (lf 1335429) (lf 109964250480692) (lf 1335429) (lf 1335429)) (node (lf 128655344124076) (lf 1144024268595511348) (lf 128655344124076) (lf 128655344124076)) (lf 122609976533143) (lf 16443416757)) (node (node (lf 97317584773261) (lf 139654084452478) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751733905) (lf 108860778528776) (lf 106114751733905) (lf 106114751733905)) (lf 140202833862815) (lf 2105473)) (node (node (lf 14832345229) (lf 1144052853481914492) (lf 14832345229) (lf 14832345229)) (node (lf 12550774941) (lf 127554087092256) (lf 12550774941) (lf 12550774941)) (lf 131407143526599) (lf 3424567)) (node (node (lf 3689583026114474057732) (lf 8265096193911231774748) (lf 3689583026114474057732) (lf 3689583026114474057732)) (node (lf 1630403) (lf 129753378816036) (lf 1630403) (lf 1630403)) (lf 9298226494919463764140) (lf 878304192119652376))) (node (node (node (lf 90169349832837) (lf 1144021520219095098) (lf 90169349832837) (lf 90169349832837)) (node (lf 1417357) (lf 9150593972437638709312) (lf 1417357) (lf 1417357)) (lf 65977140822040) (lf 17114833147)) (node (node (lf 10268893331) (lf 1116979578671136798) (lf 10268893331) (lf 10268893331)) (node (lf 516153) (lf 140746616209416) (lf 516153) (lf 516153)) (lf 8657838175) (lf 141304359002337)) (node (node (lf 8191210140627843104918) (lf 8264852997332330070040) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1135012671697289372) (lf 1818718) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 132506789404873) (lf 3457381)) (node (node (lf 1368103) (lf 8264925058224903012382) (lf 1368103) (lf 1368103)) (node (lf 13490503816) (lf 140750776959046) (lf 13490503816) (lf 13490503816)) (lf 8855513644349823500462) (lf 1035935127148740636))) (node (node (node (lf 84122371432583) (lf 16107765955) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449485359) (lf 1144039663100477540) (lf 7449485359) (lf 7449485359)) (lf 1810525) (lf 14020102025498824900700)) (node (node (lf 87971199107208) (lf 1135009370343440442) (lf 87971199107208) (lf 87971199107208)) (node (lf 8120705081) (lf 87970325725196) (lf 8120705081) (lf 8120705081)) (lf 140752589668512) (lf 9482770506747171700960)) (node (node (lf 106113677910169) (lf 963880281621315608) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575583) (lf 6493992588950267789338) (lf 12953575583) (lf 12953575583)) (lf 1925227) (lf 3391869)) (node (node (lf 57727112224777) (lf 7084360464600666636328) (lf 57727112224777) (lf 57727112224777)) (lf 1925339) (lf 1085498367919587504) (lf 109964250382376))) (node (node (node (lf 1879154692) (lf 131956428505155) (lf 1879154692) (lf 1879154692)) (node (lf 26941122248744) (lf 1144046261780856928) (lf 26941122248744) (lf 26941122248744)) (lf 9298167940976811278492) (lf 70927023726687)) (node (node (lf 981886983818403986) (lf 1026937272937513044) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 172627486793754) (lf 8560181039900245147660) (lf 172627486793754) (lf 172627486793754)) (lf 134706081079461) (lf 3375401)) (node (node (lf 8265006124671624773776) (lf 8264852999531353325596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575601) (lf 108862389141536) (lf 12953575601) (lf 12953575601)) (lf 68177036656684) (lf 13423370384)) (node (node (lf 128105521160357) (lf 1080987067414741036) (lf 128105521160357) (lf 128105521160357)) (lf 7852499029) (lf 8121131109) (lf 1035935128222482476)))) (node (node (node (node (lf 1597575) (lf 1035935128759353396) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1144024268998164538) (lf 26941055082509) (lf 26941055082509)) (lf 122060220711062) (lf 13872528070710125199416)) (node (node (lf 96767761850508) (lf 774702708455473176) (lf 96767761850508) (lf 96767761850508)) (node (lf 8855234388183685070992) (lf 130851011411976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 140202699579599) (lf 70927023808609)) (node (node (lf 6375612447) (lf 6641530511643681980440) (lf 6375612447) (lf 6375612447)) (node (lf 12953493661) (lf 120957285662756) (lf 12953493661) (lf 12953493661)) (lf 1044962122311188646) (lf 3359035)) (node (node (lf 99517413531813) (lf 9150548916650155622428) (lf 99517413531813) (lf 99517413531813)) (node (lf 56080864960578) (lf 108863462883376) (lf 56080864960578) (lf 56080864960578)) (lf 61030076833839) (lf 963877532842246168))) (node (node (node (lf 188423) (lf 1026927930309902400) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1135039060378615872) (lf 97318390243469) (lf 97318390243469)) (lf 6241869851) (lf 17114816747)) (node (node (lf 10671546515) (lf 954857688666898476) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 87970325725196) (lf 1515671) (lf 1515671)) (lf 8657838173) (lf 141304358969537)) (node (node (lf 1318945) (lf 6862945483724127797272) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 2097280) (lf 4362592315) (lf 4362592315)) (lf 132506789388489) (lf 3424615)) (node (node (lf 11342766243) (lf 9150395795362336374814) (lf 11342766243) (lf 11342766243)) (node (lf 15570903176) (lf 130856648556636) (lf 15570903176) (lf 15570903176)) (lf 132507192107241) (lf 1144021518205829148))) (node (node (node (lf 110511187370117) (lf 1008922877850550356) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702695) (lf 136355549610104) (lf 11879702695) (lf 11879702695)) (lf 68725718556701) (lf 16980599005)) (node (node (lf 101165808427144) (lf 1116998270368809024) (lf 101165808427144) (lf 101165808427144)) (node (lf 12953526453) (lf 8191093036038052151308) (lf 12953526453) (lf 12953526453)) (lf 15504023779) (lf 9482761497348356702400)) (node (node (lf 123708011454623) (lf 7896161310237346398232) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325179) (lf 108861986488346) (lf 17114325179) (lf 17114325179)) (lf 16040960235) (lf 3383707)) (node (node (lf 89464347826474012186542088) (lf 1035937876733116456) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15906480269) (lf 1007733) (lf 1035935127954047016))) (node (node (node (lf 95118293082253) (lf 1144037463741677664) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 1117024664285020260) (lf 132503030849709) (lf 132503030849709)) (lf 69825498701911) (lf 141304358985967)) (node (node (lf 51129505521691) (lf 1008923973939626070) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325083) (lf 87971265249306) (lf 12819325083) (lf 12819325083)) (lf 1099008066820260004) (lf 3457325)) (node (node (lf 11208532131) (lf 1080958479038251036) (lf 11208532131) (lf 11208532131)) (node (lf 12953526449) (lf 129753110380576) (lf 12953526449) (lf 12953526449)) (lf 139104127639781) (lf 125357412974692)) (node (node (lf 128105521160329) (lf 6862999539014284247086) (lf 128105521160329) (lf 128105521160329)) (lf 16376307922) (lf 8389566517) (lf 1135014320024813612))))) (node (node (node (node (node (lf 548869) (lf 1008913530592428078) (lf 548869) (lf 548869)) (node (lf 8560118009301034107016) (lf 9150422825756193669166) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6376054855) (lf 16712114389)) (node (node (lf 918828892453732493) (lf 1144039662764933220) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132504104607919) (lf 6493884492663606050824) (lf 132504104607919) (lf 132504104607919)) (lf 69825364418591) (lf 140204578824415)) (node (node (lf 121506840682651) (lf 1144037460319125600) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953542837) (lf 127553684439066) (lf 12953542837) (lf 12953542837)) (lf 61029808365639) (lf 3391797)) (node (node (lf 1351717) (lf 7896017197248293535772) (lf 1351717) (lf 1351717)) (node (lf 17248559265) (lf 9445732852826087604256) (lf 17248559265) (lf 17248559265)) (lf 139104396091565) (lf 138551552508028))) (node (node (node (lf 1089541) (lf 878307492936286266) (lf 1089541) (lf 1089541)) (node (lf 11879686309) (lf 9150593969139103825978) (lf 11879686309) (lf 11879686309)) (lf 8120967255) (lf 140754200461496)) (node (node (lf 14161207443) (lf 1008892088102420508) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 90169080578056) (lf 64325255864357) (lf 64325255864357)) (lf 9371954918371161194654) (lf 70926889394241)) (node (node (lf 122606352326811) (lf 8486204919017992585240) (lf 122606352326811) (lf 122606352326811)) (node (lf 12148121757) (lf 1441840) (lf 12148121757) (lf 12148121757)) (lf 66527500754985) (lf 3375425)) (node (node (lf 125906229436549) (lf 9371954881531346681884) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489772093634) (lf 130853695766576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 140203907735783) (lf 1144021517937393688))) (node (node (node (lf 11208302727) (lf 1135014321366990912) (lf 11208302727) (lf 11208302727)) (node (lf 11611185293) (lf 1144031966519083094) (lf 11611185293) (lf 11611185293)) (lf 14832853147) (lf 2072701)) (node (node (lf 7895918115861830975622) (lf 1008901983707070510) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 122055186694156) (lf 1515577) (lf 1515577)) (lf 141302345490653) (lf 141304224751841)) (node (node (lf 35736342732825) (lf 900822190256504856) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 129757136912476) (lf 4228341791) (lf 4228341791)) (lf 136905372803273) (lf 3424627)) (node (node (lf 8486285992611741450374) (lf 1144024267119116318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794253) (lf 140753058660456) (lf 1794253) (lf 1794253)) (lf 141303419363505) (lf 1035935127282958366))) (node (node (node (lf 6198790635083801870468) (lf 1008923977362178134) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452263) (lf 9150548947436481200212) (lf 16040452263) (lf 16040452263)) (lf 123709890928845) (lf 17249050861)) (node (node (lf 405355854179819538) (lf 125357748519012) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 12953526425) (lf 108861046964236) (lf 12953526425) (lf 12953526425)) (lf 64328745918501) (lf 3375385)) (node (node (lf 106113677861009) (lf 9298122867041077215256) (lf 106113677861009) (lf 106113677861009)) (node (lf 70922862469153) (lf 130852219371546) (lf 70922862469153) (lf 70922862469153)) (lf 1925347) (lf 107212853870620)) (node (node (lf 128104447402149) (lf 1080987067146305576) (lf 128104447402149) (lf 128104447402149)) (lf 14430150867) (lf 2007251) (lf 1144021519011135528)))) (node (node (node (node (lf 297256268312133636) (lf 1116999921649516590) (lf 297256268312133636) (lf 297256268312133636)) (node (lf 12550774947) (lf 8486340042399976734772) (lf 12550774947) (lf 12550774947)) (lf 122609976631495) (lf 16980549813)) (node (node (lf 376862) (lf 1144040762276560998) (lf 376862) (lf 376862)) (node (lf 106114751766673) (lf 90169080578056) (lf 106114751766673) (lf 106114751766673)) (lf 140202833862871) (lf 1153061709118423230)) (node (node (lf 10805813389) (lf 139654084034686) (lf 10805813389) (lf 10805813389)) (node (lf 12550840493) (lf 90170691190816) (lf 12550840493) (lf 12550840493)) (lf 131407277777095) (lf 3522869)) (node (node (lf 55528894341157) (lf 9150395794262824747036) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 108862657576996) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 9298240007368016167084) (lf 878294296514854936))) (node (node (node (lf 9463472261) (lf 1035935129162006586) (lf 9463472261) (lf 9463472261)) (node (lf 1417381) (lf 1144024269400817728) (lf 1417381) (lf 1417381)) (lf 6510256153) (lf 8523849851)) (node (node (lf 2080579607) (lf 954849992085504030) (lf 2080579607) (lf 2080579607)) (node (lf 12416622757) (lf 120955406614536) (lf 12416622757) (lf 12416622757)) (lf 1843297) (lf 581033629217194048)) (node (node (lf 122608365592731) (lf 6420178589958019465240) (lf 122608365592731) (lf 122608365592731)) (node (lf 864793395117523100) (lf 140749300564016) (lf 864793395117523100) (lf 864793395117523100)) (lf 132506789404901) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 6862945487022662680606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 127556637229126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203773452463) (lf 878307490923020316))) (node (node (node (lf 1122313) (lf 123158725681248) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1035953272043389028) (lf 1433647) (lf 1433647)) (lf 14698569883) (lf 14020102025499227619436)) (node (node (lf 10330428900450345598984) (lf 1008908580776837178) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639541) (lf 140746884644876) (lf 8120639541) (lf 8120639541)) (lf 140752589668572) (lf 141303956250817)) (node (node (lf 88521357631641) (lf 8486340027006813945880) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341855) (lf 129757942218856) (lf 8523341855) (lf 8523341855)) (lf 9150666052579048063144) (lf 3449251)) (node (node (lf 26940786647049) (lf 9298167906335885885470) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925327) (lf 9445732885811436437596) (lf 1925327) (lf 1925327)) (lf 141303419314353) (lf 878300894658461736))) (node (node (node (lf 7379454317793767399558) (lf 1117010368419266646) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416622125) (lf 1080989269927690336) (lf 35737416622125) (lf 35737416622125)) (lf 9298167940976811344076) (lf 16980484317)) (node (node (lf 837756402579759250) (lf 139651399680126) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622809) (lf 129751768203276) (lf 16711622809) (lf 16711622809)) (lf 130307497681061) (lf 3359007)) (node (node (lf 7084274890716363292816) (lf 9298194924635115274264) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11806492703664705503264) (lf 6493992592248802672672) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 68726792478765) (lf 107214464483380)) (node (node (lf 97318121808009) (lf 1080969475228434476) (lf 97318121808009) (lf 97318121808009)) (lf 14698569875) (lf 137455329886418) (lf 109964250415148)))) (node (node (node (node (lf 1597573) (lf 963877534721294388) (lf 1597573) (lf 1597573)) (node (lf 128655344107682) (lf 9298167918430513791028) (lf 128655344107682) (lf 128655344107682)) (lf 122060220809414) (lf 9298276040562678857908)) (node (node (lf 97317584773257) (lf 1135043458626453624) (lf 97317584773257) (lf 97317584773257)) (node (lf 132504104607889) (lf 122054918258696) (lf 132504104607889) (lf 132504104607889)) (lf 140202699612375) (lf 70927023841401)) (node (node (lf 990879889489084556) (lf 5829873772398985314328) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980074669) (lf 96768029491236) (lf 16980074669) (lf 16980074669)) (lf 131407143297191) (lf 3473719)) (node (node (lf 99517145063587) (lf 9150539909450900865052) (lf 99517145063587) (lf 99517145063587)) (node (lf 1728707) (lf 130852890460196) (lf 1728707) (lf 1728707)) (lf 9298240007367613317292) (lf 878307490654584856))) (node (node (node (lf 1105927) (lf 109964250579008) (lf 1105927) (lf 1105927)) (node (lf 1941677) (lf 9298167925027583557696) (lf 1941677) (lf 1941677)) (lf 65977140805656) (lf 16980599019)) (node (node (lf 10671562903) (lf 1134993977180651550) (lf 10671562903) (lf 10671562903)) (node (lf 1396149973103722518) (lf 8560181037701221892104) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6510338081) (lf 141304359002305)) (node (node (lf 999903581619609754) (lf 8486213926217247342616) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1135009372759752860) (lf 1900648) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 132506789404841) (lf 3539301)) (node (node (lf 3154452519) (lf 6862999530218191224862) (lf 3154452519) (lf 3154452519)) (node (lf 127556839325832) (lf 122060555403356) (lf 127556839325832) (lf 127556839325832)) (lf 9372026984762365821102) (lf 131954482839580))) (node (node (node (lf 110511187370119) (lf 136352865214584) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449468967) (lf 131956832010342) (lf 7449468967) (lf 7449468967)) (lf 68725987057749) (lf 141304224768237)) (node (node (lf 101165808427158) (lf 109964048859200) (lf 101165808427158) (lf 101165808427158)) (node (lf 3825541145) (lf 6493992581253686394892) (lf 3825541145) (lf 3825541145)) (lf 140752589652128) (lf 9482770506747171700928)) (node (node (lf 123705863954585) (lf 1008916277895102488) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341567) (lf 90170288537626) (lf 17114341567) (lf 17114341567)) (lf 7449976939) (lf 3416479)) (node (node (lf 57727649128457) (lf 8264979106917989695528) (lf 57727649128457) (lf 57727649128457)) (lf 1053962173398220994) (lf 1153054011731837104) (lf 963877533915988008))) (node (node (node (lf 2952896516) (lf 131956429316192) (lf 2952896516) (lf 2952896516)) (node (lf 35187660800044) (lf 9298276029010826690656) (lf 35187660800044) (lf 35187660800044)) (lf 9298154428528259072156) (lf 14093889002893577404478)) (node (node (lf 981886983952621714) (lf 131955623592020) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 172631513350203) (lf 8707854071681992327180) (lf 172631513350203) (lf 172631513350203)) (lf 1099008067021611234) (lf 3408169)) (node (node (lf 8265006124671624741008) (lf 9150296715071022415900) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575585) (lf 120957017227296) (lf 12953575585) (lf 12953575585)) (lf 68177036607532) (lf 116561319952468)) (node (node (lf 128104447385737) (lf 1117024660526923820) (lf 128104447385737) (lf 128104447385737)) (lf 134155184283858) (lf 8121131061) (lf 131952938606636)))) (node (node (node (node (lf 1335443) (lf 131954483036212) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 8486457139288823463994) (lf 59926672416805) (lf 59926672416805)) (lf 999917328870719638) (lf 141303956283625)) (node (node (lf 96767761850504) (lf 109961364504600) (lf 96767761850504) (lf 96767761850504)) (node (lf 8855301943827497320592) (lf 84671522357256) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 140202699579551) (lf 70927023808577)) (node (node (lf 6375596059) (lf 6862891440528599253016) (lf 6375596059) (lf 6375596059)) (node (lf 16980123829) (lf 122056797306916) (lf 16980123829) (lf 16980123829)) (lf 1071983720075411622) (lf 3391803)) (node (node (lf 125905692598437) (lf 8412724189696705167388) (lf 125905692598437) (lf 125905692598437)) (node (lf 47283765264390) (lf 120958090969136) (lf 47283765264390) (lf 47283765264390)) (lf 69826438324271) (lf 1008913529116033048))) (node (node (node (lf 319495) (lf 1035935129564659776) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 1144046259633373248) (lf 130304007577765) (lf 130304007577765)) (lf 6376087579) (lf 17114816731)) (node (node (lf 14429642899) (lf 1008900884195442732) (lf 14429642899) (lf 14429642899)) (node (lf 1564839) (lf 90169349013516) (lf 1564839) (lf 1564839)) (lf 6510321697) (lf 141304358904033)) (node (node (lf 18144022470681) (lf 6862972505321892069400) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 120959567364166) (lf 4362592303) (lf 4362592303)) (lf 132506789388457) (lf 3457383)) (node (node (lf 11745435815) (lf 7822257243650597011486) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 140752253354076) (lf 876635) (lf 876635)) (lf 141303419363565) (lf 878307491057238046))) (node (node (node (lf 92919001391241) (lf 1026937276360065108) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819243183) (lf 139654084493438) (lf 12819243183) (lf 12819243183)) (lf 558499136593936468) (lf 141304224719085)) (node (node (lf 1269787) (lf 1135012668878323776) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 9445471633052583362572) (lf 12416622761) (lf 12416622761)) (lf 15504007331) (lf 3514795)) (node (node (lf 88521223381137) (lf 8265096191712208519192) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819226783) (lf 120956614574106) (lf 12819226783) (lf 12819226783)) (lf 15906726115) (lf 3408255)) (node (node (lf 89464347826477860678582280) (lf 131954818482216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 129757137707148) (lf 1007715) (lf 131952670171176))) (node (node (node (lf 112711552868493) (lf 1035953271707844708) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783081) (lf 1135043461646352504) (lf 106114751783081) (lf 106114751783081)) (lf 53332690001951) (lf 141304358985951)) (node (node (lf 51129237069837) (lf 1117010364996714582) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845889723) (lf 90170288537626) (lf 16845889723) (lf 16845889723)) (lf 1099008067021611172) (lf 3440943)) (node (node (lf 1351843) (lf 6641611578635998052380) (lf 1351843) (lf 1351843)) (node (lf 12953526433) (lf 130852622024736) (lf 12953526433) (lf 12953526433)) (lf 139104396091621) (lf 126456924602470)) (node (node (lf 6789194545579406164104) (lf 7822257252446690033710) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 134155184283858) (lf 7852564533) (lf 1144021519279570988))))))
set_option maxRecDepth 524288 in
private def p20522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x344e332858c871308fc1c44d118072014a687c35d0c821a4a629c4f118a534361e183cf0b21342e2ae8d098b821642668c55d0b7a1642073c43d01cd0e2601885c1012e07bc14e8cd10546098c1c48be981a62fa2683c415018d33ce12789608cc7170c331868119e5341634084a29a070b14680c0bd0182009267fc3fd08ed33f6325857697ef0f945fb4cfb8c9615d267cc02b039e014a67bc0330462020267ac03917f133ce1ea85b08543025c0fd82a099e31c943b14cef889a198a676c6810db5140e28183a099d700c40f7806699d300a403a4ce78aca33961f18ce38a1e16d2670c03901150e261c4806699bf08846434cdd87c60ea266dc03900a1329601c808c991b01841d445118a22071a642c07718db00040464be180822f56203839e95030024045496b8aae09542d141f98a1e0eaa0f4c1e903f20b124aec041073d1d76024839519091c3e014870e8eaf0f6454047558b5625aa3a7c3e717c1198e1f286628e8f0f9465247458c2a0ff23a1c43312b90e761c9839c87430e4c1d0439f87260e7a398c33d17a91cbe1f28c8c8e4b1cbc39246fb8e5e1bea2f0c74f0bc11c4e3a7871281471d3c05146ed8e621bb239ac7430e691bf63a186fc8e3f1d5c3a247198eae1d5238bc7570e3d1bbe3ae86ee8bc31d1c2f042b78e320ada38ac717056d1c4e38a82b68dcb1c4c15b40a38dca028a622c6cf188931361f68c6c98530bb462649d585b227521d7c395075d0e9e1ca83a687e30e5c1f842a98bfe0aa21d4c395075113861cc84e092c308cc61445438a86258266cc01f041e03d266bc227184d335611381ac99a70f8c1eb4cc3888a330a642c03119090e261c48047808a011a668c37904ca0a82667c09507b604441158086999302446644047808e0b12666c5570b451c3e63f805105ae1c3a37fc2b70e2a1d3c37f825a99970f9422084c9094933261ed8111005e020a038c107184101be037801100e1331e2b282610425331601d8c7e997300ec65c41b383ea0b120d5c1b3002a06aa661c4430bdd07f60fe82c48e370adc397871a994f159c6534cc1833e080a649c5ad192532fe31f868e8fd31f2c3f682710fd132f60e881929977238446c869d11b932e60668050996f15a42f74cb5846232ce0bf82168e7b1d3c39e4cb18aca08523a2c7450bc132be00d81ac995b006c0d446f38e621bca655c1850049319e2208c66995311340794ca7830a0862331c4cb0cc5329634484a899471a042db4c978066325a650c3990bdd327e2b28c9d8462309a64dc17f0351326600980f4992f08c40444c958aca16da649c5650432008c1eb4c91888212a2646c4410d023232647c441191b131c2544c8b8aca309a644c5650431321e0148076990b05fc0124c838b12161419c4c81822605e263fc02900a531f618080f28cc71a0425446598cb2198c2f74c7b845e05fc0d6438b84760a621bdc37b07160b1263cc6dd0b5a1b6263bc6810da931d626084b309722f3a639c3dd01110eb61ca8be5058a0eac1d681bd07c200941f6841897ff0f645ff4c7183722f4a255c2eb01b5129e25583cd094d31be2d585a507ad31b605f841898d70d743884c69857a0ae409d4c67899211d2622c2e90a8e18aa3adcc450eb531961ab86c1071d318e3ae875a98c30bb43124c5f85820e3a62ec54d1829316e1f3841a8e5b1cb439787588e131d3c384471d8eba1c7262cc0ff160114de29b8c5783821472374c6e9055531565888ac101f62c02629c4ed0bdd314609b82aa989f0bb461b4c4d8a861892625c60b0afe19c25f7c3610b6914fe29f81b08e1f076c15b8bef0de91b86370870e989318d43454c47823e2bf2622c75d0e911be63a186f8988711640708b0498831cac3a6c74f0e9904de383874a826704cc1608136987f0a4c2ed4c3d8dc21cb239fc7430e7d30ee30482e30c491ba638386e89873137428e47078eae1c1a388c6410d1d1b8e3718711056d1ce63ae8738986f180c3124c3582022bf2589c61305651bae07f80fb16251b7e36f86ea986719042f74c31974a192c5cf4c2f868a30b631882f6985718d43464c298ac6309e0bf8212984b0bac611c0bb01b1308622380f093ab0b5416789d4983f02ec1f3841892c318144b044ff867e0dc61b882b717de1c9a27cc1c309be146a06ec4f90bca13fa06ac0dd057a0352540c6650dba11bc17686070c5129fe51d8a7f0d362a0260ec61109ed306e17582049833092c1ee80330109305e174862a87570e541d54c1585da18aa609c2e505d605da4b5c5a507ae0fac24b863f08031064160868e87f30fe42f3840092cb178c2f583f68e031d0c3804207817a2f92101c2030576081a4b0c2ed0c51257e4af896112ca10844b54c1185de18aa607c2ef0c51257e4ae89630846257a4aec427085a2572606c1c51817137428d4c098c0a188a603c02d180b087403b4c0384c216d2600c02b03aa014a5ffc56307ad2ff622485ee97f701045fcc25501192fde22683d697eb00ec0294bf385ce0e3a5f8c2b70e0a2fbe3ae871097db01040464beb83ee01aa5f4c0d105892f9e22b85fb0ca12f960e082c497c706640d1802497c30bac05d841b17ae03641f0804900ca0eaa5efc341028a0dc25eec2e702ce036a5edc1c50a3d2f660e0851a85530b240c782a897af02ec20c4bd585920daa5e9c4d90a15) (ReplayFast.packedGroup 6 0x302700c115192d37fe08580889bfb01a42a580669bf700e40eb8c7e9bf3111c6cd4df78cda17ba63ec447021a31f26fac449094537ce1278c9e9be3073c5364def846a021a6f6c2c303fd37ae024806a9bd3100c1d74de78082140a6f2c039005233a4045805101f204640648172995f00446574de3806233526f0c0490755377e26e85189bbb03dc00f821099030e0c6404ddb821e09040404dd9846a375e08780809bab08bc6134dd383ca05f40d44dd183de025c1514dcf8492158c6d94dcd89ea13bc2f74dcb862606aa6e4c387070617626bec3c71af9371e16782ac9b8b0d1c38d4dc385c203626e0c301042936fe0668cda9b7b08cc6594dbb8aba0f646c28cbf07ad36e63b086789a630104698808c9b6f06b40d58181056217ba6dac3dd049a021a072c43d01fa03926d5c04112ba022c2018daa9b6705fc18082168af30f641ea857908ed353601d83a09a7b088403b4ce181861062606c4f30b1d14be2978c0c99a7113420780a907e131e6333858e92b3007c052895902712ade0258d4c8957017c25549db816e12924afc153094919861ca8cd28bcb02ec20d44658022354a1ddc54b0405083e08f8ce0830b12541b1869081830f6c08a8088817310643a1405b847e363202cc113066900d633483c715ea119401a8c97018201ec1c38db2806b030457a866100b20f541c386dd0db231e42df85c30d06169c1dd80351986061469e8213045e037201ac4650886111c1e88615067208bc107803501a22fa402380ab038e016c0124035806a02e406c43bb88ca0ccc30a895e81832bd4232866100b2110c22083cd05ce0bac06982e117ae1b7436c85bf0b86169c1de83a7156e179460e89db1b6a110406083bb0672086c6434db580b20b841738af508ca36ce11a8338995708d404440b987a202d605c80b500492bd60898db8957307444f446618cc22ade22181130cd20ff423946618cc2181c54cc11308e5227645e889d0862230a532c4e515d9292e2df8d8c948b07440e78a9892ab13b46614463817e00920c2c18519850166089805887770eec55c8a65156d082628a83ae81830eec57d8a6515e901ee30a82b280b336cc223844107a2016403d80c106b6083c680813a818301ec02c8db30182198423184728183111c22083d11b6a04ec06080bd12be0824012446388c60e1c30a833280f701646d9844708820f441c3866906720cd4239861506b604ec06080bd1956330a02cc441088e36cc634801500b2331c1c38669067205e4239861500f636dc1594059845208d46d98441088e00544ac813b01860e1c334817908e6110c04d805907fa181c4aa4a438cc21844239495986be0d6c64449578c5e364432887190ebd25564aa8a4312ae109c4ac4a43885610a45254955948625542198a449b7319a42394db78062026a6dac35f12bd13fe13881b709fd01ee1e38c9700f60acc19c4db3870e05ca6b4c5f71ad129b60158d1094d70f541e38089002a085a533c44307f9299620384b31485257e6538cc28e87257c3a18a65085210945354a6594ce10bc536474388621d0c2158a649b63011c0364a5193be29442948a5c9b5f155c1e04dad820a368a6d5c119094936a621d83c088f301041d0447388e60f1c23c4da59b4a01d2122c02f0489369e33a848a8e1f00a401c8ca5011631fc028834b015e09b40db870e9b4b00040454da387920f1c1808da181ea367e00f82169b3b00ec1cf4d9b860203d2122c3dd048936660d481ad0a7630ea2cbc6910d160ae42f186268b1f163c1e485968a37071428d46378c6e18e41eb4d97869a19da6cac011003606c20fcc3b1009207e266bc56519ad364e31a86b50ce117ee2fd845d0ca13646317867694b32ddc3258b7c94a71a6c527c34306d910062f185e7091e10024f0c5a70d2127761a0836c93b7293c4f089dd0a46276a527ca530a52149c5274a5394b214945294d8f8dde1b9a6c6c55d0b25362e31a868e9b1300441d54d87812a021a6c2c44107ca0f5a6c1c02d044601da6c0c03b0a051a4e1b186929aff1be43854d7d87aa1642682c4c71a0935ee0148d79820201d2682c3e51a0935de1c682a29a8b00ac6a24d75887a0f026b9c44d027135c62ae85b69a330f7468c4d61889635826b7c71b0ea535b6020808a9ad709540474d5d805e35726b4c2cf0c39359e37082ac9acb19041ae868c9ac71c643274245812609140424d618ad20f5a6afc11b19c13576049822b010907f60f581fc9ab711045ff4d2582fe34926acc40f07e1355e0cd80249aab13e41d74d53803606ba37ac6e30dea077a380c70104b5354620983f09a530e546944d4f806201a403681ef0139353602682c49a9704740454d498082351e08d808a8ae7155c2b94cd582fe33525fbc55d17ed35160ea8bf481b70b8406d4d438aca2fda0fcc3e303f134fe1ee8d3e9a830f741258033011134fe11c80889a7b06142704d2d8c1234b269dc11f011d34e626684749a6f15842af85ee9a6b061427d4d338b9a19942c94d318742093c28085b49a5f330c2f7856107ad338e2ae83e30b7a338a696c2e30c4d34ae00f81ac9a5315746694d2799e62fb2692c2330359348e10e8c869a43158c11682129a3f113c2f74d098aba08fc6844d1d823e022a68dc3dd005e024468cc2390109345e11681fb0b960a7268ac65f0bdd)) (q (ReplayFast.packedGroup 6 0x6c00a806a843b08741108b9a9e3f3c6459c4a3d94fe2a0c51e4f1d86be09a2541c69f150528f634b8a3c95071a945414a378d2e1a7451b4f1b80822b9a78cc22304422e2278bcb3915c2087c56c4f1598d2304a752c2831d4934e63328d389e270f942dd85b50d02176a724c44d072a39226f7c24d0181045608a8dee99db132c6764f11849a292e3338a4a9e1f00bc68c4f0d81fe33a2376c109192d137e0e184df0a39040e15581030dda1c32785c6cf0a761892784c6a5026d35fe1568d7f03b9354e29d8c0891bf31d447e8903084623ca2afc69711bd13862af84e08c6700c46a9806c892718cc17b448d892612341eb4f07806206b416f8e8f008e3a4a782c3d90cca292a781c0ff00e902fe1f680bf01553c061158d869dff043c6a04efd847e07c427981aa9b6b043c6da4efb8aba0f646c24ef9849e023277bc0291b7d3bd61ec8d289a5f13c46974685801a36ba310c6dd0db6188434282c49de7184c2f74ef1805a01da4aac4f112a93bbe07d8b5e9bef0f646fb4d33879e0f0c69947eb8fd606343f94eed831a04da775cac11dd300b458c4eb5867239b408b45618ac21a32151c2430b9a0a8a6fbc66f1d69197632e8df6896f12fc25b4a578452084a4efca5d14ae149c4ef4d7383c634aa5a6cd7301e910de26084369503047c5a641e383da078c16240e582362a040724dad9b5a1644735c5631cd539960fd85cb0486399244fc8eb0862227a773c24318f13b961ea84768307060c10c4e6b8602164c3358e6a9dc711242564ee187620ea217dc25f05f53b7e6be844f18a53b7632b85ee9db719bc1ec85949daf3b5c68844118822129276cc5cb0ac639f276bc24f03920a6a6d3c43f023e369a2bcc66f0af13b561ab85b69da30f94698426384c63b42769c2ef1ccd0a8e1c282a286eb097c1ba8298980715946014ed184ca0b126fcc10d1bf132561308c94984308ec0868d2b18413b3e1278ca4997719cc65d869f0d42240a150c38d0b9e0a825e7c23b179d0e2e1c1838a9d8b08a47624ecd83e2025c0188dea9d970c4c10b4de383de378a764cab7082a0eba763c1e31d8b097414c4ead82323ab222fc3bf08bd17161f285c49d7b0e0c75e4ec387461d0a093c127020a0c046544ec1994e17ba75fcd1f01ed37ae1d88dea9d7b08ec1514ebb82f6086275cc22705353ade1f1850f0b893ad6223810d08e932de10c8ca7196d3ace1e48db29d6316bc2514eaf85ba0b125f5c03117d53ab66d98301020a0f540794eab8b5a16bc2a7472d8e5a0db2754c4c1149130ae35b8c2a9d4f31341d74ea5837e0802751c40710993a8620b884c9d3f0d5c3484e9d8a2e0eba74dc3bd075515d62ab85749d331a1c3224e979c661cfe39f87509d2b0c9c0d74e93814a0092748c001073d3a3e0f981e505893a3605b82c49d17007c0d44dff87b637fa744c1830a213a1e00a8c889b4705fc6d141e7887a36ba0d9c1e70365368e180822f0421326611a83010212368c5358c9901113a1622380f2986b31343ae46eb8dd630d45824d57834e355a695c0131a553a0e21e80ff08c13a061e383d50b2515e61ec858f0af216525c3c4b1097a2e1a73fc3b300d539f61218e149a5f0f6469749158786245273dc43f07812f3e0f68e72896f12dc2628bce9a3f114468f4d9f8ac6367a73cc3c71cef0f542ca44378c3610da73ac017004606a2739c2af035539c61e183cf0b2939be06182c49cdb0cc407583389cd7158c10b8dbd1a6939a61ec866f0226319a733c0b701ad38ae34d8e2a89ff0b4427f4e37989238da327c5f90c9d25664ac81328cc70f943314137859e04da01ac4cd0069341e0258d069ca308cc72842fb846e0bea6e9c0311ba5388e1a18e229bb702546ed4dc78bee371a6d9c22f1b6508261f1820895eb133457a4cef824e33ba638c52518e138061ed8e009b7b158c6de407b85c201ea62dc0bb18b530a63028c28922b0f3c2c948e19226238435289149c2b0f6470a4e65812e0e0c1514e6387c20e546ad4e61888e041c23a4e5f86a609a272ec3d90cde396e2b185929b3f0c046cf80ee8b3f10ec258859f0915396630984f69caf09846e04bef97de16c272ac127089a041407842fb8ac60bec10a4e538ac625841ac8dbc9ca300c40fb817f09e606b2727c2ef0c4d39361278bec9c97008c1094e4987c20f5a723c0391a9532861cb8ca08497092c2ca4e458056073c5fa4e43914210ac47e4e418c0e188a2e2c5650b8a300a71fc3931b5138f622084c91c4b0f946d54bd580762f52678c563042529b60ea8a6c88cf119c1fc45b9869218cc17b8cf10ced16ce2dc83cf0b6504de71281371ad138ee27b83d907fd38e605d80d69c6f1a4463583570669335e1308cd69c5718bc7158a529c6b18c4328464f8ae2193a719c5f50a5238c616c861c8277030c09d4e2f8e3a30b2374c6e9019d38b62fe82aa9c571cb43274e29987a0db2713c549182938962fb82ac9c471a6c710c62f0cf1387e60a81ae9c3b194438c874a9c3700340454e198cd211d202dc5c100b5385e16f861303420aca01fc6091c2d00f601e803f0e25385e17186289c2b19bc2c94e13872a0e5c2f24e118ef60092707c61b120538363038c0e9c17304460a806e838307041004e098236023a703c031055e07cc0d44dd7805e02446eb4e0584ea0b4413b4e03846a) (ReplayFast.packedGroup 6 0x8b46998bfe83af075c68845698ad20c0c6594517881e0eba20ec02f0839013602685170755265611c8cf0921302d406b46ff9a22023466d81cb03a6022c1a580af0dfd23fe2ae85c11cf923f621e80ff09720e4c1e080790ade3a0a47dc65b0bdd23e60528d7291ef157426884d707ca16fc65146b18d62362a0a0c14113b923c61748624919b0d5c65f456187b23bec2b0848c91630d7c68148af86be3a32345c5fd055918263038e4e88c70bac6f6805f0956061c16181370a420812159c60905c60aca062c0c508c5166e3458c490b250efe20383bf096612242cd839c88d311a41fb46fb8a2222a2342c4e30ae5121613b869b12d507762f981dd0d2e1bec3a98e30807b15d412a896b17f2023c13b8e050c5e0d0c3428485007a36e21f4c2cf147d087624f836301861a3c2f5841e82ab0d2c05786e280bb240c4828697120d015e6e18f4b00ba0c7418f82e1169a059c1bb8b131c2e069c0aa821d00ae22c210ec4730c260ff41cb83e91aad05561fc8154842326544cc84231345055602e821d1e962d340b3838705c22c4c0cd81a71c2e0ddc0aa831d060e0c7c10888b1115e3d0a458c04700d522be02b88b1115e23dc3bb88f911e62334070853d004a109c5b588fb11e122c647f89031c22233c48088b1084614f407088fd11f62daa47fc421085a1e1447f8025017e23ee1f68ca917ad23d61cb83c508ea0ffa46ac6451941234e1a98285071d230e1a98287071d15e62bc8ae8917b0d5c34746bd86ae1af41c746eb81b62b02288c6eb0a222b1245ac63f17f901766e1831b00ba01ec17088b5116f00c445b4511957a03f455d4081805e020202ec2e10a22017206dcb3302022c4202ecf4b043a0c6c45e831d063e084410e805d063e239447680db0ae223d448440db91a6036c5a3421d8c120b8410e405d85c20174304821d91aa189a02ec05d11f62f74469831b117a05ac26b405d9b8608747a588c317ba234c06d831b063a019402e8081150e2eac571822318f62e2a543c2e10706035a47ac42d11e9230e5ee831d063e084210ec2e101b22d341bb831b00ca017410e8f491d5d087618d8b4d1bae05ac5ee88d301b60c7418f88bd0422087446148fb85c223561c380d691872bdc10f8ada917b22fc461842d1179234e7a5831d063e11cc03d831d063e0c1c4698475079232ca469c3d5196522de0f28f48837b00bc63940db85c206f406d88b581ae0ddc5f440db837a036c1bb8eae837b0c7c18d81bd0b1e0c1c14381948af33bbc5bb41bd85c206f4288c16701ad12065438ae503aa2b5a108cb6d11f506f66e181bd0636084403d817d006206b2108c31f0636163c1088f47063a0b8415f8481060e15e473885bf0aba0e3c2ca8155078e03cc28848a5969603fc56745118a2222d445b88a516da2d2a45bc8b711a6038445386a31159234e46a86a3119d22de45886a3116d22d645588d301c222d2288cb69160a2db428888a70d4622aa738c31f06360b8410880d71b92163a46fc3c507a61652108c31d05c20c7c18d858f057e12040de85c90b7a0e3c0aa82111e9201ec2bc8dc3008e01ac1d88c450566179c2f185e50d1a237c710ce711e9a39dc2544211860e36f418f831b05c20afc2c785c9071e05542de831d090206f403d82b30af2179c2f186090d1a036402e85510a26179425388de837b0c6c0df81bd060e0842240c16b0da60e3a1a7c481069e38827a1cf43114d3d3e030816701412296453842d11493d0e7a188a483bb0b640db81dc9e8710b445549ad8d461a644d6499f9346267c294897a830306042f74b6d81f23d0c2884b6b96d6186c5b64f4d87860f1c2544f4b85c23d2a74ec04d07c63a7239ec73d0a153d2e0b580d69e9305f40d64f478d9e30ea772c3c91dc93d161aa80ef81de04c25eec06117b9217642e8890969b0b8406b40ef969a03ba42ec5290fc1117622e845b10b93d0e22e845b11e539fe210877891f7144445384571149144645688fb08b224120e3c1c70a22145c73f4f1d837e3c726f6c2eb0956017c6f64f418aca3c4a79fc4970b613cf63118c090c06163279dc11d1ad53ce638e836e9e170984658468b8c7a1a2a0c8c5c903213c260df82689dbb17dc6b48d639ac61d2a0cac563042906460c88d370cbe13c42c741918b22164c27884ed1db900160ca8005032131462728bb895072dec5be84e516e110766268025074a031420e4655857e0ae40ff4653897e11821a4c71d069103de00f80f68bbb14a40c68f0886e7194c2ee865486e30b440dc837086df0d1c61642b586e60ad41b74a7f8d723c8251fc5f718a235a251eca3d14fe2a0c51f4ec7839e075c5904a3d8ce628f251bc69f146d34e61ec8d3886eb08a41ba4e89844e3b1a133c2671d11367e11b8d9e970f12fc5c344e189de1382249c2e91e150d261a484929e230f747884ee78b9a3b9a72bc5651cad0eb655b83ac9e6f18f41eb4f358b4e128a799c0410d020f942d885010741339e1278ce69e630f040068d4a97d701245f54d2f89da34ba270c1810a2a1382797c6651d0234e2796c6f1024132761278c9c9e5700ac6df4f298b622fbc65f452f8b5214ba72bc2291cad32ce1178cb2960703fc5814f2786423c9618582169e472d6c08f8ba09d2b3a540d64f218b5a0d843464a6594ca2b6262ccc59166535fe1658d7e9737))) (q (q (ReplayFast.packedGroup 6 0x1a3c25282db085e24ac48d892718de0d140dd809b0b123c4c290847303f224a420d82cf0d4602b4499442f885e16942d685a70c7a3c4a217c2cd0b5a169c2cc852108e610cc4d5898512ee06ec4f08741085e2f4c4cb8611135111ce2de807f0c0e11cc1ef8c6e85b716942d685a70b3225c448e897f131a06ec63785891e26148416d89e108661d044c78bd30a76262a16dc2db05ae263c71389788e1b0c241908323026a03bc0da83bb0ac201fc386863d0d820a5c2ed88bd0bd616942d681b506fe03bc1ab851f061208640c1801f0036026c16280c703f2105a386c30901de06d42b085ab0b5a05b434384a50e1a0f9c760407f80fe31ba386c0ef036a05b42b0830906420c8c09a83bb08e618f4637807f07bd1b7e0c182c48c7b1624637456189360a5c1ab86c106120c84191813501de06d41dd851f1d3e1a342f585e30c7a15842eb85891cd20f5c24e892307ee1084490456186ae1b04346863d0bc63a7c24d829706120c84191813501de06d41dd837f0bae16241eb849d086610a4313899c89370a5c1ab86c106360c84191813501de06d40b6851f093624944ba89a50ac22622316c5eb0bc60ff22b0c4a11e721c12250c2cd1c59126e09a849b06120c8407780f301c22c0224dc29706ae1b0418d8323026a03bc0da816d0a3e24d44dd89cf059a38b4382871d185e17a44da43bb81e605b414b83570d82147c1e2847507763a7c34685e30c5a23d424d87c50f6621ec070845d1609126e23d83c508ea03cc09e849b0942310c217878c89431f0c3cd80e11b89126e3c5842f0f610eee1e283cb1925070e5f88e2c836b08d414b809c81df0c8418486c106ae0a5c0ac838f057a06d40778af70042126c2b08c6e836b05641ab82970d820e3c174851f06460c8474f868d030a070c24d849f0bc623d43a141358d820d5c14b81b502b20e3c15d81350b5a09a209ac3bb036a05641ab82970d820e3c15e851f06420c24250863f0dbe3a7c09a80f5003e322236fc29706ae1b040da83bb0a3e0c2424a86870386186641584330f2912863478495093e12844a6842712951286215843314410eee1ab82970d8206d40ac838f05d2147c184895107761a3c24a849f144e10a451143bb86ae0a5c36081b502b20e3c174830910660af40e186870271070e31e863f052e1b0474f84a11c3106d6191832106120a5c360831b036a070c1dd8a11138a264451682cd027e02bc71687050e1a1b7c067804f0bd2281c0aa8a2b0b4e175c126809a8bd31b0414b85ad046e175a1ddc1c3052e0d5c360830906360ba4632816d077617a42f885e30c0e1814790868d0b3218644148a0d085e282a414c29705d231940b683091052247c49e87050e722f4c0dd8a01085e27fa49ec2cd0555247e3608521182d20a61668a03055606ec70e46198c0e270421789be8bd31b04174862687770ba436083570c4e178c303868d0b4e28942178a1e83871b04184829706ae147c0da8951188a251a0dac29706ae1b0428f832306420c2418d81b51e421a342cc85a70bd205b430c8943123e254c49f894f129a0b3c35181bb128e0eec49e81c30a4e252230cc2db0c320eec6f645e986ae1b0414b851f036a1a342d38f210d1e0c8c190830906360e3c16382e513ae18646cf85e9085620a230cc61913a626dc50989fd141e283405785f3036e0d2c29386a3126735bc30e46198bee0aac382861913b226bc4e881558376055230cc5f705561c1430c89c3140a06dc0aa46198bee0aac3828619126606e40aa84331401275e2d3859912861e5448f8953127e253c49e81b70a4e17a44a681c30d4625262ef8d690e7e142a2f4c5a5091a158603f809c8a3f059c5f941b586120c6c0da82cf05b6250a0dac309052e0d5c36081b502da147c3ca84d709aa158434385d68a3f10ac26b84d5091e1a1c41485610bad070e2198a29129d06d618482970d8206d40e18a1b0777018c2a583bb0492176a0e1c5e30bd610cc21683fd129106d631e863f0bd20c2414b83570d820c6c4eb81c3144a28344e0894d0a3e17dc0da81c50556280470ec1550e09070e31e863f0bd2178c2f58433129e147c0e281c3196d275e316861906460c84184831b1266275c7278a29886624f44a189530a4e17dc351845b1c3a18724ebc63d0c7e0c8c18482970d820c6c50689d71056253451481b91c5a10ac3828a2102aa28042d68e9f0bae12742c483d69c9f10cc48f4dc5815e0be24f0c0af1b89147e2d389e10a3e0e541f08e1987ae16242eb4ded8866286a499c9c5138210cc4994dc38e0e371a4c3c987085226226dcce2f0e09367e24788bc9ae717f40814d338a7a0eca681c5b1038a16da67fc4df0a3a0e6401246f5867e06dc16886f499e315742de85b098a32eec6288b9099db067c6134ce184c2295a65cc5691b9929ce5388a730d4a28ca654c4cd1c31328e1c38cec9917155c1e0800d17f131ce1278a7b845e322a53cc563046e385251cca7914f61a9451c4bdd8b8236325ebc5eb0bc6190c67f4bab9e4a02225c5c35304312db610d807696d72c4c2c94b478622085a32fc6570cbe3282589c65b0cd63282391c2bf0572081224cc49919c10be61a382f902421bcc3914af786aa04e2571c1b704e2076a56dc1051b3d2b5e34a8136957b00ac65c4a878916093c33985b6947f01241d8806c9333) (ReplayFast.packedGroup 6 0x4d66208134838305fc1178e06836b181427b415f90221a94407406f83e600c40378b9b05c206a2022c0451d25054e2998dde829f0b9c1a988af058a02ec25640fd86a609fc1c740ef9c5e1d22075c1510139033e71a80fd06d902b607589f1015a285419480eb13e229840568a15019e1d2c38c8a2f149a1aa453185f3061e0c9c50e899308b638d2075ca61015a28540678753187a1d2c38c87490e3a28bc52686a905aa03ac53180ef13260c4450e8141867a30b2077c14b08b60ad41b982730ae2278c70b8a5481d70cac4c9814b06da0cf41898a1c819f29340f08a2f149a1aa42168a410c2a216c170807b01d6278c719827b14aa27c40cd81a704e602d421382251212291c0a9815f07ce307c0678f4d18ce0fea075c4270282291a056ca61149a02b42168a40815b29845268a2f0d5203ac2138a470866256c07780ad13c60506612805f11dd02b65308d690a4217dc15282d5015a149c52a8a5f14b6184426e852f141204d43958709055a061c27d40ef94c228bc526843312b61aa40758427148e02ec6b485f705aa050438386e10e521d64077813d029612ec4c988ef03b612ac53189e31c6a09cc50e831513e10506135852110b60ab40c381d113c60bac0e0874e81df28bc219895b0d520b544ee836d138e0cfc19e8a09143a23bc0a981b505d6278c105827313e103ae5308a2f149a10cc4ad85f70d520b543a587530e0e30f415680eb1326052c0a0836d138e0cfc19e8a09143a23bc05b81530956278c0c480ee81d71d4c61e8a610866256c35482d5029e2f7c15a836b0e62271c09e833b01d5053e53082d50bee1d2c38382ad0ea630f4219895b0d5209ac0a7813d11de118c4f1818913e201f404e414f93ba0db44e3833b067a053c075c0b7143a03ac09841db885a2904213846d0c1a076a13dc42d1c66290452a81a500f5089621380d9148e01ac0248c5a841b17d430e41e18866256a0edc3fb07ce291a0dac433084e256c71c8a46826b0cfc1b540cd831204da056ca61142a1774531818d0a5217d416c82ad026e1c2c34a86f914be02b45718a5b141216a406689f104fa161c2eb40cd94c214a450a818d026e297c0568a5b05b217d4156870b0df22b8c50485a90dfa1a5413980cd044a15ac2eb40cd819a28bc50a818d14c214a42fa82d9055a1c2c37c8a5f15c6282414488ee819b28540c68a610a520b640668a09036e0bdc0ed40cd942a138c0e480cd026a06aa066c353031a298429484e303922c842a98551050e07140f081b516de03344ad41e1841a256c173816b17d2078209aca15031a29842948135041a256c0b58a4d064604dc3518a62841b23bc0b68433149907866118a4d084e291a09aca610a52138c0e4827b06a628540c681b512b6033409a863311de082c1068cb5014103360c6852905b203340f082f79b861bda0dac2e715ae0e3a09acb6f16420a1c2a940ef841627c2067c60d13260d94257813d138e05cc1a080cf148e11fc059842714c218246078695056a1cac39387090dde04840708a1d062e0c4c4f88a15055229542a1853113c60dc452d40cf8c1a316c60f83e707c232441fd40b18c0a124a056c2d109b206342ff82ad0e0a1c2c39c87350df231c42748ae3199901fe1ab81b500fe1b0446684970c7e1a342d380ef1e4211ec1908323078e319c226816d027a04d414b851f063611cc0278091015a02c406789351276116c58284c11149033e0708b05019e258c22d8966819f0384059842f0c620bdc4b640b18162033c17b80e1085226e217bcb05097a2c32067c9bb142e038405782f881630b3406782f7068a0d1c4e489cf139a02c425081bb17e10d1e1a28429139636e425042f7936a10a44d940cf859a0d1c07080af0242363c06740ad86ae1b0403f863f1e42233424b81b502da0a5c28f8321015a260c48d8429130102b61ab86c100fe18fc34685a7119a125c0da816d052e147c19080ad1342249c214899a815b04d41a283210d8201fc466849706ae06d40b6813d01de0a5c28f8323063606ec056849b1256248c05982f7052e0d5c360851f06420c6c48e82cf08220dba24dc987015e0b340aa86e7019d11ce14b82350135104616782cb1252152448c43bb956e0eba1b7cc1712510bde372871706dd02b64ba89730852245a03fc5e9052e1b040da830906420c8c09a80ef077601fc056809a80ff093403f85d6815b0a5c360830906420c8c09a80ef036a0eec0568dc90c7a176a056c1b506ae0b6c24d82970d820c241908323026a03bc1dd816d0a3e02b2081c0e108b6040a056c3570d820c6c1848323027a0dfc056832106120dfc19183570d82189c17b857b0b1216f423a8e9f0d1a25943a1849d07ad0bde2eb85a50b56329c36f82f70d0e31d43168a9885ef1a3c20885ee815b148402785e70be2178c347868d08f616642d385ab03f21294743841b015a0bdc2b086e9086624c423989448dd3286423989bc8ac3389c2a38db085ef0bdc16686e885ef1584386834505ee06ec16782cb0f1a038421781210bbe1cf4378478d9272389c496470d925e11cc4a042f98c620be22b0c96f126e11ce318842f81c20be217bc34503761c6c38987410e42142c2ef82f685b7126c14b83570d820c6c1848321064604d407781b5077605b428f85610b4e16b42d285ab00fe1c342f385f10bc6)) (q (ReplayFast.packedGroup 6 0x31aa2e9cf1f1e2d0b6e16d85d3050f0a441e98023050e084a0e3c399072a071a2e9c0b10bb60b6e3c183d300463c9c16d451d8ff20df6440857111250b6e16d8b3701620f441e280170ba602243a7851d052e0df414a878d0f2a23c461b860708ee1baa3cac85d11011e361cc8023002e037427b82b1035114762e982db166e0f4c011878d0f2a147446982128a3b0e641ca82bb05ca14742ef47958162176a3c6cc3b05d230dc19b8351071d1d3e3a782970f6d1d3e05885db0f6d174e05885d3187e1eda2e9c2db00420f4418480f5046a315216dc0b1167a0f441e28021072a0e0c0b1815902da03c42e9832308ea0b6c3b280910bb60edc42a42db87a21edc3d987bb05b61a643de45d381622cf43a787b70f66174c1e980230426085c2d6830d0f7a1a643dd474f878a005c044802107a203c43a7876598b22b023a7c3c507a20f4c01184750e7b0c3410b473187a6008c79340b181622cdc1cb8b13046e1cc446f830318a51cc61e98023046e085a394c7290e6221f434b887a8e631a74351889a8e53225c44c869910f11c5e1ca83b48e1b31543db40858112058c0424709903e1bf60c68b188def0e641ca85a917b506263f581890316206a377c8370dca15042a846e98a822162370c6e50dc11b9e5708ef117111b9629e853b0af91b862a8854110a91b7e35386a9112d18f615f88970d5221ea194c3291d9518b62a5883688d31834234462b8aa2152c2be462791321a6c44b460f967a211c42286970d4621240c2883a8bf7026c31e458387a6008c1868323042d13ee0b2878488e71a8c41d42bf8d4a1a9c43c428386a20862058cb130161071e2d38518816302c423984fb0a420a0c59e8399072a17ec0e4860f0a3214742d485a70b0618b41db81c70a52221434b8886838f0afc15d8b3d0046005c00e889711321a6c34c884510f20e3c0b681c68b070f4c01183950a420e6427d8473016217ec30785190b52160c109460f872a222c294887f1a66214a2fdc0b108e613ec2908283167a17ec4458589111a1f7434b86a305ca223c4398c6502da1dfa2fdc399072a14641cc839518ae169c3f187e50d2e1f9a058c52107320e54058851d057618aa2f3c7e50d361f9a058cb130a4213ec59e888d0162223c34d8c17107d02c627d888d08e614841e983c50bce20fc058859500fe1dfa2f3cb3d072e0e543538873182239043d08861084a21ac2d5c48f082d11ce29084fb07320e54444851d057611cc2d545d982da1e0a2bdc57b112113ee27d852107a60f1479e84fb0b57224430d8b3c89f7148459e8023002e13ec2d585e70bf6237c0d88c4f0c1e189c34585d90a461a7c44386c78c6a3282345c8450a4620f2313c4fb0bf6237c2f38023002e0c7c0d845fb8492179a2ecc5ab09f614842ec85e10c721e122f4c2c90d15179e14185210b56080c27d85d90bc2018c3be85230f0917862f088508bb3389c2d5c4fb0a420e542f444fb8b06140431385210bf6179c14183990bb216ac27d86130d8e149c410818916311b1e59e861b0fc5193e29388568b5716ac4b0445788ae1eca2d5c6270b0639d429085fb0afe2cf42d685ab0c670c1c6de45ab8c12149c44b85ab1131189e3198627185215fc59e863f0c9e1e243c386970f09193e2908b3d0c7218b231fc5ad12c118e61ca8063076d18ce3138c290afe160c2908283167a0f4c0118395040618e45ce863f072a2e3c1e28017180e2b9c31980848c7f16b4109463d8f0e1e1435287728c73160c1e980231c9a084a319c0630c5b215c42c869710b5189e29082830bb118560af88028c1316943f245fb8732008c00b8d990c0a13ea2f4c5e9076621422f4c3950a4a0ecc3ea45e18a46215a2efc891111215ee29387e088e70f4c1e28c370c4a18142c642838af60f4c01184730bbe17841418a568b13162444645e184860f4c1e28473162616541cc84fb0c0a184c1ca85c10a320ecc2f045e78ff61fd429387ca8bc31fbc3ea8857102a214c29381891641177e12183d3078a2c4c2ca8397197116ae34d88448b4b1f4c35287e28b13222c352883e8b0f0edc2bec83710ae1a9442c457b8b9611ca2b0c28f0f05154e3f0818d103d154644988910d4a210a298c78702ca21ea07ec2e501f913a642b84dd884e213225dc7990866215a255c397072a1e1421984270eca17943bc44a18632085a24ecb470351126e1e28017010a0c8404144939d2e31c209fc3c5002e008404487b7027e051c3e4884306120fec7a2447f849e3752239c3d3078a090c5b5446d872a0ed43ba44638eea0e541d9445f909a384c3cc442f8c1613da208c119191d0fee15e8c5e86e70124770436f888e3bd207bc563060208dc07b8216868f0c0411b8da085ef02a46e641c589e60bdc0e24345969612d45a241c58afe068c1a3834506de1b1c0e289de86df0d1c0d184f30afa162c2bf81c51e7a277a0e2c1c512c10a966818c390b61071627784f30a3607141528c38868f13cc59b42a58afa162c15286610c7237321a2c66f0afe2ccc25c8a488683112c6e642f9913e238a17bc03107790b864fb89fb0d3a27d215ac3f907e10ab604d88e8854b00441f183a907d634a213ec4bd0c96117c67d427b8e121d3430e84e50559089626c85e083c31a5c31785fa83b7062c2b885f90a5238cc3a8874b0e6a1c6427485df0c9d) (q (ReplayFast.packedGroup 6 0xaa437e8818855302c459c818b0ae2040c18187ef05521dd2191c4a11c4e0c0c3ea418b82b204fc0c18b3d03162214352888111062144181c3950a8e0eca154c1650605062e59e80b101ba01fc370418380fe02c459e83990306062c27e80dd0c161bba0c5c07f107a062c42381f1827e05620c5c0b105522ce40c1810300fe2cf42b887ed03e2211434b88490646062c3e9432382060f4c011828d062a0b3610c83610b5a3c220f8c07f01620aa40c181030316389c3e9418b967213ec58c41838206008c00b818b03e2060c195832d036107c608180230316005c74a807f107a02c459c81f1102617fc0da884505070d9c60a41f186560c9c42385710fd906d641e81870732008c00b8395102606bc6e385370e1620fc39a852309b213aa0c1c07f03162cf42a881b51a5a060a0dac023002e30ec70f418b820601fc0588b3d03160cb411d82a90dde176a0c5c10300fe0f4c0c581b5062232ca0dac847167a0f4c0118017035230a442285510d2e21241918cec83170f4c18c8cb282b3040c0ac83d300fe062c24d8846831701fc0588b3d036a062c06e883d050631420c5cb3d016206d424e807f0a760b3441e853f0fa606340c581f08a7f153441b453b967a02c40da849d0c8e01fc2a8862d00fe2cf405886471672169427d86ef107913ee2b8818d03e31fb41938812836b2cf4323807f0046005c0da855103e218b43778e9483e32cf4058864700fe154459c864b108a1a5c4248bb9038e20fc293860903e2176a0dac0b107320aa41b381b50552008c00b8e271d290d9e01180170a76152474a42bf864e2d1a154c07f1085060e59e8023002e1bbc41b854d035d0566081815905520c9c18a82bf045e060a15fc2a9167a02c4352864700fe154415f8c3105261e1215fcb3d01621a9415f836709f629620c1cb3d0162127416681831102207c0c684a187fe1f8224ecb950c962e421ffcc5d10a908061cb83950b55060e05882cd167a2ce43258b91030608046288547102a06343ea42018fb608042a38850840302c400b801d187e2ee460881d500ce2aba0c1c3d3051a0bb42a482011d4a060a154c0b107a6008c24e83ff05520bb425085491d4a084a250c2cd0ff222042b88b38855302c41668b3d1672192c5c884a1055215c40c487da89432e4405882cd0f9634b40c4449d87a6008c00b849d07a6008c00b83ff18522d1c0d843ff967a1a94323807f07a6008c2a883ff0c4d05661e981590206126e1968023094105660ac849b020514c659e88970d3e226c03f855107a6008c1ff41f1872a07c40f7858689372cf444b869f113601fc2a883d300460a1c1ffc32304250d4e30984fc86470f4c0118f210c82085a143cb3d00fe15441438787060701f4149809c850f1b7c298415982060564143832706460c0c41180b1059a221437e87e48693181c1fb42cd87320b32191c0b107320c8c30286e909ed0c8e01180171a5a06bc181cc5d10b10a1e0ac8023002e0a1c18181b1035a30ec2a488928607008c00b8c291a5a06a2143c10301620e641548287059b181427e42a987a6008c5a3428782b222143fe807f167a0f4c01188230bfe0aa40c7870b0e6a0cc4449821306061bdc53f888d09b213ac42c852518ba179a0acc10301620f4c01186030ce218ec1968216820701fc0588b3d0f5e040c0ac87b9050e1a9c35087bb0f7a180c31a8670850f0a1c3d581591a5a1ee2143c7b302b21ee4081807f0f5e02c41cb82c9050e1eec30183ff0ce2364c3d8863b0f7a180415587ad06921c12143c10301620a1c59e4159820601fc3d780b1167a1a94354869f0f761ecc3de8d930c1a1ec4218878b09ae1ecc0b48766820701fc3d78103027f0e641cb865c82072cf41e883c5072e1eec23b86a50f72021630383fc80ff04fc03f8103010a058c3c1408587a6008c39e808507a200841a980f102b21e0a081c13f027a01fc1e8802106360c841848323103e1edc07a8831112617f41a9849b02b2059c0b687c90f4621dc166810286a71edc1e883c50eca176423a413f87a6008c1a9821300fe04fc142878286a704fc03f856085b70d4c76a428796660a0e3258b38827f01fc1e8802105060c8418480f5050e0e3c17387b718aa1e8c09f8b10850f0f4c0118b8a8507005c011807f07a60f145d583d30046085c18583010e1901fe1e983c50046005c03f8bab046a01fe141869d167a0f44010828706420c2419180f518aa1eec3dc86970f7a01fc3ca42878d3a1ca405882db05060a1c59e853f0ff61cc43fe86970ffe16b42eb473187320e5c192865d0dd61ea2394c69d050e0f44010876906420c2407a809d0f290a0e34e83d300460ba446182830522084a141c69d05d2230c1e9802305060e3a34ec2db0d3a151c2a487710e6208d43944771802e0074035816700d91cc6394869d05220b6c2a3809b0ee91ca605882db0d3a151c04283830a7e1fba34ec0b105b61ca40428731070614fc34e816d0ed914fe1e98023002e174c65983070a7e06a234ec377010a2cf41cc839700421fec3f887a90d3a1a8c3ff87fd1b16197472a87648ed30f4c7254085878a005c0424729852204f40588b39167a0c6c19083090646175c394816d02ba1e143b387870ee21dbc3b4864b059e03846b9472986120c8c1e980230e521e6e2d682188f2b31543b3474f892a) (ReplayFast.packedGroup 6 0x11a2166c57f0a7a13da081c783084e2cf408186c5059911a63c2877708461de2231c343067a20d2213c42708d21dcc231877a88d3040c30184690ef511b62fa85230c3911a6213877302061a84363878888c71aa43c244278b06040a20fc103072e11a21f4c821031a220a18bc399072a107c28c430386061dd2146c8950b4222220dcc8830a4e21fa081c07f062e005c00e846d00ce01ac02787831c260a3408186cd08c6151c01f8c0f0be20fa473f87d910e220640dc8525031a35fa1f4c317002e0074236806700d61e0c08185471c1a1dda081c1030f090a363c18317002e0074236806b0efe07861ca85350765077e1ca85c90765040e081831708da008c0108017003a38440338e13084e1de2081c317002e0074236807f00d61e0c1ca86d31a660ecc2908535020611c43b9807f0f0e0b643c182730efa1db40f085dd0ece0c9c3b74103862e1dac3c385f300fe1a54236804f05b238c43a887530df230f40ef81b9020620fc43f828d03b620bc10587f483c31a542f9861d0e961c641cb86bf0f1207843bb83e90e8a1dba24ac20b02821f42239c7e30a461f6a0d2c1a506a511c618b876a88d705ac5f944638c0a005c00e806b00ce1504607441f87a6005c00e83cb00420e546818cff0b610ffe03f869507320e5440f8891026e148462b83fe86a70e641a9441b87320e5c779440191220ffe444852311010c5e18b878286d7215c215884c86cf0af4161820486bb1b3c36080c306ce0d74433843310dd0d9e3cf87a5084e1e72061c3d1072e0f2c1ca84170836030c2544361872e0e54061841e86bb10ac2148878862f0c5c231434f86b236f21a4c5e110a50d1e2d08d96864706fc72f42cd8046005c00e802105990c5e2a58774859b12ac708420d912e083444242bf873217c42fc85f309fa220a154c0b715ed0a3619e836a8507158c1a3424b822632a210ec601055507f614b8f4e83e30f7412541eb8d320d3a08ac3db0229076617486bc836b0a0478e419f87d61262026c3e30099063e1ab8c2a831708dc7354189857a3b220c1c3d91e5d057e3088e3a82b310ac3d1413f83121f6c3e7818f0f95040e0db81b9101503860cf80dc81630e5c2358348810b0e641ca88530a6e1f52041c6f30e0501fe041818b020603e404280b100fe0ccc18081d8810b0f441e28397010a11da058cd2d0107040c03f80b1167a057c0ac80830316154444b8b3901c20a0c44185710ff630fc3c240e181f20cca041c18b01c22cf4352808302be01fc1ca8551038e162409f8523110a34cc2be413f82be2cda070c0830042040c07c83d102b203d40af807f01622cf41cc8395108a062c2a888471672071c2f986490c961a8c2c4883b01c21efc3078363043a12542cc85ad10721a3c30a85e3037613dc41e868b09b22f4c5d78bc10e76102c38f40838042040c07c83d102b203d40af807f0306210c041876500fe060c4228b3d10921a5c09f88468107040c07c80b1078a005c0448c3f0105060e0da8b3c82b32cf40c18159036b062c1464159967a01fc0c188451086212434b88470c760c4c40985f7027e312c18b81b5107a05643f6418380fe2cf41cc8397186631ac0c181eb0c7a2114239884683d7040c07c83d1078a005c010860d08e20c5c04487651caa1baa0c1c397073230cc08180f9078a005c15481eb0cda060a0f5c3d3004619041ae868d19c2057c03f80b1167a176c2a8415f820603e403f8b3d07a60f14011818b0aa2057c42288470d2e1a8c424883b055207ac3208c6b1e42084c52b82350ee60274633876483d7040c07c807f02be2cf40c58847108a1a8c41d869710920aa405885511672192c1e9802301c21efc3cd860e81c3209c07c83d1078a0e5c0708b5f03e20cca0afc10301f20f1400b8cab020603e459e818b0c7a0a34154807f0aa20e641cb82bf059a0d743208c330e9e3c8419c8229045e10040af821b0bf607ac30482710dcd07ae00e802103fa07ac0638be918a90b3615f818b020603e403f8332857f040c07c8b3d031618f4146828705530f4401080f50e9e03c2146c6270d4a1a7c44d428781f20f441e283970eca07c63a28476831704fc08180f9078a005c0c5810301f20f440108d9a83b303e41e28017031732ac3b241838eca0c5c0444159831e2c62081c07f167a0e641cb8159031607c414381030cba008c00b85510c561b940d74103850e07c40c58187030601fc0588b3d07a60e6408184f70bc6182c2a8828d1042225c31382c90bd2071c790870b0b12057c37c81d919da18220ecc1bb072a09c457181d90c9e013c1db428d81622cf40f8807f02060e6427b860b0aa2060c3528531187e1e1a081c2870316008c00b81b102060cb40c58017050e008c0d781f1036201fc0588b3d0aa20a342ed4283873239620f8c283167a040c0f8818b00fe02c41cc8023002e3a5430286e109ed0a0e0c5810305060ffa0c5c18b050f040c1e98023057d062e0c18159020601fc0588b3d07320e5c0c584e3055207c42a8863d167211ac30b8287112e2084313857118661fec1ca8113021a0b342d2818d171e2dc46a48b56859b0f4c01182cc850f0aa40c584e303e2040c0ac8b3d030618f4235861700fe0e641cb86a50d3e226c619828706610b3614682cc855307c415488590606224a154c18b03062cf435383230e12))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba201ec085003a14040da80cd020604fc0448395007a11f403f86bf02921fec3f884330f21052603f86bf010a127400e82930292082c213414980fe1a5400e83d300460524193807d043207fc0f587db0fc61f943e787d3092a139c4ea827b0e4107ae2b583e903d6211c27d883c83ff007409e809c8293083412381ff094205240a5878a848f1f8c3ec84330f1d08364228797086620ea0ffc56b00fe1a5416881eb110621e444b87b91066139c22d833d0e5a38d20f5c2d1030e01fc34a819d0ea630f41b6833d0c31067603f8695041a0afc30e403d827e021428081b502061274044807f0d2a121c01e87ff0fce10b44248899110e1e9c1688327061e118c71987bd0ea6051c714403d827e14040da80cd020602240ce808900fe1a5401e419d9b0600742ba819d052608d4570419d8c5e01fc34a87fb0fda0d1c1b5413f810a14040da80cd0206127400e808900fe0f4c01182970d8204fc2e181eb033a360c0ff8ae0833b0d941238d83033a09da123c3650b4209da0ffc235083e085a0f5c07f0d2a1ffc18d842c833b093c1e9802305962bc209fc07f0d82007414b83650ad60f4c1e585d5174616ec12782768207126c04240cd836a1404042801d07a6008c066851d02062c842a7828b00c60ffc16f830f03fe06fc10c4103819a14740da85010206153c0ce83fe820714741238085003a0e545d78aed020607240318cc51561040e12383d10046005c01081af1d2a0c3c07a82870f6d03360da808500fe00740118017093a03342e78293035a2c82066c085093a06d4044807f07a6008c1ca80cd02062c845c78b890b862e5c28385730aea084c10c85f906120c3c27584990e6e0b246b34103810a127400b8c7a819b021424e81b501120f4c1e88023002e093c06681ad035e0ac41878103167616b446a410387a60f44666867311a9033603f8695072a2c845c78b890b862e5c28385090ae615d413b8e05199a17e4317834309d61ccc63186e30cf2010c206839e8113021403f801d07a60f141c88023002e086c0668103036a051459c837d093a06b410982170512174c04480c102120c4422e813f0b862e445ab81e7172d06d62808085080206e424e8472828b01fc1cc83970cb1040e03f83d3078a197c2ca40cd8436021403f83d3078a03340818b130199040e0ef8592819b05140e4821b019a106c73a40cd8436071c081814506a601fc34a8891019a207a0a2c21b028a06d40e3c085093a14f43c641b5810a00743f085450c71051610d807f07a60f140a2865f0b25051604281df00fd040e290821b010a00743c680630779021642a807f095602143678144810b21541cc8395020614dc0f58521069202142bf842e810b040c42a81c903d614841cc83950a6e0d2442b84ab10b6021403f869510b218bc16986d3036a20da081c30303d6148442a807f0d2a0e543ea88570c9e14a442988510dee071c6ef880510b616642df834d085e216431781031b210c0e42a807f0d9e0c0c0a2c6cd02890d1e2f9807f0d2a0b5430e874b0e320e441a38651087636ba0f5c3610a460e5c1ca841703d6138c1cb8395082e13dc42641eb83d6215403f84c3109e1b2436686bf08bd13de42a807f0b922ce434a839109ee1b2436686bf0da6216442b885b106e17cc24183431b5e255a291c36103d6115409e84bf09a2213a274c2711089106e2b4841a88bf1b4c03f869508bd12ae42a84ab00fd0d8642a807f06c212ae35c86bf05a50d8623d885500fe1a541b086c90d9a1b4c22fc85b10b2215c41b836b8be6117a0f5c4ab06d601fc2658855003a0f441cb83cb072a0d8435c81eb0bca257a271cea3175d0dae255885500fe0074271840309d21b340b4836b0f3113a627484e289ef12cc42744e98806215403f884f09d21b3c181814489c70e541cb8ea089bb01fc2e785c71789136603f8b630b862d9a25dc07f1746170c5d344ab96f6215403f85c316fe173c5b9839517f62dd2165c41f04310a36146880c82b3056444842c985920b2c3e9414d8cfe32820a4c149029a1eba22fc2d50c3a1d6c711445d9cea037422f4459837e16d222bc45710ca1eec22c887a88af117422b87b0851f00741e983c5052e0a3c2c9441f878a005c20f44a9870e01fa217c399085d0a560318295040906e60dc85290a4a222a166c60b059912863d9879f028e20ea24ec01d0a9618e2166c3990599126e00e839507660ed4031854e8933204c3e782711001121e00e839508fb01841da447187a20f2c33f84a288d3042469f441f8612107a22fc13f164110b644c8887104a3bb43f34427900e203c2198792883f0c2c044436187a20f2c06184a2868f17cc16a8d630c3904d62f982d5026a1872181c6b900fd0b4e169884e828b20dc427885b028a0b4e42b84bb109e0e54216884b18b613720f5c4bb109d05163508b3d0d8a21640f58763187a1d7c38c862f17ce212c1698a53027a05140a687c11da61e62169c2d105a61f543cc85491c1907ae71181eb08f611f43e08361109906d60818347036a2012081c07f0d2a17cc1cc83970ebe1c64081884b0c220fdc60e84550ad619320dac3430c5e01fc34a801d072e0e54711867708f6166420b81b5109a121c3e04103884610c422f401d8f060c0c081801d0ee9040e20f8102803b1e0c1ca83b3002e00741da8dfd1c26) (ReplayFast.packedGroup 6 0x7ae00b8bf683c3005c24641df802e3c1a0e7c0171a5d071e00b8d568373005c6ad41b5802e36ea0d7c0171a85069600b8636833b005c6c24191802e35820c6c01717fd056600b875482a7005c5f1414d802e0f5a012c0170049052e34084d082932e1c5c24147849230320a2c0a71b99050e00b8efa828313942bb413f805e380a09ac11f1361040e1798cb082030f7411c8cd109e213b42de855d1a622fb423c895d079a093c2808403132a08542d9801f056a30ca077c43b09621182075c3ef1b99033e0ea8cc4818700ac1c98bed1ada35346ce8bf504ae167412c80b303a60f046d480c2819b00ac01d839317da35b46a68d9d00a606ec1a580b303a61c4c38d86f10e82142c26d83c11b5210f409040c38e2610f479640b188823412044cef9193d021601c802b0dfd01fe32b8d1480fb155464e4061802e266201ec69b0d3e2442011c017197e3cdc347402194a230e44ef401d8426309c69a40178042021403f83d3078a0e5c1ca8145002e1b341d985410b1a008c23d8417003a01f45d8401d804601fc01080170d9a0f4c35d83cb010a0e541d985390b620e4400e8407176622542418dae804701fc01080170d9a02141ca83b30c3e1b4424383970f46008c05883f7098e13345bc8843028e1eda011c02300fe008400b86cd010a121c3d1842510c5008e03f8021002e1b341e98085072a0ecc1e281450a82163438b801d17622f0c26384cb02062eec5be8aef02023a4403a401d80fe008400b86cd07a61aec1e58085072a0ecc29c85b10c3e15040a283d10a3a3284322820b051a25745d94017803a0084042807f007a151c30f8023002e21b443b839708421d14431402380fe0e5c1ca8417029a030a00ec021010a00741ca80630a9a0ee200bc021010a01fc0118017072a150430f81af194211c40308b8f172601f6203886c80c301fc010861f010a15041cb807d07fa018203ec81710d206343eb40618aa621c4210885e804302141e983c5072a0184044802100fa163429983b280fb0084030807f07320e542df85c90a310086044807d00c2021403f802103be1b72010c061010a01fc0ef8021010a121c3d0888b00fa022403f86d7040210ac43540899626018203ec07f00fa199c030407d80c2021403f801d07a60f14147807d0d82164c2c680cf01d603bc06680890bbd033603e83c507a6018403f86c10b1a033c07585930d860f441cc83950a3219f465080cd08de0c8422b8b3281df01f41e283d300c201fc360858d019e03ac2c986c307a20e641ca80ef0a3219f465080cd08de2ee4190845681df008403f807d0d822222075c0610ad60084042807f0d2a0e641cb852109e214cc619888b111a207441786311db901f6042848700f9033e1e983c50636164a03ec06100fe0e5c03e803d0b92033a03ec0610042021403f83d3078a0e641ca807d0b1a12742df85c90a322cdc0dc87dc80fb01841478b2700420214075807d0a6604fc44540eb80c200840428395076e2a4c27985450a662c640e787dc80fb2cdc042807f003a018c03e86d3062e177a03ec0610042021403f83d1078a0e5436a846f0b7e12a45998153162212fc4394061810a04d40f08135003a00841ca81410fea0a4c0308479173901860108149111a04d4042801d00fe0f441e2839501d61b4c439807d0f6a11d422d8bad1a9a2abc030835c80fb01fc369801d02821fd4042807d03fa0d72075c0211116052444685f3003a04d40a087f50526021424e87dd00fe1a5441f8271101603ac10585ad105e175419e852101de38c2075c021107e222c042849d0fba0b6403f8695072a223c36c8343090e1e84075814706da1cac699874d1c6621fa075c085090e1e8400e87f505261ed403e816501d61f1c0a1807915a9052609a802102821fd44458085093a1f7416c807f0d2a0b3435986cb0d9221fc44788731c661d4c61e8149065a1ed20a4c83f00fe1a540a58a4e82832ce403f8399072e086c0e3887f0ae21964446413f8f4210c44304137870e1b7209ac085072a0ed409a8395166104d6042801d00c200840ac839c82070e545d8807f003a0f4c0498ba500822f845fc8bc31e662f22070ceeb00ed02260318cc080430084044803d16720f141e9807f0b92197c2c684f3072e064411c8eeb00ee2b02067c3fd019b0f4c1e2860d0c22163201ec39507660212010c085072a008469980210ad6022403f8695073222443fc81a5103e0b3c01e857b1ad21d2c38380cd09fa184410e8862819b15ac010889101121fe40d2803d0af6207c03f8695030e04da01ec0850a8a0382010c145036a1404042807f0d2a0334081849d027e00f426e84bb026a00840a481b5010a12740c3856b01120b540ce87490e721c7406787e50f9612543e640cf98e2221440487f30282082c41640218a0206d40668103007a137425d813f010a1274044807f0d2a0f4401088830fc6211444b87fb09ce31c40e683e90e761d04193830f0e3230f43dc80f51066136419e80ce826b06d409a84e90fc504d603f8695026a052641e84930fa504d60dd807f0d2a09c416a87db08da1cfc5e9403d827e021428081b5019a040c24e808900fe1a5401e824f0b4205243fd87ed0ffa1fa409a4149849e360c11a8085093a01fc34a83d307a20f141c8802304320c04187831515a210b40f386bf08ea)) (q (ReplayFast.packedGroup 6 0xadc6b68d9d0de6046420184290242129c10a80e31aca3aec0074215827a09ac34a85cf071a132c519837109fe0d0c2d141fb810e010c5638bd50145079e0438abe839b098468b40a3814605ee02180871591028e043804315120014043839b0126028c04b804315de393468b40a3810e010c576808700862a241cd80870126001402183931e362f8457580a315d211e4280817b0b8a2bc20bdc1e7024e2b42051c04317c22bac22084c91c4a010c5f08aeb0882132404b81fb04d602346d5824f079e0a846b6895d15e6046420184090982129c45c89011aca1bd410a829111b1021e58c8087166600b46bc8005010e2ccc020802d072606745f08f0317da35b44ae824f0696102420281210de2028c007817b1a4103360938c58810f00b40438b11039a352403a8d6d01f2046458383011d09021e11283d9039a00b400280770436021c7348229178a2f040668b62844b07347788223169d07360ce80050b9600b403b821b1cb906767788223167103361c983bf1cf5001659380cd180e001413d40cd800a2fec0218acc800b0014590819d005a30145d14005800a06740e6822517122e94016855d0b7a033403b422597c208945888251180e35245ca8b5707b207aa128cc071725089671e8276839b067478c81af9dd201da0cec0050736024c0218be11c7a2baa066c21b1c290016066800502832e7c6038b90819b2c9c00280cd180e2c82066cbe1000a03346038b93033a2e52066c0430ad608841ef8ef1172623f40d78b56800b010c5708043158a010c0028aed00862f8414340058ad601042cc8043011a093c12882531ada11e44ae85010166033459085651e262bec71f840b0ab2156c285873b000a1d02066c4790a0235b408c895d00820234129839b0126166402184b917c21014066821f0282192c13e8cfd19f60fd4211855b044a1aac3b0867a82832f8423c85011ada04640218aeb0cc62bca066c4b9049e2b742b283e50cc616ec56f86730c961aac356842304de09f2002c21f0e3e1c6c15384e7039a0012043c66f17b901f604f8086808732640218e0100f9010e06680430282351457f40438086033403e83db1aba2a320a0c04300fa0f6c039839b0126044478040cd9a9201f4588811107b63c04021cb270282033413a807d0086380457f40cd819a01f4039839b1c02024a021c21f008509d60a08b65019a2c4403e804117f6352c5b0814316cd05060668d491621033603e83db022203340a08c971c8a2bfa0a0c0cd1b3a100c722803b00fa04441ed8bf91ada083c08c8c97164a332c58f40cd80fa3324066804117f235b44ae8aa30232100c6658140819b33240208bf91ada257468e811908062a746658a9680fb2ccc1558b0100fa0afc13a839316322ce40f380cd03862a4a066c13d1a8a033215fc2bf160106561798194857f01f404a80e51621025604a8db48527029c747414197c22a8203ec141164e01045fc807d052505060a082ab962206ee0728b0082830aac59382bf0082140c290895d17da0e8412781bb04a614046b680b3059215ac0a08aff164a047c2b28f13163d050610f8140859335b4048802f0592346c7a08b52859334645408b08857f0b3415f8b171a8a2a4215fc04107421404046824f1ada15ac281852107260afc08f8d75059215547898b251c8a2a72166c2cd162e29b454842cd8082140c290839317da0e841278501057e35d468e855505920b347898b52859b265400a82cb821e34fa164ca9714da2c7a15fcaff1be22a32155c279027a2a4c1558cf501862c5a155c0cd163106062ae824707ca16540a6832b0cd611240c081b0852702346f98b0a80fb01041c9807d011909e6017829284eb00cc6ed407d80fa35d20e1c02f1bb5010e27281d10a560014296827904ea14142fb82cf05560cfc38286e3008610241cf414189ca05040e88279000a14b416a81c2852f0f1c1e18689025612b2149c0911bb10a3e47b8900850f2bbc575819d8aba0a1a049cb11012606746a48d6d023231f455d4229888e08a2146c563046e3b6a114c10d050506760498229033a09de5f08b3484571574689419d87b615940ce422981262c4413b8b3b16322af45fd83db072636bc21c8d491ada04641148d5d164d08a61148a9f0456042c07880131bfd09de04983db162209dc5a98b23051635747958a9a85172fec595427781262c4459d819104ee09145494277808208a40178bf9047237fc6a48b5a84532fec554419196223cac58c4109805e37ba07bc1ff00cd024e58880f7012604240208d4715a20f7c0d78d4b15d5042658880930082351c5688af117f6352c5708aeb089a35b45f68119049e08a41808ddc8127326458880411a8e2c02040c09304820424040410187ca064413b40f782020a2c14682451e362c445f080e501162bac5688119089a03da146cb1115262af458c428b82020a2c1228ac485172c445578abd172106961f281a504ed04061458b330202157457685bd17c234c41f28aea82032c4408083dd17c203945e081eb16c50a2e5938bfb16750a1e2de8ed084f72fec592427787ca2ff40a64257813e3462123c3e5032108662e08218843b08b478242198486196c6c6420d8aca011623f8c84802f005c022420b802e3402100c0171161031600b80c483ff005c48441fd802e107205ac0170169) (q (ReplayFast.packedGroup 6 0x9c0f0409587ba34a421c824d012a2f7407481a50c8e004469f80f903aa2c720f0c1d7162d07563298b0e836b002400281d5152a00ec12681b5048e00240f08a6d045907860ea803b049a06d412383dd0aba0f9400480050b82025468582a516220edc0f08b3f097e2922104c66b0bdd06961ee855d07ca053412685c117ba19ac0d285151e7e08220eac009152606d401d824d03aa091e1ee855d07ca0534224825083d70ef41d341d5805600ec0da800903d608b40ea8d10845b00ac5948a451a2107ae1ee855d07ca0534224824703d609342e0809517ba19ac2f785150b62125c104803718022c546af8b62836b00240da8a92837732645ae41b5836a00ec00281bb043b37c45ce41bb812a2c447238b40836b00ec78883dd1a5205ec0748df114da2e8a0bdc3e30aba16f42878f2881d30f8c788822c815f04ac34484a6810729b459b40539a3e34a201dc00500762c6c01d8abf07c6020c2ae80e900760024547803b1642020c1b788ff00a6050c0dd4053964237ec1078b548077020c00480050076014c545802d11fe301455540538012014c01d8a8480a700ec004821d015e020a01dc03b000a06d4561403b810615741f180e9036a00ac004805300763442029c17b00a6020a10accc31de9014e23d805282f706d40bd8082836b020c00281b511fe348c5ce41b5810615741f180af01d229b410a40e98b7a143c6788bef0aba0f640a681b512aa0482057c14300a5020e0048083151e020c55f8083000a2c6c04180e9015e2c846fd8b88837737ec5c640e98b8200a4004807704363294688824f03920a7414d83830131020e0048083155e06ec04180e914da348c5cf85c1005a01dc77b821b194a344412781c919c60a6c1c18b828107020c0048a92843b301c55441cb9496133a041ca6d01d2020c057cecf19c5020e04181bb01d202bc0e582159a462ca20e5c47b005a0f8c2e0807704363294688824f03920a6c1c6822c815f06ec0168d7916f5020e0dd80af027a16640168c05010502be05781bb1af637c45b940af897206ec10a813d04d61664041c02d0072336c781808b011a3444057834b0396020a10ac009013209842e0828e839b127c1d741bb81d208540dd8a6d007208742de81cc843b33e4572421581d217040dd81cd8aba00e45368aed1df233920ddc00915110506543808e81d3002400280e9180e37c454540e9800a2eb4004800515ce03a45568f0d16b903a60028e571739014e1f1821d04590026004802f1bde014c0048b11042a06ec599400981d2050c04280e9001205041b7828b180e23fc5ad8f2303990a2e5c98b57023a073607d8da4801303a40a18085001203a20a0c053161e05040748053180e23fc5b9414180a62b52074c05301d22ba45c88141005a073403a40e981d22b047748d78839b395c2bc419598da35e2081c2a30a861b5a074c05316e22ddc0298ad5005a301c5b98e5703a502160028b3080f3001457340539a36014c03c88ff01d2021458c40e99cd200261b78aeb15a210fc08f8d3b1a3a093c0048237020603a2049ce9d058901e656081cd0282024c1458b5701fe01d403c80010006086c04680e7049e0652145c02d1e06301c5ad40938aba024c56d8287849e0464047422d8b8208b47858c6b1929073604b83830b820984116829e80a700140298ae7171e301c5ce4053812e014c04b81cc84fb17e4715427b84160b1213bc047014e009213ac387099d096e2df8667194509661248e7284af196c229425388a23b7a128c24718a63342115c24d1c2908a608e8c46844b04ac3a34215805e11a20fdc1050505074e7818d7915f906de165825680a331ac6de40458d6a362a021c3ef015500ee7638480800b01140218c87005200ec002818717da35b463f805104da06dc057834b0e1e0b5c38a8d810e01033e45a84a6808b011454940cb83de074a022c0cb1622033c02240cb9ada032c0f3c11b1601032e0028e4d1b45011659380cb00862fec1108b3b0aca001402280428197032c59c404181960a2c02041d3812e0e2a065c005008239446f38b36808301040658b528317133c04340e3860a0bda020c04101c602320bdc143158d05561248eda80c30924030412187b216fc11540e3849e29ec00240cf800a025c0f78e4d0715032e693800481873bf41898dbc8167158c04940a397de008c2d84005800a010e0218ac0812708dc6e040878982383a002cb19000a033c0028c07005a021c6bc8de717c23c0c5f68d6d08f22574059834b0a0a020e12d80830241021e0ce80050a420e6c1d9802d00ee086c03a8085010e15742e088e90126025c58880fb17c234c41e183e51a1a062c5b040939cba2aba043cde7167502166038b2680c316fc63c40538b8209841168cc71e160a7c26f8379071a300c2d983e50e21003e5d2822916b500160bd804303ce003c051800504d60212007c1fb014600141cd8087012604f400780530086030c57440538b96013c021839b088213241da80611d522bca007c1fb014600ac01d839b010e024c09e800504d6010c007805100a6074c0658bed1ada35346ce82590b3a16840aa842b0852030c393821515f20da4357400f83f6028c1cd80870126001422084c90b3211ec015803b027a010c1c9805100a6074c0e580cb1596155c0468daf1a9a36ac1278259079e) (ReplayFast.packedGroup 6 0x3567368130815f0f7401d80ad01420024124805b00060f1c27083e30aba163c335865b0bde103c74e84a5036a02bc162812d01a902be00183e30012016c124858f0cd6138432d85ef081e039a056c009049200ec02d8061034e0f7400183c7015e161404d8225037e0dfc05641bf87c62adc0db84a5039a128a0dbc41503a902b609e8009049215ac1638259055e304c6ca81cd077a02b447688e704fa235a0d3cc3b182a06aa057c00900b6000c1e3824909c20f8c2c7866b0cb617bc2078e9d094a02bc09482c501cf0abc6ca814281ab144408b88a8812b0abc0cd81a704f5016e004800300961a1c6e6840f07c625842d781ea80970f1c1f184a3081e32e2009c297077a0252008c30d1b79000e00482490006292c267805b0012035402d8011001209240018a4b07c6157400985950cb60c7c45e80e70355004e004805b002209241f1855d002607142bf831f0545004e00482490006292c00884f511e2016c025809b002606dc69488cd00ba14440df40e785ca039a0dfc261004d017628888a68047241c467805d0b71004e02d809b001209240018a4b002213d4478804b07c60ddc0db8023167a0984009805c836f0044004830b1b79016e00880090492000c52584e107c615742e082191a12016c1c188bd09ea0c9402985b71a820a1437d40118022002412480030395057e791848b1741035601981b6802300241248003009600445258b3c809700242ae8db2802300ec00482490006157406a85950cb634a422983eb077a33740088d95009632bc15787230759035601d80090492000c52583e30aba06fc2bf8d291e5215fc00481c5049206dc06a8c3b1852326a06ac09b053e362c2d7872301aa057c48041bf807600240df8eff01360ef447688e50d4e235a123cd53007906fe04f8c19022e144445688a70d4e228a028c4c5170e12d45c040038012000c33380510006199c26781be84570f1c695846707e1076e61d8c61035506fe00185850cce06fc63a8900837f06fc1ee809a837f1574001858507c616dc681858b0cb619ac00484e1179e099455b82c50bde104c0a14013818212f41a240038012000c3198013001218fc00985bf099e004c2e085bf000630ec1ee81be83b327cc518827313c906fe04d8247167902e645c88bf120a076c4814003802616042e08009049206ac00182e50499000e00480130b0209240d585bf06720cc41798c6b0172000c26940b98aba0f8c00985c10012160412481ab0b7e0cc463580e706720f7405c82b681cf1c8c1b3820517ca06fc2dd4003820a03e400985bf182a07241ee8165007a0764000800301ce2d2a05cc0130b8216041ee800904920ce40d581050171039e0738aa518fe2b4a0ecc075159d057e25e815e8173026c78a40138012004c31980b882bf12d45d440b9801209242c78013034e066c15780b902be069633e86831b9a2adc01280a707da024a0afc0131876133c0af40d591760354460415f967a31d453940b9817200fc36b40b9987602e2060c8a51619004e004824907c615741ee803b00260a8439181a506720cc417682eb017231ac15b86dd02ca08aa05cc6d70595004e004803b0492163c1f1855d09c2004c14582cf05b60b2405c83810cfa37341de80c081ab09b446440c1956e013406082c501aa031a05cc1d909a60e3c1fd88bd05ce17ac0af80b885930b3c1ee803b0516002416484d1070209242c784f50c521b52164c0a109a60b240138900859f0f7414580090492157419c82b79b66045a145c0090492004c01d855d056e0ddc1bf838700a20f8c68182c5059e0574235828a859f0ef416642c985922402166cc7514910ade1de800904920ce42c784f507c615ac15b82cd12c2326c2d78d88859b04f436d86d702ca18a416388ed11de235c46585fd1c550ade15b8008859728f459e42b7899e092415b858e8593243c34c890c857f045c1858ebe856f31d46048a73167903ae0248031004a03ac6944043838e010c69442a78062326a152c049006201b466e8199018a3a3a080c4f509c21574080414b8dba052c36b40c78826031a151c2a11935004e0098e8a85431c8c17281a482b301241f185a702b20eba14fc8db12161a7c487422b87f208aa103c1b5040d08062ae85bf11ee1344100868101d1030602680c0807b238401e855f11b90a760b78291060e0a3c2f741dd92f626944d189a7133e07744c1429187c6103c22483af0b4e12b2147c44b1d310a2e68384ce839b0f8c2d381cc84c322b44d688a684a328e451b8a770d3628d2126c205037e2582123ccbb11c108b646c88c704de22fa115c3bd05f1087636e867d1a2907860bf82330361075616283bd009906961b381a50409073e1f181b50d1203a20dac36306be16da0d2cbe508b102661f1809882f7347c078414994ea29c434f8a3281d30f8c2d883a309590266004823f01d204840f7809882870ef41d441218b8209946b88357053503a62e082651ae20d5c14f40c19cde025655b8cdc8077335c0044027896e0522004c03b000a2c6c01d80270012001455688ff043900ee01d802702860f741f18d29088602540bd81cf02410256004803b004e15741f1824d018208ac0088015132a16a474d4027800a06d458d803b1e2209341ee8d29004e091c0bd4027836a002454781b5164200ec0048095036e)))) (q (q (ReplayFast.packedGroup 6 0x124270855d17d20b1409484151a0e0ea400f8d2b014e06c403185ef02de196c0da40138012000c0088249116e01841f18013004a0ddc5f48e8f099e012c0248031032e0c74062820b0752018c0b840939206228421888f2804b00240088061099e0092028c2b10cd6185a012c00909c2000c0088013004a092408280510562065c68f81df05fa04940794051820a00c412481b106720cbc00f866b05fa05ec0918e8e804b008c0098009000600c41f180490096065c01280bf075201941fc874280970024001803100220782021c58f0b4e0942011c003001200c4008806118760782009c009000600c463d8011802604040088009000613d4009824914960f8c2ae859909a6012c4788027008607bc0f9819901fa0e3c1a8835705b616ec2bf802303ca07cc0248c1903fa0a541d44023813a008a013c051004d016e1148b7902362d82025c0130006010c0048199009600241248094808700241248003002600445258c090085015e26980d70e85014e053875c8087002427084f50062014c0e082491496134c024805b0336010c06283f903fe1d0a008c01302020042025c65b01d5004600482490026292c27a80030096189402b84cf001200441248a4b01a605640048249149631d40cc81a1002215fc2cc8093066e058c011401184921574008859281a7002412480698c660a9a02bc0090492004c52584cf00ae00241248013000615fc03480958342066419880939a52190c0754069801209240098a4b000613d402586250062012427084f500a6016c1fc81c700863134068874280b7092464d40578012092400980030aba164c32d8057033203aa02bc01300120924525800318ea13d40258625071213840298057029234a433984390032057a02bc04d165d012e604803a8027002427a83e3000600c42ae83c70b02162c02d8013009623dc26b86811a06015c314814b05b6053c152817f0401015e02d8003002600241e385810b16012c26b86810492157415e82b9055e0e040a582ef054a0354074404b89ea0f8c0248031049213842ae825b181200ec02582db00ae05b40ae806900ce03a40a98e8f0d0e0512025c0490062012c0d0815306620ce40b0815102ca01a407481cf052630ca025c0490062012c0358067039e055c5f480e9091e3a72025c049006205940b4815b06720cd403680e9038e30cc0e7848f014e024a01dc1f3055e0dfc06982f08027000c02d858b0b02002427a83e30aba012c0098629012a0b6c01d8c77071d0256004858b0b020f741e384f50492138404c80af01e2068404a40f187c60124018806701ae03b620a89da815f0f7404e409987c600240f7829b0132098c20a8eb10311025619c833107f23ad408b8f4d19a630ca025c3c707c6096c112804b18121a1c6e6840f1d3a12945f4809502523a3c162837f05e1016e02d80af04ea1342057c00909ea03b400186290aba0f8c2c0805b05b600c42c583c7025a03c41c786d5034a19f405740f18012000c076805b070a31d409684f50c5200c41ee83c709c20fe409782a903fe035c00f80bb057e03c42888210825f002400180ed07f2016c0f784f50c5215741f1858100620124675806d050a3b0c2da412d801213d407680030c5215741f1858100b60b6c124838718ea036606c805781a2015c6e98be881db016c174838106fe0b9c63a84d30b0203661fc8a7114d210c44b4405b8012000c018858b0b020f1c27a80130c52016c26786d7034a19f434180af87f2007c0be8dcd1aa20b1202dc009000601242c583dd0492016c05781a102a60cc419c80ed022d02be00484f5002618a42c0858b0dba31d4539824900760064597405b801213d400980030c5216042c586dd18ea29cc02483e30aba0e24597804d02a631341d483af00c601941038176809b092400cca3313ea09cc4f3401380120704001c009049213842ae8003003204bc004801900c2016c02680e700250136004801900c2016c057801389ae00242708249003200ec1ee800300b604b40a185850aba0ef404d804d040a004c0d58caf082a124415880d9053a17bc0dac311051d050e2c781318cd623ea096c249081e3a74102822a815f002400c806100b6135c0048249055e02bc2c28331190600646ca803b0576096460d8061034e016c00184e107c605940a883bd07f20a441d58617186616a401e8b2f113a235c13788c4815f00640048249055e365400184e107c6163c335865b0bde103c0a140198aba002400180af00b6000c1f1855d0b02162c00c82db026204b40da413180b60dfc1c084d680330f8c2ae85810b160f1c02d8003003204b409881b5956e050a098c1b50d1212b2096c3e30aba0024247840f036e16dc6e68359051d0066004855d1b66002412482af0b16006419c83dd022d00662c5800904920abc19c83310b020f1c27a805b000613841f1855d04b604140b0815118120ef417883f9025a12b466e8c3300320fc2096c3e3091e02fc2d883a502a5016e0018009049213842ae805b025a04be2ca866b0cb617bc2248660825b016c001810182020022057c661015b11241a0405b8076000c00483c700b6018405680af01ce0e3c1aa874681cf0b9412c40af815a016c00483dd00060f1c12480af0b0a039c0df8747025e0d6c08b833481cf0f8c15e82b9055e365474d85a71e9a) (ReplayFast.packedGroup 6 0x3b1c26889e680fb01f421d809b03f202b66458b7f01ca32645b3407d81ba10ec2588c8b013601f42b283e3028204742688a8314dd01f65bf8b97178a352c10f807c80a7080c06e80b6806f00140038279015a2cd421d8c8b00a600445598df1172d004621d84b10aca339428783e3049e16c40468673006e0042029c43b191612c4101805301ba159405783e3016e3b1c01c89e913ce1f7c04683c1049e15b42db80b90d6a27b205ccb9914da2f1a05bcaa700d62ac2057c005015b2ab46f88b8e814f36a41188cf7118203e42b780ee81372c4411a8c9902660014072811d16b2087c4d84007800e2b0204cc3010665001e59a8007012b301c58c40079666088421d8d3d000e36bc1068b3a81271334480407d83a213940058001032501be26684b301362402036c4cd0cd204da027c12505fa013a035c4e5157101a65db8c9901ca2d82033c3b117d5019612a8c8480c3088411788c08087010c566405d82160f640de807c80af000c5964051846e158c0288dac80a72acc5cb8a6d17890146082804d84a60a0a025c2431cb5002677f80090006012c02680311b7a08cc4b083591e120c4c64d404d8096000c0048c49013636f4119896106b23c2413482bb061a014414f8e5d1b7a373c18c804c80a308cc6de8c3709e6372a027c10501e5012e02580c30011012e0258b3c809b0304454404b80060024624838312c2158c0bf823f0652012c14f8281193607140d5404b82fe158c194866b189e076c0e28c9a80872d2407f8b0a8013051c00440419176236c13888c8804b0f641ea8445088637342c64013869e3c22004c04b1dfe09242c784f5000601041ec8e1502263b942cd8d371c820ecc0218377070600240128012808709242c783b30006377c19c8a3d0342277c5e68be117a101060018041009a010c4b0404d8082092477f804b009a01a4004401f803e36f2020ce531dfe012c0268009000615ac348804f147a01045a1404f84923bfc02680090b1e13d40e08624809b09242c780031bbe13d41c18dd1076e0bec348804d18c20b2a026c6910706013c1c18ebd0c4a0b8c19c81650599012e77f82491d0224540c682490b1e13d4025804d11e20ddc63a84cf01b20142026c04b0492163c27a84ef122a000c3118c75099e29cc5978051009201345ec8ea702a5014604d83bd11c9012e124858f09ea13bc48a80030706374417d869100963ae431183bd0a36013e51e89df16a1012e0cc81ed17b2078c0d180c5077500ee01d8b3e8043148401040479812069a022c3e10311010e13f832280772c0c56140138046147c0094003800a000c59840278b0202b40a64025806207cc0cc82771d1d008e018806b00de011a00fc3071935004e0188db100da0b746564009876e0ab2001c0090006004c1f1850f19e218d42de855d17de13cc270801f03121a040d9854f1a5a180c23285170bdd007e2de83e30aba143c5f78cf109e6338c2708d8b008a1ac435b8eab043a07d40d984130775004e00185bd028e0022008cde90911000e0088009000615740aa40118012000c27a84e10429000e00484e107c6157412480030062012400880610026007c26b802301ce00940f7838f06ae0d5416d804b1c420a441044025849215740d58d2b063e0c1c1fc8e79051e35646db40238012018426b83e309c2008c344804b004a17bc2078df4804b0924158866b06620d6c71040238012018426b802303e6092445b83e309c20b1420a8189004a19ac32d80530bdd009673c8f350b1d008e004803104920f8c02484e104b206ac1588023004a027403380d71cce105406780ec804b09241ee81811a81008e2e082451afa026200fc013001200440308003009e134c013801f004603f44b0402381ce018412481ab00460c7c461858e8047039c0308249030e15740d58d2b18760c7c183831d03e239e42c780f50b82319428881dc803f002400880610026009c269800300460094160803b003e240c02180651c8610641f380928087002400880610026009c26980030076239400fc00903de0124124806300be337402183eb003e01442c28d2880a30124004855d0b220f746a7404380121384098801f8012157400f403b804a0ae416080130006012400480310076035c033403b8012009400882b90582008c030801300760fe402b403b801209241f181210582157420c83eb015e1982012c023001200440308013004e134c001824907c60124270802503de3a3c01d8c3507520ebc03280430cd6196c2f780a7018e0ad422781328087163c02185a9045a2cba01dc00900923a3c0f7855d00c63374209809d07ba1bb40f882571a510096011800900220184009802709a6000c0188249116e0f8c02484e104b206ac69582c5056200947878067016e02ec1d7803b065605ec02e403b8b1e010c2e08b2f01720762012c0090492000c00888b707c6012412c82c5004a02ec64640258012000c008824907f222dc12c82c50046018400984d30e86004400482490026000c01884e10aba104c0a18db70b82196c00fc1f10139004e00480030062092400888b700c20f8c02484e10aba004c1fc81a70076014404a8be9058a009409484151a0e0ea400f8d2b014e0a540d88143063e0c7414e409587c61a24095804b0bde103c771404b8aba196c17f828e804b00c412488b707c6)) (q (ReplayFast.packedGroup 6 0x2bc2019c03319be005201bc0150066026c6f88c8715b100ce54980151672000c67a8b3a8053090c01a86670b9a040c773402787b2012a00acb27002a2a4a00cc11f087e386c6d74015803200545998ccf162200a4019823d1bfe009a014cccf0321006600c8029006e005401f8019009a000c59c803b190e088c66b8b931cae083c5ab404d800a2eb475b8cd7177229b45c84019807e335c0028ae700322b62025c6650b9a012a01fc03f15823bdc588403f807e00545998ac1009a013c58c8ecf12c1013e01c800514da2ebc7318bc10116083c08c8adb16c501360148077043634440e48ca5049e0e0c6f2829b099a1742021ccd51cb2326a01fc01516663b6401f40419cc62cc201fcac10a4200a40ce870f00ed00ee26483831bc900de6df8b10806b343c71b86670669005600a8b26804b047401a802480370c042b181fb15b6085c1e6819f0036355201ac59f011d005e11d844d009e23e472a40159526005c01a8ddb0482043c00a8d8707923b3c10940359622005c64c80279abe2c02012c43b1e61007e2b18e48802f005c560401994da3adc57640179526005c01480190486007c2e5802719d200940e940278b96090c01483831dae3292012c0f90099007e0418f0d194a2d5c12780b280332ce46c18b18802f2b0400b8ef71525005e5608a93162200e4786808b1d5a2c02006ccd71675002e0bf8dbd00620c1400b82f71d1e3492000c001164d001e1ec84cd02260a341258af51486299a000c27915820004003800b010a025459d8255001a0f842b1896104661d7400980271a55003659a8961046636f43ae8d3b002634ac0718b008017001c01a8b38800f000c59c800700130884106400780162ce2000cb270002346c003800100060024018869512c236f40bf82331ca2004c6b281a9008e007c1898a3c80130254560400184f22c9c59c8007000213040048031001a07dc03c80111bd605a40b3822f00310036260869515da186c1178047121627dc52e8a7100c605b44f58273147500260038001013600240028ae703f22bc412a84850ae9002656c869515da037453280088003000404281f90069000611080070d2a002c000822f024e083402388c1001a27d4642816509920954021897c801b27dc25786a90d460b844f7818f13f100060058221166a34f40008c85049e095468e8a7b1b462d9a005c22101c1002630d806b182a29f2003c279000e002c0048acf000600341f081b9165e2f2c5fc8001177e049c7818b68801b00145da4009964e2b04003800b001a0024001802480130f842658008804b132c59d825517f23214000821b00ea03e43338387067200fc36e400d80f2002c0018005001a09545fc808f190a000403a8119043603e40c18adb007500360028bb280172c9c59c8b3d000e002c0128ae9000a2b9c1f0800d15e225ac6b5867308210096002800700162ccc5988025006b08840328b3a804b33bc05880bf1b061d7458c400d87ca1a043978565050e16da005cb39167a2b0400384cb044212e44fa822f012900261d883731bc21054207850d0a260dec03f8620800f001c68d8ac1164e001c0058003180e0024089800c801300245cc400d800a0f6426686651a723984012805e80172c9c0038003167601443b2800b00e9001e5938b39000e00dc0068041000e003408883db006e001401a8ab500a62ed201ac4cd0cd20e1c36d83db0496044411a80351a1e29aa029cc97017201f467a8bca801b2cd401b8053000e0154050806d04422304117800c80ab2b547238a8880a700dc0038b3500de2cf201bc053000e380459a8007006e0274036807b15aa3cec02a8af0806f014c59a8007006e12cc0448ad11a76093c12a8a7b15e10226110822f118227d4266815b026a2da201bc053000e111c01b8b3c80f734f40008d4b1621014e029802f1c06001a029c00708aa026c029809d118201b406f8447021a336463e83011bf2234405480a502720cec1af82f5194e32dc392865d0be21d6471a890c80db04cc02d88b280ab022463e4053800a0154029809100bf044c2668af50cd20e1c03686070db6343c199807b05c605cc1b1813b0d2618a4222824b07860dcc02f8ae680a7014c048cb99180e2bca02ac09b000a02640488113099a2bd4334838700da181c36d868300aa31a404f8ae703f218a204fc62903f2017e6038b8e80ab05d40b98c0f00aa2fa402f82668137087c1108ad88133014c048caf31de22e62029c1130cd20e1c029806c811325646fc407d87c6143c2b280a280a70acc04c4041813e045201bceb30495003663e800d017a37e2006c13915ee1954006401183ee28fa006c35f0081001e0038b38801700045fc4007966a001c006801116ee002c79d811d177a37cc047400b96ee2e4410f800b1c8e2aba005cb77172200145d68f3b1a962ef4005800103f22ee46288cbc802300441188dd7155e00e40158bf9177900ae01c808880232e4413c8aaf005600145d68cf50072075c5de808d19ce2ee2006c007166a00340028011162203940dd4011887612c4056856507c6050408e8b10801b004459a8007006e08c42588053001a1e0443a87f702da2104137808c80a705fc118843b07821554109824f011a00e4549403781221e040534011966a001c01b8053013610ec00880ac80a701f4258820300a6) (q (ReplayFast.packedGroup 5 0x440428ac10012158c1ee8e49000e079c6b54011800a00245cf8ae1173a03941ee801f16b5003e008801b005a003400380090ad6301c03a80fb001d004600680070022002400e8239001204f402e805b1ad62c9a00ecae11e762baa008c0110109006e0068007000a00245c78b891e76398c5c9400d808a001c58c802d1af22ccc0228b19005a001c00d8075002a00241228005027a003426a80091bee3152006c0410011001e588800d000d006e0138008800f0064003801d0012000c0028bbd17662e5c0168ef11e06086c00d8b66803b005400080970012000c5cb802d1de201d410d80f9070639a43378e5d005200d414682471795001e00c801d000e00540008097009a00cc2678039005a01dc03a821b01f2133c02680150002025c0028009000631641c1803502f2241c6088cbb00362ed201cc00900062e4c5908b990cea021c2cb890680673ba400a8001071a002404b800300ea03e401440078066001c0168077043601d407c80150002025c004800307060a3453c866f006a354c01e8b3c800f001c004403380120f6400a8001012e000c5c98b21096600cc5cc86750c36369c35586af16ae191c1b28447020e398423b83f31c8210dc48980c9030a05ba019c5cd0125007600c801d163200b40668074803b0064004801d1cc600540008097000a0ecc705802b91d62ebc30d8bb4803b13240048441002a000404b85cd071a1d5c7748b6d1aed00665888015001200041228ac08023398c004400d80120054732800080132ce4008804f00760024006401180760034027801500e609ac000809d010a019c2ea8060801b2c9c00a804f010a003401880111d9a07bc113802a801b0064006804e8033166400c813d002a013c0f78031010a089c6f1875d1936010c01c86130ace00cc00e80a5049e2cd4114808e8073089c00a81ef006200e4019c05100290066027800d0066005402781ef006200fc5bc8227008600642b38db315f900fe0278085002a012401f4033809e00cc006403f812e00fc6754033809e00540198599010a005402781ef0062086c01c8015009e01460f78031010a1d7402185ed0ace36cc055404f809e06bc01d404f8076088c58c404d897212cc5db403b807601145998ac11932005400082aa808b2b0401d8b33008a005404082aa808b070c00a403f83de0e0c744837517d100ee560813f002900e616082c3008a13e460581ac806f00540008097002a000426483831902044c068817502562fa40f48ec480671a146f1402b82fe326c05a8b4c802b2a4c0198037005600e400a8bf9167500de00a8df1163100ce01b8015006600e45fc808d18e6) (ReplayFast.packedGroup 4 0x16000409e803b00e602740028015166201240058001027a005400380310012000c4b0817f0382004c07b400b802a001c0048e51000e000400480450016003c679800c801f04f406d400d98da01d2005c001001a00145d78007001200544b0825f0eba093c0058e0916c500360008009000e2584127800d1cc6023c08e8b34801b0ecc00483d9047e00540f789611bc6012c12f825d1812008c144802080032c4400c800f08aa002400a8001012e001c11f81ef001a394402384b90036012467580c9167a2cdc30d8435010e242c20184cf02c205ac1f088ab05320ebc62c852f002d003e00480150002025c003823f03de00347288011001e2ee45df80470315003e59a80150002001c04b80090006394411f81ef001a011c1ec80cb0706044c3378035049e016401e808f1a762f5c08c8b69001e01c200dc005076600aa008c0371665003e17b8c20801b17346bb40078022003c003800d0012000c00a8bbd15e20394017846916cd0046008800d801e003404a8057001100460078009000600540848af0801f0044007800d000e006c0168c071af22e7a00dc011001e00340038b91171209540ca4011801e003400380110036007479d8068803b0044006801d000d006e5cf802517410046003800d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20522 : (runProg 6 (evenMask 217) (s20522,get4 s20522 0) p20522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h34 h36 h38 h44 h56 h71 h74 h85 h94 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6193 u10 10) u34 34) u74 74) u98 98)
  have u89 := (R (R (R (R Z6194 u10 10) u34 34) u74 74) u98 98)
  have u59 := (R (R (R (R Z6195 u10 10) u34 34) u74 74) u98 98)
  have u123 := (R (R (R (R Z6196 u10 10) u34 34) u74 74) u98 98)
  have u40 := (R (R (R (R (R Z7249 u10 10) u34 34) u74 74) u98 98) u104 104)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u39 := (R u40 (R u37 (R u7 Z1962 7) 37) 40)
  have u168 := (R (R u40 (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) 40) u56 56)
  have u194 := (R u168 Z3689 168)
  have u196 := (R u168 Z3690 168)
  have u198 := (R u168 Z3691 168)
  have u199 := (R u168 Z3692 168)
  have u201 := (R u168 Z3694 168)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u195 := (R u196 Z3868 196)
  have u192 := (R Z3890 u200 200)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3353 u197 197)
  have u134 := (R Z3373 u195 195)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3489 u195 195)
  have u152 := (R Z3550 u202 202)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u172 := (R Z3727 u197 197)
  have u174 := (R Z3743 u195 195)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s20522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4372,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1037,Z5525,Z1037,Z1037⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),(R u57 Z2956 57)⟩,⟨⟨(R Z294 u69 69),(R Z4680 u56 56),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1233,(R Z5870 u56 56),Z1233,Z1233⟩,Z2392,Z3245⟩,⟨⟨Z686,(R (R Z4885 u8 8) u56 56),Z686,Z686⟩,⟨(R u94 (R u85 Z1481 85) 94),(R (R (R (R Z7178 u10 10) u34 34) u74 74) u98 98),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,Z2594,Z3540⟩,⟨⟨(R u65 Z866 65),Z5107,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1645 94),Z7474,(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2791,(R (R Z4035 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4460,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,Z5680,Z1111,Z1111⟩,(R u44 Z2224 44),Z3096⟩,⟨⟨(R Z405 u104 104),(R Z4744 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1252,Z6774,Z1252,Z1252⟩,Z2428,Z3274⟩,⟨⟨Z747,Z4912,Z747,Z747⟩,⟨(R u94 Z1540 94),(R (R Z7211 u10 10) u74 74),(R u94 Z1540 94),(R u94 Z1540 94)⟩,Z2647,Z3593⟩,⟨⟨Z924,Z5173,Z924,Z924⟩,⟨(R (R (R Z1788 u36 36) u39 39) u163 163),(R (R Z7647 u34 34) u98 98),(R (R (R Z1788 u36 36) u39 39) u163 163),(R (R (R Z1788 u36 36) u39 39) u163 163)⟩,Z2824,Z4104⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4539 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u94 Z1135 94),(R Z5760 u36 36),(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u101 Z2304 101),(R u121 Z3144 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4809 u8 8) u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1388 91),(R (R (R (R Z6907 u10 10) u34 34) u74 74) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u44 (R u40 Z2452 40) 44),Z3299⟩,⟨⟨Z780,Z4977,Z780,Z780⟩,⟨(R u27 Z1559 27),(R (R Z7260 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2687,Z3792⟩,⟨⟨(R u91 Z971 91),Z5251,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),(R (R Z7759 u34 34) u98 98),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165)⟩,Z2889,(R Z4216 u36 36)⟩⟩,⟨⟨⟨Z185,Z4604,Z185,Z185⟩,⟨(R u85 Z1178 85),(R Z5787 u36 36),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R (R Z2353 u38 38) u174 174),Z3196⟩,⟨⟨Z621,(R Z4858 u8 8),Z621,Z621⟩,⟨(R u91 Z1423 91),(R (R Z6972 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2537,Z3339⟩,⟨⟨Z816,Z5026,Z816,Z816⟩,⟨(R u91 Z1597 91),(R (R Z7357 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2734 101),Z3883⟩,⟨⟨Z1015,(R Z5379 u36 36),Z1015,Z1015⟩,(R u101 Z1995 101),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4300 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4400,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1069 85),(R Z5550 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u44 Z2179 44),(R u121 Z2976 121)⟩,⟨⟨(R Z298 u69 69),(R Z4696 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1237,(R (R Z6721 u34 34) u98 98),Z1237,Z1237⟩,(R (R Z2403 u39 39) u175 175),Z3257⟩,⟨⟨(R u94 Z705 94),(R Z4891 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1528 94),(R (R Z7185 u10 10) u74 74),(R u94 Z1528 94),(R u94 Z1528 94)⟩,Z2613,Z3566⟩,⟨⟨Z894,Z5120,Z894,Z894⟩,⟨Z1649,(R (R Z7502 u34 34) u98 98),Z1649,Z1649⟩,Z2795,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4484,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 (R u85 Z1123 85) 94),Z5691,(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,(R u44 Z2230 44),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u65 Z450 65),(R (R Z4764 u8 8) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1329 u25 25) u30 30),(R (R Z6819 u34 34) u98 98),(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,Z2432,Z3283⟩,⟨⟨Z757,Z4918,Z757,Z757⟩,⟨(R u94 Z1544 94),(R (R Z7234 u10 10) u74 74),(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2662,Z3615⟩,⟨⟨Z930,Z5180,Z930,Z930⟩,⟨Z1813,Z7673,Z1813,Z1813⟩,Z2839,Z4132⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4552,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1139 94),(R (R Z5770 u36 36) u56 56),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u101 Z2313 101),Z3160⟩,⟨⟨Z565,(R (R Z4822 u8 8) u56 56),Z565,Z565⟩,⟨(R u27 Z1395 27),(R (R Z6913 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2465,Z3304⟩,⟨⟨Z790,Z4993,Z790,Z790⟩,⟨(R u27 Z1566 27),(R (R Z7281 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2691,Z3858⟩,⟨⟨Z989,Z5285,Z989,Z989⟩,⟨(R u101 Z1892 101),(R (R Z7766 u34 34) u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2896,(R Z4240 u56 56)⟩⟩,⟨⟨⟨Z189,Z4628,Z189,Z189⟩,⟨(R Z1199 u71 71),(R Z5798 u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2367,(R u94 Z3200 94)⟩,⟨⟨(R (R Z644 u5 5) u141 141),(R (R (R Z4864 u8 8) u36 36) u56 56),(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u91 Z1427 91),(R (R Z6995 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2563,Z3433⟩,⟨⟨Z821,(R Z5038 u56 56),Z821,Z821⟩,⟨(R Z1627 u30 30),(R (R Z7361 u34 34) u98 98),(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u101 (R u85 Z2746 85) 101),(R Z3984 u8 8)⟩,⟨⟨Z1021,(R Z5404 u56 56),Z1021,Z1021⟩,(R u121 Z2100 121),(R u121 Z2939 121),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4416,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5595,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2209,(R u121 Z2980 121)⟩,⟨⟨Z390,(R Z4712 u56 56),Z390,Z390⟩,⟨Z1242,(R (R Z6752 u10 10) u74 74),Z1242,Z1242⟩,Z2415,(R Z3262 u123 123)⟩,⟨⟨Z712,(R Z4901 u8 8),Z712,Z712⟩,⟨(R u94 Z1532 94),(R (R (R (R Z7192 u10 10) u34 34) u74 74) u98 98),(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2627,Z3572⟩,⟨⟨(R Z905 u146 146),Z5135,(R Z905 u146 146),(R Z905 u146 146)⟩,⟨Z1659,(R (R Z7525 u34 34) u98 98),Z1659,Z1659⟩,Z2802,Z4064⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4500 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1127 85),Z5732,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u44 Z2239 44),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z522 27),(R Z4777 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1351 94),(R (R Z6844 u34 34) u98 98),(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u40 Z2437 40),Z3291⟩,⟨⟨(R Z771 u71 71),Z4924,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u94 Z1548 94),(R (R (R (R Z7248 u10 10) u34 34) u74 74) u98 98),(R u94 Z1548 94),(R u94 Z1548 94)⟩,Z2675,Z3763⟩,⟨⟨Z934,(R Z5218 u56 56),Z934,Z934⟩,⟨Z1854,(R (R Z7738 u34 34) u98 98),Z1854,Z1854⟩,Z2853,Z4156⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u36 36) u132 132),(R Z4568 u36 36),(R (R (R Z163 u8 8) u36 36) u132 132),(R (R (R Z163 u8 8) u36 36) u132 132)⟩,⟨(R u7 Z1154 7),(R (R Z5775 u36 36) u56 56),(R u7 Z1154 7),(R u7 Z1154 7)⟩,(R u101 Z2322 101),(R Z3181 u30 30)⟩,⟨⟨Z596,(R (R Z4845 u8 8) u56 56),Z596,Z596⟩,⟨(R u27 Z1399 27),(R (R Z6922 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2483 u104 104) u108 108),Z3309⟩,⟨⟨Z807,Z4999,Z807,Z807⟩,⟨(R u91 Z1580 91),(R (R Z7289 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2697,Z3862⟩,⟨⟨Z1002,Z5328,Z1002,Z1002⟩,⟨(R u101 Z1898 101),Z7845,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2906 u104 104),Z4268⟩⟩,⟨⟨⟨Z193,Z4652,Z193,Z193⟩,⟨Z1206,(R Z5847 u56 56),Z1206,Z1206⟩,Z2377,Z3205⟩,⟨⟨(R Z666 u69 69),(R Z4868 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1446,(R (R Z6999 u34 34) u98 98),Z1446,Z1446⟩,Z2578,Z3463⟩,⟨⟨Z825,Z5060,Z825,Z825⟩,⟨Z1631,(R (R Z7401 u34 34) u98 98),Z1631,Z1631⟩,Z2771,(R Z4004 u8 8)⟩,⟨⟨Z1028,(R Z5472 u36 36),Z1028,Z1028⟩,Z2112,Z2946,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4444,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5650,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R (R Z2219 u108 108) u123 123),Z3052⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4728,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1248,(R (R Z6760 u10 10) u74 74),Z1248,Z1248⟩,Z2421,Z3267⟩,⟨⟨Z724,Z4905,Z724,Z724⟩,⟨(R u94 Z1536 94),(R (R (R (R Z7205 u10 10) u34 34) u74 74) u98 98),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R Z2641 u123 123),Z3578⟩,⟨⟨Z913,Z5165,Z913,Z913⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7530 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2806,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1131 85),Z5737,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2276,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z546 91),(R Z4792 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),Z6874,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u44 (R u40 Z2446 40) 44),Z3295⟩,⟨⟨(R Z775 u71 71),Z4934,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u94 Z1552 94),(R (R (R (R Z7254 u10 10) u34 34) u74 74) u98 98),(R u94 Z1552 94),(R u94 Z1552 94)⟩,Z2681,Z3784⟩,⟨⟨(R u27 Z945 27),Z5239,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z7755 u34 34) u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2857,Z4180⟩⟩,⟨⟨⟨Z180,(R Z4584 u36 36),Z180,Z180⟩,⟨(R u7 Z1168 7),(R Z5780 u36 36),(R u7 Z1168 7),(R u7 Z1168 7)⟩,Z2342,(R u94 Z3188 94)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4852 u8 8),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1403 27),(R (R Z6949 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u57 Z2490 57),Z3313⟩,⟨⟨Z811,(R Z5018 u36 36),Z811,Z811⟩,⟨(R u91 Z1590 91),Z7311,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 Z2706 37),Z3879⟩,⟨⟨Z1010,Z5358,Z1010,Z1010⟩,(R u101 Z1939 101),(R Z2910 u104 104),Z4288⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),Z4664,(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),Z5851,(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,Z2381,(R Z3234 u59 59)⟩,⟨⟨Z671,(R Z4873 u8 8),Z671,Z671⟩,⟨(R (R Z1470 u25 25) u30 30),Z7026,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,(R Z2590 u98 98),Z3512⟩,⟨⟨Z829,Z5075,Z829,Z829⟩,⟨Z1640,(R (R Z7448 u34 34) u98 98),Z1640,Z1640⟩,Z2781,(R Z4020 u8 8)⟩,⟨⟨Z1032,(R Z5504 u56 56),Z1032,Z1032⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),(R u57 Z2951 57),(R Z4356 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4380,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,Z5526,Z1038,Z1038⟩,Z2170,(R u121 Z2973 121)⟩,⟨⟨(R Z295 u69 69),Z4684,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1234,(R Z5871 u56 56),Z1234,Z1234⟩,Z2394,Z3246⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R Z4886 u8 8),(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R (R Z7179 u10 10) u74 74),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,Z2600,Z3542⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5108,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 Z1646 94),Z7475,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2792,(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4464,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z5684,Z1114,Z1114⟩,(R u44 Z2226 44),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R Z4757 u8 8),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1253,Z6777,Z1253,Z1253⟩,Z2429,Z3276⟩,⟨⟨Z751,Z4913,Z751,Z751⟩,⟨(R u94 Z1541 94),(R (R Z7212 u10 10) u74 74),(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2649,Z3595⟩,⟨⟨Z925,Z5175,Z925,Z925⟩,⟨Z1799,(R (R Z7648 u34 34) u98 98),Z1799,Z1799⟩,(R (R (R Z2830 u39 39) u56 56) u183 183),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4540 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 Z1136 94),(R Z5761 u36 36),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨⟨(R u91 Z557 91),(R Z4810 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),(R (R Z6908 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u44 (R u40 Z2453 40) 44),Z3300⟩,⟨⟨Z783,Z4979,Z783,Z783⟩,⟨(R u27 Z1560 27),(R (R Z7264 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2688,Z3830⟩,⟨⟨(R u91 Z977 91),Z5253,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1889 101),(R (R Z7760 u34 34) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2890,Z4220⟩⟩,⟨⟨⟨Z186,(R Z4608 u56 56),Z186,Z186⟩,⟨Z1181,(R Z5788 u36 36),Z1181,Z1181⟩,Z2361,(R u94 Z3197 94)⟩,⟨⟨Z631,(R (R Z4859 u8 8) u36 36),Z631,Z631⟩,⟨(R u91 Z1424 91),Z6976,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2541,Z3341⟩,⟨⟨Z817,Z5029,Z817,Z817⟩,⟨(R u91 Z1598 91),(R (R Z7358 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3886⟩,⟨⟨Z1016,(R Z5381 u36 36),Z1016,Z1016⟩,(R u101 Z1996 101),(R u121 Z2931 121),Z4304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4404,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1070 85),Z5589,(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2181,(R u121 Z2977 121)⟩,⟨⟨(R (R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39) u135 135),Z4700,(R (R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39) u135 135),(R (R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39) u135 135)⟩,⟨Z1239,Z6722,Z1239,Z1239⟩,(R (R Z2406 u39 39) u175 175),(R Z3258 u123 123)⟩,⟨⟨Z706,(R (R Z4898 u8 8) u56 56),Z706,Z706⟩,⟨(R u94 Z1529 94),(R (R Z7186 u10 10) u74 74),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R Z2616 u59 59),Z3568⟩,⟨⟨Z896,Z5121,Z896,Z896⟩,⟨Z1651,Z7506,Z1651,Z1651⟩,Z2796,Z4052⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4488,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1124 85),Z5699,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u44 Z2233 44),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z4765 u8 8),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R (R Z1330 u10 10) u25 25) u30 30),Z6820,(R (R (R Z1330 u10 10) u25 25) u30 30),(R (R (R Z1330 u10 10) u25 25) u30 30)⟩,Z2433,(R (R Z3285 u56 56) u192 192)⟩,⟨⟨Z760,Z4919,Z760,Z760⟩,⟨(R u94 Z1545 94),(R (R Z7235 u10 10) u74 74),(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R (R (R Z2670 u36 36) u56 56) u180 180),Z3616⟩,⟨⟨Z931,Z5184,Z931,Z931⟩,⟨Z1814,Z7675,Z1814,Z1814⟩,Z2840,Z4140⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4556 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R Z5771 u36 36),Z1140,Z1140⟩,(R u101 Z2316 101),Z3172⟩,⟨⟨(R u44 Z574 44),(R (R Z4828 u8 8) u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1396 27),(R (R Z6914 u10 10) u74 74),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2471,Z3305⟩,⟨⟨Z793,Z4994,Z793,Z793⟩,⟨(R u27 Z1570 27),(R (R Z7282 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2692,Z3859⟩,⟨⟨Z992,Z5290,Z992,Z992⟩,⟨(R u101 Z1894 101),(R (R Z7768 u34 34) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2898,Z4256⟩⟩,⟨⟨⟨Z190,Z4632,Z190,Z190⟩,⟨Z1201,Z5799,Z1201,Z1201⟩,Z2368,(R u94 Z3202 94)⟩,⟨⟨Z647,(R (R Z4865 u8 8) u36 36),Z647,Z647⟩,⟨(R u91 Z1428 91),(R (R Z6996 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2565 u34 34),Z3437⟩,⟨⟨Z822,Z5039,Z822,Z822⟩,⟨(R Z1628 u30 30),Z7384,(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2753,(R Z3988 u8 8)⟩,⟨⟨Z1025,(R Z5412 u56 56),Z1025,Z1025⟩,(R u121 Z2102 121),(R u121 Z2940 121),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5596,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2211,(R u121 Z2981 121)⟩,⟨⟨Z391,(R Z4716 u56 56),Z391,Z391⟩,⟨Z1243,(R (R (R (R Z6754 u10 10) u34 34) u74 74) u98 98),Z1243,Z1243⟩,Z2416,(R Z3263 u123 123)⟩,⟨⟨(R u94 Z713 94),(R Z4902 u8 8),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1533 94),(R (R Z7196 u10 10) u74 74),(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2630,Z3574⟩,⟨⟨(R Z906 u146 146),(R Z5156 u36 36),(R Z906 u146 146),(R Z906 u146 146)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7526 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2803,Z4068⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4504,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1128 85),(R Z5734 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u44 Z2242 44),(R u57 Z3118 57)⟩,⟨⟨(R u27 Z531 27),(R (R Z4780 u8 8) u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6846 u34 34) u98 98),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u44 (R u40 Z2440 40) 44),Z3292⟩,⟨⟨(R Z772 u71 71),Z4925,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u94 Z1549 94),(R (R (R (R Z7251 u10 10) u34 34) u74 74) u98 98),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2676,Z3775⟩,⟨⟨Z935,Z5227,Z935,Z935⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7739 u34 34) u98 98),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2854,Z4164⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u36 36) u132 132),(R Z4572 u36 36),(R (R (R Z164 u8 8) u36 36) u132 132),(R (R (R Z164 u8 8) u36 36) u132 132)⟩,⟨(R u7 Z1156 7),(R Z5776 u36 36),(R u7 Z1156 7),(R u7 Z1156 7)⟩,Z2325,(R Z3182 u30 30)⟩,⟨⟨Z608,(R Z4846 u8 8),Z608,Z608⟩,⟨(R u27 Z1400 27),Z6931,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2485 u104 104),Z3310⟩,⟨⟨Z808,Z5000,Z808,Z808⟩,⟨(R u91 Z1584 91),(R (R Z7290 u10 10) u74 74),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2699,Z3864⟩,⟨⟨Z1003,Z5340,Z1003,Z1003⟩,(R u101 Z1899 101),Z2907,Z4272⟩⟩,⟨⟨⟨Z247,Z4656,Z247,Z247⟩,⟨Z1212,(R Z5848 u56 56),Z1212,Z1212⟩,Z2378,Z3211⟩,⟨⟨(R Z668 u69 69),(R Z4869 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1447,(R (R Z7000 u34 34) u98 98),Z1447,Z1447⟩,Z2580,Z3465⟩,⟨⟨Z826,Z5065,Z826,Z826⟩,⟨(R Z1632 u30 30),(R (R Z7424 u34 34) u98 98),(R Z1632 u30 30),(R Z1632 u30 30)⟩,(R (R (R Z2776 u38 38) u56 56) u182 182),(R Z4008 u8 8)⟩,⟨⟨Z1029,Z5488,Z1029,Z1029⟩,Z2117,(R u57 Z2947 57),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4448,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5665 u36 36),Z1095,Z1095⟩,(R (R Z2220 u108 108) u123 123),(R u44 Z3069 44)⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4732,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1249,(R (R Z6761 u10 10) u74 74),Z1249,Z1249⟩,Z2424,Z3268⟩,⟨⟨(R u7 Z726 7),Z4907,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u94 Z1537 94),(R (R Z7206 u10 10) u74 74),(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R Z2642 u123 123),Z3579⟩,⟨⟨Z918,Z5167,Z918,Z918⟩,⟨Z1765,Z7554,Z1765,Z1765⟩,Z2817,Z4088⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4528,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1132 94),(R Z5747 u56 56),(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4795 u8 8) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),(R (R Z6901 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2448 44),Z3296⟩,⟨⟨(R Z776 u71 71),Z4935,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1553,(R (R (R (R Z7255 u10 10) u34 34) u74 74) u98 98),Z1553,Z1553⟩,Z2684,Z3786⟩,⟨⟨(R u27 Z954 27),Z5240,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7756 u34 34) u98 98),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2858,Z4184⟩⟩,⟨⟨⟨Z181,(R Z4588 u36 36),Z181,Z181⟩,⟨(R Z1170 u21 21),(R Z5782 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2345,(R u94 Z3193 94)⟩,⟨⟨(R Z616 u108 108),(R (R Z4855 u8 8) u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1404 27),Z6953,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u57 Z2499 57),Z3314⟩,⟨⟨Z812,(R Z5020 u36 36),Z812,Z812⟩,⟨(R u91 Z1591 91),(R (R Z7333 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2708 37),Z3880⟩,⟨⟨Z1011,(R Z5376 u36 36),Z1011,Z1011⟩,(R u101 Z1940 101),(R Z2911 u104 104),Z4292⟩⟩,⟨⟨⟨Z285,Z4668,Z285,Z285⟩,⟨Z1229,Z5852,Z1229,Z1229⟩,Z2382,(R Z3237 u59 59)⟩,⟨⟨Z673,(R Z4874 u8 8),Z673,Z673⟩,⟨(R u94 (R u85 Z1475 85) 94),Z7027,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,(R Z2591 u98 98),Z3515⟩,⟨⟨Z830,Z5081,Z830,Z830⟩,⟨Z1642,(R (R Z7449 u34 34) u98 98),Z1642,Z1642⟩,Z2783,(R Z4024 u8 8)⟩,⟨⟨Z1034,(R Z5505 u56 56),Z1034,Z1034⟩,(R (R Z2166 u74 74) u108 108),(R u57 Z2952 57),Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4384 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1040,Z5527,Z1040,Z1040⟩,(R u44 Z2172 44),(R u121 Z2974 121)⟩,⟨⟨(R Z296 u69 69),Z4688,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1235,(R (R Z6714 u10 10) u74 74),Z1235,Z1235⟩,Z2398,Z3247⟩,⟨⟨(R u94 Z700 94),(R Z4887 u8 8),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u85 Z1493 85),(R (R Z7182 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2604,Z3563⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5112,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1647 94),Z7478,(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2793,(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4468,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1117 u21 21) u30 30),Z5688,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,(R u44 Z2227 44),(R Z3100 u123 123)⟩,⟨⟨(R u65 Z443 65),(R Z4759 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,Z6778,Z1307,Z1307⟩,Z2430,Z3277⟩,⟨⟨Z753,Z4914,Z753,Z753⟩,⟨(R u94 Z1542 94),(R (R Z7213 u10 10) u74 74),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2651,Z3596⟩,⟨⟨Z927,Z5176,Z927,Z927⟩,⟨Z1811,(R (R Z7649 u34 34) u98 98),Z1811,Z1811⟩,Z2834,Z4112⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4544,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1137,(R Z5765 u36 36),Z1137,Z1137⟩,(R u101 Z2310 101),Z3155⟩,⟨⟨(R u91 Z558 91),(R (R Z4816 u8 8) u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6911 u10 10) u74 74),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u40 Z2455 40),Z3301⟩,⟨⟨Z787,Z4989,Z787,Z787⟩,⟨(R u27 Z1564 27),(R (R Z7278 u10 10) u74 74),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2689,Z3835⟩,⟨⟨(R u91 Z980 91),Z5255,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1890 101),(R (R Z7764 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2892,Z4228⟩⟩,⟨⟨⟨Z187,Z4616,Z187,Z187⟩,⟨Z1183,Z5789,Z1183,Z1183⟩,Z2362,Z3198⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R (R Z4861 u8 8) u36 36),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u91 Z1425 91),Z6978,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2554,Z3405⟩,⟨⟨Z818,Z5033,Z818,Z818⟩,⟨Z1606,(R (R Z7359 u34 34) u98 98),Z1606,Z1606⟩,(R u101 (R u85 Z2742 85) 101),(R Z3976 u8 8)⟩,⟨⟨Z1018,Z5397,Z1018,Z1018⟩,(R u101 Z1998 101),(R u121 Z2932 121),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4408 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1072 85),Z5591,(R u85 Z1072 85),(R u85 Z1072 85)⟩,Z2188,(R u121 Z2978 121)⟩,⟨⟨(R (R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39) u135 135),Z4704,(R (R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39) u135 135),(R (R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39) u135 135)⟩,⟨Z1240,(R (R Z6748 u10 10) u74 74),Z1240,Z1240⟩,Z2411,(R Z3259 u123 123)⟩,⟨⟨(R u94 Z707 94),(R (R Z4899 u8 8) u56 56),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1530 94),(R (R Z7187 u10 10) u74 74),(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2623,Z3569⟩,⟨⟨Z898,Z5122,Z898,Z898⟩,⟨Z1652,Z7507,Z1652,Z1652⟩,Z2800,Z4056⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4492,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1125 85),Z5705,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u44 Z2235 44),Z3105⟩,⟨⟨Z512,(R Z4766 u8 8),Z512,Z512⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z6839 u34 34) u98 98),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,Z2434,(R (R Z3288 u56 56) u192 192)⟩,⟨⟨Z763,Z4921,Z763,Z763⟩,⟨(R u94 Z1546 94),(R (R Z7236 u10 10) u74 74),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R (R (R Z2673 u36 36) u56 56) u180 180),Z3619⟩,⟨⟨Z932,Z5191,Z932,Z932⟩,⟨Z1815,(R (R Z7735 u34 34) u98 98),Z1815,Z1815⟩,Z2841,Z4144⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4560 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1141 94),(R Z5773 u36 36),(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u101 Z2317 101),Z3179⟩,⟨⟨(R u44 Z583 44),(R Z4840 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1397 27),(R (R Z6915 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2477,Z3307⟩,⟨⟨Z796,Z4995,Z796,Z796⟩,⟨(R u27 Z1571 27),(R (R Z7284 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2693,Z3860⟩,⟨⟨Z1000,Z5293,Z1000,Z1000⟩,⟨(R u101 Z1895 101),Z7793,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2900,Z4260⟩⟩,⟨⟨⟨Z191,(R Z4636 u56 56),Z191,Z191⟩,⟨Z1202,Z5820,Z1202,Z1202⟩,Z2374,(R u94 Z3203 94)⟩,⟨⟨Z650,(R (R Z4866 u8 8) u36 36),Z650,Z650⟩,⟨(R u91 Z1429 91),(R (R Z6997 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2568,Z3456⟩,⟨⟨Z823,Z5040,Z823,Z823⟩,⟨(R Z1629 u30 30),Z7387,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2758,(R Z3992 u8 8)⟩,⟨⟨Z1026,(R Z5413 u56 56),Z1026,Z1026⟩,(R u121 Z2106 121),(R u121 Z2942 121),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4432 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5616 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2214,(R u121 Z2982 121)⟩,⟨⟨Z393,(R Z4720 u56 56),Z393,Z393⟩,⟨Z1244,(R (R Z6755 u10 10) u74 74),Z1244,Z1244⟩,Z2418,Z3264⟩,⟨⟨(R u94 Z717 94),(R Z4903 u8 8),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1534 94),(R (R Z7198 u10 10) u74 74),(R u94 Z1534 94),(R u94 Z1534 94)⟩,Z2632,Z3575⟩,⟨⟨(R Z909 u146 146),Z5158,(R Z909 u146 146),(R Z909 u146 146)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7528 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2804,Z4076⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4512,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z5735,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,(R (R u44 (R Z2248 u36 36) 44) u172 172),(R u121 Z3132 121)⟩,⟨⟨(R u91 Z541 91),(R Z4781 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1363 27),(R (R Z6847 u34 34) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u40 Z2443 40),Z3293⟩,⟨⟨Z773,Z4930,Z773,Z773⟩,⟨(R u94 Z1550 94),(R (R (R (R Z7252 u10 10) u34 34) u74 74) u98 98),(R u94 Z1550 94),(R u94 Z1550 94)⟩,Z2679,Z3780⟩,⟨⟨Z936,Z5228,Z936,Z936⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z7740 u34 34) u98 98),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z2855,Z4172⟩⟩,⟨⟨⟨Z172,(R (R Z4576 u36 36) u56 56),Z172,Z172⟩,⟨(R u7 Z1158 7),(R Z5778 u36 36),(R u7 Z1158 7),(R u7 Z1158 7)⟩,Z2329,(R Z3184 u30 30)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4847 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1401 27),(R (R Z6936 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2486 u104 104) u108 108),Z3311⟩,⟨⟨Z809,(R Z5013 u36 36),Z809,Z809⟩,⟨(R u91 Z1585 91),Z7308,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2700,Z3874⟩,⟨⟨Z1005,Z5341,Z1005,Z1005⟩,(R u101 Z1901 101),(R Z2908 u104 104),(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134),(R Z4659 u56 56),(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),(R Z5849 u56 56),(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,Z2379,Z3219⟩,⟨⟨(R Z669 u69 69),(R Z4870 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R (R Z1468 u21 21) u25 25) u30 30),Z7005,(R (R (R Z1468 u21 21) u25 25) u30 30),(R (R (R Z1468 u21 21) u25 25) u30 30)⟩,Z2585,Z3508⟩,⟨⟨Z827,Z5066,Z827,Z827⟩,⟨(R u94 Z1634 94),(R (R Z7444 u34 34) u98 98),(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z1030,(R Z5490 u56 56),Z1030,Z1030⟩,(R u44 Z2129 44),(R u57 Z2948 57),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4452,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,(R Z5671 u36 36),Z1107,Z1107⟩,(R (R Z2221 u108 108) u123 123),(R Z3074 u59 59)⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4736 u8 8),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1250,(R (R Z6762 u10 10) u74 74),Z1250,Z1250⟩,Z2425,Z3270⟩,⟨⟨(R u7 Z733 7),Z4908,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u94 Z1538 94),(R (R Z7209 u10 10) u74 74),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R Z2644 u123 123),Z3589⟩,⟨⟨Z920,Z5169,Z920,Z920⟩,⟨(R (R (R Z1786 u36 36) u39 39) u163 163),(R (R Z7643 u34 34) u98 98),(R (R (R Z1786 u36 36) u39 39) u163 163),(R (R (R Z1786 u36 36) u39 39) u163 163)⟩,Z2819,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4532,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1133,(R Z5748 u56 56),Z1133,Z1133⟩,(R u37 Z2285 37),(R u121 Z3142 121)⟩,⟨⟨(R u91 Z550 91),(R Z4804 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),(R (R Z6902 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u40 Z2449 40),Z3297⟩,⟨⟨Z777,Z4940,Z777,Z777⟩,⟨(R u27 Z1554 27),(R (R (R (R Z7256 u10 10) u34 34) u74 74) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2685,Z3787⟩,⟨⟨(R u91 Z964 91),Z5244,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z7757 u34 34) u98 98),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,Z2886,Z4188⟩⟩,⟨⟨⟨Z182,Z4596,Z182,Z182⟩,⟨(R u85 Z1175 85),(R (R Z5783 u36 36) u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2348,(R u94 Z3194 94)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4856 u8 8),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1421 91),Z6954,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2516 121),Z3316⟩,⟨⟨Z813,Z5021,Z813,Z813⟩,⟨(R u91 Z1592 91),(R (R Z7353 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2729 101),Z3881⟩,⟨⟨Z1013,(R Z5377 u36 36),Z1013,Z1013⟩,(R u101 Z1941 101),(R u57 Z2915 57),Z4296⟩⟩,⟨⟨⟨Z287,Z4672,Z287,Z287⟩,⟨Z1231,(R Z5857 u56 56),Z1231,Z1231⟩,Z2388,Z3239⟩,⟨⟨Z675,(R Z4876 u8 8),Z675,Z675⟩,⟨(R u94 Z1476 94),(R (R Z7173 u10 10) u74 74),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R Z2592 u98 98),Z3531⟩,⟨⟨(R u65 Z859 65),(R Z5098 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1643 94),(R (R Z7450 u34 34) u98 98),(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2784,(R Z4028 u8 8)⟩,⟨⟨Z1035,Z5509,Z1035,Z1035⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),(R u57 Z2953 57),Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4396,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1041,Z5529,Z1041,Z1041⟩,(R u44 Z2175 44),(R u121 Z2975 121)⟩,⟨⟨(R Z297 u69 69),Z4692,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1236,Z6719,Z1236,Z1236⟩,Z2401,Z3251⟩,⟨⟨Z701,(R Z4888 u8 8),Z701,Z701⟩,⟨(R u94 Z1527 94),(R (R Z7184 u10 10) u74 74),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2606,Z3564⟩,⟨⟨Z883,Z5119,Z883,Z883⟩,⟨(R u94 Z1648 94),Z7482,(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2794,(R Z4044 u8 8)⟩⟩,⟨⟨⟨Z35,Z4472,Z35,Z35⟩,⟨(R u85 Z1122 85),Z5690,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u44 Z2229 44),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u65 Z447 65),(R Z4761 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R (R Z6796 u34 34) u98 98),Z1322,Z1322⟩,Z2431,Z3280⟩,⟨⟨Z754,Z4916,Z754,Z754⟩,⟨(R u94 Z1543 94),(R (R (R (R Z7228 u10 10) u34 34) u74 74) u98 98),(R u94 Z1543 94),(R u94 Z1543 94)⟩,Z2656,Z3614⟩,⟨⟨Z929,Z5177,Z929,Z929⟩,⟨Z1812,(R (R Z7650 u34 34) u98 98),Z1812,Z1812⟩,Z2837,Z4120⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4548,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1138 94),(R Z5767 u36 36),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u101 Z2311 101),Z3158⟩,⟨⟨Z560,(R Z4819 u8 8),Z560,Z560⟩,⟨Z1394,(R (R Z6912 u10 10) u74 74),Z1394,Z1394⟩,Z2464,Z3302⟩,⟨⟨Z789,(R Z4992 u36 36),Z789,Z789⟩,⟨(R u27 Z1565 27),(R (R Z7280 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2690,Z3837⟩,⟨⟨Z985,(R Z5276 u36 36),Z985,Z985⟩,⟨(R u101 Z1891 101),(R (R Z7765 u34 34) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2894,Z4236⟩⟩,⟨⟨⟨Z188,Z4624,Z188,Z188⟩,⟨(R u85 Z1187 85),Z5793,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2366,(R u94 Z3199 94)⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R (R Z4862 u8 8) u36 36),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u91 Z1426 91),(R (R Z6992 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2559,Z3432⟩,⟨⟨Z820,Z5034,Z820,Z820⟩,⟨Z1626,(R (R Z7360 u34 34) u98 98),Z1626,Z1626⟩,(R u101 (R u85 Z2745 85) 101),(R Z3980 u8 8)⟩,⟨⟨Z1019,(R Z5399 u56 56),Z1019,Z1019⟩,(R u121 Z2093 121),(R u121 Z2933 121),Z4312⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u129 129),Z4412,(R (R (R u1 Z18 1) u5 5) u129 129),(R (R (R u1 Z18 1) u5 5) u129 129)⟩,⟨(R u85 Z1073 85),Z5593,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2207,(R u121 Z2979 121)⟩,⟨⟨(R (R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39) u135 135),Z4708,(R (R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39) u135 135),(R (R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39) u135 135)⟩,⟨Z1241,(R (R Z6750 u10 10) u74 74),Z1241,Z1241⟩,Z2414,(R Z3260 u123 123)⟩,⟨⟨(R u94 Z711 94),(R (R Z4900 u8 8) u56 56),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1531 94),(R (R Z7188 u10 10) u74 74),(R u94 Z1531 94),(R u94 Z1531 94)⟩,Z2626,Z3570⟩,⟨⟨Z901,Z5124,Z901,Z901⟩,⟨Z1657,(R (R Z7522 u34 34) u98 98),Z1657,Z1657⟩,Z2801,Z4060⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4496,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z5716 u36 36),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,(R u44 Z2236 44),(R u57 Z3106 57)⟩,⟨⟨(R u27 Z518 27),(R Z4775 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1344 94),(R (R Z6842 u34 34) u98 98),(R u94 Z1344 94),(R u94 Z1344 94)⟩,Z2435,(R (R Z3289 u56 56) u192 192)⟩,⟨⟨Z766,Z4923,Z766,Z766⟩,⟨(R u94 Z1547 94),(R (R Z7237 u10 10) u74 74),(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2674,Z3620⟩,⟨⟨Z933,Z5196,Z933,Z933⟩,⟨Z1817,(R (R Z7737 u34 34) u98 98),Z1817,Z1817⟩,Z2850,Z4148⟩⟩,⟨⟨⟨Z141,(R Z4564 u36 36),Z141,Z141⟩,⟨Z1148,(R Z5774 u36 36),Z1148,Z1148⟩,(R u101 Z2320 101),(R Z3180 u30 30)⟩,⟨⟨(R Z586 u10 10),(R Z4842 u8 8),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1398 27),(R (R Z6916 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2482 u104 104) u108 108),Z3308⟩,⟨⟨Z804,Z4997,Z804,Z804⟩,⟨(R u27 Z1572 27),(R (R Z7287 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2695,Z3861⟩,⟨⟨Z1001,Z5296,Z1001,Z1001⟩,⟨(R u101 Z1896 101),Z7836,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2903,Z4264⟩⟩,⟨⟨⟨Z192,Z4640,Z192,Z192⟩,⟨Z1203,(R Z5839 u56 56),Z1203,Z1203⟩,Z2376,(R u94 Z3204 94)⟩,⟨⟨(R Z665 u69 69),(R (R Z4867 u8 8) u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1430 91),(R (R Z6998 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2574,Z3460⟩,⟨⟨Z824,Z5049,Z824,Z824⟩,⟨(R Z1630 u30 30),Z7399,(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2762,(R Z4000 u8 8)⟩,⟨⟨Z1027,(R Z5460 u56 56),Z1027,Z1027⟩,(R u121 Z2109 121),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4332 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4440,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5636,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R (R Z2217 u108 108) u123 123),Z2998⟩,⟨⟨Z396,Z4724,Z396,Z396⟩,⟨Z1247,(R (R Z6759 u10 10) u74 74),Z1247,Z1247⟩,Z2420,Z3265⟩,⟨⟨(R Z719 u74 74),Z4904,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u94 Z1535 94),(R (R Z7203 u10 10) u74 74),(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2639,Z3577⟩,⟨⟨Z911,Z5162,Z911,Z911⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7529 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2805,Z4080⟩⟩,⟨⟨⟨Z88,(R Z4516 u36 36),Z88,Z88⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5736,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,(R (R u44 (R Z2249 u36 36) 44) u172 172),(R u121 Z3136 121)⟩,⟨⟨(R u91 Z544 91),(R Z4782 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6852,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u40 Z2444 40),Z3294⟩,⟨⟨(R Z774 u71 71),Z4932,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u94 Z1551 94),(R (R (R (R Z7253 u10 10) u34 34) u74 74) u98 98),(R u94 Z1551 94),(R u94 Z1551 94)⟩,Z2680,Z3783⟩,⟨⟨(R u27 Z941 27),Z5235,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z7754 u34 34) u98 98),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z2856,(R Z4176 u56 56)⟩⟩,⟨⟨⟨Z176,(R Z4580 u36 36),Z176,Z176⟩,⟨(R u7 Z1167 7),(R (R Z5779 u36 36) u56 56),(R u7 Z1167 7),(R u7 Z1167 7)⟩,Z2341,Z3186⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4849 u8 8) u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1402 27),Z6947,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R Z2487 u104 104) u108 108),Z3312⟩,⟨⟨Z810,(R Z5014 u36 36),Z810,Z810⟩,⟨(R u91 Z1586 91),(R (R Z7310 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2703 37),Z3875⟩,⟨⟨Z1008,Z5356,Z1008,Z1008⟩,(R u101 (R Z1904 u69 69) 101),(R Z2909 u104 104),Z4284⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134),(R Z4660 u56 56),(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),Z5850,(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,Z2380,(R Z3233 u59 59)⟩,⟨⟨(R Z670 u69 69),(R (R Z4872 u8 8) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),Z7024,(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,(R Z2588 u98 98),Z3509⟩,⟨⟨Z828,Z5070,Z828,Z828⟩,⟨(R u94 Z1635 94),(R (R Z7447 u34 34) u98 98),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R (R (R Z2779 u38 38) u56 56) u182 182),(R Z4016 u8 8)⟩,⟨⟨Z1031,(R Z5503 u56 56),Z1031,Z1031⟩,(R (R Z2164 u98 98) u108 108),(R u57 Z2950 57),(R Z4355 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4456 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z5675,Z1108,Z1108⟩,(R Z2222 u123 123),Z3089⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R (R Z4741 u8 8) u36 36),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1251,(R (R Z6769 u34 34) u98 98),Z1251,Z1251⟩,Z2427,Z3271⟩,⟨⟨(R u7 Z739 7),Z4909,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u94 Z1539 94),(R (R Z7210 u10 10) u74 74),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R Z2646 u123 123),Z3591⟩,⟨⟨Z922,Z5172,Z922,Z922⟩,⟨(R (R (R Z1787 u36 36) u39 39) u163 163),(R (R Z7646 u34 34) u98 98),(R (R (R Z1787 u36 36) u39 39) u163 163),(R (R (R Z1787 u36 36) u39 39) u163 163)⟩,Z2821,Z4096⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4536,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1134,(R Z5749 u56 56),Z1134,Z1134⟩,(R u37 Z2291 37),(R u121 Z3143 121)⟩,⟨⟨(R u91 Z554 91),(R Z4806 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1387 91),(R (R Z6903 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u40 Z2450 40),Z3298⟩,⟨⟨Z778,Z4967,Z778,Z778⟩,⟨(R u27 Z1558 27),(R (R Z7259 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2686,Z3789⟩,⟨⟨(R u91 Z967 91),Z5249,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),(R (R Z7758 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2887,Z4212⟩⟩,⟨⟨⟨Z184,Z4600,Z184,Z184⟩,⟨(R u85 Z1176 85),(R (R Z5785 u36 36) u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R (R Z2350 u38 38) u174 174),Z3195⟩,⟨⟨Z618,(R Z4857 u8 8),Z618,Z618⟩,⟨(R u91 Z1422 91),Z6958,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2529 121),Z3337⟩,⟨⟨Z814,Z5022,Z814,Z814⟩,⟨(R u91 Z1596 91),(R (R Z7356 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2732 101),Z3882⟩,⟨⟨Z1014,(R (R Z5378 u36 36) u56 56),Z1014,Z1014⟩,(R (R Z1957 u98 98) u104 104),(R u57 Z2923 57),(R Z4299 u56 56)⟩⟩,⟨⟨⟨Z289,Z4676,Z289,Z289⟩,⟨Z1232,(R Z5869 u56 56),Z1232,Z1232⟩,Z2389,Z3240⟩,⟨⟨Z680,(R Z4880 u8 8),Z680,Z680⟩,⟨(R u94 Z1477 94),(R (R Z7174 u10 10) u74 74),(R u94 Z1477 94),(R u94 Z1477 94)⟩,(R Z2593 u98 98),Z3539⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5102,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u94 Z1644 94),(R (R Z7451 u34 34) u98 98),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2790,(R Z4032 u8 8)⟩,⟨⟨Z1036,Z5523,Z1036,Z1036⟩,(R (R Z2168 u74 74) u98 98),(R u57 Z2955 57),Z4368⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20522 ok20522)
