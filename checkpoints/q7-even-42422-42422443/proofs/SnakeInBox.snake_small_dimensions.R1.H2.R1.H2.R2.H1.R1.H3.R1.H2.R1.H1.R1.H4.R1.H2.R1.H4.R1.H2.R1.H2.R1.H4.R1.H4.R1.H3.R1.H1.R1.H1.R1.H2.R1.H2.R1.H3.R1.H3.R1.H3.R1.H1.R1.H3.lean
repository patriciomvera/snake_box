import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s23486 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 1135014320964337722) (lf 1138823) (lf 1138823)) (node (lf 16443220149) (lf 936852088599216188) (lf 16443220149) (lf 16443220149)) (node (lf 140202833862863) (lf 114361021497424) (lf 140202833862863) (lf 140202833862863)) (lf 3244303)) (node (node (lf 14228553884) (lf 1135030264486920288) (lf 14228553884) (lf 14228553884)) (node (lf 139101174472877) (lf 7231970428395444469768) (lf 139101174472877) (lf 139101174472877)) (lf 16712081637) (lf 3211615)) (node (node (lf 15033958556) (lf 109963645616186) (lf 15033958556) (lf 15033958556)) (node (lf 1646791) (lf 7674692288364302270476) (lf 1646791) (lf 1646791)) (lf 1974385) (lf 15436636262)) (node (node (lf 7315234829) (lf 1112466082901360648) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 7305757414586021543962) (lf 1744981) (lf 1744981)) (lf 16980599003) (lf 878297596391964716))) (node (node (node (lf 565285) (lf 1080971125838446656) (lf 565285) (lf 565285)) (node (lf 9076653869361316282518) (lf 5239505895649074839560) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101321425) (lf 8781587031169715273788) (lf 15101321425) (lf 15101321425)) (lf 3522857)) (node (node (lf 32437673631771) (lf 1117024658312331376) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575599) (lf 891787501600555016) (lf 12953575599) (lf 12953575599)) (lf 7449976939) (lf 3309933)) (node (node (lf 810742502202319010) (lf 138552693194836) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1679555) (lf 8191291194421656813580) (lf 1679555) (lf 1679555)) (lf 2023669) (lf 131950724382744)) (node (node (lf 1062952877965025444) (lf 806234502648332300) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14967038103) (lf 8707863086577828479002) (lf 14967038103) (lf 14967038103)) (lf 1139548161054703804) (lf 1116999921515298860))) (node (node (node (lf 13423149193) (lf 1117002671837872200) (lf 13423149193) (lf 13423149193)) (node (lf 4094124059) (lf 7231763262812585050120) (lf 4094124059) (lf 4094124059)) (node (lf 15369789637) (lf 936857582734803014) (lf 15369789637) (lf 15369789637)) (lf 3440955)) (node (node (lf 1286299) (lf 105563585773596) (lf 1286299) (lf 1286299)) (node (lf 12953526449) (lf 7674485122781442850828) (lf 12953526449) (lf 12953526449)) (lf 139104396091621) (lf 3416479)) (node (node (lf 1333096278779019300) (lf 139654889193596) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14027432077) (lf 7674584203072756809742) (lf 14027432077) (lf 14027432077)) (lf 8389566549) (lf 878296495940796446)) (node (node (lf 1071961176731410574) (lf 98415686975500) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 136353804878024) (lf 8191237164420267802660) (lf 136353804878024) (lf 136353804878024)) (lf 70927023841377) (lf 1116999921649516590))) (node (node (node (lf 927828394254614662) (lf 1026938375871692886) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33539064438813) (lf 6936714436824497684488) (lf 33539064438813) (lf 33539064438813)) (lf 13208400238163494748198) (lf 3178833)) (node (node (lf 14966579355) (lf 125355869110316) (lf 14966579355) (lf 14966579355)) (node (lf 179227241021511) (lf 7305649320498383061004) (lf 179227241021511) (lf 179227241021511)) (lf 61030076833839) (lf 13087703092)) (node (node (lf 11879653513) (lf 9297969755648862617644) (lf 11879653513) (lf 11879653513)) (node (lf 62128917192777) (lf 8191237152325639897102) (lf 62128917192777) (lf 62128917192777)) (lf 974951) (lf 864783496760524840)) (node (node (lf 1080969475564880040) (lf 891811143516471332) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8389304349) (lf 1062952877964492860) (lf 8389304349) (lf 8389304349)) (lf 70926620958785) (lf 1135014320561684532)))) (node (node (node (node (lf 1204363) (lf 900827140743299136) (lf 1204363) (lf 1204363)) (node (lf 1515699) (lf 1112497972765573188) (lf 1515699) (lf 1515699)) (node (lf 140202699579551) (lf 1071986465498316908) (lf 140202699579551) (lf 140202699579551)) (lf 3375385)) (node (node (lf 5838725143) (lf 1080989264223535204) (lf 5838725143) (lf 5838725143)) (node (lf 139100905971869) (lf 8707709954294892953608) (lf 139100905971869) (lf 139100905971869)) (lf 16711983273) (lf 3514795)) (node (node (lf 1351717) (lf 109964048269376) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 846753704350023692) (lf 14027399365) (lf 14027399365)) (lf 70926084186193) (lf 16644595832)) (node (node (lf 59927477723149) (lf 1112492471180820488) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416773) (lf 7305793443383040573466) (lf 16443416773) (lf 16443416773)) (lf 17114816699) (lf 878307491996762156))) (node (node (node (lf 13355786375) (lf 1135014321366990912) (lf 13355786375) (lf 13355786375)) (node (lf 4362543145) (lf 6936606350433440595976) (lf 4362543145) (lf 4362543145)) (node (lf 1859683) (lf 8707755023276515573828) (lf 1859683) (lf 1859683)) (lf 3309867)) (node (node (lf 1270064576834273307) (lf 1144046256076603504) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325087) (lf 936823497874341896) (lf 12819325087) (lf 12819325087)) (lf 15906726115) (lf 3309935)) (node (node (lf 1026919682631073957) (lf 125359358771296) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1695939) (lf 8707863078881247084556) (lf 1695939) (lf 1695939)) (lf 2056439) (lf 138547794247704)) (node (node (lf 1433647) (lf 846775145632071692) (lf 1433647) (lf 1433647)) (node (lf 15101255893) (lf 936845490522816548) (lf 15101255893) (lf 15101255893)) (lf 2089087) (lf 878300895061114926))) (node (node (node (lf 1155085) (lf 1144024269602144328) (lf 1155085) (lf 1155085)) (node (lf 138001528610971) (lf 8707502788712033533960) (lf 138001528610971) (lf 138001528610971)) (node (lf 16443613413) (lf 1062963869859545168) (lf 16443613413) (lf 16443613413)) (lf 3375425)) (node (node (lf 12684861595) (lf 126454307012636) (lf 12684861595) (lf 12684861595)) (node (lf 1728707) (lf 639588121490604044) (lf 1728707) (lf 1728707)) (lf 139104127393965) (lf 1138712)) (node (node (lf 11342766245) (lf 8265006121918684200988) (lf 11342766245) (lf 11342766245)) (node (lf 14027448519) (lf 891809492772634638) (lf 14027448519) (lf 14027448519)) (lf 16980582645) (lf 954870333990141982)) (node (node (lf 106114751783085) (lf 846775145766289422) (lf 106114751783085) (lf 106114751783085)) (node (lf 778331) (lf 7674737337554715590692) (lf 778331) (lf 778331)) (lf 70927023808577) (lf 1144021519413788718))) (node (node (node (lf 1237139) (lf 1117010368419266646) (lf 1237139) (lf 1237139)) (node (lf 35738221977629) (lf 8191093033839028895752) (lf 35738221977629) (lf 35738221977629)) (lf 16040911015) (lf 3293521)) (node (node (lf 14966579343) (lf 139649520484396) (lf 14966579343) (lf 14966579343)) (node (lf 8486430125394151096454) (lf 8781388846397831544844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13503584177088541573166) (lf 13087801408)) (node (node (lf 7181033517) (lf 9298023798844391161900) (lf 7181033517) (lf 7181033517)) (node (lf 184725470445649) (lf 891790800135438350) (lf 184725470445649) (lf 184725470445649)) (lf 2023655) (lf 963877533915988008)) (node (node (lf 1482931) (lf 107764153450564) (lf 1482931) (lf 1482931)) (node (lf 1567320846086340636) (lf 999906881227702340) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 3416479) (lf 900827140340645946)))) (node (node (node (node (lf 1597587) (lf 963877535526600768) (lf 1597587) (lf 1597587)) (node (lf 2023609) (lf 1062957276212330564) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161129118) (lf 7674728343549600366652) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490073)) (node (node (lf 14429708439) (lf 1135032463510175844) (lf 14429708439) (lf 14429708439)) (node (lf 1564735) (lf 7674728314962298044424) (lf 1564735) (lf 1564735)) (lf 16711753897) (lf 3359079)) (node (node (lf 55528894341157) (lf 138551351017536) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495625) (lf 8707745985290935238668) (lf 13490495625) (lf 13490495625)) (lf 16175194289) (lf 17047249022)) (node (node (lf 103915728511117) (lf 891811141637423112) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 8781532969282489057306) (lf 1761367) (lf 1761367)) (lf 2072701) (lf 963877534184423468))) (node (node (node (lf 13355901063) (lf 963880284506996808) (lf 13355901063) (lf 13355901063)) (node (lf 8120639529) (lf 8190984947447971807240) (lf 8120639529) (lf 8120639529)) (node (lf 8634112179769926238370) (lf 8707800059272789360708) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473717)) (node (node (lf 8043618172539944263818) (lf 1144050654123114616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 1062924287440945160) (lf 17114325151) (lf 17114325151)) (lf 1126030764565946594) (lf 3375481)) (node (node (lf 11745435815) (lf 126459138850916) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 1062926486464200716) (lf 1794243) (lf 1794243)) (lf 1859763) (lf 878296495806578716)) (node (node (lf 105015240155279) (lf 1112497969007476748) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711950551) (lf 96768030146596) (lf 16711950551) (lf 16711950551)) (lf 140204578824383) (lf 900827139535339566))) (node (node (node (lf 112161729912970) (lf 1080980468130512980) (lf 112161729912970) (lf 112161729912970)) (node (lf 1126003273486450842) (lf 6936669400828223897608) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16443547813) (lf 3162439)) (node (node (lf 12684861581) (lf 95668115193886) (lf 12684861581) (lf 12684861581)) (node (lf 8412670172896167502018) (lf 7305604284502109274124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9298240007368015970476) (lf 13087522846)) (node (node (lf 101716705222821) (lf 9150593952646429409308) (lf 101716705222821) (lf 101716705222821)) (node (lf 14966972615) (lf 1071953477867782158) (lf 14966972615) (lf 14966972615)) (lf 16980549861) (lf 1080950781316562974)) (node (node (lf 106114751766697) (lf 98418103107610) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967070931) (lf 8781587017975575740452) (lf 14967070931) (lf 14967070931)) (lf 70926889590897) (lf 963869285632622644))) (node (node (node (lf 14161207443) (lf 1026943869671735392) (lf 14161207443) (lf 14161207443)) (node (lf 106115557187765) (lf 846773496096194568) (lf 106115557187765) (lf 106115557187765)) (lf 16711999717) (lf 3359063)) (node (node (lf 12953313437) (lf 138550143057966) (lf 12953313437) (lf 12953313437)) (node (lf 44535120453701) (lf 891809492638416908) (lf 44535120453701) (lf 44535120453701)) (lf 140203907735727) (lf 14228676692)) (node (node (lf 163834346553388) (lf 9371954891426951331886) (lf 163834346553388) (lf 163834346553388)) (node (lf 1080978823360118984) (lf 7674584209669826576410) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2040053) (lf 1035935127954047016)) (node (node (lf 93091568025198314593337380) (lf 114361223217232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701855) (lf 936857585956028486) (lf 69825498701855) (lf 69825498701855)) (lf 3383707) (lf 1008913531397734458)))) (node (node (node (node (lf 303113) (lf 1026927930309902400) (lf 303113) (lf 303113)) (node (lf 1564839) (lf 107764153057348) (lf 1564839) (lf 1564839)) (node (lf 6510338129) (lf 882808889648119868) (lf 6510338129) (lf 6510338129)) (lf 3440927)) (node (node (lf 153935386189846) (lf 1117019164512288870) (lf 153935386189846) (lf 153935386189846)) (node (lf 4228341791) (lf 882780302345797640) (lf 4228341791) (lf 4228341791)) (lf 1117019166727536808) (lf 3539303)) (node (node (lf 99517413499043) (lf 136352864600136) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646729) (lf 8191246158425383026700) (lf 1646729) (lf 1646729)) (lf 1085498367919390896) (lf 109964249595928)) (node (node (lf 130304812884133) (lf 1071955126732570632) (lf 130304812884133) (lf 130304812884133)) (node (lf 14967038163) (lf 8191291202118238208026) (lf 14967038163) (lf 14967038163)) (lf 8389500989) (lf 1035935128222482476))) (node (node (node (lf 11275411590) (lf 1035937878545055816) (lf 11275411590) (lf 11275411590)) (node (lf 12953526441) (lf 5682236760618164142088) (lf 12953526441) (lf 12953526441)) (node (lf 13134604257418382426148) (lf 8781650085962545086532) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424567)) (node (node (lf 33537051025421) (lf 92369446043676) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575601) (lf 792711609138135052) (lf 12953575601) (lf 12953575601)) (lf 13429734148749317144620) (lf 3473785)) (node (node (lf 15503581351) (lf 138554572243056) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 7231817309306648477710) (lf 1925259) (lf 1925259)) (lf 8121131109) (lf 1116978478823964700)) (node (node (lf 131404458745999) (lf 1112511163147206668) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711950537) (lf 8191201135623248773156) (lf 16711950537) (lf 16711950537)) (lf 1148555360443547838) (lf 1026927929101942830))) (node (node (node (lf 18119770127) (lf 1135023667417153620) (lf 18119770127) (lf 18119770127)) (node (lf 35738222026797) (lf 8191047997842755108872) (lf 35738222026797) (lf 35738222026797)) (lf 134705543946405) (lf 3195211)) (node (node (lf 10551960982613777399830) (lf 98967589650476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276964839618) (lf 8781343810401557757964) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129856929895) (lf 13087637548)) (node (node (lf 12416524453) (lf 9371954888128416448552) (lf 12416524453) (lf 12416524453)) (node (lf 14966972559) (lf 7674692289463813898254) (lf 14966972559) (lf 14966972559)) (lf 16443547829) (lf 1144021518340046878)) (node (node (lf 864788446912544936) (lf 98418103189540) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846119067) (lf 8781713118765142343716) (lf 16846119067) (lf 16846119067)) (lf 70926889525313) (lf 1080971125033140276))) (node (node (node (lf 12080873618) (lf 1080987068958376032) (lf 12080873618) (lf 12080873618)) (node (lf 139100906021037) (lf 999895883427069960) (lf 139100906021037) (lf 139100906021037)) (lf 16175128745) (lf 3195229)) (node (node (lf 12886196380) (lf 123157382692916) (lf 12886196380) (lf 12886196380)) (node (lf 13490512069) (lf 1071953477733564428) (lf 13490512069) (lf 13490512069)) (lf 8855513644349823500462) (lf 15033983072)) (node (node (lf 3020201997) (lf 9298239987019668127816) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 999895884635029530) (lf 1728595) (lf 1728595)) (lf 8389615675) (lf 1134999474403246120)) (node (node (lf 12685090997) (lf 130853897633902) (lf 12685090997) (lf 12685090997)) (node (lf 12913288357932669026334) (lf 108863463358534) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3293453) (lf 1080971125435793466))))) (node (node (node (node (node (lf 1204359) (lf 1144016569262653498) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759972) (lf 1112503469786923068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862815) (lf 1062971569662165086) (lf 140202833862815) (lf 140202833862815)) (lf 3260687)) (node (node (lf 1237015) (lf 1144037459983581280) (lf 1237015) (lf 1237015)) (node (lf 139101174472861) (lf 7305757404690416893960) (lf 139101174472861) (lf 139101174472861)) (lf 16175112393) (lf 3277151)) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 8191201122429109239820) (lf 13490512009) (lf 13490512009)) (lf 70926084202605) (lf 16107266160)) (node (node (lf 33538124849165) (lf 806234502379896840) (lf 33538124849165) (lf 33538124849165)) (node (lf 1531287650685304900) (lf 7674692296060883664922) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16980598971) (lf 878300894926897196))) (node (node (node (lf 9597689991) (lf 1116998270033264704) (lf 9597689991) (lf 9597689991)) (node (lf 4362543157) (lf 5682227753418909384712) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 936852085176664124) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 50031738724379) (lf 1117024662070427760) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575583) (lf 8191291192222633558024) (lf 12953575583) (lf 12953575583)) (lf 893035) (lf 3211631)) (node (node (lf 1026915284316102818) (lf 123159664394326) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1794253) (lf 8707800028486463782924) (lf 1794253) (lf 1794253)) (lf 2056437) (lf 131954482479128)) (node (node (lf 1062946280693858444) (lf 1112479277309526028) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430036119) (lf 846773497975242788) (lf 14430036119) (lf 14430036119)) (lf 139105000128700) (lf 1135014320024813612))) (node (node (node (lf 1155211) (lf 1135017066589290568) (lf 1155211) (lf 1155211)) (node (lf 94905178124558541550665754) (lf 7305550239107557474312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15369789605) (lf 8781713137456840015942) (lf 15369789605) (lf 15369789605)) (lf 3506491)) (node (node (lf 10537361549) (lf 109961632350236) (lf 10537361549) (lf 10537361549)) (node (lf 869299194305118384) (lf 8190993956846249820172) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507057823917) (lf 3383707)) (node (node (lf 10920724715757726105608) (lf 1008908577555300376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15906480325) (lf 8191093037137563779086) (lf 15906480325) (lf 15906480325)) (lf 7852564565) (lf 810734803673841694)) (node (node (lf 8781505959783715618958) (lf 135799082319884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136354475983048) (lf 8707745998485074772004) (lf 136354475983048) (lf 136354475983048)) (lf 70927023841345) (lf 1135002772938129454))) (node (node (node (lf 927837190347636870) (lf 1080981567642140758) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 68723570860077) (lf 7231862342004387381256) (lf 68723570860077) (lf 68723570860077)) (lf 16040911075) (lf 3211601)) (node (node (lf 10671546511) (lf 131952938975276) (lf 10671546511) (lf 10671546511)) (node (lf 179227241136199) (lf 7674584201973245181964) (lf 179227241136199) (lf 179227241136199)) (lf 69826438291503) (lf 12483387450)) (node (node (lf 12416524425) (lf 7084387488397454164012) (lf 12416524425) (lf 12416524425)) (node (lf 1513271053890756680) (lf 8707745986390446866446) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 974935) (lf 878307491728326696)) (node (node (lf 1080969475564863656) (lf 1071955128611618852) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1567320846489043028) (lf 103365905219644) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70926084087873) (lf 1144013270727770164)))) (node (node (node (node (lf 1335435) (lf 954868683447631936) (lf 1335435) (lf 1335435)) (node (lf 1564857) (lf 936856486645727300) (lf 1564857) (lf 1564857)) (node (lf 9371954918371161194702) (lf 129754184286316) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3408153)) (node (node (lf 10671546515) (lf 1080989267981631588) (lf 10671546515) (lf 10671546515)) (node (lf 139100905906333) (lf 8781496930589865377800) (lf 139100905906333) (lf 139100905906333)) (lf 16712081609) (lf 3375461)) (node (node (lf 29140078370853) (lf 123158187999296) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455598217) (lf 7305793435686459179020) (lf 114912455598217) (lf 114912455598217)) (lf 16175194349) (lf 16912572540)) (node (node (lf 103915728511141) (lf 882803942382665736) (lf 103915728511141) (lf 103915728511141)) (node (lf 1745093) (lf 7674728324857902694426) (lf 1745093) (lf 1745093)) (lf 16846250171) (lf 900827139401121836))) (node (node (node (lf 10134610055) (lf 1144019867797536832) (lf 10134610055) (lf 10134610055)) (node (lf 4362543129) (lf 7231754255613330292744) (lf 4362543129) (lf 4362543129)) (node (lf 6913040483) (lf 8781541999571487998020) (lf 6913040483) (lf 6913040483)) (lf 3326251)) (node (node (lf 120407194837147) (lf 1144046259834699888) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 8707863076682223829000) (lf 17114325179) (lf 17114325179)) (lf 16846266603) (lf 3482023)) (node (node (lf 3154452519) (lf 131956428636256) (lf 3154452519) (lf 3154452519)) (node (lf 1794255) (lf 8781650055176219508748) (lf 1794255) (lf 1794255)) (lf 2056419) (lf 138551552344088)) (node (node (lf 7449468943) (lf 1112492471449255948) (lf 7449468943) (lf 7449468943)) (node (lf 14430150857) (lf 999895885306118180) (lf 14430150857) (lf 14430150857)) (lf 70927023726687) (lf 878304193596047406))) (node (node (node (lf 147337511141389) (lf 963886881576763476) (lf 147337511141389) (lf 147337511141389)) (node (lf 855787295844221082) (lf 8781289765007005958152) (lf 855787295844221082) (lf 855787295844221082)) (lf 15906676933) (lf 3408193)) (node (node (lf 103914386186381) (lf 131951865233436) (lf 103914386186381) (lf 103914386186381)) (node (lf 1859779) (lf 6051225687487578062860) (lf 1859779) (lf 1859779)) (lf 9298240007368016167116) (lf 1597464)) (node (node (lf 97318121824393) (lf 8855301932278463594524) (lf 97318121824393) (lf 97318121824393)) (node (lf 14966989007) (lf 936845489046421518) (lf 14966989007) (lf 14966989007)) (lf 16712114405) (lf 963857191004717086)) (node (node (lf 132503030849709) (lf 1112496869630050318) (lf 132503030849709) (lf 132503030849709)) (node (lf 745555) (lf 8707755005684329529380) (lf 745555) (lf 745555)) (lf 70927023743073) (lf 878304193998700596))) (node (node (node (lf 1269907) (lf 1135024766928781398) (lf 1269907) (lf 1269907)) (node (lf 68723839311925) (lf 8707601867903835865096) (lf 68723839311925) (lf 68723839311925)) (lf 131407143526599) (lf 3342673)) (node (node (lf 14966841503) (lf 109962840309806) (lf 14966841503) (lf 14966841503)) (node (lf 8486466154191170060422) (lf 738667313292935180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13503584177088541540398) (lf 13422911560)) (node (node (lf 7181131821) (lf 8265042159511796252716) (lf 7181131821) (lf 7181131821)) (node (lf 1513271053890756680) (lf 792723704705744922) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2023639) (lf 1008898684836642856)) (node (node (lf 1532083) (lf 135802840809540) (lf 1532083) (lf 1532083)) (node (lf 1826911) (lf 1062957276011003972) (lf 1826911) (lf 1826911)) (lf 3449251) (lf 954870335869190202)))) (node (node (node (node (lf 1597603) (lf 1008911878976176192) (lf 1597603) (lf 1597603)) (node (lf 1564851) (lf 1112518863486812228) (lf 1564851) (lf 1564851)) (node (lf 9371954918370892693662) (lf 8191237177614407335996) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162395)) (node (node (lf 14429642887) (lf 1144039659006836836) (lf 14429642887) (lf 14429642887)) (node (lf 4362592315) (lf 8191237149027105013768) (lf 4362592315) (lf 4362592315)) (lf 1117024664420122824) (lf 3408231)) (node (node (lf 95119098552483) (lf 139650862661696) (lf 95119098552483) (lf 95119098552483)) (node (lf 1712329) (lf 8781532961585907662860) (lf 1712329) (lf 1712329)) (lf 16175177937) (lf 107213926793240)) (node (node (lf 130304812916909) (lf 936847137911209992) (lf 130304812916909) (lf 130304812916909)) (node (lf 12618104422856248672278) (lf 882790197950447642) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658067565) (lf 1008900883859898412))) (node (node (node (lf 13356032135) (lf 1008916277022687304) (lf 13356032135) (lf 13356032135)) (node (lf 8120639513) (lf 8707493781512778776584) (lf 8120639513) (lf 8120639513)) (node (lf 1876069) (lf 8781587035567761784900) (lf 1876069) (lf 1876069)) (lf 3506485)) (node (node (lf 8043618171440365453450) (lf 1144050657881211000) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 1071931486695702536) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 3408249)) (node (node (lf 15503532199) (lf 138553766936676) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 1071933685718958092) (lf 1925315) (lf 1925315)) (lf 9224480056518695862450) (lf 878297595318222876)) (node (node (lf 131404458762415) (lf 936847138179645452) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101239497) (lf 7231970443788607258660) (lf 15101239497) (lf 15101239497)) (lf 140203773386943) (lf 954870335063883822))) (node (node (node (lf 918828892453707914) (lf 1080980471888609364) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1126004372998078618) (lf 7231817306008113594376) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15369543845) (lf 3211591)) (node (node (lf 12684861581) (lf 117658348077086) (lf 12684861581) (lf 12684861581)) (node (lf 954875284611965122) (lf 7674539165976971395084) (lf 954875284611965122) (lf 954875284611965122)) (lf 9298226494919463764140) (lf 11275427880)) (node (node (lf 97318121808009) (lf 9150666010240467468316) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714439) (lf 96766553751566) (lf 16040714439) (lf 16040714439)) (lf 16980549845) (lf 1080971123556745246)) (node (node (lf 132503030833321) (lf 846775146571595802) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846151899) (lf 936838891037130788) (lf 16846151899) (lf 16846151899)) (lf 70926889590881) (lf 1008905281906409524))) (node (node (node (lf 14161240211) (lf 1026943873429831776) (lf 14161240211) (lf 14161240211)) (node (lf 106115557187757) (lf 882802293115224072) (lf 106115557187757) (lf 106115557187757)) (lf 15504023721) (lf 3424599)) (node (node (lf 15100797085) (lf 102266661453876) (lf 15100797085) (lf 15100797085)) (node (lf 40136939708425) (lf 936845488912203788) (lf 40136939708425) (lf 40136939708425)) (lf 140203773452463) (lf 14362435670)) (node (node (lf 163834346553390) (lf 8265042170506912530496) (lf 163834346553390) (lf 163834346553390)) (node (lf 1080987069898670284) (lf 882802294323183642) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16712114361) (lf 1080956278874701864)) (node (node (lf 11363716799950966136882) (lf 122057804611678) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52232909938719) (lf 999907980739330118) (lf 52232909938719) (lf 52232909938719)) (lf 3178765) (lf 1026927929907249210)))) (node (node (node (node (lf 565257) (lf 1035933476740448320) (lf 565257) (lf 565257)) (node (lf 1564823) (lf 936857586157355078) (lf 1564823) (lf 1564823)) (node (lf 8657838175) (lf 7674737350748855124028) (lf 8657838175) (lf 8657838175)) (lf 3490079)) (node (node (lf 1261038683667218440) (lf 1135033563021803622) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8523341883) (lf 8191246156226359771144) (lf 8523341883) (lf 8523341883)) (lf 1117024664419893416) (lf 3178861)) (node (node (lf 99517413531813) (lf 138551887888456) (lf 99517413531813) (lf 99517413531813)) (node (lf 876635) (lf 8707754992490189996044) (lf 876635) (lf 876635)) (lf 958547) (lf 116561319460888)) (node (node (lf 130303739076749) (lf 1112519958971924488) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134471) (lf 8707800036183045177370) (lf 14430134471) (lf 14430134471)) (lf 139105067180221) (lf 1080958477897957420))) (node (node (node (lf 13422895238) (lf 1080973871060746312) (lf 13422895238) (lf 13422895238)) (node (lf 16711688377) (lf 6051171642093026263048) (lf 16711688377) (lf 16711688377)) (node (lf 13134604253569890156580) (lf 8781713136357328388164) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506487)) (node (node (lf 1946378253) (lf 94568469331996) (lf 1946378253) (lf 1946378253)) (node (lf 106115557171377) (lf 6936615359831718608908) (lf 106115557171377) (lf 106115557171377)) (lf 13429788193594314407980) (lf 3506553)) (node (node (lf 15503515783) (lf 139654083887216) (lf 15503515783) (lf 15503515783)) (node (lf 8634058124478226382986) (lf 7305604285601620901902) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8121131093) (lf 1135014318951071772)) (node (node (lf 855780697969049742) (lf 1112518859728715788) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1117015867253227720) (lf 8707709969688055742500) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 1148553160883421374) (lf 1080959577409585198))) (node (node (node (lf 148437157003279) (lf 1144030862913814612) (lf 148437157003279) (lf 148437157003279)) (node (lf 68723839311931) (lf 8707556831907562078216) (lf 68723839311931) (lf 68723839311931)) (lf 9003074083391570215076) (lf 3260747)) (node (node (lf 10671579287) (lf 102266124582956) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 693631317019148300) (lf 1630279) (lf 1630279)) (lf 69826572574823) (lf 11678081070)) (node (node (lf 11342749833) (lf 7379481350381815316524) (lf 11342749833) (lf 11342749833)) (node (lf 16040714383) (lf 8707709957593427836942) (lf 16040714383) (lf 16040714383)) (lf 16443416757) (lf 878296496611885096)) (node (node (lf 8855301943827497320616) (lf 846775147242684452) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510305309) (lf 882808892869345340) (lf 6510305309) (lf 6510305309)) (lf 70926889394241) (lf 1116991672963498036))) (node (node (node (lf 14228357266) (lf 1117015862219309152) (lf 14228357266) (lf 14228357266)) (node (lf 106115557138605) (lf 1062946278210371592) (lf 106115557138605) (lf 106115557138605)) (lf 16711999689) (lf 3277149)) (node (node (lf 15033680028) (lf 131953475846196) (lf 15033680028) (lf 15033680028)) (node (lf 13490512069) (lf 96766419533836) (lf 13490512069) (lf 13490512069)) (lf 9372026984762365821102) (lf 15301959780)) (node (node (lf 7315234853) (lf 9150621006130030886998) (lf 7315234853) (lf 7315234853)) (node (lf 5839167571) (lf 1071953478673088538) (lf 5839167571) (lf 5839167571)) (lf 8523833403) (lf 1135014319756378152)) (node (node (lf 12416622757) (lf 12013928576) (lf 12416622757) (lf 12416622757)) (node (lf 12913288357932668993566) (lf 999913478297469008) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3326221) (lf 1116994971498381370))))) (node (node (node (node (node (lf 1335431) (lf 1144021520219095098) (lf 1335431) (lf 1335431)) (node (lf 466967) (lf 1071960077420576828) (lf 466967) (lf 466967)) (node (lf 140202699612375) (lf 1071978768916922462) (lf 140202699612375) (lf 140202699612375)) (lf 3293455)) (node (node (lf 2080579607) (lf 1144037463741677664) (lf 2080579607) (lf 2080579607)) (node (lf 103915996946589) (lf 7674692286165279014920) (lf 103915996946589) (lf 103915996946589)) (lf 16175112361) (lf 3318163)) (node (node (lf 15235063971) (lf 131953878499386) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 8707709956493916209164) (lf 13490512009) (lf 13490512009)) (lf 62129856946257) (lf 16107724912)) (node (node (lf 59927477723173) (lf 98418102960136) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916741) (lf 8191201130125690634266) (lf 14295916741) (lf 14295916741)) (lf 17114816747) (lf 878304193461829676))) (node (node (node (lf 10134560903) (lf 1116999922857476160) (lf 10134560903) (lf 10134560903)) (node (lf 3825639449) (lf 6051162634893771505672) (lf 3825639449) (lf 3825639449)) (node (lf 15101321425) (lf 7674737355146901635140) (lf 15101321425) (lf 15101321425)) (lf 3195179)) (node (node (lf 1270064574955225115) (lf 1135039056821846128) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 17114341567) (lf 8707800026287440527368) (lf 17114341567) (lf 17114341567)) (lf 909419) (lf 3260783)) (node (node (lf 1026919682362613922) (lf 138552827412566) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1925325) (lf 8781587004781436207116) (lf 1925325) (lf 1925325)) (lf 2007251) (lf 136348770959384)) (node (node (lf 1062952877965025420) (lf 98418102992908) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122609976533143) (lf 882802294994272292) (lf 122609976533143) (lf 122609976533143)) (lf 139105000063164) (lf 1144008872681259052))) (node (node (node (lf 1171595) (lf 1135017070347386952) (lf 1171595) (lf 1171595)) (node (lf 105016045559963) (lf 7674485120582419595272) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307497681061) (lf 8707863116264642429008) (lf 130307497681061) (lf 130307497681061)) (lf 3178813)) (node (node (lf 12684861595) (lf 123155772080156) (lf 12684861595) (lf 12684861595)) (node (lf 1614019) (lf 8707502790911056789516) (lf 1614019) (lf 1614019)) (lf 139104396091565) (lf 3211649)) (node (node (lf 1333096278779019272) (lf 9297870667660967264284) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 13758931085) (lf 8707601871202370748430) (lf 13758931085) (lf 13758931085)) (lf 7852564533) (lf 864777999202385950)) (node (node (lf 1071961176664227982) (lf 806229005224329230) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136354475966664) (lf 8781532974780047196196) (lf 136354475966664) (lf 136354475966664)) (lf 70927023808625) (lf 1135014320159031342))) (node (node (node (lf 927837191354310794) (lf 1080981571400237142) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 68723570860061) (lf 7305649318299359805448) (lf 68723570860061) (lf 68723570860061)) (lf 15504007367) (lf 3244369)) (node (node (lf 14966579351) (lf 136350985551916) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489772093634) (lf 8191093036038052151308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13503584177088541573222) (lf 13087752250)) (node (node (lf 6789194545579406164104) (lf 9297996777246626889772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 184724396580936) (lf 8781532962685419290638) (lf 184724396580936) (lf 184724396580936)) (lf 2040055) (lf 900827139132686376)) (node (node (lf 434227) (lf 98417297588260) (lf 434227) (lf 434227)) (node (lf 1567305452923551772) (lf 891820490170613828) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 116061638510497148659695712) (lf 1144021519816441908)))) (node (node (node (node (lf 1597579) (lf 954870336271843392) (lf 1597579) (lf 1597579)) (node (lf 1515687) (lf 1112503470323793988) (lf 1515687) (lf 1515687)) (node (lf 8265145767599913156766) (lf 130853695914094) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3424537)) (node (node (lf 14429642899) (lf 1117018061242564708) (lf 14429642899) (lf 14429642899)) (node (lf 7084401006900703232156) (lf 846751505326768136) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16712081577) (lf 3391845)) (node (node (lf 55528357437477) (lf 131954281152576) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646789) (lf 7674728317161321299980) (lf 1646789) (lf 1646789)) (lf 132507192107185) (lf 16913031292)) (node (node (lf 97318390243469) (lf 1112496869227397128) (lf 97318390243469) (lf 97318390243469)) (node (lf 2007253) (lf 8191237158922709663770) (lf 2007253) (lf 2007253)) (lf 16846119099) (lf 954857688331354156))) (node (node (node (lf 11208351879) (lf 1144021520621748288) (lf 11208351879) (lf 11208351879)) (node (lf 8120705081) (lf 7305541231908302716936) (lf 8120705081) (lf 8120705081)) (node (lf 15504023779) (lf 891820486949388356) (lf 15504023779) (lf 15504023779)) (lf 3375413)) (node (node (lf 6862900449933387776138) (lf 1135043454868357240) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819226783) (lf 8781650052977196253192) (lf 12819226783) (lf 12819226783)) (lf 16040943843) (lf 3391859)) (node (node (lf 6912548903) (lf 136354475212896) (lf 6912548903) (lf 6912548903)) (node (lf 1925327) (lf 999876091680899084) (lf 1925327) (lf 1925327)) (lf 2056403) (lf 139647305891864)) (node (node (lf 97318524477583) (lf 882803942651101196) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711868629) (lf 1062946280089419812) (lf 16711868629) (lf 16711868629)) (lf 70927023595583) (lf 864786795295408174))) (node (node (node (lf 94568470126730) (lf 1008922877850550356) (lf 94568470126730) (lf 94568470126730)) (node (lf 1126004373065261234) (lf 6051225685288554807304) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15906676901) (lf 3440961)) (node (node (lf 1286285) (lf 136349911810076) (lf 1286285) (lf 1286285)) (node (lf 1613893) (lf 792718206208000012) (lf 1613893) (lf 1613893)) (lf 9298240007368016167084) (lf 13087506460)) (node (node (lf 11879653543) (lf 9150449837458353291292) (lf 11879653543) (lf 11879653543)) (node (lf 16040730831) (lf 999895883829723150) (lf 16040730831) (lf 16040730831)) (lf 16712114389) (lf 1008913529518686238)) (node (node (lf 106114751783081) (lf 936847138313863182) (lf 106114751783081) (lf 106114751783081)) (node (lf 745499) (lf 8191291207615796346916) (lf 745499) (lf 745499)) (lf 70927023743041) (lf 864790093830291508))) (node (node (node (lf 1728659) (lf 1144031962425442390) (lf 1728659) (lf 1728659)) (node (lf 68723839311901) (lf 8781388844198808289288) (lf 68723839311901) (lf 68723839311901)) (lf 9076870067985174806694) (lf 3391829)) (node (node (lf 122606218076303) (lf 123156980039726) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466157489704943750) (lf 846773496364630028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203907735783) (lf 13423370312)) (node (node (lf 7181131823) (lf 8855337969871575646252) (lf 7181131823) (lf 7181131823)) (node (lf 8855446076609906966728) (lf 7231862351899992031258) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2039929) (lf 1008913530189774888)) (node (node (lf 1466531) (lf 108863665078342) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 1071964475265761348) (lf 69825498701911) (lf 69825498701911)) (lf 3482023) (lf 963877535123947578)))) (node (node (node (node (lf 873787397950750854) (lf 1008913531800387648) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1466535) (lf 1071964475467087940) (lf 1466535) (lf 1466535)) (node (lf 9371950412022486253726) (lf 8707746011679214305340) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195163)) (node (node (lf 963857191810515078) (lf 1144039662764933220) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592303) (lf 8707745983091911983112) (lf 4362592303) (lf 4362592303)) (lf 1117024664420122792) (lf 3424615)) (node (node (lf 99517145063587) (lf 123158724870216) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399305) (lf 882782501369053196) (lf 14027399305) (lf 14027399305)) (lf 16175177905) (lf 105562444922904)) (node (node (lf 130304007577741) (lf 1112503466297262088) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104419007622332438) (lf 8191246166121964421146) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70926889492541) (lf 1008913530458210348))) (node (node (node (lf 7305658333200028598407) (lf 1008916280780783688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953526453) (lf 8781280757807751200776) (lf 12953526453) (lf 12953526453)) (node (lf 59930162274341) (lf 936856483223175236) (lf 59930162274341) (lf 59930162274341)) (lf 3359031)) (node (node (lf 8043618172539877081226) (lf 1144052853146370172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441187619047702584) (lf 5682236762817187397644) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 62129722662957) (lf 3424633)) (node (node (lf 11745419427) (lf 139653278580836) (lf 11745419427) (lf 11745419427)) (node (lf 1925339) (lf 6051225688587089690638) (lf 1925339) (lf 1925339)) (lf 2007157) (lf 963877533110681628)) (node (node (lf 131403519221903) (lf 1112503466565697548) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711950549) (lf 7305757420083579682852) (lf 16711950549) (lf 16711950549)) (lf 1148555360443678942) (lf 1008901983371526190))) (node (node (node (lf 1171471) (lf 1117009265149542484) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 7305604282303086018568) (lf 1548349) (lf 1548349)) (lf 134706081079461) (lf 3227975)) (node (node (lf 1302559) (lf 123155906297886) (lf 1302559) (lf 1302559)) (node (lf 1026932878649893058) (lf 8191048000041778364428) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9298240007367613317292) (lf 13087604776)) (node (node (lf 11879653541) (lf 8265006128515753967656) (lf 11879653541) (lf 11879653541)) (node (lf 13893165199) (lf 7231970431693979353102) (lf 13893165199) (lf 13893165199)) (lf 16980549813) (lf 1116979578335592478)) (node (node (lf 132504104607917) (lf 882803943590625306) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070875) (lf 8707863092075386617892) (lf 14967070875) (lf 14967070875)) (lf 70926889590849) (lf 1008913530995081268))) (node (node (node (lf 12147990675) (lf 1035951072684589152) (lf 12147990675) (lf 12147990675)) (node (lf 139101174472891) (lf 891809492369981448) (lf 139101174472891) (lf 139101174472891)) (lf 16712081639) (lf 3490135)) (node (node (lf 15101075615) (lf 105565196386356) (lf 15101075615) (lf 15101075615)) (node (lf 44535120453641) (lf 999895883695505420) (lf 44535120453641) (lf 44535120453641)) (lf 9372026984762366017742) (lf 14362894422)) (node (node (lf 1417261) (lf 8855446071655795523656) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670280) (lf 891809493577941018) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2039993) (lf 1080971124227833896)) (node (node (lf 11363716797751741530148) (lf 129754386006124) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 69825364418591) (lf 1062958375522631750) (lf 69825364418591) (lf 69825364418591)) (lf 3195149) (lf 1035935129162006586)))) (node (node (node (node (lf 303117) (lf 1035935129564659776) (lf 303117) (lf 303117)) (node (lf 2023615) (lf 1071971072536854608) (lf 2023615) (lf 2023615)) (node (lf 70925010329681) (lf 8191291220809935880252) (lf 70925010329681) (lf 70925010329681)) (lf 3375401)) (node (node (lf 1261038683667218440) (lf 1144040758518464614) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4228243487) (lf 8707754990291166740488) (lf 4228243487) (lf 4228243487)) (lf 1117024664285675688) (lf 3195245)) (node (node (lf 125906229469349) (lf 139651399532616) (lf 125906229469349) (lf 125906229469349)) (node (lf 22146793562) (lf 8781541968785162420236) (lf 22146793562) (lf 22146793562)) (lf 811091) (lf 123158389325848)) (node (node (lf 130304812884109) (lf 806222408020246540) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134423) (lf 8781587012478017601562) (lf 14430134423) (lf 14430134423)) (lf 139104664527037) (lf 1080971124496269356))) (node (node (node (lf 109962438189190) (lf 1080973874818842696) (lf 109962438189190) (lf 109962438189190)) (node (lf 1116998273120764072) (lf 792711608869699592) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 13134604257418382180388) (lf 1062957272789778500) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3522871)) (node (node (lf 4093878299) (lf 95667980976156) (lf 4093878299) (lf 4093878299)) (node (lf 12953559225) (lf 7231763265011608305676) (lf 12953559225) (lf 12953559225)) (lf 13429788191944845590572) (lf 3187075)) (node (node (lf 8486285992611741450374) (lf 138555109113976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027432133) (lf 792723703900438542) (lf 14027432133) (lf 14027432133)) (lf 8121131061) (lf 1144000076588236828)) (node (node (lf 1071961176731410598) (lf 1071955127001006092) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 123159665344712) (lf 7305793448880598712356) (lf 123159665344712) (lf 123159665344712)) (lf 70927023841401) (lf 1080971124630487086))) (node (node (node (lf 148437157003279) (lf 1144030866671910996) (lf 148437157003279) (lf 148437157003279)) (node (lf 33539064504365) (lf 8781343808202534502408) (lf 33539064504365) (lf 33539064504365)) (lf 1892455) (lf 3293515)) (node (node (lf 10671579279) (lf 105564659515436) (lf 10671579279) (lf 10671579279)) (node (lf 56630687899719) (lf 792723703766220812) (lf 56630687899719) (lf 56630687899719)) (lf 62129856897071) (lf 13087653934)) (node (node (lf 101716705222793) (lf 6862999537914772619308) (lf 101716705222793) (lf 101716705222793)) (node (lf 8781650092566125265038) (lf 7305793436785970806798) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 991351) (lf 878297596123529256)) (node (node (lf 1080961229026328744) (lf 882803944261713956) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510256157) (lf 936852088397889596) (lf 6510256157) (lf 6510256157)) (lf 70926621089889) (lf 1116999922052169780))) (node (node (node (lf 14228553874) (lf 1117015865977405536) (lf 14228553874) (lf 14228553874)) (node (lf 139101174472885) (lf 1071953477465128968) (lf 139101174472885) (lf 139101174472885)) (lf 16711999657) (lf 3293533)) (node (node (lf 123158188507292) (lf 138550545711156) (lf 123158188507292) (lf 123158188507292)) (node (lf 110514274869385) (lf 7231970430594467725324) (lf 110514274869385) (lf 110514274869385)) (lf 9372026984762097385646) (lf 15302418532)) (node (node (lf 4094009357) (lf 9298240000213807661152) (lf 4094009357) (lf 4094009357)) (node (lf 14430150867) (lf 96767359057946) (lf 14430150867) (lf 14430150867)) (lf 17114833147) (lf 1144006673658003496)) (node (node (lf 134702591025317) (lf 16577331328) (lf 134702591025317) (lf 134702591025317)) (node (lf 140202833862875) (lf 1062963873080770640) (lf 140202833862875) (lf 140202833862875)) (lf 3162383) (lf 1116999922454822970))))) (node (node (node (node (node (lf 1597575) (lf 900825487919087680) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123072213014) (lf 891820490371940420) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612319) (lf 122057602891870) (lf 140202699612319) (lf 140202699612319)) (lf 3326223)) (node (node (lf 5838675991) (lf 1035953271707844708) (lf 5838675991) (lf 5838675991)) (node (lf 139100905971885) (lf 8191201120230085984264) (lf 139100905971885) (lf 139100905971885)) (lf 16711983305) (lf 3342687)) (node (node (lf 1017911383462019235) (lf 138550948364346) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14027399365) (lf 8781496932788888633356) (lf 14027399365) (lf 14027399365)) (lf 70926084202577) (lf 16644137080)) (node (node (lf 59926403915789) (lf 846775145363636232) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 8707709964190497603610) (lf 1745107) (lf 1745107)) (lf 17114816731) (lf 864785695783780396))) (node (node (node (lf 11208302727) (lf 1135012668542779456) (lf 11208302727) (lf 11208302727)) (node (lf 8120639541) (lf 792710509358055432) (lf 8120639541) (lf 8120639541)) (node (lf 1843409) (lf 8191246189211708604484) (lf 1843409) (lf 1843409)) (lf 3260715)) (node (node (lf 10404369013426501156891) (lf 1135039060579942512) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819325103) (lf 8781587002582412951560) (lf 12819325103) (lf 12819325103)) (lf 16040960235) (lf 3285391)) (node (node (lf 1026919682631049378) (lf 139652339056726) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1679499) (lf 936825696897597452) (lf 1679499) (lf 1679499)) (lf 2007219) (lf 136352529055768)) (node (node (lf 1062952877763625100) (lf 135801498337292) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798001593970114710) (lf 891809494249029668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104597409980) (lf 1144021519279570988))) (node (node (node (lf 1269899) (lf 1144024265844047944) (lf 1269899) (lf 1269899)) (node (lf 138001394393243) (lf 8190993954647226564616) (lf 138001394393243) (lf 138001394393243)) (node (lf 125909316706469) (lf 8781713142954398154832) (lf 125909316706469) (lf 125909316706469)) (lf 3350935)) (node (node (lf 10537361549) (lf 125354795368476) (lf 10537361549) (lf 10537361549)) (node (lf 1630403) (lf 8781289767206029213708) (lf 1630403) (lf 1630403)) (lf 139104127590573) (lf 3309953)) (node (node (lf 97318121824421) (lf 9297996768450533867548) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480269) (lf 882802293517877262) (lf 15906480269) (lf 15906480269)) (lf 7852433461) (lf 878307491057238046)) (node (node (lf 97318524526761) (lf 98418103009294) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794139) (lf 882795695508586532) (lf 1794139) (lf 1794139)) (lf 70927023808609) (lf 1144009972192886830))) (node (node (node (lf 7600842271574514024582) (lf 1117010364661170262) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35738221977645) (lf 7674584199774221926408) (lf 35738221977645) (lf 35738221977645)) (lf 16040911047) (lf 3260753)) (node (node (lf 12819095695) (lf 138550008840236) (lf 12819095695) (lf 12819095695)) (node (lf 7896134315035445444742) (lf 8707601870102859120652) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13503521126143666995246) (lf 12886040640)) (node (node (lf 3959808045) (lf 7379562415175108132908) (lf 3959808045) (lf 3959808045)) (node (lf 184725470322760) (lf 882783600880680974) (lf 184725470322760) (lf 184725470322760)) (lf 2089207) (lf 954870334661230632)) (node (node (lf 483379) (lf 103366106939452) (lf 483379) (lf 483379)) (node (lf 1567320846489042972) (lf 936856486444400708) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 3318163) (lf 864793392365174842)))) (node (node (node (node (lf 1335443) (lf 963875882702389312) (lf 1335443) (lf 1335443)) (node (lf 1515671) (lf 1112511166905303108) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194654) (lf 7305793462074738245692) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3473689)) (node (node (lf 10671546503) (lf 1117018065000661092) (lf 10671546503) (lf 10671546503)) (node (lf 9298023808194401697964) (lf 7305793433487435923464) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16174882985) (lf 3457381)) (node (node (lf 55528894308389) (lf 136352327729216) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490495625) (lf 8191237151226128269324) (lf 13490495625) (lf 13490495625)) (lf 16175194321) (lf 17046790270)) (node (node (lf 130304007577765) (lf 891787497708085256) (lf 130304007577765) (lf 130304007577765)) (node (lf 16443416773) (lf 8707745992987516633114) (lf 16443416773) (lf 16443416773)) (lf 9372081034554964132026) (lf 954870334929666092))) (node (node (node (lf 13355835527) (lf 954873085252239432) (lf 13355835527) (lf 13355835527)) (node (lf 3825541145) (lf 7674476113383164837896) (lf 3825541145) (lf 3825541145)) (node (lf 15504007331) (lf 8191291225207982391364) (lf 15504007331) (lf 15504007331)) (lf 3391797)) (node (node (lf 8043492070650799079562) (lf 1135043458626453624) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325167) (lf 8781713103371979554824) (lf 17114325167) (lf 17114325167)) (lf 16846282987) (lf 3252619)) (node (node (lf 6912598055) (lf 139653010145376) (lf 6912598055) (lf 6912598055)) (node (lf 1695883) (lf 8781713105571002810380) (lf 1695883) (lf 1695883)) (lf 2056371) (lf 774704907143184412)) (node (node (lf 131403519221927) (lf 1112496869495832588) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101255881) (lf 1071953479344177188) (lf 15101255881) (lf 15101255881)) (lf 140204578824415) (lf 878307492130979886))) (node (node (node (lf 112160656171146) (lf 1035944475614822484) (lf 112160656171146) (lf 112160656171146)) (node (lf 9224227824150620029082) (lf 792718205939564552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16443547845) (lf 3547567)) (node (node (lf 1548445) (lf 139648446742556) (lf 1548445) (lf 1548445)) (node (lf 55531042054213) (lf 7231817308207136849932) (lf 55531042054213) (lf 55531042054213)) (lf 8855504637150434525356) (lf 10604339230)) (node (node (lf 11342766217) (lf 8855446047466539712540) (lf 11342766217) (lf 11342766217)) (node (lf 14027448463) (lf 1062946278613024782) (lf 14027448463) (lf 14027448463)) (lf 16712114357) (lf 1026927928028200990)) (node (node (lf 132504104607919) (lf 806234503587856410) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087579) (lf 8707800041680603316260) (lf 6376087579) (lf 6376087579)) (lf 70927023611969) (lf 878307492533633076))) (node (node (node (lf 10403111059) (lf 1144031966183538774) (lf 10403111059) (lf 10403111059)) (node (lf 95509714830349899919622172) (lf 738665114269679624) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 16175128805) (lf 3490133)) (node (node (lf 8191210140077751713934) (lf 125356003328046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 882802293383659532) (lf 1646665) (lf 1646665)) (lf 132507192058031) (lf 14228217940)) (node (node (lf 163834346455084) (lf 9371846803936382615596) (lf 163834346455084) (lf 163834346455084)) (node (lf 1008921229322191048) (lf 7305649328194964455450) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1693419988264583224) (lf 1026927928699289640)) (node (node (lf 1466515) (lf 135802975027270) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 107763951730756) (lf 53332690001951) (lf 53332690001951)) (lf 3514795) (lf 1008908580441292858)))) (node (node (node (node (lf 106505) (lf 1026926277485690944) (lf 106505) (lf 106505)) (node (lf 1466519) (lf 1112519962998456388) (lf 1466519) (lf 1466519)) (node (lf 1843297) (lf 8781532987974186729532) (lf 1843297) (lf 1843297)) (lf 3277083)) (node (node (lf 153933305790472) (lf 1080990367493259366) (lf 153933305790472) (lf 153933305790472)) (node (lf 4362592287) (lf 8781532959386884407304) (lf 4362592287) (lf 4362592287)) (lf 1080990369708572840) (lf 3457383)) (node (node (lf 125905424130211) (lf 131954818023496) (lf 125905424130211) (lf 125905424130211)) (node (lf 14027399305) (lf 7674737324360576057356) (lf 14027399305) (lf 14027399305)) (lf 16174948529) (lf 107215269134360)) (node (node (lf 103915460010125) (lf 1062947927477813256) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248573974) (lf 8707755000186771390490) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8658067517) (lf 1026927928967725100))) (node (node (node (lf 40134926082057) (lf 1026930679290298440) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416622761) (lf 630578723212591112) (lf 12416622761) (lf 12416622761)) (node (lf 13134604257418382426180) (lf 8707863109667572662340) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3408183)) (node (node (lf 1286173) (lf 1144052856904466556) (lf 1286173) (lf 1286173)) (node (lf 12953575613) (lf 6051171644292049518604) (lf 12953575613) (lf 12953575613)) (lf 68726792429613) (lf 3449251)) (node (node (lf 15503515811) (lf 136355548954736) (lf 15503515811) (lf 15503515811)) (node (lf 1794187) (lf 792718206342217742) (lf 1794187) (lf 1794187)) (lf 8389599349) (lf 1008913529384468508)) (node (node (lf 131403384938639) (lf 999897532962947084) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711852233) (lf 7674692301558441803812) (lf 16711852233) (lf 16711852233)) (lf 1148555360443678910) (lf 1008913530592428078))) (node (node (node (lf 18119639055) (lf 1117009268907638868) (lf 18119639055) (lf 18119639055)) (node (lf 35738222026805) (lf 7674539163777948139528) (lf 35738222026805) (lf 35738222026805)) (lf 130307497435301) (lf 3162443)) (node (node (lf 52228882915343) (lf 139648580960286) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026937276696404162) (lf 8707556834106585333772) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1957999) (lf 11543863340)) (node (node (lf 101716168319113) (lf 8855446054063609479208) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040845519) (lf 7305757407988951777294) (lf 16040845519) (lf 16040845519)) (lf 16443547861) (lf 1116999920575774750)) (node (node (lf 132504104607913) (lf 882790197346467866) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569883) (lf 8781650068370359042084) (lf 14698569883) (lf 14698569883)) (lf 70926889525345) (lf 1026927929504596020))) (node (node (node (lf 14295670941) (lf 1080987065200279648) (lf 14295670941) (lf 14295670941)) (node (lf 139100906021045) (lf 936845488643768328) (lf 139100906021045) (lf 139100906021045)) (lf 16175128777) (lf 3178845)) (node (node (lf 15101075613) (lf 109963242962996) (lf 15101075613) (lf 15101075613)) (node (lf 44535120437257) (lf 1062946278478807052) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017710) (lf 15033524320)) (node (node (lf 4094009381) (lf 9371954905720602493000) (lf 4094009381) (lf 4094009381)) (node (lf 1080987069898653896) (lf 936845489851727898) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2056315) (lf 1116999921246863400)) (node (node (lf 103916265447589) (lf 135805525164140) (lf 103916265447589) (lf 103916265447589)) (node (lf 12913288357932669026390) (lf 1071965574777389126) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3260685) (lf 1080966174479351866)))) (node (node (node (node (lf 565261) (lf 1080969473014235200) (lf 565261) (lf 565261)) (node (lf 2023591) (lf 130853897240686) (lf 2023591) (lf 2023591)) (node (lf 8657838161) (lf 8707800054874742849596) (lf 8657838161) (lf 8657838161)) (lf 3457321)) (node (node (lf 153935386189832) (lf 1144040762276560998) (lf 153935386189832) (lf 153935386189832)) (node (lf 12953575611) (lf 8781541966586139164680) (lf 12953575611) (lf 12953575611)) (lf 1925227) (lf 3260781)) (node (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695949) (lf 891789700623810572) (lf 1695949) (lf 1695949)) (lf 111830139851395718072385586) (lf 125357412614168)) (node (node (lf 846773498580074636) (lf 1112467182681440268) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967038151) (lf 936833393478991898) (lf 14967038151) (lf 14967038151)) (lf 139105000128748) (lf 1116987274916986924))) (node (node (node (lf 109962438189190) (lf 1117002668079775816) (lf 109962438189190) (lf 109962438189190)) (node (lf 1531963) (lf 6936615357632695353352) (lf 1531963) (lf 1531963)) (node (lf 15906676963) (lf 8191291226307494019142) (lf 15906676963) (lf 15906676963)) (lf 3359035)) (node (node (lf 4093878285) (lf 102265050841116) (lf 4093878285) (lf 4093878285)) (node (lf 12953559217) (lf 7305550241306580729868) (lf 12953559217) (lf 12953559217)) (lf 13429788193594314358828) (lf 3219847)) (node (node (lf 1384489) (lf 139654620758136) (lf 1384489) (lf 1384489)) (node (lf 15906513101) (lf 7231862345302922264590) (lf 15906513101) (lf 15906513101)) (lf 8389566565) (lf 878294296917508126)) (node (node (lf 1071953480082833550) (lf 1112519959240359948) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 136354475983060) (lf 7674728330355460833316) (lf 136354475983060) (lf 136354475983060)) (lf 70927023841393) (lf 1116988374428614702))) (node (node (node (lf 783713206178758790) (lf 1008923977362178134) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 68723570860085) (lf 792723703497785352) (lf 68723570860085) (lf 68723570860085)) (lf 13208400242012121219110) (lf 3342667)) (node (node (lf 12819095707) (lf 109962706092076) (lf 12819095707) (lf 12819095707)) (node (lf 179226167279687) (lf 7231862344203410636812) (lf 179226167279687) (lf 179226167279687)) (lf 69826572574767) (lf 12080734260)) (node (node (lf 12416589993) (lf 7084360466799689891884) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 7674728318260832927758) (lf 1712209) (lf 1712209)) (lf 1040503) (lf 878300894658461736)) (node (node (lf 1080969475564880044) (lf 1112496871106445348) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8389402653) (lf 999902483181191228) (lf 8389402653) (lf 8389402653)) (lf 70926621089857) (lf 1135006071473012788))) (node (node (node (lf 116560313417874) (lf 1135030260728823904) (lf 116560313417874) (lf 116560313417874)) (node (lf 106115557073053) (lf 96766151098376) (lf 106115557073053) (lf 106115557073053)) (lf 15503794345) (lf 3162463)) (node (node (lf 15033958558) (lf 105565599039546) (lf 15033958558) (lf 15033958558)) (node (lf 114912455614601) (lf 7305757406889440149516) (lf 114912455614601) (lf 114912455614601)) (lf 9372022478413690945710) (lf 15436177510)) (node (node (lf 7315365933) (lf 806221308240166920) (lf 7315365933) (lf 7315365933)) (node (lf 8043744303020015894674) (lf 7231970438291049119770) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599019) (lf 1144021519011135528)) (node (node (lf 12685058213) (lf 882808893070671932) (lf 12685058213) (lf 12685058213)) (node (lf 140202833862871) (lf 1071971072335528016) (lf 140202833862871) (lf 140202833862871)) (lf 3211535) (lf 1135009370007896122))))))
set_option maxRecDepth 524288 in
private def p23486 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x204a413c5d30bc2209a663c52b0b3d32961588ca4997b15542d14cb18aaa32be2be85a28c1b1adc3064ca5808e01140488cbc994308d42ad81e9001609f410185230982131409146978d561a5a64ecc990131182e360860a9933182c62fc6c10c5d286e2c485b88f8f17c431a82068d231b0c34845ed813210b61038c5f0c11070636981c1085a1c1c2f687c69007178c2e5882a8f8f1b9c2e6870e8f7f1f1c3d28167100517b6004870f0b961bdc1da855781ee01ea216c1c10a020ce419385ed054a1efc21685570e0e1bdc2ba8571090e175c161870b050215f4267859e8aaf10b43df85ed03821c1c280857508f6121c37b85d7054a0ce419382bf0aae072426785230e15155e2b38339065e002c00084f9027a16ec2db8557132314bc1104843845e32c2307c61f0d56183a216c7bf0bda32940e0842d10861bda456c7b502ce1e4a421c575195e0a9402385d7115a16242be8729108632643ff80371436295c12082bf150922b62eb8575195e0a942b385b90b6e22b46508339065e140427c8991143606bc2ab82209437002c16186c90e161bac13e8281006e1b7c09086d70216299a2abc00900020e842ab4991993a264a456c001065e00342b382a50b7231e42db85710aea32bc193847108c611a416a88ad1322328450d8a0b05e61baa650c3610dd52646193800d05aa262c4c8899305e21baa456c009000214cc11083990aaf039404a442d995e159c280887b07861c941e2849b093a20fc2eb855706fa10b41b08037115a264c2be85329933175c1b08842992f11a411047bf8bda03dc38380090dff0ed403d45ed8ace07042808339066e0cbc0068009198e108c2f683b9075e0ecc411872510ce0dfc2ec82290ac6021c456857d0b7216d41098291055e0aac27c84630f7e1fec299812b03ce155410387db0c6a095c2f886498c920ad22f6c1c1194a331c2118501192e15c41da83b119321bfc2f688070bb2332c42146ff9942159c28087150dfe17640ed8cc50e5117b62b38501199a176438a880b101e08bc2b1808706f60274304860f0be217b4338861f072a051416e812b10361eb427982af0b75333666681e2992f159c2808823093a1764456857d0aa216e42cf82af192d331e66381c0999f0bc44c84ccd998a1c2a665ccc503c532661978327001a00041da83b1195e0ee416982e70dd6326453b8a7519930bc45394cc78dce178c37b4cc58afa167c0c985a29987208c2f1887a994b0704280832f064e326e1898c9a992f131c15587bf194a1e7a37fc7150bb21734394872d0afa0abc2dc41c1865e0c9c37f81c119130c4c28b837083831bfc0e086db192e3222660c5ef0c2132fe53382f114c532266448706997b10240774cbb83d6159c2c48532991332243694cb380862c340c08c309947010c17b82f5161606046144c898e06328c000848b007e32cc193800d09020b5465d832f08ea0ba465e82f1191132f60228a4303562a7a65dc045148206ac54b4cb9842614ca65bc817021a1e1a65ac1e9040532ce0228aa703562912658c1450c3e17b4307809c8dff1bfc3814caf8002327a656c57d0b3d32ae213836e9953164c5f54ca782f205ec57b4ca582ce1fea649cbad03022b7237fcc93194a0cbc193800d000200e438386ff0902122c16a86fb05d21bac53a82dd0de60eb437782cf14e532763758c99806e1b220e0c1c109ae3264381850b09de3274652c6d30e0e328e364848b194300dc3754c9d993a1c1a64fc319007d327624086d30df61bfc2b0812d18961a442f8861d193a08bc3644c9d8086050c084810d03461b5a547c2dd151d326e213836c9933070464bc5110e0532562e7881e99230604646c4a30975070619b832f064e0114006800119220bbc0e085690272071415082af055a324c3b988a1103e22a43a88471191a0b544448877076a0ec401f872110a2218c20a8037059e0fd45494c9388ea1c1a648c7030e0e322624586ea838301140df81c119121c0a647c6c30ce132362ed85cf114a22a41578c8b8afa16da644c4810e0d070617784970932072c0e786ff0016048c1778001007a07043694c858086321c0bc8c84990f28bc51582f1145932160218a25030229aa0e0c12d0ac20c9c177800d05aa1bec37386d7045204340a0861d038210ac2f886f30d220b7423041c1875a1bbc36482cf006e298a0dfc1bf04320702641c1030279169e06f80db016607ac12685290441148e2d385230b4932060f5858304a131fe0f5824a98fb0a942dc4c7b819a013e021804e98f30e7c1734c778086066c1a3805098eb086416143978ac60e5a174c2c705d131ce021834500a131c6458887b0b9e208a637c23901fd31b60c6805098d7011403146238d7a188a33dc5f70c531a9c33d45e78bce18a2634c4a70675319e1e885328c4b1afc3124c6580b2316e62d862498c7058401e4c618d821ab2328c6bd0ca1317e361863498bb0ac42be8c548bfb1af42fe46138d7a184a62dc6bf0bfd316635086850bf10dde1a7806286eb0dd418f837698af0dec1c94c558ace100c2dc41338ad204cc110424f855616241274117822e005221ec56306f6150c1678395087a19c4361868a98a70d1416a4c518ace13cc627c13908d9313611181e50222099c0f8414d82be0534110497b8ac2158c4bd4c4b8856117a089c1130029) (q (ReplayFast.packedGroup 6 0xf7424286df0df61b5c0f286e3822214da2dac09d091a16d21eec87b10aa0f7439c45378aba089c6664439813a123421c85670a6d10e604e848d087214de29b87068873003419c800b013a121423c8431087209862be85b704c232e221cc57d0bd509862be8337065e09c43bc85b684070274373848d0dc6155465786e70dc602740f482370aaa080c08d8047190210e40eb82c305460a8413080770e151ad629685a284c30cbc19b84110f7e1ad413085c711591ad63fd85c70fdd0986023879f10f61d5439c82610d691b9e04e86e303d208dc2aa8203023a046c19c8327099e148a371c09d06720cdc1978327008a003400580090dc61ca424686e70a92159423e848d0afa168436d837f07321d862dc82710e970abc27c47298e0e1dac04e87290e8608e4005870f0ec20a9416181d1024e1d2a3b5c09d0e521d0c11c800b11421c3c15282c303a21d2c3b581268e871d0c43b88a10bc2207a3a1ccc30e861774409474b8e52011c640809d0e961dac3838761813a0ce4197870f0e8617742b3857d0ec2204a3b5c09d06720cbc43b88a10bc21c3c40f85670afa1d8611c82a50b6e0b0c0e6875188e613e23a5c7510e9617742f08761103e08e416182a50e1d1d2e1938339099e1fec3ed888d0f3e1d2c45047618ea21d0c2ee87f7103e1e6c0e681670f751d461938339099e1fbc3e9887710e21e4c3a5c11104ba12d45dd47438bbe178443b45b58e0e16d437b473d84720a940eb82c28e531b8c04e870b891e0f1221cc43918e11b8e04e800b0002154c67085a30a4615f438586e3087208e438784c1098a075c09382c304320594247803a8e1f334c2ee85c711511c2e04e848d0dcd1b4e38588130da6220a385c803192a22a2373c6f70e1e172c38146e3808e320419b832f001621ec3fd87db116231c42e580f111421d5420884c1098a0fc4446879f024e044412e8bb88db7159c246847d091210c42678533042608542db84f9038e06ea369c5cd10ed1ad61f880a11709193627c8473099d187e2ae853b18ae15bc30f86708b6b1784373443999b210e229bc6f70b8e1c3a214c2ab0e950a460f281f284e3159c2be85b48383216c2e4880a813b07041388291085202742de870a813b1934119855d0efa22d42ea853710561ad41d983a9108e21b401b8087013a15ba35ac0f710b622d41f0873c8c9b1ca42de872c885310a43644635810a146e31a8098885309c421480f7001201e428d8429052209c40e0800901ee01ec1d98ca10dc600dc369451b838208cc04f81c10466157430885ef0d76146c304c53b0add146e138842901ea0a440e0864d0a36216c2e288508a3718442f786bb0c1217c433882330aba0ea435a856f0a361c8445488630db61d42390c5c50e1d1b8e42385c51075193630885ef0d7618242f8867104661574326856f01ea03dc2ae80090a3614f403d83a919421ad43a187d10db70fd41c9464d90b61934650853d0fc519362ae86358c2217bc35d856e88531b9c14881c10b921c3a148c1c104e210a432684230afa159c63e85b905220aac15882af0dc61b6c31a87150bbe1c8236dc7610bbe1dca31ac085046618d42a8859f098e1dac2ef87f70db61eea3b5c7e70f5a059c3c346358aba1dac2ef87e70f5a18d440b476b8aba1fdc3dd88890c6b079c09585390c691b8e3a285df0ea119362be85670012108c2da864d19b617aa30fc6c30d6110a6214861e8db7059c3cd461f83821c2c2ea86e68b4b1aac30f442988521b5c0e085a50dc6335c36d46e3854a1d2c0b386e28e97011c129c1eb0b12094a214c42904f609fc6704635840e18d42f886b10add10a60e082a5085208d416181d50b491ad604380850e9510a62d2804303aa10a40d245a58e16174438144298086002c0ea84c3024a067a138c6f704e207042ee85c70852169435a87c30f4a0a0466a472f898a148a2d2c1c10ba61c2c21481c10bba09c42d2879b05023372326c5530bd7142c2cf45a588520a942b3857d0b6e09c40e085a50aa6168c14086d68b4b169428585228b4b1934140878d07ba1cba214c1c10bc2171c2ee82710ada209c3c3881f105613142be85a50b3e0a2c2a983bf194a03f2138c1c104e233642148439905617844414429838209c4413857d08521dac40985df10ee08c42ae84390fa615542d1859f04aa09dc26087ef10e20a4c29c85ea8873099c66844298382209c0ba80470bba178440f876108521f34668825504ba32043f34429846215f42b3855d066e0cbc0f485550b3e12cc2608cb7102e14e42b786b30bd21a3421c8429085614cc40d84ed0b6e16d43bcc2b107321032138c1c119c61de466f82550fbe1ffc13887b48fff1f0c44185bd10fd1f0e2e985c711691ed645287b50ba61ffc66b81670f85335e02281cf19ad1ed602287ef057e059c66b87b4914b339443b85d3114933962e885dd10fd338e0e08cdf050609f4670c00900f1337e37b85d30b8e1c3c3858cdd801215f42d1855319b7155403e4cd390ee171444146b58bba171c45481d50f491936141828b19a517ae15a864d0bd61ad42b7409d813a330435d4cd98b8e17244094cd789e206fa66ac04311521e9426281a499a71e1c2f087928ef31dac2e987788fbf33443e985d30fbd3346118855d03ca14f40858ccd8ade07c4665cc5f0d65209e413887f0baa) (ReplayFast.packedGroup 6 0x7823c6c02704411e1e25084e88efb0bd41b3477982c2010231bc59907cd147e103851f18c218da0acc1590441018e022802d036e018a3b9c23700f11dae18c803a8ec3058c110463d840e193c31e46158d7e18523aac5490b411d1602283d501da1d122fac6bf0be90b5616282d48ea3164c60c424f83d6093a3a2c0af000601823a1c0bf017a2b522c3c5870a351ce615781bc8e5b008c01c472980ca13c4208472588a60492390c0cd01f51c562cc84ba8d2b1adc34a46a18bf21a1435084bb0b26308a356c6ad0a3d1c3e00281228c371a2430d470b800e0cea383c3e50e0719e4331469d8d3a1afc33146738d6e19ca37dc131037909360f5824c8de7008c63546ef895e12b4299466d858a0c3c16a460b8c1619b2375c5b308211b9e2c1824c8dc70b2c29946df88360f9a36dc6230d3517ee32385fa8daf02e402546798d7e19e2364c0430d911b4e162834508a60b52367c0450d93008c03046c38ad6159c20a467d86460c7c2b58567081519c6192831f08ce144427c45738ae614ca30bc6a70c2d197e0dd84fe8c9b0e2c03d46358b3218d2325c38b0c7f01ac03d4635831202fc25d8c59009518be209867c8c2307bc0f680148c13119c17d82e88be317bc0a782208bdf058c01f45eb81c6039c11045e9825a312a209c6850d41103e209832b081d16e61968335081914d62b382ab1435146e2b385b888730c3c16b424b83d6092a214c65f0639092e154824a87bb08ec15282c286f30c4c1b743618bfe0ce635f869c866f12341e1424383ce0284121432f83ce090a130c3cf01ae0292101c50f06d907ce00f8bee83831954357860080171b0c31f400980161bac04e848f0011003615681ba80170274004848d0e0e002c11986c8801715740f982030d92002c07a86ef0d9e14ec31a400b8d920cdc0f982ef0012080c04e832f0002108c005880b085214ec2b5855d090a205c167856f0d661aec2f485ef0cda184404c838301060de41d3400b8406109c211833703e60c9c00682ef05a6002404e85c906c2070413086b30bd219b434683dd0a36002c2428892801714ec177848d06720cbc02282cf08f2227421584370966002c28c843909fd146e177832f000210a21eec5c905de0cbc00083dd085311e417443dd843614ec2b583a706f2121444982cf07050d86211856b05de0cbc000857d0b7209c410d84ed05d20e9c29285ea866f02740f98009091a0bbc1e042618aba182442d41f3813a002424682030752121438386f30d921bec2ae8233010e14e428d400b83ae074c0aa8161001607cc1b088070b9220fa0f9c7870b921e7a005c1f3108d00263818203013a0ce41978327008a002c00483b50aa60cdc13041cd8542073219bc5670afa0a942d1859f039a322c140864c84c31c8438341f386c21e92004c00b040603dc004807a801707cc101809d06720cbc193800d0002002c3a28c5d10561714411849108fa0ed41d88489100e0b9c169881b09ea202c407881705ba136c1678c2a801707cc101809d06720cdc1978327008a00340058009000203541308823092211f41da83b10912201c17382d31036202c40783dd102e0b744158415059e0fd4613426183e6080c04e8339064e15742e2882b0afa09842a985a30b3e1c5412a8233084610a42398817099e14e4143856f0f9a1acc2f4862f052109862be856706720cdc193800d0012202c29a880f06fe022413083eb0c3e089c3e685550b46167c14384cf03d210fe21f853284c3202c29a880f06f60034004833706fe14ec2ae84290be211cc23f8555102e201c3e682cf044e15bc13086b28a6b14ec2be85670aba0ebc1ff88070e2a16e413884290466086c23384730ade0e9c40b86b306f20b3c130c5e90cda0e0a0f9c203013a177c13081f308e614d20f9c1f308fe14d621184298afa159c19c832f0ec107ce19c8337065e0c9c022800d001600241ee847d08521fec14981e70ce214d42aa87db04ae07ca15ac56707fe16e410d83a683e7088c0f9862f0bd2192c15a41f3844607ca338c88d0afa0ce4193867107521c942d1859f10ce08ac0438255099e0a1c3ed8545193a0a42338c57d06720c9c00485a30b3e133c143807c8be315f42b385b904e2084c231853287bb15f42498549076a0ec41bf86db0b3d09862e685df0406027419c832f064e003400088b1092211f41da83b109120b5442382e909ea2274396885b10da224c2b0842b0a860dec16e8087059e0e5461586710a0617c4345843684070f7410186d300020cbc04e83dd04061d0c2b28549092211f4174800d0672002c2448431064e0b54385804504c213e41578131037605540b081c7099e1c0c36b83610f26178c3c346d7900e178c4194361990a328c65986df05e605ec5e4420387ba027410184890dae22841b0870e8daf0274101848907ba0d8438786e686c30ce419780450ace0a946458751039b04c40e681ba84070f743818203050209f413a825506c21b5c38385dd0fde1f4c43881e70a7a1b8a385c32f064e0c4c1b646df80862c8c0bc8bce8daf1e7c2ee879286c3027410183dd064e0ce414084cf04fa0cbc248836d0016049c36f86fb0dae1bac08884b50dee0d845e746e79162172c43d453783ca14f429b45b5873e103221cc13103750f7604e848d0406095421c85350aa615542da82810506))) (q (ReplayFast.packedGroup 6 0x1d860a787608f5b018463582ad0f59337603580b299b70b4c16a844107113366252816e99af0d6c0304a8586862a1266ac34310d9334e2a78575196933461c582d2999b00140924cc38f8e18740a24bdd98b6016a580c03304410dfe1cc837e950b115c54246bf86a61afa405c41b07c502960528b01101632dc5ee4cb988ce125a65bc347032a014a405c80b196e1de45ee4cb78632202a659c0d700b50456023806b00f2045400a455b80f2156c03d4caf85420b0a367c0e906b21b3a652c35b00c617ac367480786b6201a651c4a90a65328603c807b0ab632d264ec2e10352117427c4c958b220f8a645c6251077129441d45fb8bf610a2642c4a50cb132061a1844b05a9306e1a18c1a8ff7129c1a9850b0ff531f6007812283830b840e0805898f305d40b74c7185820402636c0dd00cd31861eb853283c31d140da806301ce038c2f5814d0582078262cc0dd10cd315e153864e98a7129431d4a85894e063c5424c4f81ae015a626c5f30bfa1baa580c0cd1601312e1ad80630d9e17ac0b1872c9847008c610c3110075307e0a580389837115c16a4c1186060102580cb011836007c60847f7831e1fda60dc0a5068621b460d4c1d88960c343534c1b819a202a5e4c19518e5202e4058b00887f112421f4bbb855e16da5dbc3010d552e1618f832d099d2d661a1844b16b12e0e030802b04412d6618682d4950b143426746178c2e0c7250dc4a70a16133a501c359082122c645884ab09520e261c283890a651fde28681530f261fdc0f14a018a2a1134267497b8246001401c486d871621b245ac5530b4522c61a185150896133a456c18d009922a60ad8038914b10d425e86db02dd22862118410913b0bf4014803a91270884045c08b011e0052446c6170c06015a444c4a3110719642ff805690e30d1463d438f80ba316c0b740a5871e2f740528b01009a21c40c68021176d21fe001803a90f7119c172487785f61a9a438c0a5160230441c7868490db0c3c169485b873e0b92415c5ff00b11f0e25186588e5318ec34d46a187921a4e0b7862b8c5610a2342c345009d0e3e05280cd1601029660f8181014a0e3c5008a030f8502961c780d50be61a845ac80dd014a2e0a1c7c729071e1d145ee438f8e52307c0c08a0114060e3c02580b701762e0c407806b066a0f5c1ec807b00f2156c299801d176e110e0828442871f307c251838e8b6b1a14349438f8be62d64394882b071e306c31d83c70792307421185b4871f307c39485f3105617e4209838f030218ec1e383c9183a308c2c984bd0866216a433c0c1101d216e2f986510bfa140402c81a910b6218e211840c90b72804501839105be0b8c177845d09f2124c1cc85710ddd20ae1ab882a8e53307c394838e907706ac0b7438f983e20ec5ac8181071e035406e8b8310ab02ec05285f30095029605d80a490a313fc207845d07220b8a423c1b1049920fe1e484289077307c5008a0303020e3c35087c3802e2a14025801f003a02dc05d8c11176e2e0c162804701be036c03587c3004e040c00a46a18d4217ca053c3cd014d1a8606a858d8bfa015a1c7cc1f0302280450186a1002e2a14025801f003a02dc05d8c11176e2e0c162804700d6203c056807b00f216341eb838f03f614cc08280150f1a0a7c07c483386360f9a31fc0c10c7d116622384590a651a8660f818109461a82273c6a909cd20ae4138c1c814b184c1e680a4904f0f2431d48238c260f34054481f8622010240dc45d0b52139240bc1530071204e11f8170901f01ac057479f85721e7a405c0171509201e0da8c6a9007128c31d47ff86a61fee23384f88fef1e7c01c444388861fbe23184308e8b06d41ad80648e5330842818c228dd706ac02c46e786aa00bc03346c78b120aac12646c1801e01e235fc46705d1057601786088297052c0ae82208d7b0d5401780608d6f17cc2fe80588b4f011c2d346af86b61ca2356c3570dd517a62b085e88d570d4463c468f808631b2344c561189511862b0846088bf158422f43938ac60e4a2b7c56318ad0e562ae856e83e3158c1ca41e583ca07c20fac1e503e9193e0f586e68c8f0d643a2460986a61822310c64f0c4118e635b86388c57191c31546078c8e181a32cc6bf0cb119d634486748cdf1a24337468d8d561a3a342c6c10d5919fe360868c8cbb1a1436346558d5e195231dc6bd0c75196e35e867e863b196c18e46598cb20c7232bc65d063918ee32b831c840f18ec10346398c72081a3f3c0c3009e0c8c0574439858a10e23f1c56719151f7e2b38c7c8163011c05840ad808e02b2059c047016502d602380b485db0b1c17642e5858e0b9202fc04500bd019e022806684a307ac12845b78ace16da057c047015d0dfe164837e80a7010c029404d80860132169c2c505a516ee2b385ba8fb715a4627446d8ad211b23e9c54518990bae16382ea85cf0b1c1734431859610c2168c2c505a10b6616282d885af0b1416b410783da041a032c04500c90186022806086ef01141bb4051808601421d3c56b074d018e1ad80628fa315744bd46a7858a314a274c4e907f21a94341c6a70d051f36014830300751f0e11087bf83f601e23ddc3510b691ed60d68c828f5b06b411046a98d0a1aa2227c441089e14ca3d2c5ab09d11e7e160878c8f370c643bc478d804a1e323c9c2b90366) (q (ReplayFast.packedGroup 6 0x370e0178d6a9b8314141b34dbf88320d926dec3091b792c2600b8b089b7b114c691484787b201944238db09b770e2c6dd4d0d87aa34326ddc34305b136e622582d09b6f0bf41694c19803630626dac39f077936ce213837489fb145c1ba427984f2315a27bc4fd065a13da30bc241094a185a6d8c06b015936be1d0840c9b5b15141484145806e05126d5c12b028136a611a8da78aaa32d26d2c2af0b75368e15384fa9b4315246624bdd97ba20ea659c66b196536763348368908700dc4214d898d3a12ea452c17b094a06ac45246f78df21bdc00a4d8381ba030c3f3804f00060c7c03046878c0e1a1a6c0c03b091e00e261ec02f002930de063804e919317f4463c6611afd0de61a58378918b0d0463d48bb832e0142411c33309fd1aae0cb805283a72fac0e9851718621aac61482f50f362a52355c51718620b1c0e982ef117600bc3558c3706aa0ba422e85011046144461d8c3d0b560da4272c02f0cd23604354831b09c922ee28b8c310a022d8c28888231175230e1a8885a9177230c1b448238a2e364461841d98482208a0e9c5171862076458881d301862e3c1e68d89182a360c2888c3b187a22e620f85970d2a191e38183e683a707645888d830c8e074c45688b91786120c463810d117607540e588c1117a14442458477187630f446688c90356138c2f08b63119e231431c8d9c9b13360c0ec8b110c8e074c0c880d1115a22ec45c8bc3021a120c4634d838a02145c0ec8b111b06035405b8c31009a064460a83670cc202f42fe8b8f01ba015c5b14d83816e360c6c48c149b0702dc63d8323101e02f45c741d98a2e30c42808d8316c60d9c33186610bea17f40ec8017152907660e98a11142600e402c8057035203543cf81d901f205d405b804a9b3f06d46944d9d8e8a03e461d82bf0572108c61e85bb182a30dc29185ab0b2e25026c1c017152a074c3964d059a0a0d8a323c5171862191c6c889148c8f145c61885010a22191c5b1841706d6230e33085fd0dd630ea323cc3d0a2230ec6cf8b111b3a305406788c301762e3c6c1864701ba01ac05685ab0a6a24726cfcc3d1b3a362c60a4d9d84aa148c2cb891a9b372c440be8c149b3300a417441d383a6058454a4d9781ce05320e9c1d3002e2c420e9c1d31b2b03340264d9380460dda6c8c41f1879363e06f80f89b1b052c1d980409b1703446c4c191009901be03780db015d361e068804c9b0b07fc0904d83971e30dc064864688ab19ec025444588aa111429944e980c231ac06a81a909d136061aa86690cc21aa432d83f907ee03541c8806705da06a422e84ea9aff10641b44d138646344a6bec12d08c310ac2304d7b8a0a0da21b8c513067e0dc26bcc44d068e066c50d4c9d8bfa194464e80589aef128c12086169aeb0d043474969884225a26b9c6510bfa0b7c02b83911aa50de621083789ae311342664d6f81ba1af26b6c575078535ae16382f90d550aee15d815103c515be17d82d4840b089404c409f811215ba04bc09f040a025a580c031160135a61a282d29acf0ac405a4d6586920d2c1d340b98172356228fc42b0a3d358e017835505cd21ee1a9887a9ac30e5433f86b29abf0bdc1b2496986960dba4b2c07d12c7003c092496184b223d24afc915123e0b3c494463988060ac42dd455d8aba08cc0428638920b116416c48fb91f6243412b890492bb25744b4896104ae25924aec95d12c6097c4af495d84b609ac4ae4d5d803600644ee4d5b8cc20d9a6acc61304c1023604680149aaf15a42b384f480d301a403c4d55894218ea1fdc0d507220fea6a9c0d5081935461e683e69a9f0f2432c4d4d875a0b9a6a5c2ad037935261a0804e9a8f16ac1fc4d45857e077a6a1c3d501c210326a0c0eb01fd307e15c82bf058232843c68069183d34fe1a3804e9a7b19841b24d3b894605c2672c34719c934e60fa8c99013534de096814289ab120409144cd899a0c9426a47df8afa0ffc3ef4d3587aa02c22bfc57f0b020cea699c2f9190134c600281269a5f06e407380649a5b0bc41b24d2b8a7a0e522bdc57b065d34a6017835518d5349e15784f10fc5349627685ba9a470cf416a4d21810a026268fc3670cd6016268ec57d0a350db6289833f06d91b7e1e486de9107035c1e788829a3710641b14d199a061df2684cd09003631ec00f8a288d2b107c2838362893f127c2c884d08a3b18ec34d84ba88bf1a54339845f0a3a0e4a2dac5b50bd1345e2d2863085530aa44074d1581d203fa0f0c51103c1344e19a84ce9a23031c4074d0998f6344468448138c4a128c0c08659078e204c05940a38c4a17d425181810cb2012c05181709a23005c1868afc9a1f0c7431483e29a1b0304070880e9a17159424a4ca389aa133c2bf8ca29a130c345404d0786b203a4030458d8b1a1982335c6070cd5341631d86609a0719543324d01867212e267fc3cd0cb133f60748744940703a45014cfb894e13ea67cc6070851139e27386568c2f185c0544cf7871601f267ac3d3067533ce1d182e699e30c640204ce1861a3342379c38b19c11b2636482ad0de533be251816e99db056c0924ceb80520b1c18186aa860b00a418246bf86021afa674c02f176f0b1c5db42ab8b120aac2db42a9855202ca673c1ab19c533960ca805099c7319441d4ce185f20b4a66fc137085e041a182c3050d7d) (ReplayFast.packedGroup 6 0x39ca13bc12918fa09da17fc151028e0882014c02905fe00ea74dc0bb1ab13a662a485a29d2f01ac74ac0c10165328e1808db48b4f169c0574421832613342ce8ca286970c4c1a5842106d93a4e06782bf020139c62cb86de9b6b108c6da4c1f9ce2307a558c41f15613a46060807892f711344bd4e8f889a397a746c365083e2a32745c1ff02aa3a26090800f019e01e26a3c51517092566036853292af0f3c06b8d4692ab255c4ac85cd12a9386e22e8e1a9d070a9427d480f835e3a0a064c0c9101d3a1e2b4856509353a160f481ed02413a0e0d982209d03016426e82e09cff05340ee4c9b869e326a722c1e91c8911a60168468988339fc62082f3155139fe17882f7154139f606280f89c2716547094de38316378a73cc2f3132534566ed81b1084603a471d8d07005a0d645c182c11a291bbe07087ba88a3164c709439b88ce1afc1a9887b1972126c1cd84510aea1bbc73c4e7b857e062c0ed4e798e962c0273bc00500750bae01482ea9ceb03ac20643a596020e941764e73884e0402738c79f102d39be2b384f69cdb0f241f145fb879a17ea360c1ff0d8109de13b80b29cd71424559436b8a120daa734c595127136161e48a868d831b046c24e67884a0dd2732c5171b670c4c6d94cb9860232e2731c2ad01dd39860d3815e9c27140c7094e5f831634ba729c2bf1ca539761778e5b82a6010272cc06f0299395e25085050975395625085050971393e05b8e4e9ca7062c0f14e5188a215540944e4f81aa03f2726c435097937de0ff8df682af008c0ab8ca484eb0a7c13a864e847b15d411e4e4b850203f2082c2cb020a0052724c2330729391e2b885328073007c01c4e45846a08826a5c02f06aa0ba469481391a95390e0fc80809b9b00845d440398072006c6e64e4183de07a406680789b9b373453b44e786b203a403340e389e213cc24a403981c600e417782f705e2360c5f18a7514f600bc1aa86e319d234a41748de914fa06a422e85050942139a71fc45d09cd12fe31784be8073006c01c4e2b863e17ac0304e19819a04026fcc061000601e411a80f893ef14146fc403981c600e44fb8dcd14fa14146c18a4f1c1219841b18d1b082e29e406680e901f527de6e68a7a807300e46e68d83149e0f3425189f714f2106469c8e1906c527de074842301f602dc0688d7714e100e653d89f713ea008c6528be3007208e411b8e2a9c7b314c3304e3b8ad6159c2074e3980c617bc1ad81e9046a2e0a716c6631b7d38ae0668e2a81cf0ecc08040e39c5a0bbc17b82f1134e26945138af10d7a039c0718e378ec2010271ac6590d4538b600d8e2c9c6734345664e2d95ee26944d38a271c5a14146258af89c5b1b3c7168af486d7107c1b54573844205642b984949c63033c0ff80809c5f166405e83e69c5b0f2460c8d1a9c5704041d980809c5315941e14e27804622a2712c2a10379320e1c884170819034e06981ff0d82320a711c4a10cb1388615285ba80db0e1c0364e1f883234e41b14e1d87220b7a70dc1a909ed162e1cc853284a3162c1284e198a1229fa036c06d06fd385e1e487c29c2b041421849438482250a709c4a1097533760638cdc9c231a5c35c4e0f8dc62b82706c5a909fd382e14281249c130f346aa4df99bf20d8a703c1e903da0492702c1971b0d380e0f781e900f9380606480b29bff128c0bd816e9bfb0f3405e8d769bf70a9c0de4deb86aa37aa6fccd550cc1320e0cb8d8482b305240ac446988d2320a6fbc06b019201e265ac3d51969352e35e8d4b1a5137d602280230c2137ce0d880650546077a6f8c1e903da049a6f7c3cd01760f9a6f6c5670ad603a420a47ad805e1af407187ac9bd715a42b5802f05d9365e0c78515089a0554685812903d2365a6f4c3cd079229626cbcb851b2e379e0d681b11706057e160815f03c5365e635806503ba00ac6cb408f836a376c2f784a706b6143427d808f0a5e146a196c31f0659314e1e48c529bcb14546b84de382a2373a6f0c3cd07922e626efc2f106cd055e0ab803880ff01ac06481ff00fd31861ec8c609bbb01ac060838100f5376e1ac80e900c9374600981209b9f07dc0944cb580d602d22acc55919692e0e2f58b829a1715a46854da9819e03e2047c1b506b6129c6ab880709f60774032808f0562053269cc8270cc134be0ff812883b302f40ec4d2b844a34e266dc30d19b51abe02286ae97bb06ac5ee4d21844a348236bc1890dad28060c78a008be30d1c6e7457b844e34aa14dc29b0af517be1ad8d2e86ff0f441bf44ad84fa36a216cc34505b1110e2568442865b0cb42684303894a05c2099c15b0081045634d84bc81b700a4181803f058e01ac060855b022a01e42f78cb51ba204cc1d180db012904ce01485ef0be204cc2b582ea9bb305e43494d8f8836351a0a5c03b0182052c3cf8d8e8e971d2c27a4cd1867a33426ebc1ff00f1375620f83689a470d14347430b8616348a6e9c2f505c13746062824501be02b20a5c03b004a052c0204dcf833a01426e6c0230ed5318e236849697c7008c01d4b098622318a546cb09151a1e6c5f14dcb834231ca6e4c34718f530663e1866296132c2460c4dc7873e0c0443d46e3805e1afa1a6c2c90dc5080e1a682029b8b066c26946658cca0d92369c30d0da52c264388b0890b70c1c353481b86a20e7c42d881b081d)))) (q (q (ReplayFast.packedGroup 6 0x1c2c1bb43c38c52189a1bcc2dd153d082e10c820b02c907ce1a0837881b7036c60088c503e5036e06d8bef10e207ca06dc1f301b63bac5a940db803629fc06d8c071b4e036c6038d0d16fa0f340f980cd181617fc33180571a5a035420b8720871b0e7c1a8842300da0c045db8ca311860f0c1c684650aea14cc58083d31ce907ce57d89fb03e52ec602b866b1a592d6e2878db293f72ec457d40db93f62fe469f8c0108323b9c5a98ecb01b62df406b8eed14fe3ba45ad4eed93f61f345fc40db9d96036c1918c7a81b73b2c63d886701aa3b2c7738b531a7e300420c89fb17f20d145f78ee901b629fa765cecb15f52d6e5ad8bee9dcf3bb4765c01714fe27ec5fc889d03e534fe6688bef13f62fe4014801b14fd30366aa8eca93f73b9c57d88c51dce2bec4fd887117dd27ee60082f1079227ec6068dbf13fb321433149fb87923b9c57d88c51a7e198c32985ff18023bbc53f86630ca63b9c57d89fb13fa21c463d8bef063e0c941788d1b05c214043b58cf108ba1d2c01287609ddf3b9c57d82f505be0d941f78eeb00ae2d4a69fcee715f60334605cd3f18153bb657d8eeb819a23146e480390d0a2fba773cbb103e525a615182c28ddf108c1ea86ee860f0cf4183896899b72c0c1a2835719b53a9e7538d7a9bdb35cc19a8c9c9bd7144c6d94de58646336a67ac3a108292ec600e8eb91761336e1628cf519b52c0e1928b029b4f33ac5fc4c0b8f86302a11bc2371b4d329e0f482370441324e08d8cd28f6b329c6494147828e1ed2234c14908d10aee0c582ba8f5b37ac3d640db9d22036a146c0d105190aa603582a883eb151c0fa4317862e2f8a6ebc3591bd92f860c78de490a30d5c4284a89819e375a2c2c585067513f654480a506262f8454480a5084e13f2746c0c31a91305615c80fe96b70d143794b0585f20e2c6da4a8996b63054544887116092a2600b8a890f362f8271ec38b0c7d344668a8a86970f38f46df4b5b96b6006c5444b5b96b63b9c5f04b5b803e2c1463d83231d1a19845ad85fd170e3bac06a8d1096b703341af8ed516b619842fe8eeb01aa035c07d8423150d3bae1af8ed500ae2d6a774c58d1abd3b9e17b879b15113b961f78a86838313ec27a81a908ba0702771c32308193246020887f1942046c03c406386b6018c2f78b82982714246484bdf83521b1c27d4a87950e1e6c5ef4833883e164c05d883282670c640994bb985ee06ac68f4b03895e336a543ca871772006c609834516053b8606688ac9cff031c4564807900e00ac0da85111be639fa581c01716052ee65ef8bb919c2304a76fc0c30d0936762098d9c9dbb107c4954bb9803e2c0c3478021177132ae3a581ba86130d3c1a08caa84070c241014ed78b263a062cc8a8c9cbb2dcc5f480d7168d382e7058122977713c45dd4cc78aa2331c22d4cd1860e3342655c3071955091e1ec8246992b0e0464a4d4d8d0e0fda68bc5ff0ca6198c740836681db03b42084833809617e42fb84130c5220cc25e422583ca345c0a141f5844a07d22dac561085616d20c1cbdb03062e9268cc1ff024d274e1db8d4c8803142454643fd88020ff419d47ad86aa1eb21b9c34f06e5273e68c8dd28147028c00f8ced1cba3b5a051c01d132e007c0f78ee106ce198c4e98edd1026028c4e749d386ce198c4cb81ef1dbe204c05189d29dc3265c28489e519da286276fc997094618d276ec997096614bc29381eb03d20afc0c5828e99db055439248138bea060402580b710252846017835505d1275676b89ac932f28444cb8cf719da26b44f48edd03d632dc0ca80d10186236c4ea89fe9dbb27a465b8c7701a227740bb89fe9daf005c4c54ced99ee265c5088ed719d93b6e0f481ef00f13b5e76b89e899db00744ee4a11932e284400f8cec9db30bdc4bf4e9183d207bc7484ced99ca33b476bc1e9187b063c0aa844d0251126e180846709352846508801b130907b602281ed03de0b1c61e4a11932e3724508801f19db00844d04a1183da07a42268cec932f28444cb879b13e93b563cd8038851b07ac0f481910519284667b801b142102b60f581ef018602b247bc90111ee095c484428d857e0a326a2c1931a891a5e34b86309da70d0c22584ca93ab09044ea4c5b98b637fa768c1eb03d223d647a88ff04be2442308c0430c213b3e1c58d689d8f06347634ecd831a3ad2765c6611af53b260c78ec68e4b07b40f487249d8f054c7424ccf999e262c17a8a06999f0bdc6674cf783d207bc67b4903920623e412b890a9d8b064c0aa844d1bca0a240944e018d3619dc25c83e508660e0416b424780d6091c7004e138312384a761c17b09713b062198d090d4d3afe72b84130cd21df275ece090cc13aee747817d15013ae62298eb7871636ee18682d688af115c6dd4e5f82aa114c72f4e8f82aa3a3a75ac1551d093ace20883a9082932462c98c909d63114c186849c916322c46dc46958d2a1a7422843858686112c28a8db9070a10826dcc343061a36e2757c17704820c0a308c2c50c213ab619580b49bb312946ec4eab82f6060456f4ea98f06043c3cb4ea78d3a3952752c509166539f6283850516611a8625286a08d6b037473e45258a4a1ad2751c56b077d0a3e2cf828e932314a44c84ea1819e07fc14648c1919623042e688ce9d3f02fc05d8b869d3b0a1403e4e73819e) (q (ReplayFast.packedGroup 6 0x141c6ea41cb8076009471b419799ee06840cb898b1c82005c4d641c3894a10a20d0ce41003e0a340cbc79b0159061e64286528227054c40f40ad830e265c25980ad138e00e44f481a110e22692056c197130a02b400d89e8815b02b410a8217032e015401a89850c221ec2056c197130a061c4f8811313b202b417b8eb913d106860cb8208815b02b40cb87b1130902b60c389f1132e07b425e818713e2271c0cb8d1f06ce070c3308ee70bfa27cc627805713a203540564197822627640ad872513d23b6c06688ee8227065c08981090396265c34284b30341072e01089e8832f00744d241138226065c00e8c731349065e4fa81090a62149c22d89e9086a05ec4704187814636ca055c0f500c1028e055811313ea028c0ba818713b206040bf89a514e2065c2428e84830f02ac08989f502f6028a089c4b3132d02ae28a89970226028c0ba8e410156072c0c3818913b5072e4d08185135102ae15f80aa8227028c0ba8eb48147265c67b80a2815714bc29381eb03d20a3a051c2e90156145c3cd81130146072c1858a0b1432333c34a430b8f360c2c1788e7886171e6c1858d5d13250c2e010869513c9072e503802113c1028e17480ab014612cc297852703d607a469481cf03960a3c259852f0a4e07ac0f485a112ba276c01089fe85d302ac7668ced0f36275400f828d803625fa051c0ab0a2e028c4e68ce70225028e720850101560ba414689970226028c1858e55082619a400e83671db226b2185c2e9051a044c4cb80ab0a02028c21a801d1359028e051801f12fe2ee44ce428d85d2044c055828d19da27944c1830b002e2682185c997061610cc20f8ea68617085410b861110ee00d2146c01d05d2265c08980ab06160c5c1468685018621dc2198e550d360d244e481d913890d26089899705f61a9c2198e550d36188c41d43178a02044c174830b132e12844ce82fb1382322c2ff86630d46015c6bd80d5082e107440d89b68617085410b80350c2200644bf40a3935a028c4ee42e98f3602aa089c0ab1cea0ba44cc816102250ba673a82e9002e26f2174ce7501560a345028997096614bc29381eb03d2287c2d0859511ce23f448381d504ae3b42089ce750226287405582e913c6207c0108a1485d3028c76389bc8227145c055c113191a39d410a8213061632342898e75191a044c17489a5130a02ac00c89d8815727d41a0834f008a14c42978215042622ec0de84b11a92279c0328377016e0f1c0558d7713a10c2e0de8d9285d3044c64683170413005c4c24113991a044c10482e9130a0c2c1a487b1802e26921a4c43313ea381c4ec843510b627a2185c9c71cea27e410489f5094214040e180591a0217fa174ce75038639d44fc8209138e044c646850113ea128417489e906161a6c25c8433086a381c4ec430b83d607bc2fe8d5500ba0f1c06a80b5079a2742174c9f5061610cc41584a11a0108262898c8c838727e40d589c6822739d408989f8832f065c6f841139cea323423c8485091e144c1048dbd03d2044c1a482e91a62070c0cb8eca83873bc44fa41139cea323423c8485091e144c104815b1b7a085410981c3042a085c01a81ef138e27a44f689851d960bcc0d580430f62044c4ad48ef803e2692104c2150412059418582130a5e16dc0e189f913b227a44fa8435126223bc27189349de713142de88289de3036c2978527042608240f581e9058616844f385951b4e3b42777c7111ddb17243844eeb81a21a12773c215042e261400d89e90c22371c01a4ecb934a007c4f44e758a1e1444646c5011919068606881a0991b265c06d89f10b26107c1b48663067232326d3c8fd04ae241a6cec41f01b5102620482b10122146c29683a685a70bec43d8325095e0b4c16a837d089d361614e80850f8d101620285869aeb06045774d538b1e0d3269fc23107292bee57d859315ed118e24e849908c61462269c3210666134a68dc02d00c1090e14c824290470ca44114927814a2a0417a8c0e91af29c405f80bd1599235618f83230821234e46a892711ae0fb446947438e862a1a493c3ef07e2249a66bc1bb19ae06f2217c42f060211b2688c1030245248e2b2856909312356497892307ea2352200c4fd08020292684c44d0939336e2c984fc8ea3165c3a884fc9947159c1528e44992305fc57e4ba3853e0932576cbed0a0a2f9a53fc2310c3d29c65388bdb174629fa538cba314e221c400b8aec974733c40ad8c6915da00745d14c798086336a634c0cd009a302e18c8773808221fc3b98c90980f0c6471b4c01895e0cea2acc55900f92fe654686df8b261b7a5f7c5ab15192df62fe863b00ae0f1c6a94b538336048a53fc01b14e1136626c82e093f71d2c68e498980ae0b7c1f78364930f046c11b46279b3a12ea25ec50901b50c26022835b18d1031e38580c71aea0c2453080211501031e25180c7097a2a046918a61130e189c0d48ddb1b09261e311869b1311031e46284a3097a031c403c02114c1031e45683cd018e294225ec63b0d3619643318987014a201c5418ce509fa2624530868f1a46063418f8a81097a0bc468d8d109313339427e80a502f6008454083451a121a9c21984010971201e32b85e71a5206a40b78ee114c205ec385cce509f9189e63c8c72897b26244c38505100e2a2a232c4a3097a1b6c0b84377869e) (ReplayFast.packedGroup 6 0x6ac12087aa84e70b1437486e50dc2095c5ed420b82b60b141638513098a123c37486d90dca1bb40b3c259124d05962268333064204c6265848d138100ee01e88ef06660cc419082c505920b1c36a823902ce281409882c3043a084c152829f0b1e10fc2658513091e12344d0803b02b6046c493870d0dca097c370403b800e00ec105413193fe004436a8167140a09cc198827f016606640ba803d058a27a45b98131141a2fb40b289e7168d059625281ab071e1eac0508732826308e415081310376059465286fa941b0ccc19083290a1613e423984ca93ff00f44ff4a0586660c84268848509a5059e36a8239007a059c50282c29417028c503c9eb0cb1281616289f513ff0b144f549f986660c842468489099d059e01e82cb058a0ca4163821905420a9414f816719f611b4382895d17d927c638287090b8a1c420b3c2c50a16131423c81670f321e9c4f8878082cf1b740b386e493eb27a432c49f3884634724f8c4e317d927b62ea85db10f9279e003832918d5279615786fa93bf083463a49dd8ef6170c3bf49db858a09ac5d28891021e1dea4ecc567138b15f41a6418383062bba4e0c70d0e12175437449a1908221142de88488f8b1f143d746658cca1dea38ac4890241071e0e3889a8ccb1d8c2ea8776838f22642ea881c832b202442085d5108900f647783330642280428a803d032a065c38a419586660c840c984d1058a15942b389df134206544cc88ab11461724410419583260c84162828300a605e44d7403d8a2a23bc1998331058a0ca4732803d0aca159c5068d57142e141c45588a30b56171c2e48a0f10f2208407a86c2807b0b1473289d9007a3394586403d93b21454199832111de276c0ca81c709961c1416282c71616001c33289d1090e122401e8a2b05ea1bb2332c2c50a0e2c4c1998329039213e4238897e838f0b144ec82c711de276c0ca8b0b15fa0ccc1908a0115be065c28a8329098e107c4ee85071626071c0e481d119f613e4662845d0a92127417782e10caa19920e3c2c515fa2b7c0ba83330652278c4e089e509f609e40e389c50ec6043c40c49e5802215f445a807c93c723bc65e8cd313c315f44cc49c191de27043e749dd82ea23bc44589dd1042278445185c9115615f43638cbd138a1f624f0ccd30a921f641a68583138927760e884ad0eea043c3ec49db832e1454199832114020b2426784d1087e160c4ed89dd0f3a1fe412c825d104212b43ec49dd86660c8428a84d10592133c21f857d14020b14194850713ba0c5423889d500a205dc56f49dd858a339458949db858a339457e49d9803a0ccc1908a01058a1e6c00b8a6293ab0ccc19082c9099e26842be843e93a3260c45388a30baa20824e6c9cd10fa22042e88878939b273445385dd115d27362eb85d31145272641a88450bae20f24e3c849108a16fc41e49c591de095c3c287f90b9a177c4028da10ff927062e685df0fca36843ee49b78afa26a64cc88ab0b92228a4d2c7d50b9e1f924d0c7a70f3a17143d04999933217342ef88b2933b26742e685d9116d267645585c3114d266641685c51049261601b872a9307260c41485d11049260e2ef85d9115d25fe38485d10e19257638084db0e21197e32f878904ba1f3a32fc25904ae1e0a10fc569043a087c2b3865e92b70c84028827f009d24d6009844d16a524c60958d850c3a050247ec419176123be16288ef11fa2a644708017162923f63cd80da8e2b0ccc19081930e2923be1908c7b01b61e6c00f801b146d239e00f8b2691c30c8463d48bb86b201141e98c009127046400a48778352216e62d80588f6303140f7c0e11a6901ce0f78073088912fe03e87b119a50fa66b486a7070210cc25f83e8908f0bec43d482b803e28923aac57d0ea9207e13e8235039e32ba3e2c7c50baa1f02076c3d506b203b2305c53b07290e0e04282970f8d026e1bd809b0c160e0a102c08704091e3614389868c1b158c1038675072d162e20d8419173d0cbe050832e86fb183404c42258a8a043c1124375846a09ec161413989ea04e427d436f852a04ac1148cc2862b129c28584f481230f141de85710b1500a618a8427103e01041ba80a3012231bc014836f0f1a00ea048c427062a0dd402083370122109c18a83750146010440f848d078a0df43e683a701d6072a1b7c42706de0dd410d80ff054a0cdc415837d091a0f12415c3a71aca104240fc56b1c510dbe195832306dd206e6598d7e902702fc5288a4f003e294c72f801d1499202e2b5856905c91ec674e807a8e4b08d411c81248e2b1964268468d89463b0a0cec659033a134a342c6590332134a32cc59b0b3a0d32321c3c90b26202a30dc17917b913ae09784e30d110cbe14c832f01b2186c32142eb8b561e94275831b08ba0fdc1c882ea893f19e432c849f07cd199e3338c7b068a006c5d946678f362982308c6290cce36fa2d0c1ab02f6338a298c51102c21e4c0e5452f830206ac6328cee8a4f01ac409451798b20374060832b108d12c62bc824282cb08e409881648877114c6dd43638e0e0d8a214c4a302fe1c521bbc59b0a650d26635802b03ba37cc17f4317845a14ec6908c9905210c2e156889285d3048c669428f86f60e0a049c3d308150236049808c851b09f416142158222150c0fa843b0d1a18c204dc087013508262cc8e5683db))) (q (q (ReplayFast.packedGroup 6 0x2d42c7420b858a00f44f589e9007604fc477844d174a082c32c84c1098e2f6c0bb89d5090e09643c5420b86e2082a224c82911de274441084710bae20741eec81505ba0ec44084371807a00ec09f825884170b1401e844d174a112404f88ef05960b240ca8371108a082c24084c313421e2c65d87e904c605e45ed85f115dd082e477809f007a06541b8833306420044268883d138e272410583dd076a09fc03d4371858a00f4164844911de0ccc19082cb0022121c24184d10416228c45385bd11560a9465d83750ff21f6412f8bdb04fe01e2105c97f11dd06564048195090e274204fc03b027e00f447782b3013e082c12c819509b627442ec848710890966162832905de09641b88be684b30b141638be505ea096226dc19513a2121c41e4195890612040ca420b858a00f404f83330642082c6e28aef002e00ec09f82c5007a096611b8a7284170b1401e88ef013e134c199832109961404285819d17b600ec09f83310022276c12c84db19a6138c4578881041618e43638801016a09045b944e391de175412d87330d8e1ff226dc8ef0fc2170c12d87e50d8e1f2a12cc5db04b2334c3f0419d858a27ac4f4819d0d0a10de577842b803a2e921ffc98510890e5e13988b70b9e2202139c5db0b86221212cc5db0bc222ba098c9ed115e1784440409f807a23bc162809f026207a42aa827313d60d342be8583072e2f6c12c87fd0b9220121cbc2b313320e5c3d084c511450e5e2e4820b0f4d09ce0f482c5140d08de0038c9e826300ec09f8131007a0b1410acba5058a004403c80cd033f0074577409f807a159401d813f058a001c04f81e90cb2334c0c1c8a9126a29cc00b8aee82cf2fa46868b72813f027c0b3413180261134092409f8a92159401d813f096623bc162800706520b1c1da83b706da00fc4cb8659069a138c2be89a50262173c402809f109104c616282c7106a1fc404fc257124d00ee01e84b311de04c40c1819f007615942a4823704e60ed41d683b7132e19641a684e30afa269410a809f0ed90856162847d042a2f6a139c167046f15242b2801303d219641a68cd30afa113411b82e90efe13142e68774846f324c4fc421584ae19943f487f505ba1fb20b3c01100f9027e2f185cf0eea349c3bf403b833e060c09884b311de0ccc19082cb058e09cc01d8d2718a20abc2678495092634743c683eb013e08b42f085df10f231741ff875310ca022430f83b310a5027e1f5888f114622643ee85e30856151443e843718ba0ffc345875710d2323c1d9809f10ad00ee139819f030604c401d803d096623bc16582c5058e26641cb80a30a16144c26287db09b61ddc44787a1113222cc247842b0b9e210443e85390cb2199416e886907521c9c42b82150fba32f411b858302b6059c3fe4539858a0b1c2b58a0905ba21a226dc22d0b92225444f85390856358421b439786660c84267820b114509ce0cf8183007623bc26089a9030612cc16485670afa265c21f419f830604c401d803d11de0ccc19082c505921d8c0cf89f904e6159c693857d099e27a421f4273904a12cc4cc8821098211e440c881d0a7210ac21b867f0d6614e41ca82330e2d067e01d8763030623bc1628329058e1314410819f133220b4248847d0b96202418a881d102a136c1d88c2b05ba20420cfc03b03061d8c3c687cf098e20642a2813109660b2c163856718a215f440e842b086e19fc359857b104a15244cb834c830704c401d84b311de197c502818313a2142c242848f08f206540e386fb104a09cc40c8829033e369429f842b0ba61d1c1f58437102a1a2c1ff8c8f10220b7404483968df723bc01d865f0306260c50286fb04161cce45985c3115d1bee01e81310cbe23bc01d818313a2142c4f24665858a0b1c5f2465f826200ec25988ef05960b1c3b1877b0cca27742ec85db18a21dd43b687710a16122c24086391b4a1d943b7873f07d60ffc29f842b0ed210dc16e80890d16323c1cb4131807600f447782c5000e0ca409887630eba1bec3bd89dd0bb2176c3ba876d0a1618e432f46fb91de00f401d81310ec61bec2b282c50a921ccc3ba85cd0efe27a44e2473391de00f401d81310ec61bec2b282c50026028c26284c10cb21d6c1748bdb04ce1d7a37dc75d0ec60b1400383290cca1ddc2f085c90bbe1db43bf877518ba142c32fc06702c9138e2c18e9884e720944cc882d1de62082105c5d50b9222dc26288aa826300ec477813104161ebc13981830f8909ce47782730f92159c19983290cb2084c05187e30f7a13e42ef847d0f8109ce2e685c90f7a12343e0420b826200ec01e88ef058a082c27182730aca27d2271c03d058a159c4fa4273858a26641398821105a028c28584790cb220742718a1684e70b144cc82730b92282c4514273858a282c455420b807600f447782c5000e0ca4506818302ca019c0cf81eb115e17842e488810c7222da0f5c8ef13da17542e186391165067e4778829104a16f42e9882d0c7220520c1c3330642123424484ca82cb2fb40d58b46826304c4477803d00762384162819f030627e450287890f4208dc2e487a70d8e1e1432f8bda826300ec0b2844d11de0ccc19081310d8e07ac47780130c9e160c10e834d197a152409384c513e1059601d803d11de059422683330642082c267898704e5163e5a38bed16e6) (ReplayFast.packedGroup 6 0x2c04b88290a460a24145809b0242049c2a884850912167c4f088208137027c04b88290076148c14584ef0f11025e16288ef0076025c0d2810b0ea2027c088809b1032047c3b1810f021a02d208fc48d08fa1244410881d1012175c1ee40b58f120a143e7409791de00ec1628591013e047c477803b058a025c3a8801309021234705409791de00ec08582c50ea2164404f88210bae20541d8881103fe027c4778013012e065440484910249025e009844905ba049423e881c80171b3401d88ef058a002c3a88097050a050405a818b1951050647785d50e1102d616288ef0076069408585db0bb2026c05a887911161f641d88865021e05043ba41a58b262f0a0a0c3b908fa20f416e889682170b1416385931851025e47785d90076025c0888141091a026c3ce888b021612dc0d287d8828300ec04d82c5016a1dd43ce888b096e04345e140b5807623bc16280b4822323bc2c8809f00760b1408f4097858a23bc01d87510bb617642c8809f0026025c70584db0222047e05a89d08223004c1628007058e1354238877510f2225c1d8872311522194065c037151d025e16288ef00760554654400b8d9a027c01d88ef0026002c386852305120a2c04b80cb024e154424289b70b3d032e01d852305160a2412a88ef058a032c0c187a10f0617842e487950f4e317465687410aa61e3c18b8712819700ec0688522812f1c34366803b0a460a2c009828904aa002c47782c50242331c04b8013024213ba04bc7a10f061d6c11685c90bbe14f41b887a70f3a079469386310f0216946d5400b8d9a002c065809702220a146694111812e23bc0088111091a229c2f18881076a12fa088c7e10076026c44885450ef6043c3958111075a21ac04383b707fe34aa088c011097d026e16582c50221025e47782cb058a0b240038097023e12242a587e10ef61204243899d1976200412b83ff007e2a040c58a72812f04240098891012e1f840928545013622041da88590e5607d4319866f07620a3c435409b91de178c24688a6812f0424477811b0ef601dc395822910b2150c04d88810bc6229c245847507fe226c04b860f1a6d026e39583b907620ffc04d886a8197002c01d82c500261e8c06581411122048c2468155114e12d45f54141821223bc16582c9091211c42a584810ef6226c4ce88a7045204b42b08cbb0bc6050440088810c3a079c14983b10f8e1cac043886a8197002c3d186cd00760b2c162810b019604462a5845a82170b142638cd28197002c44887a30d9a00ec16287e104ce04442778bb280171b3401d88ef058a004c29185490b3e160c144828b03a2042c09380cb0016131c3cb400b85120a2c00985490216049c162800b098e1e0a005c5cd05120a2c00985490216049c12a82230a8a0694277879d0f0a12343ad837103ca128c31684bb00161a7c14d86291aa113be16284c781a2060a0d2c2c503a62f0c088879c81971b3401d852305120a2c00985490216049c2cf857d058a1e9c3f280cb112a12d40d2410b85960b1422d84891ba1032e2a4803b0b3e15f4366852305121f9414587a7002615b447782c50bca22ac36281d3091a19e426a877f1d56042c0658d5116d907462a4803b0b3e004c291828b0afa23bc16285e30b9e1e9c45581d3091a13540688eaa834f152465640b58b26074a04fc09f09de03dc263803b11de0b1429187510e75027e26384ef01ee004404f82a5016a0b0c11a8078816b13bc07b8011066203d405784c7013e093c190804f00760b1405a80ab0db21b9436e86d10d9607440d381e701421b5408489d7045e24c205ac4ef01ee131c190804f00760b140e480b4813f131c01d852309de03dc00884c7013e00ec47782c50ea2229c45b85c500f60ed445744ef8a2613bc263809f007623bc16285230ea2229c44085cb116d144e04f84c7007623bc29189cc89df131c01d875511de0b143a8870c898f131c13d827f0339131e02882bf00761b6416284c59aea2faa0c1ceab030509661998329042b0a8474141a582222f0a04fc03b034a014410a82bf0db20b1404f4215834a014401d82c5016901461908050834b08540ea803b064231ec0d2421580760b140e988ef0502164c386420b880614d20cec01100f1060e5888179178502d636c80ab9b360604648409f9aea074a033c007065202aa01ec2cb058e13bc3ed403b813e00f447782c50416060c01d8829033a165c5ed403b807a082c0ce82c5007a0ccc10583210306132c285833100222f6c01d82a105460a7c4f380b48077082c0c184d3007a0b1419983210996019c01d850b06ea0b0c10681bd13ce05943dc810f0f51019e162803d0666082c19081830996144c5f3850b0a02134c01d813f0026001c1948ba50332049410a872506ea096465782a300ce2d1c261c1651a3d085601e82c5174a0b1401e88ef0416060c269819917b6027c2cb88288307082c162803d13d627a404f803b027e001c32c82151032130c2628821098e060c5d244e3802e29ca263c109021e278c3e744c3903204fc162801302461e240868ba4842b082c01d813f007a0b140098215098a048c5d284ad06e33aa4085810d0fad0856162803d13d227ac32c820b042a0b0c152829f06e108561628013046a1c9410a4371858a2f6c1998331000e0ca400882c3195e0a8c27d8067016b)) (q (ReplayFast.packedGroup 6 0x52a028cec90fed00ee01d870c807b1bf437682cf0de100ee01e86e9010a00ec07b83b5034a1b3201dc08500760cc41648329058e014410d8213054a0a8c14f8087056e221440287590822153c1d387e510de097c77240518132021411d82c30022026c028827f06ea01e2028c0cf010a026424084d300a2004c24681230f6a1e541ef873081370264042823b058602d402888ef01960ccc19084d10f6a07fc04d40cb8f2a175c3ce40b58132021411d82c304fe0dd40ce409991de00ec04c810b0016068415f82b9010a08ec2b280cb0b6e16ec088814d132202d419983210026001c26884cb039211c409e411186620ca40728dae81970264042833306420ca406581c909f211c426582bf0169032e04c82bf0195042e45585d71109032e199832109a202d6477859719b5026600581a1057e0ae4042823b0aca004c0038011090207540e781d702460ba404c80f108ea04f41108095075a01f204cc0111941021601e86e911de1c242e9803b0026001c00886f711de174c04f80b70662004407a80af0da21c44365808501321b92042c085054a23bc2e8870503ce15e4132829904860cbc32083eb0aba388469284f10e0204bc36e409f813e03dc366409f8026001c00886f681330a94129403b91de00ec38685bd0e11021e1998331043a0a7c6a9403b91de00ec0438099013e16fc2e08878813f229c2e58880810f122c2408087112216a40058331000e0ca41638845059e21640658475091a0eb4440889b0ef600fc1ff886b08160fb416e8a9a810f120401d88ef0b82021c04c8872810f122c47785c10b52157c198800706520b1c04f80b5019621341d6871d091a217c20584750eda00fc0438875006e08bc16e812d1afa263c54d86990b5a18f2065c03b01330ed404c40b5906a0ed4417409f91de170401d800b07020b3c41a80998022155a01dc5a9007a002c4778829007616fc1da8821101a12041dc8819059e202201ec00b11de0acc01e85a90b8600ec08f899d07720ed4240884510b20b3c448403d8e1a23bc16582c70bb602640a080b5007a1cdc1cb820118a22eec24088750b1221cc24687f10eda096c114812d091620d4065871d006e089403b87d4807b02d40a0800b076a042c04f83b9007a05141d882af09e22eec31c85bb0aee16241f5848d0222048414b812b0ece213c38d884b024a1faa095c2cf0ede221c38f88610fe60496114812d010e0b740f3860c82231d9441788370e3220c43f48839045204b42a080870ac60dec0f382930a3d027e08588ef0bb2002c04f8124821723bc2ec82b305960b24244854b08e212044ce88530eea1c8c44b83b1197608a42b0812d10ca1fe41bd808703ce0a4c103867503e20b7426d40b5828223bc2ec800b022204ac1da80b5021626741dc84810289042e47785d900160ccc19483b1041618e40858577077204c4238848109f104c626b8131107a1d94417883710621fa4276854106f6079c2da88388263027c2768195059e1ee43b788870e3e218409887f2832b1ecc3b3884f0e36212c3f581318ac200dc0438130816b0ee424680b5107905164248895059e2172095c8ef0bb60b1c1cb82010f6e102442f848d11de08043b68229025611d4240848b10ea21cc41a82dd08c21c7434c8621028904460a088ef0bb6044410087b70e9a12343b688ef04020e5c16582c908ea122c43a88350ac2032c2a6871d1976021401b87f10263079c1b741118222050447785d905960b244ce87bd0ea60ed41d8829510a621942b18131111612242a58775197608a409587230ff2079c12d83830c9104c647785d900160b3c092c3b9107904863a782cf0e91044636e86d102820ee437686cb010a12340f486d4813323bc2ed85d50566004405b826d01322744098811f024201e4393807b024a08ac3fe81e7052606543ab82b103d60ea42018d2509e221a40e387d10221065604284b106fa190204cc0b711de0b2c16480110ab601ec1da83b7075a0e5c100871d066e217c65d847504561db42b180870fe221d4096809903ce0a4c21641118f8a021c09785ec82170ac462a40cb801623bc100884d09020b3c43940b580161224246809f91160b3c429403b872e20b441485c11029002e05a8195001602dc04f803b11de0c8416280cb0a460a1c029811103fe060c0e887890b9e1e52065c1a711de032c0858195133a12344ee847509160b1400382c7116e211444d85cf11020ec401f83ff151e21aa0d3c8ef0196042c0f282728217032c04f88ef105a20a42e081e51029032e005809f0216032c41481e507be2052085c1950076069a065c195001602dc01d88ef058a001c00882c703ca08042468475091600fc03d83ad02161cac43588450ef6032c44d42018402229c2f18880840317642ed88788217176c085885f106a0b7443a41e98256210a0f2c195001602dc0e8c0110dfd06961f086f0832b23bc04b809f1381049616582c9049e080465d412186620044059820b015d047e39985d50b9222da04bc097016a00ec00580b7013e23bc19082c50a460a1c0ff811100a6060c2e48788822307a42aa89d906420b1414381ff00a6060c3d3410d8ace15f4051834c816b002c05b819c812f002c05b803b06420b14291819d050e07fc02980968137004c38a8126812f060c3d0400b8d9a027c01d88ef0026) (ReplayFast.packedGroup 6 0x324594428d85e22bba064c3d506ae105465a80c90d8d0a1617a8cc88507337411f8d3a84ff0bc417a8a9484170f4c257820a84db09b456241cf8cc2073a139c3690a122c52129c25314c509b637585fd0cc207b45984269840e2b22132cae918a62b9212fc509146d09662848bc684ab14245b342538f362e92127cbc11daa2d0a121cb451daa2f0a104c185041108f64388bea846f07b458a423383da2a62118c35717d108be1ab8d5718ce082a020c30f008108b60be804a823b17f433081ec80830e2c21c804110fe047403e422b81aa06a44284229861a33841c58eb7184233c418f832510fe0094013848508e601f46ab874b194d089e25e8368800f001c4494225800e22ea045c0070115088e003830a811b001c046421d800e0c2210bc00707f9084e0038df4841f001c2bf4117800e045a105c007067500560038014840f114434e81ec840b0c3c60d4201833235c20fac071088907c60bb883a83d7327420f86611a59004620f801083d3142420f8d0483cf0f241b141e59d7a37020ebc6eb0cd637020e8c36b01b5073e0f680da839b356433041c981ae23f20e3c1ed0b2e107c32340a7911a029a0dbc3c908320f9a0d3c2ef1c0106864fd8314833b0f3430b41958a1216546c4877c828f15a4737414582ee339a0a1c5fd0ca2016470d8dd2825704ac5f0413f81b20f2c30c8673072504ee0ba8ce6819734240658494826f02fc31b412d8742024a095c35b0a16129c61e81b509f615f47478cbc824f001c0358014824b03046d841219b06037419583d516420f641eb83c7066a0c8c4d989b5164e048459285ab024a049c68d806100562bcc21f85150362133c21084cb029a08840e48cbd0479049e0d48b25164e2c8c2818787190a1a8a092c0dd06560192090cd8301ba1d14579411f9c6a1e92087c19517e20bdc53a410d9b62219c1ec8ba282170a8410682350472333466b4097800e04dc09d801480ef001c2c385850a3500f66df8be880770bd464340139ae6356a008cd2d1a060b82005c00b05e20bdc54d400b807a30fa003c0070022004c00586f1000e028c01d855313b201dc77788ee80270ed4093400b812e004408583b1021a004c1c08077001623bc37e8145059e1724420410d802200ec16482c70afa0ad2009c07711de3bb4003803b0aa2004a085c0970702001c00881270781025e03b801107720ebc04b822b045a1c9a04bc03b012e042c2a886fc821701dc00388ef02161724241888e8217001c051803b13b2120c44a4097800e028c01d810b0e12043404b89d8821b23bc03b85c90e21042e384854300ee001c01d83950d661aec62f8cc10fa636b412a826902161cd409087908217001c01d82050e5e1c4a003c8ef0022001c01d86e90e0a042c2ef87090a92276410989f2821723bc00386e90e0a1734388409f8aca3a8a04dc57d1d31004600888ee80cf09045bb4011800e019c37480110df1019e01d854900ce1be204bc5550dc101de00386e880cf001c374803b0bc6173c3828013821a1c42008c5e10e11001e009806700ee08d41618013007601dc11a81250e22019c00386f100221b34190804f06620b2419482c704360a8c1548eb30da20e9c0a386f480ef00440ce40678076004413e819c8027004401d83330642067413e84ad1402148a008c011002500f61798aa2802700ec14180b7000e1bc404f870511de172c45a857d0e21004607880f700760a0c05b800706620ca4378809f0da222d403b85830afa1b8439786e50e22104436c83f104ba2a1a003c06700760b2c00982c9000e0044477803d0ace15f404d810b0dee043c38280970bba14cc2a48708821f135c01d857d0ace0b2c16480a309da14cc38085510a92155437e87090dc217a4708857a821700ec01e8c5d0da21f7c37a8089054a34741f5857d0ace019c16582c9012e14cc2a48a7f0e11025e0d0800a807b002c4778067027e0e041998329058e1c4404b86f902161c142e28709046e0ee41d886cb007a1bb437a803708e213d4380895d06f1042e1c080970df2019c01d82cb058a049c3848231021e1544260845b090611bc08486ed0e02042c09686b90b4a050c01b86ca821f0e0404b86f900161bf401e810f0dba047c27584770e01047e1c081270e121a44358811f0d95043e1c081270e12019c29d813f0076207c370810f0d9607d46658e48824f002c24083b90079025e00588ef0b8e172c38487050902122c01e4067870200ec36a806701361c4404b870511de002c2e287090922122401e4097890a002c247803c80cf1b5401d8097014611e424688ef0e12019c09389d880cf1c4441185c7039a019c37c40978daa0e0401d8333065204ac27a847d08e611fc01e80968257096401d8333000e0ca468e800b1a0e073427c847308fe00f2093c03b0aaa154429081d708f2028c009809b0e7a349c26b825512b60a0432c81270f6a1e643c187810f2e089c097812b0d2e1a220cac2f3032906962828af8832b0bc453b410f8daa1b8408786fc829700e45768bea828f0fd43a1414183562d2a09ecb4705e22d2a098cedb183d021e10b80868257151c1484125854a0a32063c79b018d0486145872e823f08cc305411188a615ba085c53b1a7d032e09b842e805b00b40a340b5836e11a204dc2a50fc50266743839a810f083c1d240859d22))))) (q (q (q (ReplayFast.packedGroup 6 0xb2a0f5c35703d628da174c1971a290b765c38a3485970b2c12980ad05a3009c3cd8a2b16b228ca165c0ad04a6009c3cd817b094628dc20f82b78a12164c313425f84be093a129c01f003a094c05682b7002e1e6c53482d103021e6c75b8d0d086629bc4198a4c856f02b400b82b70f360b4215bc79b071618fc5378a4d0a12164c15b4253803a005c12942a188320f24150419f8a22067a0dac0bb1c7a204a0b0c511032e05847438530833f06d40a381e0815b009c056819f00422b72164ce1d1a85067e00f80ad804e02b40cf82c915ba0b2c00c8a268597009c57c8cd515ee2b7461185a115710b2605682c9003a2eba164c2c9033e007466a8bad184614bc59e424f904e231a0d1c63b0ca213620cfcba5004e067a056c2cb0346093c27180ad13d6312c5a342cb8346093c16542d196b229aa165c2c91846007459e42c9803a005c52f41a3849e009c5778027061a2ae40d18c8115ed068e0138c23144e0bd418684b305922bd421187b5034636744b542c985ea0a42162ccd518462b12157c02715ce129c66a850b0792106451282a105ea1842127c2af049e10ac66a82c5003a036c284841f0b260da433186610cf217f44368def00ae0c8c5b580d510cd0b1e05f8e70858b00745d642b781760742157c24f004e2bbc15b8af504570d5c0138cd515ee0c444d380ad06be2c0c2118afb01b6142420f83690cd2198432e85fd0456015c2d485b30b5e03542f282af012215b46d784410ec2118a15bc02719aa2bdc15ac3c901b6142460c8d7e845717f432880590456015a157c32307a2113c33642a18686112c7698c9505a10a5e1c48db881230e240484293804e2bba127c24f004e289c00e8a5e84ff009c513424f802e00640138adc848710745f4423d8b6613ea113c41f153107461e484190c8e35fa06cc5fd0ca203620e6cd151719072e7758dca825f07346df40d980ae016417082df053a04bc04480d908be18620a5cde7069100f62518882804f00f4113887118f60d1c01382ef05e21de45f54027844e31ec1a38325063e21c401e8997029603340e58a13004e312c5b14027804e07420e5c22718f60c9418f803d029603340e58c7b068e0d7c4388cf102b6008412141cb932e009c3308ddf1a5a140420b8d570382040415283190395089e01e80cd044e32dc438827f007a089c43880cd196e3b8411e8a9500322f0a11ec01b007a265c113814b0a2231ec192831f1aae07840668cb7149232743308ab11a59089e01e822700360a4a113c14b044e35e411e824f14e50a165498d0d14a5093e00c8ba4847b3074113c03d047907463308d9106c9065610585a2807b06543cd803d019a06540268c7b02960744177877310fe01e413d8da90202035420b80570bfa198411341d1864a0c7c0e88661004f17f43288c9d00ae01641708d8101aa06a422e8003004a009c07c84ff194601e201ec4b306be00f401c82f1019a065402688710946302c70281d10cc6353c14280211a1a093a142ccff00422cd201ec19510e20d7c01e82ef17c604f201ec871019a3b6c01e814a832b052c16d80cd06be0a142888ee118f6362c438804d063e0c8c1928195052e0bc417a8cbf124e216c6fe81a914a613ec3638cdc852f31ec1928323063e21c46c58ee1193a070433086c706ce0dac66e82970042199c00d829b9bfa293214bc35f096610046fe8b92832b065c2888d5703c206545208021147506560cb85111aae07840ba801b16aa128c0ca8b66850b21c414288710536128c14b828314f10a5e2518d0d052e293a14dc01b09460a6c1418be88537128c6868b73052f0f340f480da807b03345a389eb06b6360c03184a316e637e467f80e90cc600f2148c4a3050734e46df420b86ae082a0a5c28302960a4463d83470f363022148c14b05060a446e48aae82970a0c14880cd02963b8465b8d8b09fa1e6c535829514b6360c0a28a4882970a0c4388c7b068e052c1788bea829731ec1a380cd10e20a0c0a58beb052e06fc37581ab0bfe17f445e8c850cc20f6c696429798f60d1c5a7414b868e360c0a542939b9229ea141c2931dc20a0c14882970f360084536429790e21e6c54b4293850612cc14880cd06be21c476d829705260bc45f64297807231ec54b8a17063e1cb43648163029e2e0a149c87105220a0c1498a7d00422ebc63d8323019a38144548a710006009c6fe87bf0b4e2dea149cb5106be2bb4261428385220334282887105063b846c5804d02ea0a4c34d84131c1219a46ef8dc11af635fc17784170ef21c8452980e115250a4e25085051caa12ec2cc80c70cce10d42d08b5485070a4443880cd05060bbc178829705262f8c0268175040e2a6214bc0cd02760132149c35f02790a0e43884b306be07940eb82831b0600e45b942839b82198c31281e5019a2cdc63d804d064605d41414291819a0a4443882931b1601340ba829705350a7e60b8dfd17210a6e770801b053300645e242978a0a3afc1038e808527372414888710526006c5f6429385ea0d7c1498d83007207945b9429385ea075c00d8b468523372417a899710e20a441498d830296362c27e8d15052a2e1c5d04295817a06720a5c35f0072052c5c78367079a27f2149c0cd05263b84026817519ce00645a2429380362faa148cdc918123b8400c8bd8851f066469740c995ae) (q (ReplayFast.packedGroup 6 0x1df41b285010a12105c596835702aa044c2ff865300b2015c16f82e1035203541c8845d0b7213e2089c44306ae270c20b84a30f8633fc1e38adb003603846a18b1508220e6475885af1c8d0366064808f00260bd4039802d09ae128c331866119fe0362064c08f00260bd40398011005a009c25180c915860d5c2118ac90a12107c1b58d050cc20f3432882c91569032626b8cfd061502be2848308811f004c17a808e802700440cb802d05b602b4013835f015e004c1778e5b190e2604518843b06ae108c221851102aa3ac41d68093871216bc049401380221e6c05780c900e600b40138a31146e128c1ab84230a1207a41e38012819302bc008802d004e03243cd80108193288467e8a30815f009c0568011011e0bbc0398e5b0946097a047c29100e50226186816080e7022400d8072811301cc178808f0022065c01680ad004e02bc4dd8a3302262cc420f8bb11a5a035433186610cf2194416f8391102e03243cf80f9079a0222089c0ad00e6023c008802711fa072406a8ad71cb618fc6fb80c1021a0ecc07e40af80e60bc40478011005a02b401384a70a1a014405781eb146101460c7850d094e01440a985210a52355c72985a3065902be047807305e200b4008850d094e009c47e81c91b7e03545118661193a0cac4334073804e02b4016801100e60bd40894073811e009c0d280731622009c4dd808f032e00b405680af16520d5c2118b31083e0d9433086511ae60b84191833507a60f4422e890508b238541c440af804e02b40168011011e0fac1418dbf0cc217f4328805900ae313c16f816902da035456b83f5015e050c29a8124815f2cc41f580af03161cbc27e8597120e14d44a040af824a14d44744073802200b40568027150a129c286818f00e62c3c58a8357083e327469e4073804e26bc25380ad04ca10641e48dbf0cc217f40a18c9d00ae313c18f832b065a2e1406a8acf093e15f403980b7015d069616880108227044c54289af0349044e58881131465069654280511455023e01380ad005a004411581a5031e023c4cf805100362882115c011032e00b4013831115890696542818f011e2af2044c0b7019e0f9c2cb84fc8077106473640118666009c18b81a50076009c0088aef05e2036c20f850906d62ec468f86630cc20a74328808905bd00460d2802d015a009c57b8a2715de1134285815b06320bc424b801101b5069601d80ad08760e040168027034a289c1158af501b6142432187031afd0696056802715ee0814513403b807602b475c8027062d00ee013803b1571004622e8010807700b4056802706be0694259803b1846289a136c4230b5e280a0d2c02d06b602b4013835f132e069401d84a70a16355c0ab8a26834b115c1628a32827f0e2c718403b807226b44d78157145500b6013802d051a2cbc752802d004e0a3459781a50f3628d417a803b158e1df468f86630cc217f43288057027e0b7a01dc9bd1a2a00ec7168b2a83af0f3471741a5804e00b457c413f853a022604484a30f8633fc127813e807726f468a8e17165500b614681a5032e00b41368505004e1e6c199803b05260c84198802703ae07946868ab48643009c190833686673ae40564331804e075c5614293804e075c510426d804e09b2016c2930a0a12841988dc10cc200b43cd80271a2a0ccc19d801b161d0cee2508505049d0cce6298a3086631e6c01382f51a2a093c518402d894214146e08663015a114c3cd8155004e0c3421d8d1505aa248c18f8331139e11740168499076a15d45c185eb18290cc66a78a308527009c3cd8a3304ff0bd425282831a2a2ca20d2c28d034900ee1af82db0075069601381a505e22bbc0d282f5066202b4229827f02b622a43878175040e036a0d2c1a5004e0cc40eb8ab8834b009c0d282ef05ea2f8c51341a5804e0d7c01c8aef015a114c1988dc10cc219442508027034a0b7c1c881e5159a037418682d5049e0c7c1498af48663009c57b4293861a108c77182d4851b0a3401380ad05261e6c51a845700362c4a149c28d004e2be2146c0ad089a0a4c198828d0666063c28a8d471a260cec00d82f5004e1bac25285ff0c0217f41418cff0caa19845878acf05be0d940708c8286770a4c1468331004e0cde00d8abc86670a4c146802706620c5e00d8aee851b009c19880ad06be0b6c146879b14420c5c01386eb094a17fc1418cff14623434511428d804e0a3401383330dd612942ff828319fe38cc57a4333804e2ae2198c45701590b2e226870e85270b2c00d8292865f194c1704293815a115c6cb8292862f0bbc60d8c8685970b2c71380ac859702b40138d97144d0abe68a8b2a84cb17fc32986631311094e71e8b6a815b0b2c00d80ad004e094c18b833115d214441578adf04ca0b2c17a842316b20cbc5758ae70cc20daa198c2cb04a6009c18b82af15be0bd418681d719022b9a157c265062e02b41298197004e345455b42658596006c013831704a62b9416582f515be09945748283061a128c157426589ae009c18b825315ca0b2c17a8dbf04ca1982197c3571bd904ee09d88b086530c341e2432185ea273c3be86610bfa194402c805705be13841f783f31a090c5e00c82ca862326ec0f0430f8b8a2472185c197137207845954309832e2ccc4e181e08597094c056802705961e6c51242cb8042) (ReplayFast.packedGroup 6 0x4ba1bac2f706e3007c516413d96ba2e24607813d184d0dbe747814286d702f4568407580ea258a1b2c4e709e60d92153c535054e13da1b3caff01762e0204ac0e910c501c6038809486cb108c501412f96322c5c55f812f15a10d3605f8b0a869329c40be8af0811b02341d34347868e371c2858353094e119c0d043478a16129c0a1844d17c20d4c23386e3015a052465c433b921624b42ef892a866f129c6ab84cd0b3a0dda199c29d0b661052147c28f066617642ef893c8667243c2e8891083d708e40f542e385c624ac49b85e112190b8e17183318bc6177448741e9866207a44a985e1129507a62f181e8866325444a785df12910c8620c8b2c862f106c20f8bfa8623242c49585cd125d0c2e2ee85cb127d0c265808cf304410b8e496853711f1096e12d890085c31b1c0dd42b185620b842ef85cd127d0b8649b85c912750a3e49c89370baa2432124c28f0b12092416dc1391321097609c800d09f5096e48d825b1211095e12e825685a302fc577416d82da2bca164c6c71b4631fa07dc0fb12d20402133c06b18c202ca121c24301b50976133825d12c1099e479826711fd0b1648b85cd12390ac6486890f0b8a244a152c4cb099a0c9c00342a191ce30d20ddc139037613ea135c8f51b4e096c13588f2834b0694052429d85620ab427d40f181e2078a0d2c0bf03490a4e28681b3196233ea148c50d036633ec15281da845f0e0411741439b92050a147c6c71b460932146c2f91ac508be17c8d68829b0ac468e4143851a0534571822f02850a360a6828d02a6007458b428d8dc6142c1a984a708ce1d2c3fd828d003a05344d9850b06a6129c233874b1aae00c2146c1bb00661afa12bc8d911b6095c46e428b805e31b20a6c22f029a0a2c0a98a65105634cc531428b829a054c00b8ae105162adc1468add06a60a3c6998ade851f143420c83eb048e3ba46af8acb01aa19842fe80590352049429a8cfa851b054c5708dc715c90a2e0a6801702a6383a0a6c01d02990a0e1c883f684bf033c721414d829a1b8c12f414d84be05342858d3300360a0a0a6c22f04be0d4c51087fb08ce06a418a85a91b8e0c04518887b08320f2402c83911a9900c635f803102990a0e55e82831b8e2c3a141c353094e10641e487ff08ce06a418a80590b52180c2fe86830cc20fdc6df839105de21ea0a6cb01029a15d424d4265883e2a82130c6790541097e1178153003a0064516424781ae106477442318a0235fa117cdc9060a054c66a879b04572bc400f8be483ff10641e487071afd00fe01f866280d307fc0678068844f06cc15c81de8217042c07f4217817a09820f5c1991b9d070633d81b682a737240a9801103d6085c0e0812b158107060a981eb1d1e129c0f58153031e11346a38c3d0a1a35c40088a85042e2c340288a2f05e632c40e0421783d6054c542879b041700440824205802e2a42082c017020907ae008820516b207aa102cae316b200440108b0c83d7004400f801d177d069605e8ad282a737240d2815283d317744a641a5834a004400b8a76801f0664544800f1a31072606e8124834b004466a816d803e2f9a0b5c06b018232820b4c0eb0d59059e20d80da82c3082c117415380222bca0a1c01714cd04f6120812781ae029a082c01f152103662be8405080e036404d88b5077d03661458e4a80ef085c03b4047808e049a056ccab09f102a61e38c58802302b475c801080ff066450d4073808e01ac67b818b03fe01fc08284471a6100fe30a85f501760f3467f804b02d602a2013c1a902aa144473d40118226009c039803f152a009c03980ad002203640c0804b0bf2104c6098a98807f009c01f807314e602b4008818f027a0bbc0aa851517c2113468485911a262a6420f81431d1e026c0a981ed152d054e0398027015a29cc00880d9031e113428a8e8f15022e140be8cfb009606a435b41438cc6163433c80d51bde219c529413d804e01cc53980ad0022036409e8a971a2e17d475d804a827b009c0398a73094e143409e822706c904f60138073015a004406c86630cc217d42fe8c9d009601641ab8169104e2a4a06cc0bf01760364540403f822601cc01f8197004e29044c6813d152a34540f08a9306762a5a09ec073007e009c5208d970159044e00b801081b337dc529403f80e6004400b8a73004f1e6c0568eb9015a0044013801f005b02fc05d802c804f004400f80ad007e009c06c8a710312166402585f70c5206dc5f48d0d01b62dcc20f81d681b312cc6fb84c516e6128c2fd804a807f1e6c0568eb9007e01cc5f5403f815a00fc064c18f02a625ea01fc0c9007e0044056815b089a0a3c06c8113002202b41af8a7102fa389c0258c4d0279044e05f8a7081b302b4226815b051e01cc53884a505060a540b3403f8f360ccc01f407f848e0e2403f40c9840a02b201fc07317d601cc056815b132e00442268bed13d6142c06482ef007e125c538845d017e05f406d804b083e165c2f985f70bfa19443148e7107ce2fa41e3835702ae2d1c02b82e301aa0e4443140c9894e142c05689eb089a056c00880c9168e0a3c53880bf02fa012c2f985f5193a099411840c982ae02b201fc15b089a0664387803e811f11341474073803e0042016cb731bee29c2009c5b109fd0046047801305ea01cc0088197005a02b401380c901b2))) (q (ReplayFast.packedGroup 6 0x38e008820b164d026618082e701320e8c73140cb82aa0ae40918103038a077201bc077031e05542268d471a26001c3cd81db1d1e315c0918e97019605540ed80d91ca2048c08181c5055a168c2958c570e1e00da06cc105164a2b4c5908ac1016b12944414037802200dc18081ae806f09c424b846d00c2026405b809b006e107c4ba89730b9a25da01bc41f12aa00dc6f48a29038e28d201bc2f7006e2b3c4a18afc8137005c00f8a811bd2071c54b409980c203f204bc0f101ee03d405881a5012b233446585c5119d023e115801102d9020e00f8af280ef115c6b8800717c2066c10080db14e205b403b807f0a0e165c49c407f803e2be203bc1bf02ca165c4784075837e059472e88d080c30ec41dc82e6800f020c25384b3132e018400380450a16050c221807f099205842a4835b1aae01d411288b5043a01dc074812b016a113421180d9077e33ec1d0810b0441020e0038061094e142c03b814306b612cc4cb8d57089a132c19180e9016a0d6c2218423013201c46d785330ae608840ac81fd199a0d9203fc00700c2050c259899700ea129c285807706b6355c2268d711a2603a41ad8423013236bc65e8159025101de1ad81b9047901d60a1807f0646113422184b3132e142c0cc800706b60cdc030807187320252030c50b094e001c1ad8075042a050c095844d00e20b0c11c82350476333463580e300e2142c253800706b601d410a8143068e054c09582c3046a113411c823b1af2115c666836b00c203d407840718966265c0a1844d00ea001c28584a706b608542218d57016a066410081eb066e09f411085eb1a6201c203ac0070a16129c1ad8d570286025c03b800702860d1c0a984571af201d41b580830bde3472041c50b056101c61ce807080eb01dc003835b0342050c1a38153008a142c22b812b1af2152423d80830692026c2d18075041e0dac264896d12de17344b3408380ee001c1ad81a108fa023c0a140778286001c28584a7068e12cc0a9899708ae35e41b5828f06b6355c2ba806280eb020c03a8076810731046164077981e165c03b40078106001a078c0f1061624dc2e3893a81e324bc49685c5125503be48b830f1231032612882c8813b0304086409586b2025203fc44d00fd02661e9826c810f0d4404340978426055a046c4b30f6901461808098801b05ec2324007801a001c0a1844d0a16063c5f08c3d02aa351c6898e5104fa0a4c6858d111c8a168c02880e50afa33d2028c143000e2f8461e827d00a20a42003c0070107115c0a14077984a2c2c6078c27069a07040254007800e00360a98347028635e41154007800e03240a14007825a001c0a98347028635e40788357001a036c04185af0a16023414788b50966265c2538d570b6605640a48349015a11fc04b84c900120e8403b83ba812f237447185df11c9020e285831508fa0ac2006c00706ae04b40a18153068e142c08484a7001a16cc2d7808d0d8e025c14780090b4632f472884c900ee020c1714097985a006c550408d8b5e142c25383571aae050c22184b3132e15c44ac400d81e2142c00682b101b5003600383570a1633ec2538139025a050c078844d0376003404684cb0a92065404e80da811b0d5c19188d507620cca041c33b066223ea003c08d02a60d1c0a18d7901e204b4003850b01b60ac429a814d010603e405b8125025e04f2046c0f1000e142c14780da800f050c22684a70a16054c1a38d7901e204b412e8007029211f4056831f0996046c248809b14e213dc13c88f7010701d45f240078286054c1a38d7901e204b412e8443089a142c25989970ae215d4041809b0b46036c2c1800914e2036c2b2808d012e036c00383b901160d9c03a813c81170b14484407586ea007c58b4007823203ec07f8075011603bc00382190069023647d8965076a240c2f185cb1225020e0a18153068e03c4096825d0966265c06d8a71094e142c2ba844d09960c7c124826b064e15c42b284430966023404180978182099a046c4a709960c7c10d8219053a00d407c80750549020e2ba824904d6046408481bb0a3614b404680ef01fe03e41da83b900ea125c12d8007012e00d404185971266249421e892081df022c077424985c20b2410d824884bb050c2268d790a160d1c0a98d71170a026c18a847b03d30d240f488de825b142c0a18199088611342598997170a0cdc2538d571a2604b41cc833304ba0a240ac842301ca03fa144c50b089a0664100812918fa127414480e706fd0976253850b028611340cc8b8501e209740a4847d015909762858143089a06645c284430966265c19b812d040204a463e828906fe0ed408041e9821e2f92096c50b02860664078812d01b60ac429a8ea0825b142c0a18201089a06645c281a108fa04b20d0c50b094e0682096c50b028611340cc8b85094e0804094828901f2053412e40f182a60d1c0a18d79094e28040c7850b02aa076c226812d01c60dbc148842311aa0384078836703d20dae58f801f18590a460a18155031e11346a3829117c2193c0a983471af231f42858d131d2a06be1b38376825b054c1a381431af2063c285815503b606bc2268d470522342c63e8d13187a2f8425989970aea08841b7864f013632f474a836706ee108c096436786ce02fc1b5437786ee2c5c00f8c2486ef04f41ba812f803e) (q (ReplayFast.packedGroup 6 0x53c18c8e7710fe010c63d80cd020601e42ad807b063e0c94026827b1b520e1c10f8431044614cc0098c068047008c6c0402d80763354016403b807600b406d8ceb001500ee0168cd5005a001c06d8041007600442838bf6808300b406d800b0076108c76e403b97ce020c6e4802d805a2274084802d008200b40e5802d01ee0bf406d809b0a1233ac608831701f22bd42c983690cc619e401d8381087236dc18f84731b3103e6284801d1756164c0e880bb04a503de04d81050136007407c409b97520074579402d805a2fac0998021175900b606d802d01360434654850918d2361c0ba84a309761a6c31188270c7634ec5f483cd047e1ec45b9409b821a00b404d8e050a46036c2848e051cd229c204dc10d005a31a43e680db0a12164c18c809b05e203dc4bc409b80422e9a046c7510a4625f2016c02d17d6007c57b402d8136023408680db0a122bbc0088be519d6090c1b486630bea35d4016804a8137023400f810d013603e2046c437021a036c00f8add086a00445788ceb060a2bd457c841d011a3a9a015c02b06d104365f3816d021a38146e6410d98d205b207bc0cd009a0a1c140808100f203dc1d9887e82170f341e48b9480bb181c02e410997fa00445fa410580222e9a081c0cd0ee6013207dc15d14f903e60088af081ef033c08040f3830203c61e48419019503be05c85f30dad038e35382d907020bbc1b140df8942093a06cc0cf0c99005601a8014819702fc22a81368133037c122809881630bec6a540a989f20a7464b409b82b6304204ac4a909560a5a024ccf708960e1418685690aca124a022cb59001500ae33486610d52196c175400f86aa00bc2d5841d0cc2032c272865b0352117437383fb05d9002e015800f008a002c04a807f17f5002e00780451b0600ac024809b15ea360c0038b2b0a0e107c3cd8d6f001612940548d048137003c0158045003e012203fc2bf0d6901265f48d83161e1e6c00b8a92808b00ac0228c2f003e37245904045800e00ac0228a870092026c0588507083e001c0588dc915aa2bd41e6807e81633724595409b883e2e342cb83cd017a0f9c0ec86768093007c024874317d21e6c04d40458056001c2f8804515aa2c3c595841f079a141c57a807f8f3628c425282f71a09011603f802b008a007c5f48bc1032605e447140458056011400f8be880ff00ac00780070a0e30146cb801d17ad00ae058802b01c603c2015c02b016201fc00780d901de03cc0908c5881e702940798de1094a0c743148e7081e702dc65b81a481df35140d484a50792047a06cc0b10f360412015c0d9016201fc00780ef0056038c078879b1b2e02941e48dc901e503d6629867681e72c5c5178ae305e605dc2528693190a1374197402b832e02c400785f101c626d4579802b0f362b8c00c8a2e81df01fc0cb80b1001e038c07780f19b922bca077c7ad1a52057c0d481750d41038e00f80d98162003c5f3879b1522365c00c8bbe81970d540178507083a16ac334866109ca1aa432d845d0f4a0bb418d82828163025c03f409d80222f92047c63f11ad01166cb800e805735140d881ad03260afc0f1804505760bfc5c1802b170a0cb408b859b03e901fe007800700fe0424010808e812b0374060809d01f1023e0478dc9162501fe003807f012a2ebc00f8c7715f1025600f8dc91b2e2ba203fcbed1b2e2f12007c07f012a003c5fd4095812a02c403f800f00122ea45a583c90be200dc53840b1801e01fc0b6409580fe003c0038bfe80ff3724004800f012a01fc0108baa80ff003c04a807f012f141c030407f800e01fa04ac00f17d2107c003800f17da141c1b486690d52003c0038165094a1e92007cdc90f36003a047c01d178901de1e48037894a06ac0bb8692801f003c003803715822c9403b8b20806f007c01b408b989e1a1c4ab4077879201d62528cf90dd500de01b800f801e0024010801f00362892030c4a5049d003e003841f00c20da433085fd001e2af43758b12801f001c004841f00c20da433085fd003a003a030c0070012141c14c8a96806f0814586400f978a1bac59f400998ee04cc01b8077001e066422b80db000e09c400480f1056203dc07a8275012a36c40d2808f01c603ba004c4c9000e09c42a485a30b06160474b80d900c208ec00482c3041e0a8c1ae8301037e038c03a891d122e23ac26f807e80c3001c138831700c20c441dc808a80c329c418b80e3062203cc46080cb05a1003e01b807701b6001c22b844d1a2609c405882751d2e018407880f5001e025c00880e3045603be18080ee81c701d4065c2f7003e289a030c44d1a2602c413a8e97000e115c5c282710a9208ec00785250586277c2d1821b054614ac030849108fa03640df801103d20b941d683b1083e245449488ed123e0b3c0b240618e1e0c5c03a8061074e11b4115849700220ee44698bfa80c30c044e9806112bd02c60038457089a2e1468982710562152400785a30a56160c74b80b1092211f406c82b1002207a417283b1083e0c42058c2b10e1e344418b8311077201846314099818a02c201bc45700ee063c0aa844d1a26001c3cd80cb03b600dc04c8c571d2e0a840718ac9165a2c5451b824715b5038e00b801f153102660038077031e1134065803702aa076c3878d471a261e6c762827701c60dac04c83011a11) (ReplayFast.packedGroup 6 0x5c1af8d1500a2015c58d8515008a2c7a02bcd2317923b7c5e584fd009a2e5a028ceeb00862c6a024c4a502de0c0c0d4823f00be01940018eac80570124028801100ae2afc76f8eeb00562cea02bc0110b4200ec3698b1f023a1baa01dcae11dbe3bac01d8b6e80a3012429781810022081c5b44049802e00440288bc90a2a115c0248abf15c2051457f405190e22c6a021c5150091009e0078027032e010c00b805100ae1eb44388d6f15b237f458381f9019e3a4c04083a90519015e02b8871055d015e4388b1d05ea128c0578e1e80a3005c02888711a662cba028c01700222c745e48c428087065c0cf4027801e21c403a8027002e01ac5748051032e004458e89bf08760e04599841f0a120da433186610cf217f4321805700862caa035c01700a2004458e8b051656106459985930a120da433183390119014600b8b2f002234cc58e404381aa00061a884231ad60e7c3dd80010b723792013c01706be001c0088871032e009c0288043032e009400884a300622b8458f817b056d010e00880430a12021a021c0110946010c1278b18804f0d7c003801110e2065c0138b1b137601aa013c871032e009a043c043163d009e0088423010e107c2c9850906d2198c33083390bfa009c02b80d51c7601ac570808d894605ec25d40278022021c284842306be001c0088087083e164c01385230a2225f2043cb1f138601aa013c41f06d219842fe802700b101d6007887100ea005c563407b8312032a03cc18b0d8101d600b8011032e00c455f406b85f20d4c211839f118611ac0498db480a300c458d40438a220bec233845302aa125a020c19700630d4c17c880b0a22119c169874b006100ee6fe8bb4805737f45ab40159b8e026a007c015001e065c0158d8b00760104021870b009a37245e1404d879a12943158eae8087360c6e48b8e808331dc0c6868f03a6284c18f814a807712940158d8b1b06141401d8041094a2db45bf82090d36188c6ff81a91bb6209c5c64041879a37f45d9817b008206a4349404186be34a46ed89271c3e2a1a01dc505094a00ac6c58d8306be22b405b803b079a37f468a8a870832010401789271a09010620c83cd0d1e0c7c5f784e880772dfc2cc84290d3e18a40db81cc805700ac01d8dc916c600b45c7403b9b1600ac282803b0dd617fc2fe83390cc210a403c403b80f62ce2015ce7f018632dc6c5802b16c613f40a28bc28057141473f803b0b421bac1b0802a8077141459f8b550412104c3348d0d1afe2d842d08bc0805b0f3403a402b88522eca00ac00f06be00ac54b8007152a00545298d8b1bfa2a0200ac197001e00b40158a97008639fc061803b0a2231ec035831f06460c9403780b30d8e13d409c846719be005201dc98d010d00ae0cb800f005a010401d8b65005634340358c390fce0f2406a88888083003c1af8197000e01040e9801118520d4c0268b8f1b1613f406480bd0482033445f404d86be001c0088c29142602340264041801e01040cb802d00a2004405180a701be03341a985110602202c0278031036619c2053c511057e064443b81de8147362c28884a302f631ec03587e7063e0c8c19280d519ba2f7c1c7409b86a60134180880a811b030c1ab80e107aa1b0c69a80870d8e2282028c05116c202345ae82f50946095470f408d811a2ce46fe8d8b16a902364e5804c810f030c28882bf0322014c0f1822706463962028c51106be001c5b38423083e14246c5808c809b144423383530d7e00c400181b3054e1d2c27b83351acd01060cb800f008200b41af80870136001c5b18bc3031a381473f868f009a004427e8b8f064602dc6148241014e03540284087808202ac04380a31c0a39fc08980df981e37f45c440878dde362c0438b6d1bfa2eca043c18d0d1e0c941ab81550a22119c0af86710f26355c043880e81572f147028e7f053d028e0088bbc808301041af809b000e3b845e1409b978a31dc61d4041805a010473f8bc10946096412740419b1601045bf8b6d171a166445683c9094602dc31d8677036d01ee6fe8b548083128c0208dfd11062d52020cdfd150d00b61af802d0076001c50981e08077372461d402d9b06067c015cd8b053d003e016802b007600445858ce9161e0d7c11b800f00822c42007c011161614140078b14805700b4015835f1626001c588807b157a060c25180a3161e106404d86630cc218942fe8171189e015c11f8acf01aa0492051c0111616371c589409b86be001c1398b1080f700446cf8b0a80a3108c3dd402d8056005c00e8a62805701440cb807b01362af4015802d162500ae0cb802a8137004403d8b0b15fa1eb46b786bd058207ec567824b04ae37f40c78b1080f7005c54080bf00f62a5c11986630bea08b2041c4a10a0a18d203dca8106be001c54a80ab01e237f4142407983da2a32028c18b1d15010628a800b162900ee55e802d835601642fe8661046d00ae0088b0b02aa144402840238832079a009c023002600b466a8518804708a4009c02d0046004c01587cd17c900ae009801117cd004e0158dc9005a028c0158cf108f212140098518805700ec0418319005a036c0038501003e00445788ceb15ea2ae457c81ab005500ee041802d0a02007c57b801115e20c146758af901be2bd2015c41d0055009620f832080271dac0128cf102c6)))) (q (q (ReplayFast.packedGroup 6 0x22e451b40658a2a002c51b406194620d7c00382dc80bf004400f80578dde28b2017c01f144500ae019800106be00ac01c8a7b005e00cc51e801114ea371c53e84a10066004453a8dc714fa0e7c1a8842316fa073a015c03306be001c53e8057005629e202bc033002229d40cb804880a3119c01a80468097063c0aa82cb176d01261a8830110160e3201fc07f0a2d00ce00d8000804b15d41944023894a00fa007c51500150006007802314e600041a280110de629d2000c023001e00945398049144e00cc52780bb06be001c51e800114f629e425e8d59118d012626b801101f629d2019c35f000e343453d802f856a29e2012c00f004629cc43880248003065c008800114e90096007802314fa29cc019804914f6009452783cd0022303453a841900950096019801114ea0d54145802f004901260078023009229ca025cdc314f101260088d3314e900ce5138a7d147a00cc2978a7a8067004453a8033160a29e2019c3430792004453a8a3d14fa06ac6ec811114bd00c6482845907560b52011c023001e02740078023006600c40088d8316ea30745fa8eeb1bfa29c2019c023001e00cc04e804906be001c00889ef032e31e40088bf517e612f46bf8663061a1b4c19c86a7174e10cc34640498066008c007801116922fdc60e8bf50da616845d34033801e008c018c011002e2bc2011c023001e00c41af800717d6371c15a8be88063008c0078bed13d6065c1c6800f17d200ae04b80da8047003c011815d016100960e48047026a37ea011c00f10e200940158017004500ae1a9835f000e065c20c83c90062182417d884708ce00cc405839105a600ac0568661046100c615a8b4e805717f432d805907ee06a47064025832e34cc01280230002300c5a6852f1809009620c83c9002e2be46068af68047065c0008af4801f003c0118025005600c40088bc9153a31cc0c880c71dbe37f452a4031802200c2021ca29144637f451940419ce228da018c02b032e067c516802b153e00c452a802b032e010454e80430832345454d4043830202ec2508505079a38240d389f68083115c00e8a64807702ec0ce403180fe28b454180bf153e03740be804b0bf2179c024402b806200ac0088edf14aa00ec7758a8280770d7c0038dfd153900ae0088031153e290c5e48d2318e62a745328175032206ac0154031807601040088a2d04ca0d7c0038a9d00a200c452a4041802209941af803b000e2a74020804300a31424550404386be001c54e83690a4e198a01dc04100862d64008803b1485010e0088a9e80830044516403f83561e9201dc52f153900960078871004900c601f8368804f288c0288a28804b065c00780230076065c01380250062010c77580411515010e6998aae80833b7c6fe8a5c804b065c0138041006200947358aae8083065c01380410062010c525805f133635fc3308e9b003a29740398a6c8083009c0208a348087015c00080250085015e0188a8a808700c451a8aaf01e62ab2012c35f000e292c021835f000e28d4012850100020d7c0038045156500961af8007151602fc02b8a5d004a017a02bc35f000e2a2c05f805700bf000455640579bba07fa013c0271dd6009c0cb8d3300023b7c02b8a3f148e28e45248599017a14140e840579dbe37a41a28c7302ea063402780b700be106402b850509fa296c0268a6a80bf2a1c5558dfd14b1015e1b480e30cc610cc3128ea714d6015c11781fe80af07c4543402780ae009c17c8c81027e017c00e8a3a80bf14bc00e8a6a80af065c0138043146614140308001146101460268a24804f009c71e8051010629441e68c0d08322c1454340518a0a28a45118599017a07445828a30804f38f46998a49146613f452d8e9f004a2c1455540258172035c33b8855036e098c0934023801e21c40078027004a008c0cb803b80760e2c12f87ac80771eb417c8a1105f20e2c69982d708de114c730402590e200ec011819700a2005c2828025157616642148dfd0d3e2ad431486ef158606dc05b864a804b000401240518076008c0cb801700a22b1428a835f00020114564405185f60004028851508ae015c0a289a315ca1bac04a82610bfd015e4d5813a80a32ca437585fd0cc239f46bf403b8076008c0cb80170002009456185051afe198c33c826902f62adc21d83810c862b22012c5050dd617f4330802506d100ee0118197000200ec028400185f60d446b5839f0846202c019800101d635b418440518086005c5628b2911921baa01dc043002e39f2011c871004500ae66c86db00ad008e01d82f50056065c011801700a214142508e1f1a2a2a1c0bf86951659014601d802b032e008c00b82f50942141470f8d1500fe2b541e6802513ed00ee0158197002e008c01d850500a1015e1a28505094212e41048ec080a33b7c1a2804f016e31cc0c88175061a34540858ed707d100ee0cb850500762bfc2148dfd02fe1a6c568862301ba012201dc30d1362014401d845302aa062c16a870f1bc63444715405180fe2b4468a8b19163e05ec1e484190b2611442d5869b0d3e188c32d86291a760fe405081b68047005c0288057061a345402f83451a462f2476f804f1ad213f405b838100462f540268ba080470bd420c83c900460f940d1867680bf2d6413f40579dd634540218b2905ea129473e8e1e80a3) (q (ReplayFast.packedGroup 6 0x33c15f842301fa011c06a861b00c102b60948d0d00b5028e05180ad0252005c53d40ad810a005c29780ac8113022403040ad825204aa051c52f010b004409480a3002e0212054c011017d028e0948011002e028a02ec1ab00ba070a044c13f0149016e00b805a80db0f246c7405b80da02e4044805b01ae023471e811480b712940d5805700b501b600f8cd100d9027e02b86ea8113005c00880a3010b334400f8a9680f7140c3d24015802a029a03ccbf9150d01be02a81be80db39945394025817a049a008c0150022109c0904011800e004400a8089061a03c4767801701f5004600a80110716108c04f8e03061a009458183bd07420e2c7018423013e01b41ab830d19c23adc1e28323089e12040b485af05b5004603c806f002a021405480ad0226029403d841707163adc00880250ab102b6054808500f2029403780ef0b16047a054ceb90029021603c801501b2060404280118006004400b80b8810b021406b885500f1021600a813f00f201bc00e809480f30054186808907163b3c21d80f90032017a037ce3d002901a6251851c80af181c41f40138052004a01acdfd14a5005601a802900d2005402b84e280d3399401ac035018e015e00f8014806b00543cd8017022900565ad801500ae01bc00380c9006a34340528dfd010d00d60638035019a390421186ab00d2034c191867d02d20562037c04b00af00542118357032e015c0668d9518f61c846388101064a19f4072880f03aa02a202bc05700be00840274057802a343407b8049000e03ec2118117008f065c06782bf00d201e407e80eb05fd005600a80c7008e001c064803d807a0282023c013000e011c00d80f0808f011c052863f0702028425185990792059c68740479bee00d6010806a802b001c00a80b1009e02bc6ca8c7b1b1605d419180a5015a166425183c90246106c31f8e97070208fc1f183c302e100560038055010a3b840668d951b1605d40528523002a00d406f809b0196035c05e82410b2e25141258946806b16640898057026900566c580cd18f60c8c770819702d63a5c154806f04220834638824d026614ac0838047002a00d2042c085017603dc1e78007023a17fc62740858092021400d8118810b0304098808501ce18fa006c5990482003209acdfd012904ce6c6863e825f2bbc732804e825b3994577412b9cca03c2094c029004d00f601e80868113022400941259b16045a091cdfd0139048619e8202823f0f2405281370cee184c00e8217012904763e180fa82372a6454082c70c5e384a08cc11501f102a60a380a8806315ac018407187a201c2033c067043902461868090822f37f40524115803e02ca033c33f000d00060008066822700046f0411180020502086c0011325042e0008c46821300044ca40a580020292082c0011365040e0008b2481f7000459140f9800228ba07bc00115a503ce0008b2681e3000455240e380022f3a06fc0011889032e0008c48819300045fe40c780022f9a05fc00117fd02ee0008b208173000455140b380022a42058c001186102be0008c2e815b000461a40ab80022d7a053c0011865028e0008aa6814300045fd409d80022e2a04dc0011735025e0008b9c812b00045b8409380022e62046c00114ad021e0008b76810700045f8408180022aa203fc00114ed01d60008bbe80e700045e6406b80022ea2032c00117a501860008a6680bf0004571405180022f42027c0011619012e0008af2809300044da404380022d02020c001148900ce0008ac0805f00045a5402b88463502000c35f0002009e3cd801280232c240094001804e00ac6c5802f006600040088370805f009c0158d8b004e00ac0198001032e00bc00a8041003e28d4519804309421414127804a80830b341af804100860192020c35f059a1bbc6fb800f009d00be0158033000200bc6e38d9f06be001c025801f1446288401e8a32805f009c01580330002065c0208049005e0bbc028801f1446288451a8a33079a06ac25088c30a0a38fa028c04b003e288c5108a35146606ac282881a80931eb4010882b031605440fb8e888083065c0008033008200aa017c01f005e28d40f28a3280830d7c0248040809f0074537404b803e28c2020c2cd003e0192004c5150011009e01580330082009c0008ee1100d009e0208027005600cc000804b009e017c2cc8d83018639fc6ca8c7b02ea0c7c19183251d2e0aa4037823f0d8e0934295806b00e601440308a6c80e7395c629869a80d729a4030c4350019017e6c18e7f155629ac52483c9006e2abc73f8d83018631ec18f8323064a3a5c154806f0d8e093429580518a2204e427a810700a1013e02785991bd2365477081751bfa293402bc4a3100610d408a404f9dc20084535404b8082012c06180e103de013c363842311a9012e0158041004e00cc000804b1dc2008414d404b94b602f4066824108461c8412588be8083009c01580330002065c020805f003e28c420c83c9146600446068a2d002a28d2021c01100ad0106019802700d6010a013cdc906be00ac0198001059a009c0358064804f3434000835f0066001c013801f145228d45118a31017a03d4020402780020d7c019802b00c2001c166806b146a321c025802680d7007c000406180d6007c030406b80be0d7c003801f145228d451180bd079a) (ReplayFast.packedGroup 5 0x6f4712802a801312842cc80248003005401180011cca002406d85931b6614040098011006e301400583cd1d1a2de2005cd55001500de0008e650946002406d85931b66140400983c9104e002e034867702ea05fc00540238012000400980111cca36cc6048c030a02036c1e48022802b37ac000400b8682014c05b80d100f10026004800b0076016c2508015013e2bd2005c00b0076002457b400b8022002401d803700162bd201bc001084e002401e83eb006e00ec02a80db0b56106c189836d0656022c56681ab013206fc2dd8970807b002406d841b079200245388597007a0f8c1f38381011d00f607a8037801200ec57c400b86960002004ce65000300ec00080150176002405a80468013000401d800b00be00dc00480fb008e12840d4803b0002005405d83c90cae1aa407984a100f5002600a8055001200f2011c4a51c6a008a01ec037002201ba01bc047006e06ac01d800101f6016402384a10076000400a80bb0c0a1aa407981ab00f500de01d8001009605540c7851503b9002e000803b01ee00ec000801501760f2402381ab094a00dc05280c5007a05d40bd804b01f603cc00580230d461a94312868302e601b411f80d51b61002e02481050a0222c4005403d894a06ac3494037808e000401d801500ee02ea000c03d006e00040238dc91b160054052807701bd00f601b80011b923b840714037800203040098599006e00f402384a11b2a05d402883c9104e009434d845100c901464528072806f00f4000804710e2362c03a80a5002600dc1e480ae807b3b8400040258e5202c2000c03d019200542f880a1014a014404380010049014602384a500aa0444028403d808e129402a8111007a014668680a100ae016201ec0130079011e008805d00a2011c04b803b02063b7c01080a680bb02a40088047012e00ec73f8102808f004401d8103008e042c09280a8808f004401d8dc9020500b622880f2802b004c023803b002a343407b4015808e004c008803b005a040a009c04700ba0054009801b00fd017602e8047002a108c0088085015a3b846e48d8b012a026c76b88a4815b011c05680c19b160292058c1851c9902b614a805c81473b84030405d808e004402e80be810b038406181ef186e0aac46a405d9a1a37246c58097022e042a023c1f3002a006c023405b8076004457c40479cca00ec0148a26802b0054183801510e200ec0238eb900bd011e438803b0022040c2d0887100762d6407d4015808e108c00a803b0e42013a00ac04701aa038404e83cd00ba0052023c03b118a04b201dc0a30252016c1a58129002e02b40468109010a016c01d807f014a))) (q (q (ReplayFast.packedGroup 4 0xc68380710009001e0748e3b0006341c50183d307a20012001ccfd0006001c012400380060c8c212850f06e5000e683800301d2375c015802f084a03fc71c807c805f019c67e80248057108c0338cfd01d20d6420683ab004a03a43578e66800b00142278b030fde0242011c02f00562a5c0598023131a262c0198062805f2a04059802f067e2a5401a802b152e008c06e874514e500be01180b3005e326a019c2bd1ce500be0158a970a1e02ca015ca73004600ac4c58d148057008c059834f191202cc21380b3067e2a5454983c9068228ac6aa86771c461a0454c811b00da1b7c15f8e4e8003399401480170001009601c80c68043009c00b800c8023004400a801d801e005c009400f918a008400e8ee1118a003a010c8c510e200840154013802639940124001800228f2015c001015500960008ab880470004520401d8002010a00ac0010081004e0008032802300043cd802e801f0004017400d80260464000800f01e2010400980b30072003421a80a2801b00040788041016600e408c8ee11b16360c03080a5001a0232007c0010082043400780110171003e009807f01020fac0074013802602e443880f9036a0f2400a80f11c7a02346bb801d0111005622b801d00c1004e000810d0082004668a807e80170d3c0748ddb1a36) (ReplayFast.packedGroup 3 0x3e00080bb001603dc007800d01f6128c008805f104e001c00680fb02f6065c34d819f005a040a008c13f022d003e3cd80030036013a006cdc901e614540008044801700fc003c011005200740014005802e000e0068cd1000a000c5138e650019000e462800c8003000c0038001118a004a000c0030002001e00180070026009c00b8014800f000c0074005803e005c011400385d20014001800a800b000c0748359000a0ba468d87391bb5001600180e90846103c1cf8a0301da235417480710d9e00340cb8005003201aa002c39107a600c40638087017e020c08783cd030e0b7a001c1970846001c2d780e91c76)) (q (ReplayFast.packedGroup 2 0x22000c007000200e2005c001018d0026025800180021e6c00240019cca003c7708007001a003c00081970016362c05280110026024c04a83c9033e025c00488710139004e006800f1b2a05d46c580a50022166405e824103b2191433b826f03ae0acc20b8e188023001c0cb800b0136038c0cf804d0215) (ReplayFast.packedGroup 1 0x81290005000600d800519a20002002c007025e002c0148004800f23140054001800200840058871001100060008dc9003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23486 : (runProg 6 (evenMask 217) (s23486,get4 s23486 0) p23486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h24 h38 h39 h46 h52 h72 h74 h80 h85 h108 h116 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u76 := (R u108 (R u80 (R u74 Z604 74) 80) 108)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23486 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4508,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u74 Z1352 74),Z6502,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2416,(R (R Z7666 u24 24) u128 128),Z2416,Z2416⟩,Z3385⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u76 76),Z4668,(R (R u74 (R Z511 u66 66) 74) u76 76),(R (R u74 (R Z511 u66 66) 74) u76 76)⟩,⟨Z1541,Z6829,Z1541,Z1541⟩,(R u116 Z2684 116),Z3752⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4839 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6984,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2859,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u21 Z1105 21),Z5956,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2117,Z7344,Z2117,Z2117⟩,(R u121 Z3137 121),Z4316⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4540,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u91 Z1393 91),Z6713,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2466 108),Z7710,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3515⟩,⟨⟨Z621,Z4710,Z621,Z621⟩,⟨(R u91 Z1584 91),(R Z6855 u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2703 37),Z3816⟩,⟨⟨(R Z930 u66 66),(R (R Z4874 u8 8) u72 72),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1890 101),Z7011,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2930 121),(R Z4106 u76 76)⟩,⟨⟨(R Z1143 u85 85),Z6046,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 Z2203 108),Z7389,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3206 u128 128),Z4360⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4580,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u21 Z1455 21),Z6738,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u116 Z2570 116),(R Z7775 u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3593⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R (R Z4757 u8 8) u72 72),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R u80 Z1649 80),Z6893,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2790,Z3875⟩,⟨⟨(R (R Z1011 u24 24) u52 52),(R (R Z4903 u8 8) u72 72),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1935 101),Z7087,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2952 57),Z4196⟩,⟨⟨(R Z1198 u85 85),(R Z6098 u128 128),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 (R Z2273 u76 76) 108),Z7526,(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,Z3267,Z4412⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4628,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1508,Z6795,Z1508,Z1508⟩,(R Z2618 u52 52),Z3689⟩,⟨⟨(R u80 Z754 80),(R (R Z4807 u8 8) u72 72),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),Z6950,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩,Z2819,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u116 Z1034 116),Z5441,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2028,Z7132,Z2028,Z2028⟩,(R u57 (R u27 Z3014 27) 57),Z4270⟩,⟨⟨(R Z1252 u72 72),Z6366,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u46 Z2348 46),(R Z7640 u24 24),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3283,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4516,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1378 91),Z6536,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,(R Z7685 u24 24),Z2427,Z2427⟩,Z3432⟩,⟨⟨(R u27 Z531 27),Z4678,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1545,Z6836,Z1545,Z1545⟩,(R u116 Z2688 116),Z3763⟩,⟨⟨Z883,(R (R Z4849 u8 8) u72 72),Z883,Z883⟩,⟨(R u116 Z1856 116),(R Z6991 u128 128),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2873,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z1115,Z5988,Z1115,Z1115⟩,⟨(R u108 Z2157 108),Z7353,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3144 121),Z4328⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4548,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1399 27),Z6720,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2488,Z7738,Z2488,Z2488⟩,Z3524⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4718,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u91 Z1591 91),(R Z6862 u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2732 101),Z3824⟩,⟨⟨(R Z935 u66 66),(R (R Z4883 u8 8) u72 72),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z1894 101),Z7028,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2935 121),(R Z4114 u76 76)⟩,⟨⟨Z1148,Z6058,Z1148,Z1148⟩,⟨(R u108 Z2250 108),(R Z7504 u24 24),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3211,Z4372⟩⟩,⟨⟨⟨Z247,Z4588,Z247,Z247⟩,⟨Z1489,Z6745,Z1489,Z1489⟩,⟨(R u116 Z2578 116),(R Z7816 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3614⟩,⟨⟨(R u74 Z703 74),(R (R Z4763 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6900 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2799,(R (R (R Z3974 u8 8) u72 72) u76 76)⟩,⟨⟨(R u116 Z1019 116),Z5141,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1985 101),(R Z7109 u24 24),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2973 121),Z4220⟩,⟨⟨Z1229,Z6126,Z1229,Z1229⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7531,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3271,Z4420⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z4640,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1512,Z6801,Z1512,Z1512⟩,(R u116 Z2627 116),Z3694⟩,⟨⟨(R u80 Z759 80),(R (R Z4812 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1814,Z6957,Z1814,Z1814⟩,(R Z2830 u39 39),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u21 Z1046 21),Z5462,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z7144 u128 128),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,(R u121 (R u91 Z3040 91) 121),Z4284⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z6454 u24 24),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z7647 u24 24),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3331,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1382 91),Z6558,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2432,Z7689,Z2432,Z2432⟩,Z3437⟩,⟨⟨(R u91 Z557 91),Z4688,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1553,Z6840,Z1553,Z1553⟩,(R u116 Z2693 116),Z3784⟩,⟨⟨Z901,(R (R Z4857 u8 8) u72 72),Z901,Z901⟩,⟨(R u116 Z1860 116),Z6998,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2892 116),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z1135,Z5994,Z1135,Z1135⟩,⟨Z2170,Z7360,Z2170,Z2170⟩,Z3158,Z4340⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4560,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1403 27),Z6726,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2537,Z7745,Z2537,Z2537⟩,Z3568⟩,⟨⟨Z668,Z4726,Z668,Z668⟩,⟨(R u91 Z1598 91),(R Z6882 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2748 u85 85),Z3858⟩,⟨⟨(R u91 Z967 91),(R (R Z4889 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),(R Z7035 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2943 121),Z4132⟩,⟨⟨Z1182,Z6068,Z1182,Z1182⟩,⟨(R u108 Z2255 108),(R (R Z7511 u24 24) u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3252,Z4384⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4606,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R Z1498 u85 85),Z6768,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u116 Z2582 116),Z3642⟩,⟨⟨(R u80 Z711 80),(R (R Z4770 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1759,Z6923,Z1759,Z1759⟩,Z2803,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z1026,Z5175,Z1026,Z1026⟩,⟨(R u101 Z1995 101),(R Z7116 u24 24),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2977 121),Z4238⟩,⟨⟨Z1238,(R Z6246 u24 24),Z1238,Z1238⟩,⟨(R u101 Z2313 101),Z7544,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3275,Z4438⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4650,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1527,(R Z6818 u24 24),Z1527,Z1527⟩,(R u116 Z2675 116),Z3716⟩,⟨⟨(R u80 Z806 80),(R (R Z4824 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1819,(R Z6973 u24 24),Z1819,Z1819⟩,Z2841,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5571,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R Z2060 u72 72),Z7312,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u116 (R u108 Z3092 108) 116),Z4296⟩,⟨⟨Z1329,(R Z6462 u24 24),Z1329,Z1329⟩,⟨Z2392,(R Z7652 u24 24),Z2392,Z2392⟩,Z3341,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4532,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u91 Z1387 91),(R Z6566 u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2437 46),(R Z7696 u128 128),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3463⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),Z4700,(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R u27 Z1565 27),(R Z6847 u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2697 116),Z3792⟩,⟨⟨Z914,(R (R Z4865 u8 8) u72 72),Z914,Z914⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7004,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R Z2909 u128 128),(R Z4084 u76 76)⟩,⟨⟨Z1139,Z6022,Z1139,Z1139⟩,⟨(R u108 Z2197 108),Z7372,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u46 Z3178 46),Z4352⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4572,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u91 Z1425 91),Z6732,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2563 u52 52),Z7761,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3575⟩,⟨⟨Z679,(R (R Z4752 u8 8) u72 72),Z679,Z679⟩,⟨(R u80 Z1640 80),(R Z6889 u24 24),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R Z2776 u38 38),Z3862⟩,⟨⟨(R u91 Z980 91),(R (R Z4899 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),Z7058,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2948 57),Z4178⟩,⟨⟨Z1194,Z6084,Z1194,Z1194⟩,⟨(R u108 Z2266 108),Z7517,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3260 u128 128),Z4400⟩⟩,⟨⟨⟨(R (R (R (R Z323 u3 3) u5 5) u8 8) u39 39),Z4616,(R (R (R (R Z323 u3 3) u5 5) u8 8) u39 39),(R (R (R (R Z323 u3 3) u5 5) u8 8) u39 39)⟩,⟨Z1502,Z6774,Z1502,Z1502⟩,Z2587,Z3663⟩,⟨⟨(R Z747 u16 16),(R (R Z4800 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1763 u66 66),Z6930,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2807,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u116 Z1030 116),Z5402,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1999 101),Z7120,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2981 121),Z4252⟩,⟨⟨(R Z1248 u72 72),(R Z6354 u24 24),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2322 101),Z7564,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3279,Z4456⟩⟩,⟨⟨⟨(R (R u74 (R Z506 u66 66) 74) u76 76),Z4660,(R (R u74 (R Z506 u66 66) 74) u76 76),(R (R u74 (R Z506 u66 66) 74) u76 76)⟩,⟨Z1535,(R Z6824 u24 24),Z1535,Z1535⟩,(R u116 Z2680 116),Z3743⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4831 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u108 Z1846 108),(R Z6980 u24 24),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2855,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u21 Z1101 21),Z5784,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2064,(R Z7338 u24 24),Z2064,Z2064⟩,(R u57 Z3112 57),Z4306⟩,⟨⟨(R u74 Z1345 74),(R Z6486 u24 24),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2406 u39 39),(R (R Z7659 u24 24) u128 128),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3378,Z4500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1355,Z6504,Z1355,Z1355⟩,⟨Z2418,(R Z7679 u24 24),Z2418,Z2418⟩,Z3386⟩,⟨⟨Z512,Z4670,Z512,Z512⟩,⟨Z1542,Z6830,Z1542,Z1542⟩,(R u116 Z2685 116),Z3754⟩,⟨⟨(R u65 Z859 65),(R (R Z4842 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u108 Z1853 108),Z6987,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2861,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z1112,Z5974,Z1112,Z1112⟩,⟨(R (R Z2141 u10 10) u44 44),Z7345,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 Z3138 121),Z4320⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4542,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1395 27),Z6715,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z7711 u128 128),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3517⟩,⟨⟨Z628,Z4712,Z628,Z628⟩,⟨(R u91 Z1585 91),Z6858,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3820⟩,⟨⟨(R Z932 u66 66),(R (R Z4876 u8 8) u72 72),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1891 101),Z7013,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2931 121),(R Z4108 u76 76)⟩,⟨⟨(R Z1144 u85 85),Z6048,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2205 108),(R Z7501 u24 24),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R (R Z3207 u110 110) u128 128),Z4364⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4582,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1470,Z6739,Z1470,Z1470⟩,⟨(R u116 Z2571 116),Z7794,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3595⟩,⟨⟨(R u80 Z699 80),(R (R Z4758 u8 8) u72 72),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R Z1654 u128 128),Z6896,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2792,Z3881⟩,⟨⟨(R Z1013 u52 52),(R Z4995 u76 76),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1937 101),Z7090,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2954 57),Z4202⟩,⟨⟨Z1199,(R Z6100 u128 128),Z1199,Z1199⟩,⟨(R u108 (R Z2274 u76 76) 108),Z7528,(R u108 (R Z2274 u76 76) 108),(R u108 (R Z2274 u76 76) 108)⟩,Z3268,Z4414⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4634,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1509,Z6796,Z1509,Z1509⟩,(R u116 Z2621 116),Z3690⟩,⟨⟨(R u80 Z755 80),(R (R Z4809 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),Z6951,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩,Z2824,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R u116 Z1035 116),Z5443,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z2032 u38 38) u39 39),Z7134,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,(R u57 (R u27 Z3015 27) 57),Z4272⟩,⟨⟨(R Z1253 u72 72),Z6394,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z7642 u24 24) u128 128),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3284,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4518,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1379 91),Z6538,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2429,(R (R Z7686 u24 24) u128 128),Z2429,Z2429⟩,Z3433⟩,⟨⟨(R u91 Z550 91),Z4680,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1546,Z6837,Z1546,Z1546⟩,(R u116 Z2690 116),Z3775⟩,⟨⟨Z894,(R (R Z4852 u8 8) u72 72),Z894,Z894⟩,⟨Z1857,Z6992,Z1857,Z1857⟩,(R u116 Z2886 116),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z1132,Z5990,Z1132,Z1132⟩,⟨(R u108 (R u74 Z2158 74) 108),Z7354,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u121 Z3149 121),Z4332⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4550,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1400 27),Z6721,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2490 57),Z7739,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3525⟩,⟨⟨Z648,Z4720,Z648,Z648⟩,⟨(R u91 Z1592 91),Z6875,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2734 101),Z3830⟩,⟨⟨(R u27 Z941 27),(R (R Z4885 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1895 101),Z7029,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2939 121),(R Z4116 u76 76)⟩,⟨⟨(R u21 Z1164 21),Z6060,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2251 108),(R Z7507 u24 24),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3219,Z4376⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4592,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1494 u85 85),Z6746,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u116 Z2579 116),Z3615⟩,⟨⟨Z705,(R (R Z4764 u8 8) u72 72),Z705,Z705⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6918,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2800,(R (R (R Z3976 u8 8) u72 72) u76 76)⟩,⟨⟨Z1021,Z5144,Z1021,Z1021⟩,⟨(R u101 Z1986 101),(R Z7110 u24 24),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2974 121),Z4222⟩,⟨⟨Z1231,Z6132,Z1231,Z1231⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7536,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3272,Z4424⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z4644,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1513,Z6803,Z1513,Z1513⟩,Z2632,Z3696⟩,⟨⟨(R u80 Z760 80),(R (R Z4816 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1815,(R Z6958 u128 128),Z1815,Z1815⟩,(R Z2831 u39 39),(R (R Z4010 u8 8) u72 72)⟩,⟨⟨(R u21 Z1051 21),Z5466,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z7308 u24 24),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 (R u91 Z3041 91) 121),Z4286⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z6456 u24 24),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2382,(R Z7649 u24 24),Z2382,Z2382⟩,Z3333,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4526,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1383 91),Z6560,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2433,Z7692,Z2433,Z2433⟩,Z3441⟩,⟨⟨(R u91 Z558 91),Z4690,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1554 27),Z6843,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2694 116),Z3786⟩,⟨⟨Z910,(R (R Z4858 u8 8) u72 72),Z910,Z910⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6999,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u116 Z2897 116),(R Z4064 u76 76)⟩,⟨⟨Z1136,Z5998,Z1136,Z1136⟩,⟨(R Z2193 u44 44),(R Z7361 u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u46 Z3172 46),Z4342⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4562,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1404 27),Z6728,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2541,Z7746,Z2541,Z2541⟩,Z3569⟩,⟨⟨Z669,Z4728,Z669,Z669⟩,⟨Z1606,(R Z6883 u128 128),Z1606,Z1606⟩,Z2753,Z3859⟩,⟨⟨(R u91 Z971 91),(R (R Z4892 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),(R Z7036 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2945 121),Z4136⟩,⟨⟨Z1183,Z6070,Z1183,Z1183⟩,⟨(R u108 Z2260 108),Z7512,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3257,Z4388⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4608,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1499 u85 85),Z6769,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u116 Z2583 116),Z3644⟩,⟨⟨(R u74 Z714 74),(R (R Z4776 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1760 u66 66),Z6924,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2804,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z1027,Z5187,Z1027,Z1027⟩,⟨(R u101 Z1996 101),(R (R Z7117 u24 24) u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2978 121),Z4240⟩,⟨⟨Z1240,Z6250,Z1240,Z1240⟩,⟨(R u101 Z2316 101),(R Z7545 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3276,Z4442⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4652,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1528,(R Z6819 u24 24),Z1528,Z1528⟩,(R u116 Z2677 116),Z3719⟩,⟨⟨(R u80 Z807 80),(R (R Z4826 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1822,(R Z6974 u24 24),Z1822,Z1822⟩,Z2850,(R (R Z4018 u8 8) u72 72)⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5710,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R Z2061 u72 72),(R Z7333 u24 24),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u116 Z3093 116),Z4298⟩,⟨⟨(R Z1330 u10 10),(R Z6474 u24 24),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2395,(R Z7655 u24 24),Z2395,Z2395⟩,Z3372,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4534,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u91 Z1388 91),Z6570,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 Z2438 46),Z7697,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3465⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4704,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1566 27),Z6851,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2698 116),Z3810⟩,⟨⟨Z920,(R (R Z4866 u8 8) u72 72),Z920,Z920⟩,⟨(R u37 Z1885 37),Z7006,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2917 57),(R Z4088 u76 76)⟩,⟨⟨Z1140,Z6024,Z1140,Z1140⟩,⟨(R u108 Z2198 108),Z7374,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3193,Z4354⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4574,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R u91 Z1427 91),Z6734,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2565 u52 52),Z7766,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3578⟩,⟨⟨(R u46 Z680 46),(R (R Z4753 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1643,Z6890,Z1643,Z1643⟩,(R Z2777 u38 38),Z3863⟩,⟨⟨(R u91 Z982 91),(R (R Z4900 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1904 101),Z7059,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2949 57),Z4184⟩,⟨⟨(R Z1195 u85 85),Z6092,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2270 108),Z7519,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3262 u128 128),Z4406⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4618,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1504,Z6776,Z1504,Z1504⟩,Z2592,Z3666⟩,⟨⟨(R u80 Z751 80),(R (R Z4801 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1765,(R Z6931 u128 128),Z1765,Z1765⟩,Z2811,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u116 Z1031 116),Z5421,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z2000 101),Z7125,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2982 121),Z4256⟩,⟨⟨Z1249,Z6358,Z1249,Z1249⟩,⟨(R u46 Z2333 46),(R Z7633 u24 24),(R u46 Z2333 46),(R u46 Z2333 46)⟩,Z3280,Z4458⟩⟩,⟨⟨⟨(R (R u74 (R Z507 u66 66) 74) u76 76),Z4662,(R (R u74 (R Z507 u66 66) 74) u76 76),(R (R u74 (R Z507 u66 66) 74) u76 76)⟩,⟨Z1537,(R Z6826 u24 24),Z1537,Z1537⟩,(R u116 Z2681 116),Z3746⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4834 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u116 Z1847 116),(R (R Z6981 u24 24) u128 128),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2856,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u21 Z1102 21),Z5829,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u57 Z2067 57),(R Z7341 u24 24),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3118 57),Z4308⟩,⟨⟨(R u74 Z1347 74),(R (R Z6490 u24 24) u128 128),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2407 u39 39),(R Z7662 u24 24),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3380,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1365 27),Z6526,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2420,(R Z7680 u24 24),Z2420,Z2420⟩,Z3388⟩,⟨⟨(R u27 Z518 27),Z4672,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1543,Z6831,Z1543,Z1543⟩,(R u116 Z2686 116),Z3756⟩,⟨⟨(R u65 Z866 65),(R (R Z4845 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u116 Z1854 116),Z6989,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2862,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z1113,(R Z5982 u24 24),Z1113,Z1113⟩,⟨(R u108 Z2145 108),Z7348,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3142 121),Z4324⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4544,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1397 27),Z6717,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u80 Z2470 80),Z7733,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3519⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4714,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u91 Z1586 91),Z6860,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3822⟩,⟨⟨(R Z933 u66 66),(R (R Z4881 u8 8) u72 72),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1892 101),Z7014,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2933 121),(R Z4110 u76 76)⟩,⟨⟨(R Z1145 u85 85),(R Z6054 u24 24),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2214,(R Z7502 u24 24),Z2214,Z2214⟩,(R (R Z3208 u110 110) u128 128),Z4366⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4584,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1476,Z6740,Z1476,Z1476⟩,⟨Z2574,Z7809,Z2574,Z2574⟩,Z3598⟩,⟨⟨(R u80 Z700 80),(R (R Z4761 u8 8) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6898,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2794,Z3888⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z5071,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1938 101),Z7092,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2955 57),Z4210⟩,⟨⟨(R Z1200 u85 85),Z6106,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 (R Z2275 u76 76) 108),Z7529,(R u108 (R Z2275 u76 76) 108),(R u108 (R Z2275 u76 76) 108)⟩,Z3269,Z4416⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4636,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1510,Z6797,Z1510,Z1510⟩,(R u116 Z2623 116),Z3691⟩,⟨⟨(R u80 Z757 80),(R (R Z4810 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1812,Z6954,Z1812,Z1812⟩,(R Z2827 u39 39),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z1036,Z5452,Z1036,Z1036⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z7135,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,(R u121 (R u91 Z3029 91) 121),Z4276⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6398 u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z7643 u24 24),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3285,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4520,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1380 91),Z6540,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2430,(R (R Z7687 u24 24) u128 128),Z2430,Z2430⟩,Z3434⟩,⟨⟨(R u91 Z554 91),Z4682,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1547,(R Z6838 u128 128),Z1547,Z1547⟩,(R u116 Z2691 116),Z3776⟩,⟨⟨Z896,(R (R Z4855 u8 8) u72 72),Z896,Z896⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6993,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2889,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z1133,Z5992,Z1133,Z1133⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7357,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u121 Z3150 121),Z4334⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4552,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1401 27),Z6722,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2516 121),(R Z7740 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3563⟩,⟨⟨Z665,Z4722,Z665,Z665⟩,⟨(R u91 Z1596 91),Z6876,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2738 101),Z3835⟩,⟨⟨(R u27 Z945 27),(R (R Z4886 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1896 101),(R Z7030 u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2940 121),(R Z4118 u76 76)⟩,⟨⟨Z1180,Z6062,Z1180,Z1180⟩,⟨(R u108 Z2252 108),(R Z7509 u24 24),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3221,Z4378⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4596,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R Z1495 u85 85),Z6765,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u116 Z2580 116),Z3616⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R (R Z4765 u8 8) u72 72),(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1712,(R Z6920 u24 24),Z1712,Z1712⟩,Z2801,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R u116 Z1022 116),Z5145,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1987 101),(R Z7113 u24 24),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2975 121),Z4228⟩,⟨⟨Z1232,Z6138,Z1232,Z1232⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7541,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3273,Z4426⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z4646,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1516,Z6804,Z1516,Z1516⟩,Z2646,Z3708⟩,⟨⟨Z765,(R (R Z4819 u8 8) u72 72),Z765,Z765⟩,⟨Z1817,(R Z6971 u24 24),Z1817,Z1817⟩,Z2837,(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R u21 Z1057 21),Z5469,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2058,Z7310,Z2058,Z2058⟩,Z3052,Z4288⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z6458 u24 24),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2388,(R Z7650 u24 24),Z2388,Z2388⟩,Z3335,Z4484⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4528,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z1384 91),Z6562,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2434,Z7694,Z2434,Z2434⟩,Z3443⟩,⟨⟨(R Z560 u76 76),Z4692,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u27 Z1558 27),Z6845,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2695 116),Z3787⟩,⟨⟨Z911,(R (R Z4861 u8 8) u72 72),Z911,Z911⟩,⟨(R u108 Z1862 108),(R Z7000 u128 128),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u116 Z2898 116),(R Z4078 u76 76)⟩,⟨⟨Z1137,Z6000,Z1137,Z1137⟩,⟨(R Z2194 u44 44),Z7365,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3173,Z4344⟩⟩,⟨⟨⟨Z139,Z4564,Z139,Z139⟩,⟨(R u91 Z1421 91),Z6729,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2560,(R Z7747 u128 128),Z2560,Z2560⟩,Z3572⟩,⟨⟨Z670,Z4730,Z670,Z670⟩,⟨(R (R Z1627 u16 16) u24 24),Z6885,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2766,Z3860⟩,⟨⟨(R u91 Z973 91),(R (R Z4893 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1901 101),Z7054,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2946,Z4160⟩,⟨⟨Z1184,Z6072,Z1184,Z1184⟩,⟨(R u108 Z2261 108),Z7513,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3258 u128 128),Z4394⟩⟩,⟨⟨⟨Z300,Z4610,Z300,Z300⟩,⟨Z1500,Z6770,Z1500,Z1500⟩,Z2585,Z3645⟩,⟨⟨Z724,(R (R Z4777 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1761 u66 66),Z6927,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2805,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u116 Z1028 116),Z5366,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1997 101),Z7118,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2979 121),Z4242⟩,⟨⟨Z1242,Z6254,Z1242,Z1242⟩,⟨(R u101 Z2317 101),Z7558,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3277,Z4444⟩⟩,⟨⟨⟨(R u74 Z491 74),Z4656,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1530,(R Z6820 u24 24),Z1530,Z1530⟩,(R u116 Z2678 116),Z3722⟩,⟨⟨(R u80 Z813 80),(R (R Z4827 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1825,(R Z6977 u24 24),Z1825,Z1825⟩,Z2853,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z1095,Z5770,Z1095,Z1095⟩,⟨(R Z2062 u72 72),(R Z7334 u24 24),(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u116 (R u108 Z3098 108) 116),Z4300⟩,⟨⟨(R Z1331 u10 10),(R Z6482 u24 24),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2401,(R Z7657 u24 24),Z2401,Z2401⟩,Z3373,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4536,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u91 Z1389 91),Z6622,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2443,Z7707,Z2443,Z2443⟩,Z3508⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4706,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1570 27),Z6853,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2699 116),Z3811⟩,⟨⟨Z924,(R (R Z4867 u8 8) u72 72),Z924,Z924⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z7007,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,(R u57 Z2926 57),(R Z4096 u76 76)⟩,⟨⟨Z1141,Z6030,Z1141,Z1141⟩,⟨(R u108 Z2200 108),Z7375,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3202,Z4356⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4576,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R Z1446 u76 76),(R Z6736 u24 24),(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R Z2567 u52 52),(R Z7767 u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3579⟩,⟨⟨(R u46 Z681 46),(R (R Z4754 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u80 Z1644 80),Z6891,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2778 u38 38),Z3866⟩,⟨⟨Z985,(R (R Z4901 u8 8) u72 72),Z985,Z985⟩,⟨(R u101 Z1932 101),(R Z7083 u24 24),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2950 57),Z4186⟩,⟨⟨(R Z1196 u85 85),Z6094,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 (R Z2271 u76 76) 108),Z7522,(R u108 (R Z2271 u76 76) 108),(R u108 (R Z2271 u76 76) 108)⟩,Z3265,Z4408⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u39 39),Z4620,(R (R (R Z326 u3 3) u5 5) u39 39),(R (R (R Z326 u3 3) u5 5) u39 39)⟩,⟨Z1505,Z6777,Z1505,Z1505⟩,Z2594,Z3668⟩,⟨⟨(R u80 Z752 80),(R (R Z4802 u8 8) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1773,(R Z6947 u24 24),Z1773,Z1773⟩,Z2813,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z1032,Z5431,Z1032,Z1032⟩,⟨Z2009,Z7128,Z2009,Z2009⟩,(R u57 (R u27 Z3003 27) 57),Z4260⟩,⟨⟨(R Z1250 u72 72),Z6362,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u46 Z2342 46),(R Z7635 u24 24),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3281,Z4460⟩⟩,⟨⟨⟨(R (R u74 (R Z509 u66 66) 74) u76 76),Z4664,(R (R u74 (R Z509 u66 66) 74) u76 76),(R (R u74 (R Z509 u66 66) 74) u76 76)⟩,⟨Z1539,(R Z6827 u24 24),Z1539,Z1539⟩,(R u116 Z2682 116),Z3747⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4836 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1848,Z6982,Z1848,Z1848⟩,Z2857,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u21 Z1103 21),Z5848,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u121 Z2093 121),(R (R Z7342 u24 24) u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3132 121),Z4310⟩,⟨⟨Z1348,(R (R Z6492 u24 24) u128 128),Z1348,Z1348⟩,⟨Z2411,(R Z7664 u24 24),Z2411,Z2411⟩,Z3382,Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4514,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1377 27),Z6534,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2424,(R (R Z7681 u24 24) u128 128),Z2424,Z2424⟩,Z3390⟩,⟨⟨(R u27 Z522 27),Z4676,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1544,Z6834,Z1544,Z1544⟩,(R u116 Z2687 116),Z3757⟩,⟨⟨(R Z878 u85 85),(R (R Z4847 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u108 Z1855 108),Z6990,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2867,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z1114,Z5986,Z1114,Z1114⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7350,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z3143 121),Z4326⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4546,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1398 27),(R Z6719 u24 24),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7736,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3522⟩,⟨⟨(R Z642 u5 5),Z4716,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1590 91),Z6861,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2729 101),Z3823⟩,⟨⟨(R Z934 u66 66),(R (R Z4882 u8 8) u72 72),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1893 101),(R Z7015 u128 128),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2934 121),(R Z4112 u76 76)⟩,⟨⟨(R Z1146 u85 85),(R Z6056 u24 24),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2222,(R Z7503 u24 24),Z2222,Z2222⟩,(R (R Z3210 u110 110) u128 128),Z4368⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4586,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1483,Z6743,Z1483,Z1483⟩,⟨Z2577,Z7815,Z2577,Z2577⟩,Z3613⟩,⟨⟨(R u74 Z702 74),(R (R Z4762 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6899,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2797,Z3891⟩,⟨⟨Z1016,Z5136,Z1016,Z1016⟩,⟨(R u101 Z1941 101),(R Z7108 u24 24),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2956 57),Z4212⟩,⟨⟨Z1228,(R Z6122 u24 24),Z1228,Z1228⟩,⟨Z2276,(R Z7530 u128 128),Z2276,Z2276⟩,Z3270,Z4418⟩⟩,⟨⟨⟨Z352,Z4638,Z352,Z352⟩,⟨Z1511,Z6798,Z1511,Z1511⟩,(R u116 Z2626 116),Z3692⟩,⟨⟨(R u80 Z758 80),(R (R Z4811 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1813,Z6956,Z1813,Z1813⟩,(R Z2829 u39 39),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u21 Z1044 21),Z5454,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),(R Z7136 u128 128),(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,(R u121 (R u91 Z3038 91) 121),Z4280⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6450 u24 24),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z7644 u24 24),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3326,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4522,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1381 91),Z6552,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2431,Z7688,Z2431,Z2431⟩,Z3436⟩,⟨⟨(R u91 Z555 91),Z4684,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1548,Z6839,Z1548,Z1548⟩,(R u116 Z2692 116),Z3780⟩,⟨⟨Z898,(R (R Z4856 u8 8) u72 72),Z898,Z898⟩,⟨(R u108 Z1859 108),Z6996,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u116 Z2891 116),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z1134,Z5993,Z1134,Z1134⟩,⟨(R u74 Z2163 74),Z7359,(R u74 Z2163 74),(R u74 Z2163 74)⟩,Z3155,Z4336⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4556,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1402 27),Z6723,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2529 121),Z7743,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3564⟩,⟨⟨Z666,Z4724,Z666,Z666⟩,⟨(R u91 Z1597 91),Z6881,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2740 101),Z3854⟩,⟨⟨(R u27 Z954 27),(R (R Z4888 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1897 101),Z7034,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2941 121),Z4130⟩,⟨⟨Z1181,Z6064,Z1181,Z1181⟩,⟨(R u108 Z2254 108),(R Z7510 u24 24),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3251,Z4380⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4604,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1496,(R Z6767 u24 24),Z1496,Z1496⟩,(R u116 Z2581 116),Z3620⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R (R Z4767 u8 8) u72 72),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1726,Z6922,Z1726,Z1726⟩,Z2802,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u116 Z1025 116),Z5174,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1988 101),(R Z7115 u24 24),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2976 121),Z4232⟩,⟨⟨Z1236,Z6238,Z1236,Z1236⟩,⟨(R u37 Z2291 37),Z7543,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3274,Z4428⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4648,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1524,(R Z6805 u128 128),Z1524,Z1524⟩,(R u116 Z2674 116),Z3713⟩,⟨⟨Z776,(R (R Z4820 u8 8) u72 72),Z776,Z776⟩,⟨Z1818,(R Z6972 u24 24),Z1818,Z1818⟩,Z2839,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5472,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R Z2059 u72 72),Z7311,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R (R Z3076 u44 44) u52 52),Z4292⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z6460 u24 24),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2389,(R (R Z7651 u24 24) u128 128),Z2389,Z2389⟩,Z3337,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4530,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u91 Z1385 91),Z6564,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,Z7695,Z2435,Z2435⟩,Z3446⟩,⟨⟨(R (R (R Z587 u10 10) u16 16) u44 44),Z4696,(R (R (R Z587 u10 10) u16 16) u44 44),(R (R (R Z587 u10 10) u16 16) u44 44)⟩,⟨(R u27 Z1559 27),Z6846,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2696 116),Z3789⟩,⟨⟨Z913,(R (R Z4864 u8 8) u72 72),Z913,Z913⟩,⟨(R u116 Z1863 116),Z7001,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z2904 116),(R Z4080 u76 76)⟩,⟨⟨Z1138,Z6018,Z1138,Z1138⟩,⟨(R Z2195 u44 44),Z7367,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u46 Z3174 46),Z4348⟩⟩,⟨⟨⟨Z161,Z4568,Z161,Z161⟩,⟨(R u91 Z1422 91),(R Z6730 u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2562 u52 52),Z7760,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3574⟩,⟨⟨Z671,Z4732,Z671,Z671⟩,⟨(R u80 Z1635 80),Z6887,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2771,Z3861⟩,⟨⟨(R u91 Z977 91),(R (R Z4898 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1902 101),(R Z7056 u24 24),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2947 57),Z4164⟩,⟨⟨Z1193,Z6082,Z1193,Z1193⟩,⟨(R u108 Z2263 108),Z7514,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3259 u128 128),Z4396⟩⟩,⟨⟨⟨(R (R (R (R Z322 u3 3) u5 5) u8 8) u39 39),Z4612,(R (R (R (R Z322 u3 3) u5 5) u8 8) u39 39),(R (R (R (R Z322 u3 3) u5 5) u8 8) u39 39)⟩,⟨Z1501,Z6771,Z1501,Z1501⟩,Z2586,Z3661⟩,⟨⟨Z739,(R (R Z4783 u8 8) u72 72),Z739,Z739⟩,⟨(R Z1762 u66 66),Z6929,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2806,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z1029,Z5399,Z1029,Z1029⟩,⟨(R u101 Z1998 101),Z7119,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2980 121),Z4244⟩,⟨⟨Z1245,Z6255,Z1245,Z1245⟩,⟨(R u101 Z2320 101),Z7559,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3278,Z4448⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4658,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1533,(R Z6821 u24 24),Z1533,Z1533⟩,(R u116 Z2679 116),Z3742⟩,⟨⟨(R u80 Z819 80),(R (R Z4828 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1831,(R Z6979 u24 24),Z1831,Z1831⟩,Z2854,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u21 Z1100 21),Z5773,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2063 u72 72),(R Z7335 u24 24),(R Z2063 u72 72),(R Z2063 u72 72)⟩,Z3105,Z4304⟩,⟨⟨Z1344,(R Z6484 u24 24),Z1344,Z1344⟩,⟨(R Z2403 u39 39),(R Z7658 u24 24),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3376,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4538,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u91 Z1391 91),(R Z6710 u128 128),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2449 46),Z7709,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3512⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u44 44),Z4708,(R (R (R Z591 u10 10) u16 16) u44 44),(R (R (R Z591 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1580 91),Z6854,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2700,Z3814⟩,⟨⟨Z927,(R (R Z4869 u8 8) u72 72),Z927,Z927⟩,⟨(R u101 Z1889 101),(R Z7008 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2929 57),(R Z4100 u76 76)⟩,⟨⟨(R Z1142 u85 85),Z6032,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z2201 108),(R Z7376 u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R (R Z3205 u110 110) u128 128),Z4358⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4578,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,⟨Z1447,Z6737,Z1447,Z1447⟩,⟨(R u116 Z2568 116),Z7771,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3589⟩,⟨⟨(R u46 Z691 46),(R (R Z4756 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u80 Z1646 80),Z6892,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R Z2779 u38 38),Z3868⟩,⟨⟨Z989,(R (R Z4902 u8 8) u72 72),Z989,Z989⟩,⟨(R u101 Z1934 101),Z7085,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2951 57),Z4192⟩,⟨⟨(R Z1197 u85 85),Z6096,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 (R Z2272 u76 76) 108),Z7523,(R u108 (R Z2272 u76 76) 108),(R u108 (R Z2272 u76 76) 108)⟩,Z3266,Z4410⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4624,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1507,(R Z6794 u24 24),Z1507,Z1507⟩,(R Z2616 u52 52),Z3670⟩,⟨⟨(R u80 Z753 80),(R (R Z4803 u8 8) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z6949,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩,Z2815,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨(R u116 Z1033 116),Z5432,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z2011,Z7129,Z2011,Z2011⟩,(R u57 (R u27 Z3012 27) 57),Z4264⟩,⟨⟨(R Z1251 u72 72),Z6364,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u46 Z2345 46),(R Z7638 u24 24),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3282,Z4462⟩⟩,⟨⟨⟨(R u74 (R Z510 u66 66) 74),Z4666,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1540,(R (R Z6828 u24 24) u128 128),Z1540,Z1540⟩,(R u116 Z2683 116),Z3750⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4838 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1851,Z6983,Z1851,Z1851⟩,Z2858,(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R u21 Z1104 21),Z5954,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2112,Z7343,Z2112,Z2112⟩,(R u121 Z3136 121),Z4312⟩,⟨⟨(R u74 Z1350 74),Z6494,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2414,(R Z7665 u24 24),Z2414,Z2414⟩,Z3384,Z4506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23486 ok23486)
