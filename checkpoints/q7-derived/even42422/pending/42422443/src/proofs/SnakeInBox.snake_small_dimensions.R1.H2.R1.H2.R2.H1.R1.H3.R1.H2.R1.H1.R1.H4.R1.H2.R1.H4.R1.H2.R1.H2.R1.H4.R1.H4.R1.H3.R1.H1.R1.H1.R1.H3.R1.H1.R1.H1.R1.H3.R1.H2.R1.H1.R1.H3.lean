import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33198 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457327) (lf 129752707727386) (lf 90119)) (node (lf 1335331) (lf 6641584554839210524696) (lf 1335331) (lf 1335331)) (node (lf 2654308) (lf 1112467182681440268) (lf 2654308) (lf 2654308)) (node (lf 9298240007368016167084) (lf 8191147077034557440008) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10805698697) (lf 3490145) (lf 129754184122416) (lf 10805698697)) (node (lf 368653) (lf 1080987066340999196) (lf 368653) (lf 368653)) (node (lf 7852433429) (lf 990890334245060628) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056518695862450) (lf 84671790792716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619768329) (lf 1035935127148740636) (lf 140752387571806) (lf 18143619768329)) (node (lf 3825639445) (lf 1144024267790204968) (lf 3825639445) (lf 3825639445)) (node (lf 53332690001951) (lf 1071953475719815216) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768221) (lf 84671925010446) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 720662262378037388) (lf 109964250529850) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8389091373) (lf 9150611983537613340730) (lf 8389091373) (lf 8389091373)) (node (lf 61029808365639) (lf 1044956066809086003) (lf 61029808365639) (lf 61029808365639)) (node (lf 9482770506747171700928) (lf 792714902975676436) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 10000343173) (lf 3277117) (lf 990879885126320160) (lf 10000343173)) (node (lf 3154452519) (lf 8265105198911463276568) (lf 3154452519) (lf 3154452519)) (node (lf 1486246157188972554) (lf 135799081926668) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 140203907735787) (lf 1062924286098538504) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5570256915) (lf 3309935) (lf 140746078945350) (lf 5570256915)) (node (lf 61027123585039) (lf 8412490003615593103390) (lf 61027123585039) (lf 61027123585039)) (node (lf 1108007568553951382) (lf 98416626106394) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547861) (lf 96766418878476) (lf 16443547861) (lf 16443547861))) (node (node (lf 828750302635278472) (lf 131954482855966) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515687) (lf 1080987067414741036) (lf 1515687) (lf 1515687)) (node (lf 9371954918370892693662) (lf 135805256138822) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 8707655914397899292686) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550798358) (lf 1135014321366990912) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11658900732827557789724) (lf 1026938376207237206) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 136904835916005) (lf 8707493781512778776584) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227913) (lf 990873288056635412) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3227975) (lf 130852622024736) (lf 1122313)) (node (lf 3825541129) (lf 6862945485923151052828) (lf 3825541129) (lf 3825541129)) (node (lf 1695823) (lf 806229005224329230) (lf 1695823) (lf 1695823)) (node (lf 141303419363565) (lf 8707908112678497615880) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182981059645553156114) (lf 3391869) (lf 1062977062656868422) (lf 10182981059645553156114)) (node (lf 35737416605737) (lf 9371954882630858309662) (lf 35737416605737) (lf 35737416605737)) (node (lf 16846151899) (lf 98417028759584) (lf 16846151899) (lf 16846151899)) (node (lf 13872496543863466164280) (lf 1071933684510752780) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 981886983952621714) (lf 878297596391964716) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639541) (lf 1026930677881012270) (lf 8120639541) (lf 8120639541)) (node (lf 123710025212065) (lf 122052099571763) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841345) (lf 1152999578523009038) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8191210140627843104918) (lf 1144030866671910996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 135800423866400) (lf 12819325103) (lf 12819325103)) (node (lf 9150634525732254580904) (lf 5903624711100845686792) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3358995) (lf 9445732846229017837588) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1206988891270258698) (lf 3408215) (lf 9445804910420125663264) (lf 1206988891270258698)) (node (lf 11745468579) (lf 8412526031313100505116) (lf 11745468579) (lf 11745468579)) (node (lf 184724396580942) (lf 1044933529370951694) (lf 184724396580942) (lf 184724396580942)) (node (lf 811091) (lf 8781289767206029213708) (lf 811091) (lf 811091))) (node (node (lf 2080563219) (lf 954870333587488792) (lf 1062971565098647632) (lf 2080563219)) (node (lf 16174686381) (lf 9150395800859894513704) (lf 16174686381) (lf 16174686381)) (node (lf 139103053766869) (lf 96765009772592) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 8707908114877520871436) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129505521677) (lf 954870335063883822) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 1080969475765305396) (lf 16711622809) (lf 16711622809)) (node (lf 7315726437) (lf 140754065293392) (lf 7315726437) (lf 7315726437)) (node (lf 141304358969569) (lf 8707908115977032499214) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10625756967207516209176) (lf 1117019164512288870) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197744817) (lf 98415418146824) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056427) (lf 8707556831907562078216) (lf 2056427) (lf 2056427)) (node (lf 3326235) (lf 990876586591436826) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1161947396767301638) (lf 3260721) (lf 8707854079378573721626) (lf 1161947396767301638)) (node (lf 6778331171) (lf 6862999526919656341528) (lf 6778331171) (lf 6778331171)) (node (lf 1468220762757849094) (lf 806229005090111500) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9298240007367613317292) (lf 74772159971336) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11879424137) (lf 3457383) (lf 8560280138883256778800) (lf 11879424137)) (node (lf 11879686285) (lf 9298185919634883772444) (lf 11879686285) (lf 11879686285)) (node (lf 134155184283858) (lf 1062947928283119636) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131093) (lf 6493974566855176880140) (lf 8121131093) (lf 8121131093))) (node (node (lf 31338296188937) (lf 1144021518205829148) (lf 130857722298476) (lf 31338296188937)) (node (lf 134152768102578) (lf 900818893063749676) (lf 134152768102578) (lf 134152768102578)) (node (lf 69825364418591) (lf 12013142086) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 720654010402734094) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302559) (lf 131954483085370) (lf 1302559) (lf 1302559)) (node (lf 8389140533) (lf 9298276008120105762874) (lf 8389140533) (lf 8389140533)) (node (lf 131407277777063) (lf 1112516666208354398) (lf 131407277777063) (lf 131407277777063)) (node (lf 9482761497348356702400) (lf 8191147083631627206676) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 1153009474127577120) (lf 4764803079)) (node (lf 15503532199) (lf 9298194924635115274264) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 16577036300) (lf 1925325) (lf 1925325)) (node (lf 140203907735759) (lf 127552476479496) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 3506547) (lf 15838576710) (lf 10403111059)) (node (lf 11879702671) (lf 6862999530218191224862) (lf 11879702671) (lf 11879702671)) (node (lf 1794139) (lf 990876586591281178) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 9395814412) (lf 991351) (lf 991351))) (node (node (lf 50031738740763) (lf 878296496611885096) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466535) (lf 1117024660526923820) (lf 1466535) (lf 1466535)) (node (lf 70925010329693) (lf 130849870561350) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887647) (lf 990869989521670158) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606352326811) (lf 123158725681248) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592287) (lf 1117018065336205412) (lf 4362592287) (lf 4362592287)) (node (lf 132506789404841) (lf 5682236760618164142088) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178765) (lf 1071938082557263892) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188972293469052934) (lf 3342667) (lf 8707854082677108604960) (lf 1188972293469052934)) (node (lf 57727649128457) (lf 9150341751067296202780) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465167) (lf 1112485874513608718) (lf 5436465167) (lf 5436465167)) (node (lf 141303419363505) (lf 9445795890026731372552) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117108257235077) (lf 3383707) (lf 14764703824) (lf 117108257235077)) (node (lf 1369129474381414440) (lf 6641602578033813061672) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1810525) (lf 12013797408) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 127552744914956) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214830107) (lf 109962705862667) (lf 2214830107) (lf 2214830107)) (node (lf 3825541145) (lf 9371954891426951331886) (lf 3825541145) (lf 3825541145)) (node (lf 123709958095008) (lf 127550328799283) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926889590881) (lf 129751902421006) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1318945) (lf 1144031966183538774) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 630578722608611336) (lf 17114325167) (lf 17114325167)) (node (lf 7315742819) (lf 8117233999950018412552) (lf 7315742819) (lf 7315742819)) (node (lf 3227925) (lf 720660608143589402) (lf 3227925) (lf 3227925)))) (node (node (node (lf 918828892453707908) (lf 3539287) (lf 999895880608301104) (lf 918828892453707908)) (node (lf 102266259734690) (lf 9371756723147742019612) (lf 102266259734690) (lf 102266259734690)) (node (lf 22549364817) (lf 720657307662549012) (lf 22549364817) (lf 22549364817)) (node (lf 2056437) (lf 6493920523659648335884) (lf 2056437) (lf 2056437))) (node (node (lf 10268893331) (lf 1135014318682636312) (lf 1153049056546455632) (lf 10268893331)) (node (lf 16174817457) (lf 8486340035802906968104) (lf 16174817457) (lf 16174817457)) (node (lf 123709890928797) (lf 96765009854512) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816699) (lf 6493920524759159963662) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241361941) (lf 1135014320159031342) (lf 6241361941) (lf 6241361941)) (node (lf 11585104751532957909018) (lf 1080989266974900276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 958565) (lf 14899634270) (lf 958565) (lf 958565)) (node (lf 141304358772929) (lf 8191048004439824875540) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 106113677910169) (lf 139654084452478) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695649) (lf 12013600776) (lf 141300197695649) (lf 141300197695649)) (node (lf 1639378441399517284) (lf 720650712538939400) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211553) (lf 1071941381092065306) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 8707908122574102265882) (lf 1204359)) (node (lf 6778429481) (lf 9297969744653746339864) (lf 6778429481) (lf 6778429481)) (node (lf 1646728) (lf 1112477078286237708) (lf 1646728) (lf 1646728)) (node (lf 69826438324271) (lf 1044909887320539144) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96766553849992) (lf 3178861) (lf 8707863098672456384560) (lf 96766553849992)) (node (lf 129754184654988) (lf 9298275991627431346204) (lf 129754184654988) (lf 129754184654988)) (node (lf 134155184283796) (lf 720660606197432346) (lf 134155184283796) (lf 134155184283796)) (node (lf 7852564565) (lf 8117288045344570212364) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330428900450345598984) (lf 878304192522305566) (lf 8707908158857985982556) (lf 10330428900450345598984)) (node (lf 466995) (lf 9371783753541599313964) (lf 466995) (lf 466995)) (node (lf 123710025162911) (lf 1466438) (lf 123710025162911) (lf 123710025162911)) (node (lf 1153060609606975708) (lf 8781370833098833657870) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 52229017165847) (lf 109964250579008) (lf 52229017165847) (lf 52229017165847)) (node (lf 3557138461) (lf 1117002671636545600) (lf 3557138461) (lf 3557138461)) (node (lf 1108013067185963174) (lf 1071984262045827123) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3252619) (lf 81369229738004) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 1044923081460154400) (lf 4764917767)) (node (lf 1384489) (lf 6862900449926877265948) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 999897532962947084) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 8560280116893024223240) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46730922074131) (lf 3408249) (lf 1044956066809086022) (lf 46730922074131)) (node (lf 16040452263) (lf 9150395795362336374814) (lf 16040452263) (lf 16040452263)) (node (lf 6241869851) (lf 1112516661644951578) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 1062926485121712140) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957988797898440714) (lf 109964250382376) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023615) (lf 8486313017503677579310) (lf 2023615) (lf 2023615)) (node (lf 70925010329633) (lf 655411) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445881521099734106334) (lf 1071934784022298638) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606352326799) (lf 136352865214584) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341883) (lf 139654084493438) (lf 8523341883) (lf 8523341883)) (node (lf 136904835899593) (lf 78074452492296) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293453) (lf 127553281785876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7379454317793297612932) (lf 3260753) (lf 8707863089876363362336) (lf 7379454317793297612932)) (node (lf 128105521225897) (lf 8486276978811053899804) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449862223) (lf 98415820800014) (lf 7449862223) (lf 7449862223)) (node (lf 141303419314353) (lf 6493893502061884063756) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7822122132367603810436) (lf 3211649) (lf 15972810832) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 6641611585233067819048) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725987057693) (lf 1044923082466983968) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 8191345237617185357836) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 1008913530458210348) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622761) (lf 900822192135553076) (lf 12416622761) (lf 12416622761)) (node (lf 1859683) (lf 129750358917200) (lf 1859683) (lf 1859683)) (node (lf 14167680482238421467200) (lf 8560280120191559106574) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 53330676293663) (lf 1135030264486920288) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862583857) (lf 806225706286743560) (lf 70922862583857) (lf 70922862583857)) (node (lf 16040960235) (lf 8781316786604770230280) (lf 16040960235) (lf 16040960235)) (node (lf 3375385) (lf 792718201510559770) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9961593105864873598986) (lf 3277149) (lf 990888681219424304) (lf 9961593105864873598986)) (node (lf 128655344124066) (lf 1080966175619760156) (lf 128655344124066) (lf 128655344124066)) (node (lf 14430150867) (lf 98416223371284) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 8117234002149041668108) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 878300893853155356) (lf 122060555403356) (lf 10671546515)) (node (lf 483379) (lf 954873083440300072) (lf 483379) (lf 483379)) (node (lf 8265136760400524181660) (lf 16577331248) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389615709) (lf 8191020979543525720078) (lf 8389615709) (lf 8389615709))) (node (node (lf 121506840682651) (lf 954870335466537012) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362559541) (lf 1080969476167958586) (lf 4362559541) (lf 4362559541)) (node (lf 1099008067021611234) (lf 15570231400) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224686305) (lf 720657308937617428) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 106113677893785) (lf 6198808653873847435288) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027620231119008) (lf 1044933528968298504) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1639378441399468076) (lf 8560009900915381501960) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3178789) (lf 999883785980477466) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 8191147090228696973344) (lf 1597587)) (node (lf 1315106070263562274) (lf 8486340027006813945880) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 745551) (lf 76973800472588) (lf 745551) (lf 745551)) (node (lf 13503516619794991923246) (lf 9127460872) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 3309933) (lf 122052099571782) (lf 1204243)) (node (lf 34637904994319) (lf 6862945487022662680606) (lf 34637904994319) (lf 34637904994319)) (node (lf 12618104422856248672278) (lf 84667093377050) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114357) (lf 8781370831999322030092) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715631349897) (lf 963877533244899358) (lf 9445804944504986124382) (lf 101715631349897)) (node (lf 319511) (lf 9298023798844391161900) (lf 319511) (lf 319511)) (node (lf 9371954918371161194702) (lf 135804450734150) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089087) (lf 96766553096206) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915351) (lf 1026927930309902400) (lf 52228882915351) (lf 52228882915351)) (node (lf 11658630516849915559964) (lf 9298194946625347829824) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 57731273498665) (lf 630578719320277000) (lf 57731273498665) (lf 57731273498665)) (node (lf 3383707) (lf 1062930883168223252) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 120957017227296) (lf 11208302727)) (node (lf 57727112241161) (lf 9297870667660967264284) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611405) (lf 1112516660705427468) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762365821102) (lf 8560289124092278980616) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801187861) (lf 3506553) (lf 1044957166320730182) (lf 46732801187861)) (node (lf 8781505959783715618958) (lf 9297996769550045495326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832853203) (lf 1153006175592538138) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 990868890010124300) (lf 2039929) (lf 2039929))) (node (node (lf 837756402579759250) (lf 131954482937896) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361316282518) (lf 1080969475362652206) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010214945) (lf 120952453726259) (lf 70925010214945) (lf 70925010214945)) (node (lf 9408965512754617893054) (lf 999877188910710798) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606218043535) (lf 1026937276360065108) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 1135039062526099552) (lf 12953575611) (lf 12953575611)) (node (lf 132506789159081) (lf 8707502788712033533960) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244303) (lf 8560280123490093989908) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155085) (lf 3391829) (lf 8781695102167609573408) (lf 1155085)) (node (lf 1044931881915957384) (lf 6862972507520915324956) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966972559) (lf 12013649934) (lf 14966972559) (lf 14966972559)) (node (lf 1153054011597586608) (lf 8117206980551277395980) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 7822230220957885309060) (lf 878300893584719896) (lf 1062970465587003472) (lf 7822230220957885309060)) (node (lf 106114751766697) (lf 7084360464600666636328) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492374438441861148) (lf 1071944680231256096) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523833403) (lf 8560289126291302236172) (lf 8523833403) (lf 8523833403))) (node (node (lf 18143888187405) (lf 1135014320024813612) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 1080966177230372916) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 130849870561360) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002353) (lf 8560289127390813863950) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 53330676293657) (lf 1117018065000661092) (lf 53330676293657) (lf 53330676293657)) (node (lf 8657575969) (lf 720650710592782344) (lf 8657575969) (lf 8657575969)) (node (lf 16040943843) (lf 693629114774667272) (lf 16040943843) (lf 16040943843)) (node (lf 3522841) (lf 8707655920994969059354) (lf 3522841) (lf 3522841)))) (node (node (node (lf 927837191354310790) (lf 3318163) (lf 1071953475720052784) (lf 927837191354310790)) (node (lf 7315267629) (lf 1080969474154692636) (lf 7315267629) (lf 7315267629)) (node (lf 6241820755) (lf 9932529684) (lf 6241820755) (lf 6241820755)) (node (lf 2056419) (lf 5903651734897633214476) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 140752253354076) (lf 14429642887)) (node (lf 1532083) (lf 1035937876733116456) (lf 1532083) (lf 1532083)) (node (lf 9298167940976408625308) (lf 1044933531652653104) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389566573) (lf 9445399576558056931342) (lf 8389566573) (lf 8389566573))) (node (node (lf 88521223348365) (lf 1116999922052169780) (lf 88521223348365) (lf 88521223348365)) (node (lf 3959857197) (lf 1080987068354265146) (lf 3959857197) (lf 3959857197)) (node (lf 134156258181349) (lf 15972810803) (lf 134156258181349) (lf 134156258181349)) (node (lf 141303956250817) (lf 8191075026037589147668) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 12953329817) (lf 8412417942723020161048) (lf 12953329817) (lf 12953329817)) (node (lf 1728707) (lf 1071955126732570632) (lf 1728707) (lf 1728707)) (node (lf 139104396091565) (lf 792708305905909768) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309861) (lf 1153006175592775706) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 130852219371546) (lf 155655)) (node (lf 1368227) (lf 6862945483724127797272) (lf 1368227) (lf 1368227)) (node (lf 21744091220) (lf 806225706555179020) (lf 21744091220) (lf 21744091220)) (node (lf 8855504637150434525356) (lf 8560081958509419560968) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11879440521) (lf 3514795) (lf 130853695766576) (lf 11879440521)) (node (lf 892973) (lf 9371954881531346681884) (lf 892973) (lf 892973)) (node (lf 12544308438262509879316) (lf 999897533499818004) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 8117261023746805940236) (lf 2007157) (lf 2007157))) (node (node (lf 18143619751945) (lf 131954482839580) (lf 129757942218856) (lf 18143619751945)) (node (lf 434197) (lf 1080987067146305576) (lf 434197) (lf 434197)) (node (lf 69825498701855) (lf 1071955129416925232) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180253) (lf 8191048001141289992206) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489084564) (lf 954870335869190202) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389091357) (lf 9150620990736868098106) (lf 8389091357) (lf 8389091357)) (node (lf 108203214782563847118798886) (lf 1062970470351863900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9482770506747171569856) (lf 792714903646765076) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 10000375941) (lf 3309885) (lf 999887084515278880) (lf 10000375941)) (node (lf 6912548903) (lf 8412679151501408124952) (lf 6912548903) (lf 6912548903)) (node (lf 1695949) (lf 9395658764) (lf 1695949) (lf 1695949)) (node (lf 132507192090799) (lf 1071931485487497224) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 14764703814) (lf 82814444134824463330082835)) (node (lf 11142112670088899641358) (lf 1080958479172468766) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 135254360342678) (lf 135800021450778) (lf 135254360342678) (lf 135254360342678)) (node (lf 16443547829) (lf 8191147079233580695564) (lf 16443547829) (lf 16443547829))) (node (node (lf 828750302635262088) (lf 1116999920575774750) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515671) (lf 9371954890327439704108) (lf 1515671) (lf 1515671)) (node (lf 9371950412022486253726) (lf 129754385449030) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 8781442890692871716878) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550765582) (lf 1144021520621748288) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11658900736126092673052) (lf 1117010368754810966) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 128108608659657) (lf 8781280757807751200776) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260681) (lf 999880487445594132) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188972293469052934) (lf 3342663) (lf 140748226822176) (lf 1188972293469052934)) (node (lf 7046897705) (lf 900812294920142876) (lf 7046897705) (lf 7046897705)) (node (lf 5436465223) (lf 1112473779885522958) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107185) (lf 8781695088973470040072) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108257235091) (lf 3416479) (lf 1071986461069115462) (lf 117108257235091)) (node (lf 11215908654132681343016) (lf 8486529181489698734110) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070875) (lf 87968916832288) (lf 14967070875) (lf 14967070875)) (node (lf 13872528070710259417144) (lf 1152998479011381260) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1286173) (lf 878300894926897196) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 1117002670428586030) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490593) (lf 122057803939920) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808609) (lf 120955809267726) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8191210140627843104910) (lf 1008923977362178134) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 135804450734131) (lf 12819325087) (lf 12819325087)) (node (lf 9150666052578913616040) (lf 6493920521460625080328) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391763) (lf 8707908119275567382548) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11610988677) (lf 3424599) (lf 96762392526896) (lf 11610988677)) (node (lf 12550791341) (lf 8486313007608072929308) (lf 12550791341) (lf 12550791341)) (node (lf 22549241934) (lf 1112516660839645198) (lf 22549241934) (lf 22549241934)) (node (lf 679987) (lf 9445372553860781031436) (lf 679987) (lf 679987))) (node (node (lf 5838659603) (lf 1008913529116033048) (lf 1071978764487606352) (lf 5838659603)) (node (lf 12953460905) (lf 900822191330246696) (lf 12953460905) (lf 12953460905)) (node (lf 121510733455517) (lf 135801497763888) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598971) (lf 9445777877827245113356) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241394717) (lf 1026927929101942830) (lf 6241394717) (lf 6241394717)) (node (lf 1531963) (lf 9371810779537410097204) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 14764703795) (lf 7315726437) (lf 7315726437)) (node (lf 141304358969537) (lf 9445795893325266255886) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10805829789) (lf 1135033563021803622) (lf 10805829789) (lf 10805829789)) (node (lf 141300197744801) (lf 74774777298952) (lf 141300197744801) (lf 141300197744801)) (node (lf 1941613) (lf 8781343808202534502408) (lf 1941613) (lf 1941613)) (node (lf 3440927) (lf 999883785980395546) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 8560289133987883630618) (lf 1204357)) (node (lf 6778363939) (lf 7896017195049270280216) (lf 6778363939) (lf 6778363939)) (node (lf 1468229558850871302) (lf 1112473779751305228) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1957999) (lf 9127378952) (lf 1957999) (lf 1957999))) (node (node (lf 11879587981) (lf 3506535) (lf 8707854091473201627184) (lf 11879587981)) (node (lf 15906250925) (lf 9150620974244193681436) (lf 15906250925) (lf 15906250925)) (node (lf 120960574963860) (lf 1112518860265586708) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131061) (lf 720652910891106316) (lf 8121131061) (lf 8121131061))) (node (node (lf 84626873552489231146975240) (lf 878294296917508126) (lf 140753461313646) (lf 84626873552489231146975240)) (node (lf 1098979476296319124) (lf 1080962878158569516) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105784551419033653416149022) (lf 7986610246) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527069) (lf 720654011073822734) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022454287) (lf 1116999922454822970) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362444829) (lf 1008916280579457088) (lf 4362444829) (lf 4362444829)) (node (lf 131407143526567) (lf 1062971565098647603) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162371) (lf 8560081965106489327636) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 10738073632) (lf 1543626759)) (node (lf 11745419427) (lf 1144046256949018648) (lf 11745419427) (lf 11745419427)) (node (lf 1695939) (lf 990890333708189708) (lf 1695939) (lf 1695939)) (node (lf 140203907735727) (lf 129751499767816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 3539315) (lf 15972810822) (lf 14161240211)) (node (lf 16040468655) (lf 8412526032412612132894) (lf 16040468655) (lf 16040468655)) (node (lf 6376104027) (lf 990890334647713818) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 990868890010042380) (lf 1040503) (lf 1040503))) (node (node (lf 85231410240267290920763402) (lf 878300894658461736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466519) (lf 1135039059036438572) (lf 1466519) (lf 1466519)) (node (lf 53332690051105) (lf 140746078863411) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887615) (lf 999877188910628878) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521357582479) (lf 125357748936804) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523358271) (lf 1117019164847833190) (lf 8523358271) (lf 8523358271)) (node (lf 136904835915977) (lf 5903597689503081414664) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195149) (lf 1153002877057892372) (lf 3195149) (lf 3195149)))) (node (node (node (lf 145138219417609) (lf 3178833) (lf 8781641058972081029152) (lf 145138219417609)) (node (lf 57728185999369) (lf 9297915703657241051164) (lf 57728185999369) (lf 57728185999369)) (node (lf 6375989319) (lf 98415820718094) (lf 6375989319) (lf 6375989319)) (node (lf 141303419347177) (lf 9445804897225986129928) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117110136316053) (lf 3441023) (lf 14898937936) (lf 117110136316053)) (node (lf 106114751783085) (lf 900814494748737576) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725718605909) (lf 990879885126164512) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315284664) (lf 129751768203276) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129505521691) (lf 109964250415148) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 8486529190285791756334) (lf 8120639529) (lf 8120639529)) (node (lf 1153045214564941984) (lf 127555362160720) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590849) (lf 130851414065166) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 18144022470681) (lf 1026943873429831776) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325151) (lf 1112466082901360648) (lf 17114325151) (lf 17114325151)) (node (lf 8255283307) (lf 8191020976244990836744) (lf 8255283307) (lf 8255283307)) (node (lf 3277077) (lf 87971265249306) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171471) (lf 3178845) (lf 1044931877553094704) (lf 1171471)) (node (lf 128654538801314) (lf 8264979100320919928860) (lf 128654538801314) (lf 128654538801314)) (node (lf 5839167571) (lf 1112477078823108628) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 666609715362562060) (lf 2007267) (lf 2007267))) (node (node (lf 10671562903) (lf 878288799225069596) (lf 1071986461069115472) (lf 10671562903)) (node (lf 8855301943827497320616) (lf 9150422822457658785832) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218653) (lf 11811577904) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 666610814874189838) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241361933) (lf 878304193998700596) (lf 6241361933) (lf 6241361933)) (node (lf 12819325083) (lf 9150620987438333214772) (lf 12819325083) (lf 12819325083)) (node (lf 130307766132963) (lf 14899142750) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224751857) (lf 8559982885914686996500) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12953329823) (lf 1135043458626453624) (lf 12953329823) (lf 12953329823)) (node (lf 141300197630113) (lf 990866690986631176) (lf 141300197630113) (lf 141300197630113)) (node (lf 1639370194860933164) (lf 87970057289736) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3277089) (lf 1153006175592693786) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 8781713113267584204826) (lf 1335431)) (node (lf 6778429485) (lf 7896044216647034552344) (lf 6778429485) (lf 6778429485)) (node (lf 15570903176) (lf 806241099718197260) (lf 15570903176) (lf 15570903176)) (node (lf 69826438291503) (lf 1062924286098456584) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96767761825932) (lf 3195245) (lf 8781650074967428808752) (lf 96767761825932)) (node (lf 1433647) (lf 9372062967922403770396) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 792718200235491354) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 8191075021639542636556) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954929301) (lf 878307491057238046) (lf 8707908159957497610334) (lf 88520954929301)) (node (lf 466967) (lf 900825490133614636) (lf 466967) (lf 466967)) (node (lf 140202833862815) (lf 2023494) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153060609606910172) (lf 9445453619753585475598) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 34636831121423) (lf 954870336271843392) (lf 34636831121423) (lf 34636831121423)) (node (lf 8389042221) (lf 9298122889031309770816) (lf 8389042221) (lf 8389042221)) (node (lf 1108016365720846502) (lf 5239505895649074839560) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 9932685332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79187223900077411688054791) (lf 3195205) (lf 1062937480238071840) (lf 79187223900077411688054791)) (node (lf 3288670247) (lf 7084261378811794538524) (lf 3288670247) (lf 3288670247)) (node (lf 1925315) (lf 1112511163147206668) (lf 1925315) (lf 1925315)) (node (lf 9372026984762366017742) (lf 8707854069482969071624) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 29139004497941) (lf 3424633) (lf 1062970465587003462) (lf 29139004497941)) (node (lf 16040583343) (lf 9297969747952281223198) (lf 16040583343) (lf 16040583343)) (node (lf 8255168603) (lf 1062947928685772826) (lf 8255168603) (lf 8255168603)) (node (lf 2089207) (lf 1071933684510670860) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957989897410068490) (lf 954870334661230632) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1368215) (lf 8412553062806469427246) (lf 1368215) (lf 1368215)) (node (lf 70925010313297) (lf 1466448) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099734106302) (lf 1152999578522927118) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 87421577519247) (lf 138551888470140) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 1080987070233313366) (lf 4228243487) (lf 4228243487)) (node (lf 128108474212521) (lf 8117206978352254140424) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326221) (lf 129752305074196) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106507) (lf 3293521) (lf 8781650066171335786528) (lf 106507)) (node (lf 128104984289417) (lf 1080958479038251036) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989263) (lf 78073312182286) (lf 6375989263) (lf 6375989263)) (node (lf 1153054011731837160) (lf 639588117598289932) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7822230220957885309074) (lf 3309953) (lf 17180917840) (lf 7822230220957885309074)) (node (lf 12953460911) (lf 6862972514117985091624) (lf 12953460911) (lf 12953460911)) (node (lf 68725718556701) (lf 1062937480237834272) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849851) (lf 8560280119092047478796) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946378253) (lf 1026927928967725100) (lf 1946378253) (lf 1946378253)) (node (lf 12416622745) (lf 8264979113515059462196) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 135805524607056) (lf 6913040483) (lf 6913040483)) (node (lf 14167680482238421270592) (lf 8707854072781503954958) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 35736342732825) (lf 1144037463741677664) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362543153) (lf 693629112828510216) (lf 4362543153) (lf 4362543153)) (node (lf 15906726115) (lf 9445399573259522048008) (lf 15906726115) (lf 15906726115)) (node (lf 3408153) (lf 792718202181648410) (lf 3408153) (lf 3408153)))) (node (node (node (lf 81605370723245044522893318) (lf 3293533) (lf 999895880608383024) (lf 81605370723245044522893318)) (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 81369229582356) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 8191020978444014092300) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 878304192388087836) (lf 127558113624156) (lf 14429642899)) (node (lf 417827) (lf 963880282695057448) (lf 417827) (lf 417827)) (node (lf 9298167940976811344028) (lf 990888681219186736) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889492573) (lf 8559955861018387841038) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 86322065875085) (lf 1008913530995081268) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362559533) (lf 131954818629690) (lf 4362559533) (lf 4362559533)) (node (lf 129757943210210) (lf 16577790056) (lf 129757943210210) (lf 129757943210210)) (node (lf 141304224686273) (lf 720657309608706068) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 12953329821) (lf 6641530511643681980440) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231053472) (lf 1112516660436992008) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 139104396091627) (lf 8707583853505326350344) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195173) (lf 1044919782925271066) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597603) (lf 3440955) (lf 8781442900588476366880) (lf 1597603)) (node (lf 1315106070263595042) (lf 9150422813661565763608) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 876623) (lf 135799081844748) (lf 876623) (lf 876623)) (node (lf 13503584176538449985582) (lf 990866690986868744) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1543675923) (lf 3342701) (lf 127550328799302) (lf 1543675923)) (node (lf 61027123601455) (lf 900812295054360606) (lf 61027123601455) (lf 61027123601455)) (node (lf 12618104419007622332438) (lf 98416626024474) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 9445453618654073847820) (lf 16980549861) (lf 16980549861))) (node (node (lf 6789122479188201341064) (lf 1008913529518686238) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93696104730989123072213014) (lf 9371810775139363586092) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8265145767599913156766) (lf 122052099489843) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023726687) (lf 8117360104038119899150) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52228882915343) (lf 1035935129564659776) (lf 52228882915343) (lf 52228882915343)) (node (lf 11658900736126495391788) (lf 1135039060378615872) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 66527500754985) (lf 630578719991365640) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424519) (lf 1071938082557181972) (lf 3424519) (lf 3424519)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 122056528871456) (lf 10134610055)) (node (lf 3825606697) (lf 9371657643955939688476) (lf 3825606697) (lf 3825606697)) (node (lf 14832738445) (lf 1071955127001006092) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762097385646) (lf 8707863076682223829000) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10182836931263069331474) (lf 3539321) (lf 1062971565098647622) (lf 10182836931263069331474)) (node (lf 1450033) (lf 8265006123018195828766) (lf 1450033) (lf 1450033)) (node (lf 16846135515) (lf 792721498770374688) (lf 16846135515) (lf 16846135515)) (node (lf 13872528070710259515496) (lf 999876089399083020) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 981871590655615122) (lf 1116999921246863400) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 954873083842953262) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 120958292295760) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 1044913185855504398) (lf 2105473) (lf 2105473))) (node (node (lf 122608365592719) (lf 131955624009812) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 1144046261780856928) (lf 12953575599) (lf 12953575599)) (node (lf 136904835670185) (lf 8781289765007005958152) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260687) (lf 8560289130689348747284) (lf 3260687) (lf 3260687)))) (node (node (node (lf 147336437276682) (lf 3490133) (lf 9445777888822361391136) (lf 147336437276682)) (node (lf 1044936279962468488) (lf 6862999529118679597084) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040714383) (lf 9530433550) (lf 16040714383) (lf 16040714383)) (node (lf 958547) (lf 8190993956846249820172) (lf 958547) (lf 958547))) (node (node (lf 1677910035) (lf 878304192119652376) (lf 1071977664975962192) (lf 1677910035)) (node (lf 11879686313) (lf 8412526037910170271784) (lf 11879686313) (lf 11879686313)) (node (lf 12839492372788973043740) (lf 1153009474127421472) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8255266875) (lf 8707863078881247084556) (lf 8255266875) (lf 8255266875))) (node (node (lf 2214830101) (lf 1144021519279570988) (lf 2214830101) (lf 2214830101)) (node (lf 16711688377) (lf 9150422829054728552500) (lf 16711688377) (lf 16711688377)) (node (lf 8634112179769926238370) (lf 140746078945331) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002337) (lf 8707863079980758712334) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10625612834976808796184) (lf 1135032463510175844) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862469153) (lf 806241099449761800) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846282987) (lf 8117261021547782684680) (lf 16846282987) (lf 16846282987)) (node (lf 3162395) (lf 8781442897289941483546) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9597722761) (lf 3342687) (lf 120958090969136) (lf 9597722761)) (node (lf 3288702989) (lf 9298023790048298139676) (lf 3288702989) (lf 3288702989)) (node (lf 5704933397) (lf 12013699092) (lf 5704933397) (lf 5704933397)) (node (lf 2056403) (lf 6493947545257412608012) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 963877533110681628) (lf 127558247841886) (lf 7895918115861830975622)) (node (lf 1466531) (lf 131954818482216) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 1112516663121346608) (lf 1826911) (lf 1826911)) (node (lf 8389501021) (lf 6493947546356924235790) (lf 8389501021) (lf 8389501021))) (node (node (lf 121506840682645) (lf 1135014320561684532) (lf 121506840682645) (lf 121506840682645)) (node (lf 3959857181) (lf 9371954898024021098554) (lf 3959857181) (lf 3959857181)) (node (lf 1892455) (lf 15973376110) (lf 1892455) (lf 1892455)) (node (lf 141303956119745) (lf 8560009907512451268628) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15100813465) (lf 1080949682676662296) (lf 15100813465) (lf 15100813465)) (node (lf 1859779) (lf 1071931486091722760) (lf 1859779) (lf 1859779)) (node (lf 132507057627309) (lf 792708306576998408) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424553) (lf 120956614574106) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 286727) (lf 3211569) (lf 140747824168986) (lf 286727)) (node (lf 1859747) (lf 9371720692151699734552) (lf 1859747) (lf 1859747)) (node (lf 56630687948871) (lf 666609718650896396) (lf 56630687948871) (lf 56630687948871)) (node (lf 9298240007368015970476) (lf 8707655911099364409352) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11879587983) (lf 3359079) (lf 140749300564016) (lf 11879587983)) (node (lf 7315234829) (lf 8486529180390187106332) (lf 7315234829) (lf 7315234829)) (node (lf 121510330785941) (lf 1044916484390150164) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389599349) (lf 8191048000041778364428) (lf 8389599349) (lf 8389599349))) (node (node (lf 31338296188949) (lf 1116999920441557020) (lf 130857453863016) (lf 31338296188949)) (node (lf 958517) (lf 9371954888128416448552) (lf 958517) (lf 958517)) (node (lf 52232909938719) (lf 1153018270220443696) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224719085) (lf 8559982882616152113166) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990879889489084556) (lf 1008913531397734458) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362510381) (lf 9298194943326812946490) (lf 4362510381) (lf 4362510381)) (node (lf 108203214755541699262988326) (lf 1062970466325332060) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9482770506746634698944) (lf 96766955749396) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1105927) (lf 3326269) (lf 1062937480237989920) (lf 1105927)) (node (lf 6912598055) (lf 9371954879332323426328) (lf 6912598055) (lf 6912598055)) (node (lf 1679555) (lf 12013633548) (lf 1679555) (lf 1679555)) (node (lf 140203907735783) (lf 1152996279988125704) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 3359091) (lf 14898937926) (lf 10134659219)) (node (lf 11142328850567662002214) (lf 9371720695450234617886) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 135254830145686) (lf 12013748250) (lf 135254830145686) (lf 135254830145686)) (node (lf 16443416757) (lf 8560081960708442816524) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269787) (lf 1135014319085289502) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 8486529189186280128556) (lf 2023609) (lf 2023609)) (node (lf 1843297) (lf 130849266253875) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 78070694854670) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88521357615255) (lf 116561655914580) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 1035953272043389028) (lf 1564735) (lf 1564735)) (node (lf 128108608659625) (lf 9445363544462503018504) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293449) (lf 1044916484390387732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 145137145552902) (lf 3162443) (lf 8191345248612301635616) (lf 145137145552902)) (node (lf 7046766601) (lf 8412471988117571960860) (lf 7046766601) (lf 7046766601)) (node (lf 6376005711) (lf 720654009127665678) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363561) (lf 9445777875628221857800) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516339658901) (lf 3441021) (lf 1153051255569743942) (lf 99516339658901)) (node (lf 1369121227842879528) (lf 9298185920734395400222) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698569883) (lf 135800424103968) (lf 14698569883) (lf 14698569883)) (node (lf 141303956283625) (lf 120955675049996) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143888236565) (lf 878304193461829676) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543129) (lf 1144024268192858158) (lf 4362543129) (lf 4362543129)) (node (lf 141302345474209) (lf 122053777408080) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808577) (lf 122055320911886) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140627843072142) (lf 131955758227542) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 630578718045208584) (lf 17114325179) (lf 17114325179)) (node (lf 1925227) (lf 666607517010395144) (lf 1925227) (lf 1925227)) (node (lf 3522835) (lf 8781713109969049321492) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11611119757) (lf 3473751) (lf 11811733552) (lf 11611119757)) (node (lf 12550774947) (lf 1080962877084827676) (lf 12550774947) (lf 12550774947)) (node (lf 184724396580942) (lf 1062947927880466446) (lf 184724396580942) (lf 184724396580942)) (node (lf 111830139851395718072385586) (lf 5682263784414951669772) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838725143) (lf 1026927927625547800) (lf 1153043558988234832) (lf 5838725143)) (node (lf 132504104607913) (lf 8264979106917989695528) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103053766813) (lf 96762392371248) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816747) (lf 8781713105571002810380) (lf 17114816747) (lf 17114816747))) (node (node (lf 1946329101) (lf 131954482987054) (lf 1946329101) (lf 1946329101)) (node (lf 4228341787) (lf 131954818580532) (lf 4228341787) (lf 4228341787)) (node (lf 860261) (lf 14765416540) (lf 860261) (lf 860261)) (node (lf 141304358904033) (lf 693635711844433940) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 106113677910173) (lf 136355549569144) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 135798813491208) (lf 106115288670369) (lf 106115288670369)) (node (lf 68726792478821) (lf 6493974564656153624584) (lf 68726792478821) (lf 68726792478821)) (node (lf 3490079) (lf 1044919782925189146) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 8707863086577828479002) (lf 1335429)) (node (lf 3557138473) (lf 8412526029114077249560) (lf 3557138473) (lf 3557138473)) (node (lf 12027736550504854511622) (lf 720652909616037900) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 69826438324327) (lf 990866690986786824) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879587977) (lf 3539303) (lf 8781641067768174051376) (lf 11879587977)) (node (lf 15906218125) (lf 9298194926834138529820) (lf 15906218125) (lf 15906218125)) (node (lf 134154714497172) (lf 1112519959777230868) (lf 134154714497172) (lf 134154714497172)) (node (lf 8389566565) (lf 720652911562194956) (lf 8389566565) (lf 8389566565))) (node (node (lf 10330428900450345598996) (lf 878296495940796446) (lf 8560289170271767347292) (lf 10330428900450345598996)) (node (lf 1098979476296319124) (lf 9371756731943835041836) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105785658228184424664121374) (lf 16576544838) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131228) (lf 87970459942926) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52229017165851) (lf 1135014320964337722) (lf 52229017165851) (lf 52229017165851)) (node (lf 8389140525) (lf 1026930679088971840) (lf 8389140525) (lf 8389140525)) (node (lf 1108016365787996386) (lf 1062971569863491678) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3195139) (lf 8707655917696434176020) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 990879885126402080) (lf 2617368583)) (node (lf 15503515811) (lf 6198817663272125448220) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 1112510063635562508) (lf 1794255) (lf 1794255)) (node (lf 140203773485287) (lf 130851011411976) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 17180917830) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 8486313008707584557086) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241869907) (lf 999883785980239898) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 999876089399001100) (lf 974951) (lf 974951))) (node (node (lf 85232590831888008332066826) (lf 878304193193394216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564839) (lf 1144046258291195948) (lf 1564839) (lf 1564839)) (node (lf 70925010329681) (lf 140749501890630) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358756543) (lf 1044913185855422478) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606352326807) (lf 126457260564582) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341807) (lf 136355549610104) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803301) (lf 6493893499862860808200) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244301) (lf 120956211920916) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13490135177) (lf 3211601) (lf 9445723845626832846880) (lf 13490135177)) (node (lf 89464347826477860678582280) (lf 7822194192156302082076) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7449731143) (lf 135799216062478) (lf 7449731143) (lf 7449731143)) (node (lf 132507057856689) (lf 5460875833932270125068) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117110136348821) (lf 3506559) (lf 15570108496) (lf 117110136348821)) (node (lf 11879702701) (lf 8264916056523206393896) (lf 11879702701) (lf 11879702701)) (node (lf 68725987057749) (lf 1112510064977739808) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933496) (lf 130851279847436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15944730714125) (lf 954870334929666092) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 9298194936729743179822) (lf 8120639513) (lf 8120639513)) (node (lf 140752589668512) (lf 129749620490291) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889394241) (lf 140747018862606) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 53328528793629) (lf 131956429316192) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 806222407751811080) (lf 1581121) (lf 1581121)) (node (lf 7449960547) (lf 8559955857719852957704) (lf 7449960547) (lf 7449960547)) (node (lf 3326229) (lf 8117288053041151606810) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9961593097067773902854) (lf 3195229) (lf 1071953475719970864) (lf 9961593097067773902854)) (node (lf 128655344124076) (lf 8412553052910864777244) (lf 128655344124076) (lf 128655344124076)) (node (lf 5704933395) (lf 792714901700608020) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 666609716033650700) (lf 2007251) (lf 2007251))) (node (node (lf 10268893319) (lf 878294296783290396) (lf 1153051255569743952) (lf 10268893319)) (node (lf 1466419) (lf 9297996775047603634216) (lf 1466419) (lf 1466419)) (node (lf 139103053717661) (lf 12013928496) (lf 139103053717661) (lf 139103053717661)) (node (lf 9372081034554964132026) (lf 666610815545278478) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521223397525) (lf 878307492533633076) (lf 88521223397525) (lf 88521223397525)) (node (lf 16845856923) (lf 1144046258828066868) (lf 16845856923) (lf 16845856923)) (node (lf 134706081112293) (lf 16577708126) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224751841) (lf 8707556838504631844884) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15100813471) (lf 1144050657881211000) (lf 15100813471) (lf 15100813471)) (node (lf 869299194036617376) (lf 999897532694511624) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1639378441399517228) (lf 8117288043145546956808) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3293473) (lf 10335420442) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 792721500716531744) (lf 1597575)) (node (lf 1315079681447624738) (lf 8264979098121896673304) (lf 1315079681447624738) (lf 1315079681447624738)) (node (lf 15570903176) (lf 1112485874379390988) (lf 15570903176) (lf 15570903176)) (node (lf 69826438094895) (lf 1071931485487415304) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96767761825928) (lf 3244397) (lf 655430) (lf 96767761825928)) (node (lf 26941189316623) (lf 9372080982320913285148) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641470535) (lf 792718204798894106) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114405) (lf 8560009903114404757516) (lf 16712114405) (lf 16712114405))) (node (node (lf 88520954912905) (lf 109964250300446) (lf 8781695136252470034526) (lf 88520954912905)) (node (lf 417831) (lf 8265006130714777223212) (lf 417831) (lf 417831)) (node (lf 140202699612375) (lf 120952453644339) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548161054703836) (lf 792711604440793102) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 52229017165839) (lf 963877535526600768) (lf 52229017165839) (lf 52229017165839)) (node (lf 8389042205) (lf 1080987068756918336) (lf 8389042205) (lf 8389042205)) (node (lf 1908841) (lf 5903588682303826657288) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 999880487445512212) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 1071944679627030560) (lf 9597689991)) (node (lf 2751782921) (lf 8412426952121298173980) (lf 2751782921) (lf 2751782921)) (node (lf 1925339) (lf 1044912086343639052) (lf 1925339) (lf 1925339)) (node (lf 9372026984762366017710) (lf 8781641045777941495816) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46731190542357) (lf 3449251) (lf 1071977664975962182) (lf 46731190542357)) (node (lf 16040452239) (lf 8412553054010376405022) (lf 16040452239) (lf 16040452239)) (node (lf 6376087579) (lf 1112518860668239898) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 1152998479011299340) (lf 2023655) (lf 2023655))) (node (node (lf 102815008792731) (lf 1008913530189774888) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 9150422825756193669166) (lf 2023591) (lf 2023591)) (node (lf 53332555735073) (lf 974928) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099733975230) (lf 9530114062) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014032031887) (lf 139651400097918) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 9150621006130030886998) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803273) (lf 8190993954647226564616) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162383) (lf 130851816718356) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122891) (lf 3342673) (lf 9445732852826087604256) (lf 122891)) (node (lf 828759099802173576) (lf 9371720694350722990108) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449731087) (lf 135799216144398) (lf 7449731087) (lf 7449731087)) (node (lf 1153054011731837104) (lf 639588118269378572) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7822230218758660702340) (lf 878287699444989976) (lf 999920069864292432) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 900815594260381736) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441861204) (lf 1062937480976498720) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 8707854071681992327180) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069837) (lf 131954482970668) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622837) (lf 8412553066105004310580) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 130849266335795) (lf 7181492323) (lf 7181492323)) (node (lf 14167680482238152835136) (lf 8781641049076476379150) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 53328528777241) (lf 1035953271707844708) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362477601) (lf 806229004821676040) (lf 4362477601) (lf 4362477601)) (node (lf 16846266603) (lf 6493947543058389352456) (lf 16846266603) (lf 16846266603)) (node (lf 3424537) (lf 96767358402586) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11745353871) (lf 3342685) (lf 1044931877553176624) (lf 11745353871)) (node (lf 401453) (lf 7896071240443822080028) (lf 401453) (lf 401453)) (node (lf 8043744303020015894674) (lf 98416223453204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 8559955859918876213260) (lf 2023635) (lf 2023635))) (node (node (lf 10671546503) (lf 878307490923020316) (lf 129757136912476) (lf 10671546503)) (node (lf 417811) (lf 1008916278968844328) (lf 417811) (lf 417811)) (node (lf 9298167940976811278492) (lf 999895880608145456) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658067565) (lf 8707529813608332689422) (lf 8658067565) (lf 8658067565))) (node (node (lf 121506572230805) (lf 1026927929504596020) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362559517) (lf 1117002671233892410) (lf 4362559517) (lf 4362559517)) (node (lf 134155989721314) (lf 15839158380) (lf 134155989721314) (lf 134155989721314)) (node (lf 141304224555201) (lf 87970862596116) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15100813469) (lf 6862891440528599253016) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933327044768) (lf 1062947927477813256) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091621) (lf 8781370829800298774536) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227941) (lf 1062934181703188506) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 873787397950718084) (lf 3178813) (lf 87966299504672) (lf 873787397950718084)) (node (lf 1315106070263595048) (lf 9297996766251510611992) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 647179) (lf 98415686582284) (lf 647179) (lf 647179)) (node (lf 13503584176538181550126) (lf 999873890375827464) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812111379) (lf 3162479) (lf 129749620490310) (lf 1812111379)) (node (lf 61026184060943) (lf 8486258965512056012830) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104422856248573974) (lf 135800021368858) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549845) (lf 792710504929165324) (lf 16980549845) (lf 16980549845))) (node (node (lf 720660063086346376) (lf 1026927928028200990) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515699) (lf 1026930677746794540) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161194654) (lf 122057803939910) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726655) (lf 8191147080333092323342) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 52228882882575) (lf 131954483134528) (lf 52228882882575) (lf 52228882882575)) (node (lf 11658900736126495391772) (lf 1144046259633373248) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 66527500738601) (lf 76974940848136) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178761) (lf 1153002877057810452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 127554087092256) (lf 11208351879)) (node (lf 3288670217) (lf 6420223628153316507676) (lf 3288670217) (lf 3288670217)) (node (lf 15906480269) (lf 1071933685114978316) (lf 15906480269) (lf 15906480269)) (node (lf 9372022478413690945710) (lf 8781650052977196253192) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182981046451145187346) (lf 3187075) (lf 1071978764487606342) (lf 10182981046451145187346)) (node (lf 26941189365801) (lf 1080969474288910366) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853147) (lf 87965628260384) (lf 14832853147) (lf 14832853147)) (node (lf 113643749955258445950943288) (lf 1044912086343876620) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 981886983952629915) (lf 1135014319756378152) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825639465) (lf 963880283097710638) (lf 3825639465) (lf 3825639465)) (node (lf 12987084341976450596896) (lf 120954265763920) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70927023841401) (lf 1062927584633421838) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 7010483411371519295630) (lf 1117009268907638868) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575583) (lf 9150621013826612281444) (lf 12953575583) (lf 12953575583)) (node (lf 9150666052579048063144) (lf 9445372551661757775880) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293455) (lf 8707863083279293595668) (lf 3293455) (lf 3293455)))) (node (node (node (lf 147337511018506) (lf 3539285) (lf 8781713116566119088160) (lf 147337511018506)) (node (lf 8560118009301034123400) (lf 7084360458003596869660) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130856783569038) (lf 16577052686) (lf 130856783569038) (lf 130856783569038)) (node (lf 958515) (lf 8559928838321111941132) (lf 958515) (lf 958515))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 1153042459476590672) (lf 2080579607)) (node (lf 12953460909) (lf 8486313014205142695976) (lf 12953460909) (lf 12953460909)) (node (lf 12839492374438441811996) (lf 96761721282608) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114833147) (lf 8781650055176219508748) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129505521685) (lf 878307492130979886) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416524441) (lf 9297996781644673400884) (lf 12416524441) (lf 12416524441)) (node (lf 1876069) (lf 140749501890640) (lf 1876069) (lf 1876069)) (node (lf 141304359002305) (lf 8781650056275731136526) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10625756950164884652056) (lf 1144039662764933220) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268019740704) (lf 74771488727048) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1958123) (lf 8191047997842755108872) (lf 1958123) (lf 1958123)) (node (lf 3195163) (lf 84667764621338) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10805698701) (lf 3375457) (lf 122057602613296) (lf 10805698701)) (node (lf 7315267629) (lf 9371810766343270563868) (lf 7315267629) (lf 7315267629)) (node (lf 7852499029) (lf 16577101844) (lf 7852499029) (lf 7852499029)) (node (lf 1859763) (lf 693631313126834188) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 1008913529384468508) (lf 129757271130206) (lf 1253401)) (node (lf 1466515) (lf 1117002670025932840) (lf 1466515) (lf 1466515)) (node (lf 53332690034719) (lf 1062947930162167856) (lf 53332690034719) (lf 53332690034719)) (node (lf 114852675792889672658419804) (lf 693632412638461966) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682637) (lf 1144021519816441908) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389091381) (lf 8486529196882861523002) (lf 8389091381) (lf 8389091381)) (node (lf 61029942616135) (lf 17180917879) (lf 61029942616135) (lf 61029942616135)) (node (lf 141303419248833) (lf 8781370836397368541204) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15101075617) (lf 9297861658262689251352) (lf 15101075617) (lf 15101075617)) (node (lf 21744091220) (lf 1152996279987888136) (lf 21744091220) (lf 21744091220)) (node (lf 139104127590573) (lf 96766150443016) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457321) (lf 122056126218266) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 286739) (lf 3244337) (lf 8191345245313766752282) (lf 286739)) (node (lf 3557105699) (lf 6862972505321892069400) (lf 3557105699) (lf 3557105699)) (node (lf 1468229559387799623) (lf 1112470481216372748) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 9298226494919463764140) (lf 8781442887394336833544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805682313) (lf 3408231) (lf 8191345257408394657840) (lf 10805682313)) (node (lf 7315234829) (lf 9150611967044938924060) (lf 7315234829) (lf 7315234829)) (node (lf 134705007206549) (lf 1044933529773604884) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131109) (lf 8559982881516640485388) (lf 8121131109) (lf 8121131109))) (node (node (lf 31337759285257) (lf 1135014318951071772) (lf 140753058660456) (lf 31337759285257)) (node (lf 101167217918100) (lf 1144046258022760488) (lf 101167217918100) (lf 101167217918100)) (node (lf 69825364451359) (lf 5369282611) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719069) (lf 8707556835206096961550) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489035404) (lf 1035935129162006586) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362510365) (lf 1144046259230720058) (lf 4362510365) (lf 4362510365)) (node (lf 131407277777123) (lf 1044957171353976926) (lf 131407277777123) (lf 131407277777123)) (node (lf 9482770504547611443392) (lf 8117360107336654782484) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1071944679626948640) (lf 1006706695)) (node (lf 11745435815) (lf 8486529178191163850776) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 9396215820) (lf 1794253) (lf 1794253)) (node (lf 132507192058031) (lf 120955406614536) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403094675) (lf 3391859) (lf 15570108486) (lf 10403094675)) (node (lf 11142328850567594819598) (lf 900815593589293086) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 16577151002) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040562678857908) (lf 76971183226892) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 32437673631771) (lf 1144021518340046878) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 9150611975841031946284) (lf 1564851) (lf 1564851)) (node (lf 53332690051153) (lf 130853897093190) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985951) (lf 9530032142) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88521357615247) (lf 117661167542358) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592315) (lf 131956697792612) (lf 4362592315) (lf 4362592315)) (node (lf 132506789404873) (lf 5460875831733246869512) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326217) (lf 1062930883168305172) (lf 3326217) (lf 3326217)))) (node (node (node (lf 145138219294726) (lf 3195211) (lf 8560280130087163756576) (lf 145138219294726)) (node (lf 31339370061833) (lf 8486258964412544385052) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449747535) (lf 806241099852414990) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074417) (lf 8781713103371979554824) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108525703317) (lf 3359103) (lf 1153052355081388102) (lf 117108525703317)) (node (lf 1369129474381430828) (lf 9298194927933650157598) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16846119067) (lf 10737836064) (lf 16846119067) (lf 16846119067)) (node (lf 141303956185273) (lf 122055186694156) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888236557) (lf 878307491996762156) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 1080987067548958766) (lf 8120705081) (lf 8120705081)) (node (lf 140752589668572) (lf 135804584968272) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023611969) (lf 127552879132686) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8191210140077751713934) (lf 1135024766928781398) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 806221308240166920) (lf 12819226783) (lf 12819226783)) (node (lf 7449976939) (lf 81372987424776) (lf 7449976939) (lf 7449976939)) (node (lf 3195157) (lf 720660607472500762) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13758734477) (lf 3490135) (lf 990888681219342384) (lf 13758734477)) (node (lf 12550791331) (lf 9150395794262824747036) (lf 12550791331) (lf 12550791331)) (node (lf 184724396580942) (lf 806229005626982420) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023669) (lf 5903624713299868942348) (lf 2023669) (lf 2023669))) (node (node (lf 84023517438318590189256710) (lf 131954482806808) (lf 1062977062656868432) (lf 84023517438318590189256710)) (node (lf 16174686377) (lf 8412553059507934543912) (lf 16174686377) (lf 16174686377)) (node (lf 139103322218709) (lf 98418102501424) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 9445795892225754628108) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129237020685) (lf 1116999921649516590) (lf 51129237020685) (lf 51129237020685)) (node (lf 8254873627) (lf 9371954894725486215220) (lf 8254873627) (lf 8254873627)) (node (lf 893029) (lf 14898937907) (lf 893029) (lf 893029)) (node (lf 141304358904001) (lf 8117261028144852451348) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10805829785) (lf 138554572824700) (lf 10805829785) (lf 10805829785)) (node (lf 141300197695665) (lf 9127223304) (lf 141300197695665) (lf 141300197695665)) (node (lf 68726792429613) (lf 720650711867850760) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178785) (lf 1062934181703106586) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 8781650062872800903194) (lf 1597573)) (node (lf 6778363945) (lf 8486313005409049673752) (lf 6778363945) (lf 6778363945)) (node (lf 1900745) (lf 720652914179440652) (lf 1900745) (lf 1900745)) (node (lf 61030076833839) (lf 999873890375745544) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 87970460827784) (lf 3309929) (lf 8560289146082511536176) (lf 87970460827784)) (node (lf 130304007577741) (lf 1144046257217454108) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 1153002877057654804) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566549) (lf 87970325725196) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330428896601853558792) (lf 878300893987373086) (lf 9445732885811436437596) (lf 10330428896601853558792)) (node (lf 134152566751380) (lf 1080966176693501996) (lf 134152566751380) (lf 134152566751380)) (node (lf 140202833862871) (lf 573491) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153060609606975724) (lf 8560009904213916385294) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 18144022421519) (lf 1144021520219095098) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389140509) (lf 131954818678848) (lf 8389140509) (lf 8389140509)) (node (lf 9076870068535266394278) (lf 1112518865902731368) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227907) (lf 8781442893991406600212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 999887084515360800) (lf 4764852231)) (node (lf 15503581351) (lf 6641539521041959993372) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 999876089398845452) (lf 1925327) (lf 1925327)) (node (lf 140203773485231) (lf 8191345235418162102280) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 3375481) (lf 999920069864292422) (lf 1220629)) (node (lf 11745419407) (lf 1080962877219045406) (lf 11745419407) (lf 11745419407)) (node (lf 8255152219) (lf 1044933530176258074) (lf 8255152219) (lf 8255152219)) (node (lf 974935) (lf 1044912086343794700) (lf 974935) (lf 974935))) (node (node (lf 85232590957989897477251082) (lf 878307491728326696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564823) (lf 9372080991117006307372) (lf 1564823) (lf 1564823)) (node (lf 53332689952801) (lf 140754065293382) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204578824415) (lf 1062927584633339918) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 105014166282383) (lf 16107765955) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 138554572865660) (lf 4228341791) (lf 4228341791)) (node (lf 132506789388489) (lf 639585919246123016) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260685) (lf 122055723565076) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13490266249) (lf 3244369) (lf 8560289137286418513952) (lf 13490266249)) (node (lf 128104984289447) (lf 8264916049926136627228) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302181903) (lf 78070694699022) (lf 5302181903) (lf 5302181903)) (node (lf 141303419347121) (lf 5903597691702104670220) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6641530511650192507012) (lf 3178881) (lf 15838576720) (lf 6641530511650192507012)) (node (lf 11879702697) (lf 8412490009113151242280) (lf 11879702697) (lf 11879702697)) (node (lf 53332555767837) (lf 1044923081459916832) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315186360) (lf 140746884644876) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1946378261) (lf 963877534184423468) (lf 1946378261) (lf 1946378261)) (node (lf 12953526453) (lf 1144046258425413678) (lf 12953526453) (lf 12953526453)) (node (lf 140752589652128) (lf 129754385449040) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926620958785) (lf 8191345238716696985614) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 53328528793625) (lf 1117015865977405536) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592305) (lf 666607515064238088) (lf 4362592305) (lf 4362592305)) (node (lf 8255299691) (lf 8707529810309797806088) (lf 8255299691) (lf 8255299691)) (node (lf 3227927) (lf 8707583863400931000346) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9961593105863866925062) (lf 3244381) (lf 11811815472) (lf 9961593105863866925062)) (node (lf 128655344107682) (lf 8486340029205837201436) (lf 128655344107682) (lf 128655344107682)) (node (lf 6107619411) (lf 1112485874916261908) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 81373255860236) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 878296495806578716) (lf 1153052355081388112) (lf 14429659287)) (node (lf 434227) (lf 900825489865179176) (lf 434227) (lf 434227)) (node (lf 9298167940976811344076) (lf 11812134960) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2072701) (lf 81373390077966) (lf 2072701) (lf 2072701))) (node (node (lf 88521223397517) (lf 109964250480692) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 9298276004821570879540) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099008067021611234) (lf 15570108467) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304224751809) (lf 8781343814799604269076) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10805813401) (lf 1144052856904466556) (lf 10805813401) (lf 10805813401)) (node (lf 1153027620231119024) (lf 1044909887320383496) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13429788191944845590572) (lf 8191075019440519381000) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326241) (lf 990876586591518746) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 96767761055776) (lf 1335443)) (node (lf 1315106069726691362) (lf 8412553050711841521688) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 15570903176) (lf 98415686500364) (lf 15570903176) (lf 15570903176)) (node (lf 13503584176538450182222) (lf 1152996279988043784) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 96767761809544) (lf 3260781) (lf 120952453726278) (lf 96767761809544)) (node (lf 61026184060967) (lf 6641584558137745408030) (lf 61026184060967) (lf 61026184060967)) (node (lf 52232641372183) (lf 1112485875318915098) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114389) (lf 8707583855704349605900) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715631349909) (lf 954870333990141982) (lf 9445777922907221852254) (lf 101715631349909)) (node (lf 417815) (lf 1080969475228434476) (lf 417815) (lf 417815)) (node (lf 140202699612319) (lf 120958292295750) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153060609204256988) (lf 792711605111881742) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 52231030448159) (lf 1008913531800387648) (lf 52231030448159) (lf 52231030448159)) (node (lf 8388976669) (lf 9371954901322555981888) (lf 8388976669) (lf 8388976669)) (node (lf 66527500755045) (lf 6493884492663606050824) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 1044916484390305812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 1153009474127659040) (lf 10134560903)) (node (lf 26940786663433) (lf 1080950782456741916) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398220994) (lf 1044912087350706188) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8855513644349823500462) (lf 9445723832432693313544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801155093) (lf 3473785) (lf 1153042459476590662) (lf 46732801155093)) (node (lf 131404458745999) (lf 8486340030305348829214) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967087323) (lf 1071941381091909658) (lf 14967087323) (lf 14967087323)) (node (lf 2023639) (lf 9395896332) (lf 2023639) (lf 2023639))) (node (node (lf 120409073901723) (lf 1026927928699289640) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023575) (lf 900825490267832366) (lf 2023575) (lf 2023575)) (node (lf 70925010313249) (lf 2023504) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881518900173848766) (lf 990869989521752078) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606218076303) (lf 1008922877850550356) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 1117024664016584800) (lf 8523341855) (lf 8523341855)) (node (lf 136905372803241) (lf 8559928836122088685576) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211535) (lf 140747421515796) (lf 3211535) (lf 3211535)))) (node (node (node (lf 221195) (lf 3375445) (lf 8707908125872637149216) (lf 221195)) (node (lf 1044936280432255142) (lf 6641611578635998052380) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 16040845519) (lf 9529876494) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731804336) (lf 78074720927756) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7822230220957683957892) (lf 878288798956634136) (lf 1044956066809086032) (lf 7822230220957683957892)) (node (lf 16174686383) (lf 6862999535715749363752) (lf 16174686383) (lf 16174686383)) (node (lf 12839366271999406669852) (lf 1071944679626792992) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523833435) (lf 8781641047976964751372) (lf 8523833435) (lf 8523833435))) (node (node (lf 6241361947) (lf 1116999921515298860) (lf 6241361947) (lf 6241361947)) (node (lf 12953526441) (lf 8486340042399976734772) (lf 12953526441) (lf 12953526441)) (node (lf 15504023779) (lf 130853897093200) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002361) (lf 9445723835731228196878) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 53330676293661) (lf 131956697751652) (lf 53330676293661) (lf 53330676293661)) (node (lf 8657575985) (lf 1112473779482869768) (lf 8657575985) (lf 8657575985)) (node (lf 1941739) (lf 693629114103578632) (lf 1941739) (lf 1941739)) (node (lf 3490073) (lf 8560081968405024210970) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13892837519) (lf 3162463) (lf 1062946276331094064) (lf 13892837519)) (node (lf 3288702989) (lf 8486367050803601473564) (lf 3288702989) (lf 3288702989)) (node (lf 1744981) (lf 135799618797588) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 8707529812508821061644) (lf 2023603) (lf 2023603))) (node (node (lf 14429708439) (lf 109964250284060) (lf 130856648556636) (lf 14429708439)) (node (lf 1482931) (lf 1026930677478359080) (lf 1482931) (lf 1482931)) (node (lf 9298154428528259072156) (lf 1112511165563125808) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8658067549) (lf 8781316789903305113614) (lf 8658067549) (lf 8658067549))) (node (node (lf 121506572230797) (lf 131954483036212) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389140539) (lf 8486511182484352008250) (lf 8389140539) (lf 8389140539)) (node (lf 134156258156770) (lf 16577822828) (lf 134156258156770) (lf 134156258156770)) (node (lf 141303956250849) (lf 8117288049742616723476) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 123708011454621) (lf 7895909108658213191704) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027619828400288) (lf 1071931485487259656) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 132507057823917) (lf 9445453616455050592264) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260709) (lf 1071941381092147226) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 9463472261) (lf 3195197) (lf 10737991712) (lf 9463472261)) (node (lf 1368103) (lf 7896161310237346398232) (lf 1368103) (lf 1368103)) (node (lf 876635) (lf 76973800554508) (lf 876635) (lf 876635)) (node (lf 132507192090855) (lf 1044909887320621064) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1812127763) (lf 3285391) (lf 130849266335814) (lf 1812127763)) (node (lf 61026049777679) (lf 7084324430306089467934) (lf 61026049777679) (lf 61026049777679)) (node (lf 135254830145746) (lf 84667764465690) (lf 135254830145746) (lf 135254830145746)) (node (lf 16980549813) (lf 792710505600253964) (lf 16980549813) (lf 16980549813))) (node (node (lf 828746454143238280) (lf 1035935127282958366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564857) (lf 131954818514988) (lf 1564857) (lf 1564857)) (node (lf 9371954918371161129118) (lf 127550328717363) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634747998) (lf 8560081961807954444302) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 52231030431759) (lf 1116999922857476160) (lf 52231030431759) (lf 52231030431759)) (node (lf 11658900736126495326236) (lf 131955624050772) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1621353597059760168) (lf 8559919828922833928200) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3211529) (lf 9932767252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 747680011046158471) (lf 3211591) (lf 129753110380576) (lf 747680011046158471)) (node (lf 7046832169) (lf 6641584557038233780252) (lf 7046832169) (lf 7046832169)) (node (lf 129757137707148) (lf 806225706689396750) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507192107241) (lf 9445732839631948070920) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981059645284720658) (lf 3219847) (lf 1153043558988234822) (lf 10182981059645284720658)) (node (lf 35737416622121) (lf 131954818400286) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070931) (lf 87966299349024) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 1062926485121794060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 981886983818403986) (lf 1144021519011135528) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639449) (lf 1008916279371497518) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490653) (lf 135804450734160) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841377) (lf 1071934784022380558) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8191075032088930599054) (lf 1135023667417153620) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 1135039062794535012) (lf 17114341567) (lf 17114341567)) (node (lf 8855486620552901755048) (lf 5682263782215928414216) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326223) (lf 8781650059574266019860) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1206988891270258698) (lf 3359063) (lf 9445795903220870905888) (lf 1206988891270258698)) (node (lf 1044936280432255112) (lf 7896017197248293535772) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 184724396580942) (lf 1044913185855266830) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007667) (lf 8707502790911056789516) (lf 1007667) (lf 1007667))) (node (node (lf 5838675991) (lf 109964250251288) (lf 1044957166320730192) (lf 5838675991)) (node (lf 132504104607917) (lf 1080962877890134056) (lf 132504104607917) (lf 132504104607917)) (node (lf 139103322218715) (lf 98418102419504) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 9445732841830971326476) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214830093) (lf 109964250431534) (lf 2214830093) (lf 2214830093)) (node (lf 16711622825) (lf 8265006135112823734324) (lf 16711622825) (lf 16711622825)) (node (lf 827491) (lf 140746079264848) (lf 827491) (lf 827491)) (node (lf 141304358969585) (lf 9445732842930482954254) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10625756967207516225564) (lf 131956831969382) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691323553) (lf 98415418064904) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925347) (lf 8559982879317617229832) (lf 1925347) (lf 1925347)) (node (lf 3277083) (lf 10335338522) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11879440525) (lf 3440993) (lf 127555160834096) (lf 11879440525)) (node (lf 59926672416781) (lf 131954818383900) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241820693) (lf 990873288056397844) (lf 6241820693) (lf 6241820693)) (node (lf 1728691) (lf 693631313797922828) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 1026927927893983260) (lf 130856782774366) (lf 18143619768341)) (node (lf 1482805) (lf 1135017068535447592) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 1112518862144634928) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768237) (lf 693632413309550606) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121506572181645) (lf 878307492936286266) (lf 121506572181645) (lf 121506572181645)) (node (lf 3959791645) (lf 1080989267377553466) (lf 3959791645) (lf 3959791645)) (node (lf 57731273252903) (lf 999920075568562268) (lf 57731273252903) (lf 57731273252903)) (node (lf 9482770506747171700960) (lf 9445453623052120358932) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8265006124671624773784) (lf 6346436649659320827928) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 2654292) (lf 806222408020246540) (lf 2654292) (lf 2654292)) (node (lf 9298240007368016167116) (lf 8117360100739585015816) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3440943) (lf 127553684439066) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p33198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d420d852524b617b4937c893117e49ba92dd25b21654a36223841b0832430c85a85ed251714d40b19289912e458426c527ba03e0f54223827524ce4a04220841b087612dc93d90c7218a17b444988bf100a0b1c149928780f20054942c5dd086d49ee22083d5083649ec39490c3250717b444988bf100a49aa940c2bb0882408c1ea924d117e2014163829324ff01e401a8096a4fb383c70a8e1724f312dc3949278a04711142238441083a106c8149023204e48d4394902124f712dc93cc53f0a3d49de7848e8b00f6379a933c44924ce3c9a938c54124e149d62248f26a4e310ec0be84b70a3e13c427a872f24db1a743875267a4ce106c85485ed112622fc936807d00f649c2939c16309b149c66f3853924df2134234526d883642a42f68893117e20141eb926b847a0b22934c0a70e2d499e85492451d5149961cf836324c71774138526182be017a92dc4452176496c0a1815702d23f9c7cc925f814e4976261813aa4b7106426c8871113e214423452598bda42a292bc4eb1633019458c52538836494c85d525588364094929c27d0bd9494628f8b95249f481432a524d8f56224c20d85ed00ba3ac2925c23d249311a41649247a426214a922c41b2459490e35b86b30a45490620e852509e648fe23b85baa47b109c211923b8d6e1acc28c458f865219f42c7459f8b3e100291cc53921f148de0d89218a46b40949158e8aa2eb06c40db8fc68fbf227c3ef41a3825e04c40709175034548ce394851ea46308fc8b8522f913221e43d8805aa45b488402e522b8df60a1c0b592298bda489e899805ea44b0f8c1f48338a4470bf417d801ca44344cc2f6521f847a08520d5c1ab2249487687885352075486e22290a4a2df09248b75219856a01e290bc6ef0bd948563c4862b0f05484e43c880aa423215443a84610832135a907c00b241b10f4034515d887245720d7c05302b2016a0d5c1ab035e0ce2905c2232235482629a84688a4321e444c451d8a4210b428e5207885e10d428d52058c52188421b519781e6128239ac6b3078a465a185c6b30e69031617b80c506a60c2a3dac7b5117a1e72901c323063e071a900c54109e921264248420a3ff20cc42651fd80ba47ee23091f98f66209c42a51f7877e0fba248c6b109211e8645687a08d9f1ac41ad85b50d9d47d635886cea36f46dc46351f38f6e47c645f8892a28b1ac48a2435f8b6e0d7a8f7c323063e06f28f6c8c9118d0d7e358835f0d9147ae25a819b025947a619783f4a3cf07dc1f951e583e60fca8f1c09d025947868e8805ca3bf1edc419c8bf106547768c08400a3b704b48ecd1370f5116ee8e9805a892316ec24851d781ee475623884a2a3a70ffc8e8c7b3104e20ea8e7c841115a1ee22d4c5a90452164208dc32f023547362b58680894f1acc2878735065e129a8e1c2f1075e049c354834d01ba470a8e5c6b106be1a4c2db86c8a39319ec38851c7879218da0e1c69b03850b961ab83bf05ca0fba8e2c6a90d1244ac360885fa36e217a8e1c1a122eb0c6c8ba87e2a38305a474151bf8d661b7439851bd918621628ddd1ad021d46e617b834f0d3e0c2a407c31b0d82203c8dbc8c9115d1ff61a586a90ff946d62fc8712a36702e426781271ecd46c645a88b2a35f1a6c38851ad8f2e22e2187c2f7061d46ae2d7865891471b7438747fd849a1b043fe88a3116d46a617b834f0615070e2fa870e837f06fc19781c2a34f0b8432c51a58f56468e45f87e88fab22d43ea51a190ca22264518888a33f1ac434a919906421b228cec6b10d320d5436447d391861f4a452c7d102191e663cc88a50cc9466e8c687d0a333155c2c851978dd21cd28cac799101e0c6a3fdc8b50ff522164648884a327043489fc31b227e1f423ebc6a306191e5e3cb87d6a3230be435986e90d010c2617b8308861b0bdc186518f910a23243e8518d9192217a8c5c6dd0e6546261ff91850179461e074811ea30b20dc56cc89f0f951c5e25e813a860f0bdc18347138e2e19a43894579868e0d0456c45738d3a1c521fbc3dd063644fc41441238ae619ac2bc411d82460c8c08e43f387ee0c7c1f951838352223e053813a8f271a842b741e986b207a409043e187ce0f8419c459f9072167c3c9888ea30322548bfc8ad106945f619683ee893b1abc24e517b86b61b3a8bcc31b22ef1ffc8bac8b5102545ce358849186be1b3a245c48b0cda1242400c6690cf6122212fc8a31001096612c832104bd45c613b916f80ba45b6162916b8f5622fc4025169855618da8b3c5610801459602e87918f5a1e4441a8400a2c71ebc8b0c89f10e1457e2b38400a2bb175c21b515b8ba210da8acc28d0c05455e08a80cea2ab100410d915390721fe643c87f8a2a312fc340514f805e453614e806ea297130c21b405d80a601728a4c23d228f00a402351458d261b2a037c05500dd450e24c866510c2450646188a6907b22f441e513f9192203a89ec02f00dd44a61e586dd225144ee3d49139917a1ed289bc8bd0fb544d63ee88bf0f6d44ce44c88790f6144c63d6912f915a1fd2896c5630bd522064418880a25711ac24c51298d66144c3ad8734a24f0f14374836ea24b116c03c5123875207441ee51218d6618c4117c22f0b25447e0328290a23b03bc250424f84a2093c19c4bb58d5a1abc5da511b8aa6160a35dc6a90d75) (ReplayFast.packedGroup 6 0x1ec41eb8dd6835b111c2248541247a109c3ea86ef08821bd46928f311e6648cc39481e3035a14648ea84f29a4b1f5437a84470a8248f421392550dde11040d880810a3634a4692805d02860e3c3d884f310f211c440582c7052649dc03c4d299d6a48cc7594d258882111c27d87d50dea06c493e9255083a017c3d88879101649ac92a841d00be1eac45f879f0f5222f43ed87b3104e21542208541084e06c428f87d50dea13ec21486ef07a60ddc1e78d2900f2004c0128d2524f234b4234924102e2449c1384d259a4a08dc0234d29883a017c3d488bd0fb61ecc41388550f6221e440584fb05260b1411b82b51a4b111c22484270392107420c8d251a52068c7f4846902e24902099c133259539f61a783ec8267425409990a898373ccc29f87d3a4f21ca427791d70a3104ce3ea86f5088e1f4c92a86ef057611040498097006a04cc73e84b718363ad4759853f24f21ca427a84ef036e06e428c928f030139f61ea84491cfa12dc220841d245e1ec43d58879117e202c3f482c7052601e40c481df0a4a48fc2774133888e12dc22090231d1640a48139175249a14fc39487a90a3222f40994e7d9ee23c240af8e528fa74b2c15d8093085249543ea8441083a106c7b887d3213a3a9c37a92c52586017c85087b10e5249e443c8075113218e4896864521351f4e15d80931ee21f4c04b8035084e49543ea86ef0882107473e90251d620f5402f92410f621eac43c88bf10161fa490cc2c703be0a4c0c480789cfb111c15d80931ee2025c01a9255258648640c481b71cfa495496347d38fa64b2e90d9094a593216484f845121312166223844521791f4e0a182bb0126025c01a8041099249543ea8441083a106496490251d620f5402f87b10f521eac43c88bd117e202c3ed87e9058e0b241498079031206dc0ed81811fce0d24057812d0b76027c050868f0906043c3e98858a593050c15d8093012e495496292c3028600d492a82bb243206240db8e7d258f106c95f521988824862962c41d0836111c75392c100bd4b0e20d90271d6648bc960c7b110f2226495fc5670bd5228e25b92791146147a95ec4c10bb610da95dc249008d4ae607e80d0a56f130c09e52b5840a09c2919c54324654ace85d922b215d42de20e841b1d6a431491590b69b33107420d8d991c2648ac70652b18e5218e2957c8eb03d623d2956c3fb0d014aae07e8042a55308f470952a78fb6478a40fc8bf103d4a961ac83eca54714a426c52a1883a489a8f1c41d0832478a94bc293079a0b1a73ec41d11324a5c43c8e7d0f62017a94fc41d0836430c759922b21691f563ea9094a53710d4138526f9fba3e449349096a4cf11dc26d5261898605027e3c1b724d13dc67b881b725363f1c0a98e8a9ee3050c7b88e8b2536056c261888f1cd53dc60a1815f02d6054c0b290211f8e49a47b85259913e208292ac27d04f63ac2929c8270f651f563ea9274a49b10740a9805ea45f107493047d5a49a111420e87d50362069c9298fe300fa48bc75648098e5212dc21d817f0a7e13c494785188fab486c926818904ea106c0db87d51012407c92a81491fce3fac2f6853924dd1fae44f87eaa4ab0f5420d928307aa431429c81df0fda375e43c880b24d51f5613a924d031206dc933925524b2375c0a487d49baf01ec6eb529d900a0b1a3eac41b0faa17b403d8e128fab0f542238449083a10644488893112e22f445f889f0fb61fa44028821025e04b40ed82c705920e8c1b2809d013e088419e82a7021e1f543ff5259a49a062413a82bb24b24a6e0af81491cf9496620e841b24b239f49148fe6a4b3106c92c9297883a10644489293917a1f6c09782b525230d8c92dc5dd052209b292ad24d083a49546f3917500f63a2c917c153245d2026933872910124a4c1ea82750882106c94885ed21664a5c92d8805253322fc43652918bba4a42949d24d0312107420c925522ea4084448889302ae22f445f87db0f3e04b4001927b847a011a404d24d036e49ec13a818924ce1ca4220841d0836106494985ed24aa3f9c1ea8149252e201440488bf113e1f7440f87eb025a0e8c0ed8099013a0bfc07e8f9902fe008c0675297858e0b2414982492182191494ac5dd0c714a4e21d8729088212dc29f85191122224c45e88bf100a04cc1ea926a82671f6c35b84b703720624220841d083245d415a928d026604bc04e81431ee213c4947c48509454a361b192818bba09c400d8436a4f7010415d8096a4e7004c9325267888e42aa926c449249a3c9a92dc41924e54936223827524ce1114220841d0836496c040924d1c2649f4706922b00fa366293bc03b0945493692d8275088a49dc92690bb248a01f4756527784ea499c03e927aa49b09d492d854300fa111c220924d24ee22fc394879f0a3e10d4940928b856a01e431c80250c8a011c12490c0a503110420d85ed248a22544568835056a18e432291671d5d49ee86292451d6949de86192451d65496e224844704ea499c222844108361064940805900f6496c93b8e1324fa17b49458e0ca4b7486c80f827524ce106c20c927b24b617b444b889f10e24a3493990b6a51b106c13a925b0bda4a34220928f0e52147c21a9290a4b742cc29a925aa5230f5422084191126225c45f889f100a21c416382c90526092431c8645216249ce29a9272a51f)) (q (ReplayFast.packedGroup 6 0x106413d922f0f621ea43d58879117a22fc40587db0fd20b1c164812d025e076c11083ad013e0d24153c31b22ee0a9a0dcc133089a113c22584430882106c13e87d30bda224444b88bd113e1f6c4108c4d087606e462a8c511e723cfc78584b70e5249e41ea8519031203dc4048eed02b6478c1cf8eff06c605dc09f84f5003202ac3838d98837306e4810502387aa01ec9358e1c837310ec20d827d0bda225c44f8821112622fc4028891117a1f6c2268443088212dc81190b30e5249e428c81b703721adc40490b6a1870ad494050b7a1820f541638293216d43060a4815b1ec942de220928d073d42ce1ea82c900f608f471141cd957a2c5c0e6909f80ca29e2811c44d08861104662903524f206240db81b91f9220247b9814f23c5313620d827d0fa617b444c88790f6204cc22784431fd6313472a922f1e153fae22584431d7648bc8174c4d826609f420d87d30bda226443c87b11fd6224c45f880508860aec2208c4d24f21c040dd81b720460f5491782c7183a0a4c1b7925aa04b107420c922f1cfe05248f1812d0746076c736809905fe03f406950239d1a3f240a992a09fd711342219035245e3b02626cfeb02651f4e099844d089e112c22184410dde313421d87d3189a1bbc0999021087611342218441096e1f2c27a84ef206a050c0bf81771f523fdc04e8477089a110c03d8e231c2b040c8c44c4d8dde04cc226844f0896110c2208c4d1c2a1f4e62a8f391e7e12dc3e94e1582663134377844d08863854810c44b0886432a70ac4410f964342626c6ef04fa1134227844b0886110420e842920423ce472a8f3f1e161ca40af805f189a1ec479d88790c8a202c70a50218dde112c22190cb1fd709f422684430576110420d8feb1d823c243228d2d1d793fae13e841b25820172784c7291e113fa694c884c9ee3224c45f884c9e131e143bf835b07da06ec15b851f086a18e270ac785252e18e2709c293058d1f2e93c81b90f9534be1488b168f8f22fc3e34d2da25a15848ee4d25a14a114c79341e981d607a2626c41d0836489c8964c1b8182218e45687c88fab22d44314133826642520d6c7db117a1f9a099c1330faa112422281ad1a4a313403e8c1a989b42bc37d90ba98371f5422481ad1a4a3dc42238275026601ec60d90252166430c8628e1307aa1ca462690c10c8a1104686c2b52529313612482c9248e482260dc6fb214506b6222844902661f54377843b035a05f43f7807d1e551fbe25b9200835b06b490d47ed83c221543d1c8270fdd06b6099843b088e11243ea86ef088212dc0d68f2f189a3cc437a8c1a835b111c13a81330faa1bbc0d68189036e06e43d186f507ae40947f38539029206ac3f6887910160b2403d92a88f4712dc21d82bb08821e8c3e583f3205234b46978feb07aa05246868f9d02fe13dc47a8487090a36662ec84369a1b478c3ed88bd0fce076c081807b1c2d1f2e25b853f0e5213bc28c86b723a917662ed85d90d011e8e25b843b218e409c7f4853f07aa052427a817f1f36478c3ed88bd0fce076c081807b1c2906b63ea86ef0266111c13a81ad0dea430c25b87a2835b12dc0d687a38876110415a9286835b1104223844500f649f425b843b218e409c29f83d509ea13bc0a1817f02ee11dc7cd8fe90206027405e87c90f9622b444f88070f460b1c1498079004a0112099c7d50882107420d9255026634347848449088e11140d68d25253e3dc485b902103621ca47f08081086a366402e87ab117e1e7c811922b2515408e22082b500f218e40128645257642c2810c41d08364aca7f0c1b124653dc637a86f721653c2684e86fb212d06b63ea81331a1a495415d8441083a10642248447253e06b41ea815f245e1ec43d487ab10f222f445f880b0fb61fa416382931a4a486c93f8189036e06ac29a8fe1252204ba692cf2f0df63ca2686ceb10df63aaa0d6c41d083648d481041ab87aa077a099d2550faa04cc0d68d252592486c84e8ea72132114c79286f521421514686843503553436377841d083213d4277814302f605c423b8d0c9a5309c400980789a4b4954377841d083212dc2a084f509de050c0bd817108ee34947538d0d9f2234347ee4d25896e4954220841d0892111c6928f2f1ca63cc477e8eeb0dea017c79987a9246622f40c492a69a4b111c92a841d0832349437a8eb11f323f9c686c05f013a1ea43d688bd115a1f6c3e48d0c9a4b11040d884b7083a1064694805f0f521eb445e88ad0fb61f2478492791f3a34947f54f09883a10647cd8fe91a4b0274686c13106fa03020d6c13324aa1f5421481ad2592486c84e8ea721321bd422990a11e4a15140d5c6f52142342468686ef0882106c02e87b110f22264896909b0c8a0ad431c86370e5616243638323007606aa363d22506721b1c3c441ad826649543ea81ad213a3a9c37a90a10a82109c3778441083601743d887a90f5a21e445e88ad1132202c3ed87c9225a426c6928f2508aa427c91987290c8a07ac3c24d258a8213ec213844100d606c4040851f1c123c24163838f1a493c266848429084e0a4c03c8011002609c48938171027534966858d07084e072426486ef083a106416382c507a60ddc1e78389046e068c7ee817109e649bc09d8477013203020d6c4470892495422081ad1e5e3ac486181b1010249e4709805d218a) (ReplayFast.packedGroup 6 0x106c86d8e230df64a0a1d6c3ad0bda225c44f88210c450eb637d8443219106ee13e80ab002204cc226844f0886107420d8419205a3c2c81a86fb0bda22444498895112e22f445f88ad113e1f6c3cf87f5104221c40dd8189036e3f240ab91e3025e04b426d8f7306c60264003847700460ad42ee826d00f637a411e8065042a0bfc06b41bb8266110c2269035089e3c2c008902d08820eb40dd8623873e14f61b18405856a177469443ad8286055c0b48fc924be3dca0ddc1330886113481a83d7206e1ca41e783d31986004481680ab0896110420c84db09b211dc292851f086a130c26081bb0a7a21fc43e88b5119222cc4638725152a2a3c3b5871515261a0c35f41bb88863f241e783d3089e3c2c03d8de90052113481a8cbf1986112c20e84190306008c0dd83a1034604c417f823701324aac06a41bb86c60ad4032826c81570044099844b0886107420d80ab0373435475d922b21c102ae0088133089e110c20e841b0156395479b922b1e7902ae0998443089e004405583d5089a0aec22087cb0266110c008844f015606ec1ea844d0836106413e81b9031206dc0c283ad0df617b44488893112e226445e88bf113e21e43ed87e9104221c43d8926720490eb669e8d391d721f4c7f741b98266110c226801103720aec22082b524fd073644187e48377057c0b18eb88373107420d90db24563b02055c41d083640cc816922b1d1900460dc81cd0a9a04cc22190cf0266113c2218f35026606e40dd81cd075a14942218405029200440db8fec8023056c0a4814304fa0f5425b8133089a110c220841b248611c430f86f50bda224c44b88bf113e201446888210ea61c64291801121821c5c05580a90945004621d801105fe1ae41cd461f9f5649a47fc44719fee49a47d44405826606e40dd81cd05760fcc1d683d5096e10ec2268443088218b423885110c4623d453c8a75086e101430f8a768c4710ec221844109d6434c37a8b9b13422e4c21b84050c3e2e62238c3d5096e0aec1f9843b248618bc47a8a79086e493c31185db0a4601e401d84a30cda11c438784f68c5f09f41ea90d30dea495a1d6c4432055004601182c7052601e4008803b251e035a0e6c1330372112c221853f219506ee15d80930a4a0eb429f8443057611040dd83d50c5e3afc13d815f039a48ba317c443089a14941d6853f03760f5422782bb0882106c13e862f031206dc40486f50bda224c44c88bf10f21fa43d8922f0356052473f462f87e649fc317814302be05240ad8e7f24d239b2317c2b50c5b43bc32a86f514f213ac5cd43ad889e112c22182bb08823aec8708f39205e09fc0af83d51fd607363d887ab10f222fc40587e9058e077c149818924fd06e6099844d089e112c22182bb0882106c0dc83f3075a10ec0e68f391e7e3cf47858f41096e09f41ea86f50bda224444b88bd113e1f6c410862f031218b40a1814902b613d42788eff1dda1a74053870f0dc604fa316c44b0886113c79c84b7089a3cfc6288c55087611041cf83630ea218b477f47518896110c2278f39096e113479f843b0882478c77685dd02fe23d421b462f896e10ec28f862f073e050c27a84f10d3a228a317c43b06c6177494084370c5626720e6c3ad0896110c20d81cd21ca438481786f504fa17b444988bf100a408a316c17714f623d409f84f1086e02ac34e85d8839b0eb415d83f3088618b481983d504ea110c22690eb096e10ec220841d083207340c481b71fea052431786ef0d720e7c097913710391ae61b190c28c5f0524221843b09ea13bc0bf84771f4e027470a807b1c41073628f81cd0c5618bc4ce84368c5b12dc1d6843b05760fcc220841b04fa18b41ea87510bda224c44a8897117e22b444f8805106a208462681b70d72110c60f4d2f889a110c7fb91e31f51307e1ea843b0576110460f8655216e05fc53d88f509e210dc34e85db0e1d313615d8e13039b147c03c801524a2493c0e64c1fa13e2c5a3a8c43b08861bbc37a84f509de050c0bf817708ee3eac7fc809d1c2a01ec712462d84fa12dc1d682bb07e611342218441083640dc81a86f507ae17b44488893112a225c45e88bf115a227c3ed880511a220d4410862d031206dc7e48443198610ec16482c7054e1ae60a184f108ee0ffa316c4b7087601ec28f8de90e321d4435c84b70a3e0b24163823104920a4c8188079002a10dc902862d173616f434d88a2875b113c221841b183e0eb472a8f3d1e163d0413f86f5244248ba60fc44b0886106c75d90e521c209fc37a92211fd50eb6226844f08860aec22084b703760f541d687cb9a9a354475f827b245e1ec443c880b058e0a4c93f8189036e1f4c7fa43ad87aa11342278443083609f43e58189036e202437a85ed1122224c44b8899117a22fc44f88790fb6201441087b1245e0b241638c1f1cfe0524153c221089a113c20e8419073e0e8c178833d075a04b404f82a690133b0c6af8d5b0fa63fe23e5c27d07aa0aec22684430882106c93f851f05261f2c37a85ed112622fc94e47cb87e643bc3158d2e8377106c81990371d1a09f437a85ed113221e43d881bb0286054c0b28fc91f8e3dca0ddc41d00bd06e6099844d089e112c2218441037235346a790e11aa23cf48759033096e49e40c481bb036e3fd43e98ebf08761f2c380836f21851f4e0a483d5083a))) (q (q (ReplayFast.packedGroup 6 0x1c964cb89a30e86267a363c871113e20da317c62f1da2055c742462f82a605ac8034623834e49a230fc6e70615176618f811e856f1cac15b863883630ef40d881c486df0be41e1836e8a7b0fb419181c088e311c40af814902c63a0a251c2b5224911c6238816b02ae39e2238ce9102a63f32220c929128e0afc4a042a78836106437d82a6883b19e42ed85910c790f3e29b84d8875b0be41b741b186460fb20d1c6b7094504ce34085d907f610da02fc3d5058d0046099844f0886004479a403ba4f249c2008c01100fa0044099844b08860eb401d81890362069c7f882751d76054c15d841d0832017c94987a8807b1774136403b826600441d6844b0886020401d8143034600f46cd815302ca37649348dc48347068c86a816b1d75068e0a181a31d72055c0b48e7f24be39b20d1c14302a605940b58622807b00f40a181a31d76054c0b28ff124d23e8a0d1c471088249e41e781a288e3050c75f815302ca3fd49348fa6879f09d420d86f5250506e6413880c8347050c761815302ca187a01ec38f07ae09d422081a3007a06e4922816b21b106e675c8ec302ae3f842618e7e83473aec92290e0807b110493c8ec3248a43b201dc011010204cc22183ad04ea112c20e841b0076366c70e8e21007a48ac70d403d8882020420e841b24f2389437a92288077068c0998443002209d422581b90076435475d90e10df6491201dc1330022068c0dc8443075a09d4220841d079e353c6a990d91d7e017c3d888791016208c163829300f2004c01e803b24ca1bdc87692250c5d0f3e0998011034606e41d682750882106c1e7844304ea110437a86fb0c5e34ec86e83e31fc2130c260836f080906e622183ad04ea112c220841d03723aec6a18d4721c2491402f86ef0dea1ec487288790a8a202c16382c90526092403c90df007a00ec32292250f0a1cac36341b988860eb413a8441083a49e40dc8ebf00be375c3d841b984ea110420d81b9079f17b44498897117e227c4028821058e0a4c93980788373110c13a841d0dea3b0c02f87ab117e1e7c8a441a3802202040998443075a09d420e841b08e2068c6cd8e1b245638820d1c13300220eb42218275010211c4225841d083606e40998011075a110c13a8441010211c41e783d307ae0f340e4844f0896107420c862f0e4a35346a88ebf21da3f8402f84c30f521eac7fa88bd117e14f43ed879f034608dc8a34725802204cc2218441083617b444a88ad106a491476185430e523f8426087510e2a1a4c39287868ea31e14392c64522ce3af2317c443083a1bbc39286fb1d7e43b42a1872900be1e143d58645117e18bc87347258886107475c90dd0a861ca402f87850f56191445f90d70c5f1e7c0dd447187ae112c221844108e2387493c8e2488e30f3c1e983d7079a112c221841d08e23aec87090e5248a151402f86ef06ee1ea43d587ad117a22fc45687db0f3e1f243178ff102e212f4279871703fe11dc04c80a701fa02f47d1462f8886112c6a28d4100520724227841d0832068c0988237013a010c3178fa288e300a41e783d307ae0724227844b0886110420e84190a8212dc93c90ed1d86357c6ad924500be1bbc1bb87b30f521eac41388bd117e20ec3ed879f07fe011c23b823709e6068c0b88ff8875b11342258443083a106c8758ec121c606c491590db075a050c0a9816508e10eb620d8443089a43ac13e8ec10896438c0d880811c4601743d888790f5a22b43e487ab117e1e7c3d488bd0fb6202c922841d2456436c935844b089a110c8718541005235546ac81c9089e107420c83cd07a60ddc1e78389075a068c0988237013a010c7d4862f81fa05ec0ff43ad9fee05c438b81ff08e2026407e80ba854f4a242f641bb8492451a055c8a70cc90046099844d089e112c22184410836106400880ab0376435487190e11e7240bc37d816304fa0f542f688911126225c45e88bf113e1f6c3f48805104221c41d1839f09b60bfc23b853d03120a9c35c87251f450a9e2258443089e0a9c79c41bb826606ec1d6462d963229ea1d6c443219d06ee05580110266113422784430836106413e81bb07aa0eb40c4862d1e6e3cfc37d81630bda22444498897117a22fc44f87db0fd2208443883a3073e136c26c82ff08ee14dc7a087290c5e1ae47768725816e076a35cc02302e6029c06b462f86c6113422784431e7e31540c48441083a106477f812d23c6026477680230bba035431780eb078e06f2316c3ad088606dc316814902c63fba316c3ad036e062413e8443083618b435c85ed1122224c44b88bd117e227c3ed880510420a9e1ea8443058e0b2403d823d17c60a9c6ec46b987aa09f415d8441083a106437786f50df643747f787290e4a04bc3ed88bd10061f9c35c90d70c8a3c2429281de8e4b34fc1b182b50bba18ba35cc2c9049201ec70d462d87aa09f42268443083a106c20c90db1fee1bec2f688911126225c45e88bf113e1f6c3f4882110e234bc09683a309b6008c04c82ff08ee035407e81da875b0f5413e844d089e110c220841b083218b41d68c551e6e3cfc37d85ed1126225c45f889f100a2084438839f09b20d8c29285371e821ca428f84351c2618be31e863904e2191410282030b2118b60a1814902b6058c311cfef24be3e821d6c44107aa09f4226844308360eb403d83d504fa) (ReplayFast.packedGroup 6 0x478e01392830f3e1e743ee913923c54b560c588c2a5a70a2403452d18ace4b2a967c58723a94b3621c8602894b03dc25252cb8b8e17aa709c4b1258214ac89b8e12a59312dc8ae52c788a21f3a1a9c353061911ce23981a2a18714ac86152c582ea029c09f52c38132001c06b82ff04354b060c692bb896a04b295ac3cd05d54ace0ac91c32505232622688c8906b06d441a52ab89062046423881090c311ac24c8483237a21820d6c1ad03b94aa6258818b1f8e04b2953c109101621a2950d29703ba4a7e3f587baa52f114c94b51e38316478c036529d813a02f294bc19500d94a4e2eb828b0c9a180a948c02f089e062c0a3928f80da44ec02d528d88721c2c24384f6a51717447425289848a451a943c02700891e463c8805aa507040c022527f8816473c036527d8bba3a121e0c26b04de089c1e082b8a4f310f41468068a4ef47446a3527384ee0172938c2050ab549be34c9200a4d7066c5c95267a49a34f2932c453033601c292fc0cf0d4a034292bc6e306dd49562a284f4a4a309dc927c56522c949363db85d58f5601722e9c5d50ba61a02922c0cf01a249063528308829b02740a68876a47f08142ba523d8c9e48d63848604a467102c149857b0c6d48be929884881a7034c10a522b90421a042ea8436a4530ad413852278aba100281ac44d20694886263836d027d486e1188046a4170a2c301518b88a6462a900c3550d95036620591cf1a79034e17f800b81b2002c06951eb80ba1f4c02351dd8bae0a2c13551db848a42cc8ebca95008d475621c85ff239b1c2c3e5c70310421f2c34051cb834e36628e1c7d300b5468e13b9149233f1f4c02e519982ce11fc2dd519790661e8484fd09f00b9462e0cd806ca313116c15a913ca2f744ec69e51778f5601828bac43922971c242ff514188fe0ffa89ec1e300f11ce61e286e90e7144ae2b691cca24f108c2178602a23b22243e2511b8ba2190c30150eb8c9a15d26ebc4551bad431e2e8863f0c0543162588130a18712ac26b50b7a4a6016a81ac565206942ce2b28400a13f451c1078400a06b10042be8831107a102a812c3c10759408e41f90218f56016a803c69d0e213fae41e879c9fc302740a8812c8dd71bac1b74fcd81e203d400e4fc9a27201b27e3c7df0f7601b279ec6f30be117962f284da9e130a2444f4e8588ae452a741c29300dd39e654a84009c2b0d4c184403b88ae00ea709c86b09ad375e013914c9b3305b4447451d8c7a14742bd84930819357e258812e9ab7059c0304d598bda107c26c48bf82da22fa6aac4c310f1351e23f84029a7f15ec2064d0d89621f3a469c4b1013a04c2464c57d0815230e013806c9183009c03748bf814e034245ec29d1a7922d60cd8877115b000c03648ab8b8e0a7430d48a98f5244e4037467188b6101220ec671083916ee02985ba913b110c4a048838886118a0e5c1cb23850ade22d82b690f3115c919487780ae47aa433c6ad24152166356911a8b0b1ab42c245838d5a160a1b4c2f106d112663578498904f1abc89546bf8d521afa361c6a90d851af635486bc8d831aa4360449b8d5e126a391c6ab0e451c7e355871e8e431aac390412b80ae04aa098c057026104be02b812e825b015c096407180aa01c2039c05500e501b602a806c80b7014c02d406180a60182311c16d0c4520664138818905f116c6864827888621623cdc82f0f351f6641787d88f8722d43e14033916a00ca3cac8270f29209641388248fc3209c3f047cd904e1f323dfc8270f7d108645f8420801322fc00447f3917e1fca42dc88310cd211e441885a8157230c055478d91861e32422c8c31181028e46480a2908321e4469482390f2208a073c8ad01cd1e3e456878e902f22b442047cf917a1f3a3c5c8bd0f15205645e889c902722f443b466591561992408c8a90cc9108642384208f9f2114210431b902e0c6a3e2c81506351f0e409831a8f83204418d40e78f9e039a051c7c101451e6e3e280a28f1b1f0c05140338f3600ca004c78d00111e563ca80088f1f1e3c004478b8f16002269ec44f00aa44f2367c7790d9d16a635a85a89a5f11cc8cb4d298d66462a661c5a1233d313635a919885cb1d9c1724579869615e260fc6b122f51cc635987308e731acc39c47338d661cca23ac3f908e91b3635886cc8d931ac436447378d661cda056c2fd01591b2e35886ca8b231ad42c8422f8d6a08ba2c9c6b50b25163635a858c8ab70fec2ad46778d6e447224fc6b7093d128635b84a0894b1adc252458f8cee163a5f1c76b23952ed63548bb4973311dc2784b9380a6053404e91db00c12c6600b8265027d2a56419879e904312ec4104a93884610b427848a190f2228253dc2850ace459253bc6e304dd00e601b803894eb15ec2df494180a6228a01cc0390671231e18d8813116a1ffc15248b3880246042f547a7904e1e9a451c8a308c5229e0b88716914721343d5805a913f1774155826a91331bec26c4893863619948a0881090ff1a6c38a487187da21b61a78359019d20d60d98338904312e4340481da24e343240cd2c908961134871480d86060302405c31b105e20623eec8bf0fb92026404815702c63f22404d02d02923fba3fac5df25691f968d1886c8fb715742bd84110b7d1f4e3cf87ab917e1eaa3e5c3f9086d1f2613887b385f2449a3a8c2911655)) (q (ReplayFast.packedGroup 6 0x7fc1f583e307d20a44043806307f931966328cb2987f31d49b48c3e87fb10d4204882107fa156a204c431065600fc91143fd89e607fc1e683391fce49142ae8477097a12dc25484091e0e02741fe93b5263e3e049798f99a2fe213c44143fd9f32373c7c683fd276f2a548a44fe78aba11dc25e84b709520264052840988123c1e9db8fe7277a3c1a9dbd3b72771477e8ef8d3ca7733f747e992fb1bb14ede98f8fd11baa3bec014936888134ee49db8409263f0b1c0089213263d4ee61fe8831106e44e456c93a31a7a3bd4406c14f1019102620493b927764ef669e87b710660ff29ddc14f1dd14ee60a78f8088130ff441b8ad9081220347c04409881200bc0148dac8813110c418917f227244dc41e884f1a7a04b420484610a023c729dbd3b5029e4edc9d78f251e2e4bec6d753b7a0e6426497d8e1ca76b37147c892fb1f0534be7f68d2f1fa24cb46ea4d2f858e484c42988831fbd03e66b4877f0d6612f425d8d2907d612e425b8435086234bc250832b01f22084102911384de00746c6c063052135a621a842d0ec61de43194287897212dc24f86b503fe0f341f483eb097a12ec6948415086a0f8c9d6822b04de444c4108293050e35a4652428785ee0bf4067828700c630926b4c4b70d6a208462c8c7b029e0bdc51c819b1ad1319617b8c651b1a32249d9c19b029e28e2889c6b5275a4eac2c386cc96e73f647838b731fcd28e651c8a2f06fa28c25bfcfc322264ec47b04b69897a2da45bf53b1813a2efe0a793ae96ff2dfc55f8fd71fca2dce16393171a792afe5b98a7f024e2afa5bfcef31e0a053c53f4b698ac62efc5bf837d16d14ebe9329135a26a21da9d6d2630fea0bec41053ab8c62189c3bf4c9b9a7a31c468e814d193510560ff83e907c61dcc21a842d0eba18cc35a86390e12105402c83eb274b12f425d8d29274a08ac9d3c29104dd08ae21880170026003407d822a97473d2487e8fb324d64002143cd7519da0a1c9c740398072014220ac1ff0ede0fac25e84bb1a521c243838773086a10b43ae86330c720ac41f493ab082a2e8c9d353ab8aae15da9d3d3a71d924ea60439103a20641fc71492fb214d4e9e35a85c30b0e20846128ba7810e10425d1c6b5086a095c2c3882105f609bc148808704a910562ca8591189a08141378415010e0a4220ac595082a09745d0cafb174e16745d64af38b2a105412e8ba31742167457953a5897212dc24f53a3a1763f9c9328f2ea74312ec25e842d056a021420286eb00fa496a202c1ff1a5210129cfc5c7088e1f3a9cec1890a354e6e456812ca733458c26b5397a65e21344199140a72b12c426c53938956111421053918f5a1eac8bf884d07fe118423b852509e513e6017840a89e713cc21384f8a71f0b1c2eac5d51009478e0a291e2a71b458426e538b805e1022469c8d301820df426d4fe189623f829c4c28d270f175c13753858d8e136a412c82510e94e0e1ff86c709ad4e0600b826ea6ff059c02d537d805210229bdd1ff07fd4de60aa805a8c131cdc398831f0c0319a436544298c0210a4304422b803a488c11583388dc303740e781108dbf1b7c3708436a6ef079c03a81c4a6eb0ed439053738b2e21629b8c43b02fa13c2899c56322654dbe34586c09a530ee41d641f783ee0fc25d5c759079218ac6944ba98d1204348d686be974b1a7c37183ad063e0c22253c6690cda129a33ac6670cea123257ec13506dd2be65d28afd15f2165c57b4ba5975216742cd8ba497532eac2cc8ba8a6db106c9b5c84f08c54da622484630f7e01ba9b3c5d10c094d9636e830aa54712ac9515363896e115c21b5361888e118a9afc8830f7e34f29aec02926b74d5c46453598dd6498a9abd3231105093612688c4a6ab14cc22f53538b8a1bbc30252df8f424ae2256c029095612b2447d2df111d4d4601492b30f3e20fc426804508121184080852f03aa016c2dd87ad10c245fc34884008cc7198c24c534f886a180a9a6c171269712f42785349804605fc034534789864d160b9888ea6874d048fc932ea683058402d533fa65611827e4cfc90f39460e0b69182a67b1ac42de478f8f1e1eb299dc7090a8a13d421a85fea673062c99bc449266611823dfc7bf10a94cd63e7884aa667212c89c88c2a663062c036532f8a6a1182996d28911064cae3d38854a65300243c6c78d0f814c9e01492b2a64b1c242775323902e213a990d1f900b54c7e4298462a26717ac899805ca63b47e402e531b8962108298cc2c500e24c5e89c8802a62b14fc27a5313a2724bc2988c4c303894c3e41983fea61b174431c530b889e230c984d1df08014c1e2168077111d4c163518308a4531774914530388024c0641c883b0ff21e9c10b8005008d4bfe3778606a5fb1b8c1d652fba2924be62b38e78a5ef155c34045e18982178297ac80b11754bce2b38402a5e300bc227806ca5730ffc95c8044895b12bc2568409008a037c97852b988ee4ae2978c3ff08021024205847d0aa6450a977c40308ee4b0a976c29d00e14bae07f8892a29b11548a647fb88fe450436390c2849b1fec12652e9906e20ec56c87a7017b4ba405e52e380524b8a974c00300894b9e04e92c0878b1ba41e28732a5cb009c971d28325c32a548a052df878604fa96ec36d0dd94b6e861929725b31efc43a45e18bc210da96bc2890129) (q (ReplayFast.packedGroup 6 0x13c12c4217895249940cd93af0f6e001c17a809d0142027c3ee87f31806301409788210436085c1b283670aa20cf41828233112530ce2b5882098532f5c0524c158606086a5ebc55d0f212efe93291770f6d2e4e2548ca718ba33c46148c7d1ada066c13d8b9296ff00e413283e3055610d40be881d274d21f603087a9227244dc64d8c58903b0bec1028820880b46a4186835524290f8e07a93ac84cb12f425d803909ca1ecc1d68d290f0a1e0c18f86450d99071e15a913d010a004c135926305f220743208290807312ec25e842d00720ad407a93a1080a1c2405286eb16fe4eb207dc435085a19142c3863681eb10d421686b50d6618f2078c2b5097a10d4135826d00261bac8924039807212f425b843110fa2efc07883c304ca3f340e340f1977e21f401c80f10e0e03ec27940f1897a12dc21883e3038e0cdc07a80f1275a098400e40fb80722efc27081eb01f62dfc34b80a50f12192432293a905212efe01c84bd096e10d4375826f04da0bec10282b3038e0cdc410870709e61a5c0f5921490fb12f401c8435001a21f4375826e90fb003401c84bd10fa0aac9ac4b698ace3b8243ec06316d2109c43e933b05212da601c84b7097a003454481c7066e0cac21a842d16fe20842ab8bbf0c8a15ac5b48636977f09cc07d81230e120a342798477050e3b225bfc7070d4213ca5b4c2ab1b192b1674385d5013a39d2544c3c70786498a43ec6490c82363207dc4b7097a00e421a843101f613cc38487070dd60f8c0e3832b066e03d40788821275a081415591128e5713fc41343e9a3da21f21f1c331078e4eb207dc039097a12dc07d83e3038e0cc41e383c327590f8e01c859501f60f8c27084b7097a1cac1f44a6d889201c2395c43101e203d419b832b1042081400e84b90c921234318c021004602421f4c7890f0a1b343958323038d0f8e0f5803881f7138401c84bd096e19ac3508697014a1bac07d83e907c60fac0e38333082a496c9d583330b2a103c12b8af8882b16540438257082e164457c40fb897a1bac0528595096e1e0c3c4872b0c4a18ac32481c724b60c8c199808704ae105c57c4039896e105427984770072121c35086a5014a03ec322863116d229b47d98faf1dde15840cd8a35158a0e545554a6d83fe13cc23b863116d212f425d8d29096e053c51c8b7f0ac22a24530837d14d92dfe87e819b1e912da625e84b716d23ff25b9d1ff08c52da625e90011e023fb42b0845308c647fc201463183fe12f425d8d29096e43ec3188ffe957f4dec23146318c62053c7d846319472066c7a340fb882a13cc01c86970cde199c0ff84bd097634a41f183e9097212dc3bf8abf0c62498c00b801304060ce424f80fa957f105427980390d4202943528697090e07fc25e84bb1a520fac1f483cd086a10b431b829305622dcc0438c0104aa09cc2de841716d22afa5b9c41509e600e435080a50cce07fc1f583e307d22dfa55fc435085a18dc14984bd157e2dca5bfc435085a18dc9d281fe814b10d421386410bfd00e620a81ff097a12ec69483eb07c60fa421380a50c824d9c146822b275a0ac401c480d9cf63944734809d1d45175673a8e871cba2efc76c4039812219041158427086a17fc27984b9007215ac41082fd091a00849224039812212e412b8038850f47841ff4039891a15d420780210cfa00e2115c435085a03e635a86b30c65029620a81ff097a12ec69483eb07d210d421682871ad203e432287670c7a0a4c158822b014a021c010829127024912052c3eb07d2024412e84170046491409182fd014a489457c8d2117e633ec97d8d8e845713cc23b81ff097a12ec69483cd096e08ac2ea8b7f17ae02446008273186630fc16388051006201c90991f10f8e44e43d08853182a2034621c463083644b2406c80d1dd930569328c15101b02744064c418892118a60acc151b9530fe61f8dc31f060ff47744c3f896e3c6404e8c3f26d22efc8394c3f805e009c6fc4c33897a12dc78384bd096e0b1c4019139274634f47a44c158492302e0138046980310d42138069001a09ba5ebc30d096e10d40438bd71802302c139826f040a208413b8cfe9817302c60a92650f6e1ef43ee9213029a0b1c7c64c15a71e3c82605d38f2121300676d8e5f276639da5ebc4b7095210d41418bd7104208149d34bd797ae0b1c40288030f5644e46058c0124ca30ca605c15300c12f5e67b8c6f189249ac60a4b7f896e12a45bf8c0b010e0a0c5eb82c71e3e423c7c5926b1d492f5e40288030f5644e461f8d3d17ad30fe02e8e5c981712dc5bf8435024649c44108bf319f63624631823d04fa066c229931897af499485c45d5897a10d42ea901119623f5c7f98f05104209f42248205058e09bc40182912272021c03780271bbd175625e84350baa2084102826f04e60a440438d2e8bab325c65a8bd704fa021c16385d518152f5e5eb8c4319460ff60139368845707fc25e84bb1a5212dc21a843105f619f46328c8704de0a44031857104ae488c012822b19424da4620422b987e02741159369177e350a115cc47047e158c0a78a4481f307fc1438d69082a12f425d8d2907c60fa421a842d0efe18dc3598293056203e411583fd04dd321e6578c611b0e4ec46434f079f1a02747834ea39d462efc7344f079fb23e348488bbf1e410ff6139877f0d66) (ReplayFast.packedGroup 6 0xa745c840e988a603a25c8d31705892e36219863c8bb3040c2ec47bd8f7a01ba5bfcfe909b12d1699a845e968700ac0c7806c9683029c6cc84c50e2e2cfe92f848901a11ef63de88a10c3501267f58048967b112401384632656011a59dc8832656451a59bc029228e3fac4644b01800604b20d2c0a9034a04ea57cc351060d2bde0b181aa95eb458c03042618a4e0982579c44326a12bc6213934e95df0bc41d7880a95bf088c2a9858495ab06540314ac58326230a553c44708c91c7e227871e9537174421c93630c3e10da544c8cb0e4522d65b9916690fb00bc89c883d246601ba416c3d505912086258814b02591e4e0b1852b0956226238fc83d227200bc9c5806d09264e72386c02723b517ce21c84350be613da366c029081519de13f805c8ce7050c5cc463189b242dc43a45d9847a012a2eac4b70a7e4c922d0d39900c1162e07288268b131b4c38f455786821afa2a8ca890389138e34c8355061113860bb934a897720343d44483836e0502233c02708921ea43d691390f4201bc0368047008a03741d982210692464a20bc15310191056013844908134cfc0224405802e003406a43eb88d6120a1f1c85108c10e961f980fb05670b4c13541c1877a070419183f0856347ec02d4261888a119a12fc30313e5095e01384490497101446142178aa6224a08fc14700b5046e1ac83f081df03bc0d14119841e08441d1411786b2046c1f84113a646118a07dc2dd07e503d61d392f481e3113c9c540ed88921182074c19b1185032634486be8187139c34e870c815b144c1e5873680c7009c7e480468073046438380ad00c61c2425d84bd086a0a44074881d064a08ac3228038815b12f421a842d055619241f187b30c7100e608c87090246018c38380c3007212ec25e8435052203c40748203103a095c07a80ad0192013404840e9856609aa056cc3914f6363a031c1190e0e00e470a811909ca022c043870709c21c2410b80c3007212e425b81c900c602bc0898117004619dc06b81f903ce005c05682b104ca095435a8673045615dc3228ba715f235ca056c4bb097a1cec30584c901ea498c0768821075a1ecc2c580fb0aae0e9412a8417023e38a407480ad1c5637f42b082bf15ed047e20b8255015a440c57980e9023e2bdc54d8af115ea2c0407286910a06218208fc221049609241ee82a504be20b2074cb91171a167457740ad966e2cec5538b4516822b545a18b3f167a0d0c2ce850301ca4712031c087007212ec25e8063075a0cbc2ec40638232022c04387070e12085c06183e300c61ad431388210b0e155c12c84131742440a031c4bd0072046438383e3056a139460082610526021c10b84b9086a10c408f882124e2157403180e9015a007401283eb1c324da46d843eb81fa10c407480ad003a00940f8ce790089047e19b8325023d046601c81f901860fac0f884e3081212f425d81190baa300414680870f12485432292630fea048c10184152205102601c80c307d612f425d85d503f2102208cc1f10072030c1ac87890c8a046420b87830c4a0d743208325242a03b4335879315f20fac88141f189e605f40f840ed897a10d421693ad0f6618f2074c43101da03a400e42b385560acc14883ad04dd07c60618039097612f427983eb0baa07c4204c789242a190492d42178cde0be41f182b5052600e407e82171a663164224802700de10163dc87a100890ade8ff8460842f19bc17d843505f209bc13983e3056a0a4c01c84bd096e085c15b80870812162420284090aa22ffa2c4c409186215460a9887c88133024633816510f9101693287b70f56017461242b797da2f345ea93b117a1085e08a8be8838f112403740c995f2189c5d040c3807210c43588361038e207410b817b022a044c3668645080a13cc06480c3003a102401f8435056a0adc9d682f90671102621a842d0b120ac431b44058c8a1ac421a842d0eae20bc31c82b105560994318840884cb0ac41598338842f071c01c83610d62207425d84bd0862085c0be8087023e461c19780ed075a00740318c00842f0d8418686cd0c8a1ac440e84bd086a10b413285a10c6e18cc15587b304de101415a8217104110162b58290842f09cc3228435085a168431987570c6e0a4c3588291097212f425b848d09e6050c43e821717fd099640e843504ca208417c83e304de0aac1488709014909962c39270838f12f425b8435085a1c1c34b86c50d2a13cc052814302f605f40e384a915be0a0445a8ba2807300e413284e50aa2191436284048aa300e42168435097a05f40e3855116fe0a045624b7f885a10d425e803902fa071c0a184b715bf3adc72b8ec71d021124406884b08c52b160bd84bd096e12a45d18143097a12dc45ac0610f621eac290884d116a31046218f46916b3cd403087a91fda432c406d1372272114c45a45d58f6634a43c143eb87d619243c4455184ca00e42728641014a1a54202c1f30f11087611f830304390c16320936684cb10b421a84bd007205ec0be81c7096e09941f182ab172620745bf826f04e60c1219ed15304390c16272817b02fa050c0528641096e12f45c98405052630a4406821717fe0c147264217896e12f4406821718123994182c821060615ac1828ac4842f12dc25e880d0aba085c6188e7310420274181856b0baa0c1611f8adf16ca))))) (q (q (q (ReplayFast.packedGroup 6 0x32a262fccf3199609ec8e88c8700b931169a081610a6a1ebc9a19161083213620d9c12b0366315a5e1c45900f10f86053814086df108c217860686bb19a433c857486a31ad499e424f869e329a0d9c24f0c8606cc042835102be016c3d687ab22fe21341ae93611a910d768598d9086a332fc66792e719ad093e0d98085049e4ccc667424f8366175c154826b040a004c13682ef06a20bac1ae85750cd21a6c35186050846093a1aec2ef0c0610a421186e31ae6093a1a8c0850366175c154826b040608140068013002e09b462282ef00b2096c1a8835d06de15d434d86a10c0a035421c818702be29921b7c2ef0c0610a421186e3049f01e40af8afd14c906ce2eb82a904d6004c326808504da093c0d982eb26320bbc3018429084610e43718d7300f22bf4532815f02d6332a127cc5f197d06ce98c83e1088e0aa432680850bae09ac009826d05da180c214842308721b8c03c83c306de06cc1278bc126862f0a1f0c64d0bae0bb404283e119ae317e0af92ac87c30aa41358203002609b422d80f9105e44943d983cb036e06cc39a824f07c20baa622c12b01063114326933318bd31160958083255a057c0468c449a934ccc6a4534ba66a220a9a4c1610f214cee2009325a3fe0982973c56525414ab602d87b110460bc41778281255a0e842ae92a98dde10a2938d361193d2d060b68b40a447052c9544d0d80ae343256ac45315a944ce221932e9c2710e499d4ba9869a2ea26aac285226534ae22393549a3f052c70940398a8a00e20fbc34f03ed33fe1e3937681470bd4051479b85ea1e6a36cc3ab19fd13e622784f887630ec436c4adf8b322b7a68ac34126dd343e0d48d5490cf16644334d0788764d222efc5df24e1031634f80c4997b10bc3024c9988022f768ff8c4086231594963424da66a118a095c12b264a347a095d32517ba010499285950bae3454973812b0bc6343c9a5827300ba1ec43d587f91046213412682730872326466e8cbd097a05c4911855d062217e468384f508923192188c43905e20bbc2ff933b1a550936188865f062a197417882f305de057c8e883a107320f6410a824d0df94d2e99285d71a2a10e4973828100ba1ec43fc882305020bc41778cdd2446157430186070c9634ae3778d2b07ae0e6a68ad2e71a1e015417a82f319e609ec02e87a90f1600bc68a5335a3fe1002973d32525ce347e9998d1ea64b015417a82f3005e4c92999c56525592f7602a82f505e62f7401393258f161ea498fc28100b94b9e14592e7087219342eb860326331574956c281255a0172095c15305ea0bc402d87a9226e04c4254812b031220343d8882300aa1e3c013802f2632343c1778d1517ba346c21c8541263e31e408a817b03fe13d41e686ef07394c7e17a82f100b61ea489b813109521ec441182ef183611dc27786ef074209ec0468cdca6330bd4178815300b61ea489b812b0316331a98bc4bd02e213d297fc47707421bbc27b4c1b85ea0bbc60d805aa5cf343c6b152d187760ae2966c64b058e0f5c64752c7a4e609dc956c7b10ff2488a950c401253b47fc9b052778bae1812935d21f18f149a623b88bea3a309ec8e851d984e6227a687cd311a1e112402a82f505e600bc3c5878f1062212c1ff84cf08c143160aa937923b24312919ccc71fb2359a45fc021022a22fa862c2f505e243123c7c2f505e61e3c02d51c7a38e18ca90fc2f505de4dfc23f921ea44b49dc9bf522385e60bbc10d521f82ce306e60d87ac8ce70ffc339805a8f2b112402a82f505e6009c231879510a9485608180baa42305d493451f785e60bbc90f51d185e20bbc0af83d50731473e0148044a387110c366514f84f24b423fdc15d0ff530e6017844f1872453a8c9c29d22e1356e8e88d5aa30f0d8436551838afa167a8bbc01b04d51f4e3e9804aa2e7175c9664ea3888a3a8a8b5c027252d458e25584d8a28f0fe495651458492475c8b3513f887605fc01180a7097a1ae406884f71c2b1a7c70a513d828a4b9a898c173014e4ae23e6c4d90b8a4bfa05ec53508fe040c0ae92110f4e1f3405e5113828a4a72881c23d167542de43e879c9fff44bc4034ffd8bba191c8b44feb8956112c3e74fe98c6e18d41e585db1fcf144c1854fd98986460a1f1d16107c53f5e2eb826a9f93091459e46eb88924ccc99744e18876138209bc1370dd53c1e11e8b3c9dd309cc1354ea5a2820432751c52f08c13a1e224932e9cf712ac963463b832a4a8231ac63b085e18d2734c5010b150d4e35280cb06a5397e343859d1b1f0d2c35e4d8d869a0322658c3b11961362606f810c9b0f16dc8b94d73869e35a634f83089a871dbc1ad91449a5f13ac2a745578d16155a690c3c90e6d33fe3a08cfb8da61c8a3dec4550f7933de898821a8db31b643914cf1832a3ff265ac0272386011a3ebc3510fad32c636c85030e4532be015802d0f85329e1de83f099470d54186487d889e21f264dd13f021d325e03083a1190f49643d74c7d8d4a03348d44c6f98de3c340c68f4498df066c0c5903a98cb14942324c638eae4512624c35b0ec647da621c177037d30fe164916b00c130e68e788c898631c7c4254c2980e2302698b82c6980b0f5c37b8752980305840304bed858a0d0c1634bd584ea017a5e8c17700d12e8e11e827705912e8645886c0973309d44164b939bae) (ReplayFast.packedGroup 6 0x12c423f815109ad4e860d18522a73b3dc422f539984fa1bec2f85333a6663a829c6c53308d1463e433918f1d494e2e427937b8f424522423c3eb108e219a279c17109e54ab606f8826a46f116491b52ab87760fba025d2ad00964aaa9b7c1030606056c9bd9154a5574dbc8375181880246042f7436787ae40da18ac14925820c541b380a125554e0629284e0a6f7001c05d53778d4212229b7ce192602433a9b6c1031f3d4d6641e84ad0f9d4c068af856704f208f4980514388fa11e48a152e98206450423f815d25d1485e1df873681cf20941d1404ba55a039c90b804b22be45fc42784630886419299ed14108fe05749c68836a42f4204025d1d10095482623f9038809740fc9ac804b23a2485c90490f4a42f214c9098c45847a2e622ecc45b056a20bc62280788097474402540d39a0e4cf4139921680974d64946884d109e1fcc41987a107fe11dc2ec823d0096011c07e80051f66341c0bf827301a5176642787a10bb14c5625b9314a6b34744715535587b61c6c3a94c9b87aa058c5cc8bd515ee078411d82330536037464d481188d620441f5535184fa1bec2f6c5c70bd94d3e13e86fb1ab3058c6ac533d887605fc27b40b181621e2a999d1d11d954c6672f88b7911222da443c0ab110e219a97fc885111722bc3604847908e222a956c07b25594b1696290d0a55b4ab475b52c58b8e4b12966c839258f14842f842b7856e457a8e5c567239502a6054801ca58b159c13c88b2a587110c2229068a55b01ec0735271a4e23eca946c463088642a2938d14121e949ae306850ca46700d4251522b9106125e8ff90b281cf487c765409b813600c407f849701cd487e754920b8886474c231405f84fa017a887c18d221d47de419915ea3a747fc8af51d1a2be159c13c917f26da22ca8e5c5c7116545be297921ca21f05240d550c587920eec3c150278fba1fcc96192c09eef001c0604d6388762f426adc3db0a62077a69cc3d51a030c0c1d14cf3a73e212a66dc5391729335e0bb8ccb897a13da65fc15d197d331e053817301a132fe23f90c2997b05dc65dc4bd0279197602b865c87c3130c1f04cb9877a0fb265bc1630a561e4c3f281aa995b057c0ef4ca9897a4b1264fc537192f0f640ef4c9382be05947b94c9182be05ac8164c8f830e0f840c24c87884e10d430241a7834e04f22f9c439085217cc3034c8582d605947bb4c7f82d6412a63cd1d300c131ce29385331c7d31b66ad914098d34c742314c1b9bee14cc6f64bfd8bae482a5f7c4470886409a5ecc5270a6641525e9c43924552f3e21c85ff086a13ba5e0c42319792316226937c8f1f193c22c82ad0ba24ac232fd3351d45197625a87ce8743040c941800301750c5e25884ab1fe10c5625a818d025d0c462eb82a904d90bb626c841908c106ce17e82f9027d04ae2978539221d00ce0958c5718da34c40d9827300ba1ec4411878f00661c2437782f105de474460d83a1073605941eb8cdb0c46323a019c1b304e601743d5884d00a60bcc17a87a90f161ec441187f90f1e132409583170cbe0c5432e82f105de178c17683a107320f5c37e88c523ee220c01942ed85da06cc139805d0f1e10e40a187ef02ca054c1888cad088a4e42188c62318f10bb60d9827300ba1ec4411878f08720bc417785d7258e0c442ae85ff05da47441cc8ccf07ae192c66d42ed836609cc02e87b110461fe48fb8bcf00a60bcc17a87a90f1600943c782ed0286054c8e881651782324463484bd014e4a340108b192442451c00e4bcfa3a22f623c7cc6d0f1e2f4c0d98d63243e09cc02e87b10ff2325c37786f7010247dc2eb8bcf17fa4b1c18891cb0aba2fbc213864b0bfd1e3e63681b304e61e3a636cceb051606ca622c1890e3214320d9c12b0366315a578c061190e0e621b7c36d228d06ce1b7855d03664b1c675436f83660dbc675843915e209ec02e87b11046335c60dc27b05e20bbc377870907420e6c0a983d719712fae137902504d52bc60d9836f17d633ac21c8af105e20bbc0b884bd034e188c09d8017003209ec02e87b12426208c622816525fe306a622c27b0872175c8ae826b0c0e116c1498709259a195a5f5c1b319d609ec3c7c05d0f62208c8e88cc686df06cc622836f19ca34e464b90c5243e1bbc64f8c731996472a1b7cc4515e206cc6368beb218a0dbc13d8c9700ba1bdc3d58cb9109a19049388cb686df487c02981a718fe09ec0b58c970f1e1bbc37b802506de323c03c80810c960a4c5e7916f190931fe8e58427086a181c3778c9698db33cc6498c6d02d63f64654805a98bf1eac63f4c458366317c6228ce5197e4d0464391d0988b06cc62f90c515e2311465d8d010f62208c91991d1192148ce68087ab109a098493584690a6a48ca6c8c1891a0b14d457b4d0180ba0e5c02d4cbb99761bdc9a08d050f5619044268d01088e4cba6a4c3ff19eb47fc2344c6d98da487c6794bd397d6431413b92730f621fe48fb808117a52fae13b92730f621fe48fb808117d5324e64990c519e5335e2eb86069997109c21a860699531eac67a8c7f909a0982578c1b315e210a4377917318fe317c6228c9719c931fe63f90c5243e32a464bc2f105de325a654cc93239631b2622c2f105de317c6228cbb192f09ec0b58c9698ff0bc41778cf304f601743d88823074205940a98c7f2396)) (q (ReplayFast.packedGroup 6 0x11d6022804726b212b430681010412173c8a1878b0cca14ac3cd818d0a190c560418e210106366c6f48e1b02c21134305828100b61ea43d687af22fe45848598e1f0c9a0aa418894210516004c10182050b260c543c8855d27e610a403c86ef036e458c70e43159b3637a470d81611bb206143d98d0d14a2183452a409980922cdc04c8029099202bc18a885d198240d423a903090bb132405781591d6d11d6326843928420a2c2eb8bfd002e0814302855d0ada1c0c200881d0d0220c42428475107a124c462415980521134029803302be16ec02d87910f521eb42b4855f226e20f43d086cd118a011402386ad02b10c5601490331a9a354475f93c100b6014c3d487ad0b761e4489b883d0f4215a42af88c5008a011c0acc46b07d60404104885d10c21e2c18a879a81332cdc0418de91c42366c041815f0502016c3d887ad104645fc8598e1f0c9a10e404183110516175c1b186050dde1c241cf83d91c490126024809902b23dcc7469199205905660ac8e6d25d23ae20acd3271f3d02660418dc51c3611fc70d8d9b1bd24fac6e281870606016c3d687af10c6458406090c30132027470e8dd9098606dc09d4049966e056401492b3087200a404180491ee63a3481a8c8b27650e763778118809310e4014942d1cda040c0ad830306220a2c2eb804906c63af432686050dde1c249418ec30f3e0f6440f839ca85b324c4648791264e504c7d252b3a0663afc9598fa682b3020c6e28d9b010637a40ac8e210872016c3d6917f2166387c645c64d050250845fe82010aba322aa14c1b707c10f3e258814b079d2cde53d94289193091459b40498052091402488c8a8571bec26e536fa2be20dc56c856705064dbaa14c07f1d6d0c461458310a77b4ef475154278c9e2ff291ec53908c910be2178423247933de4a1821112a502ee0ad83030175322e0b2830319ee0182644cc8b19120ce2a12d29d22bd508e29782b6a8430aa48ee51838aca460aa0dc5350a4e3a4a922d0b31d912c9e22384451db92c965928acf0b362c9a19ed0b30aca0cf28e4c0eb248919b633691c89ecf054c0b58f66a41348247ba51f9a3f244ca095c535025549b629b90d4952710b42118a9324da13d29fdc02725054fe6988813ea79f2b14927c281249d22b623f90f49043062c4568820a79b057c0b59048a783057c8194ac5a7822b149e645f388020ffc2ae84770be54f067a38ac5a7824f3c56293f905024fec8cc93c921914fee7cf8f7527da3eb2562c08d158931b62218460958b0a04562864d278201743d6917f080215749fd941b27ee31b2a0dd3cf27f60a0402e87ad22fe100414393c128363e7a9fdc28127924f3e1408ac527824fec9e7541f8e1215145e7541b80ba1eb43d087a900a6506aa0ec401041e302a5ebc4390852321c5eb84f4a32f213442787ab232d506e0138c0b01630824058541982aa2032a04ca7717d5501625787cea7834f04a0493cd85024f2486653c1a7822b14a04828127f24f3404682530042193402c805d050e1ea423b883d2792425427c857b0b7e16f40269405030a029ca0bc4e301a9505629c90aca8271934a0053c1958a502414094111c3201743d487ad0f4245fc200855d181608c441e864d08224f0484a5411a81238de14093c898e731cc717852d1c6d503e1458604a81b05ac57a940aa8130a04a04540b8dee4a8a2e1c4e30b85502602e87ab109a3cd44418f26a80f063477f53f9850201743d6917f080215749fc8ac4a80b138c00553fb80ba1eb48bf93fb08014fd62238f5c958b0a0456293f494eb157453a4ac594f64f24867478da5aa2b143c654038dee1372125c45304952f5e0a18bd6a80315745fe53ff83162082954c55d0cbd33d667a840085db4aa417653dda7ba2ff29fec6ff0d014fbe89c93eea7f715749fcc64d27ef10e45fe53f594f63d229f9c64d224d4fc627c80f125e234f41128859234239a21f3c3e705d545a62ee9168a7df0a4c03853ed9d0e47e68fc9340a7d705840ac8dc8a7d3037c43053ab85ee4eaa9f3c2ab24c54f963949294a7c7230c9f0c1cf01d94a561559294a7bb4f744265125913e004c8924723a3da1c8a9efc76d24dd4f764199226a7b70be417d82709fdf05ac0a98feea7b3214c9b0445f8a5a117a917c5c7245d4f5e22987cea58f4b1c3d84bf397e62fc419c53d582d63ee2125c02704954f4e359863499e733cc9b04c6d9b8a31b470d52cd8ace4b348af53d18ace1bd42f853cf9dde31b47a153cd8aba45929e5c6b10d661e1a9e4c44918d134b62e38d2ca78f432423f8f9ea78b00141ca821aa787108c28d53c18b7e4c3e2bd84f89ab711dc98745ef8ace17ba379c147031a356a1e7c6f3079d4a3627784f508ee050c63c46178d561ab430b4ccb82ea332a025d28d009642029dfc5650f21012e53d804aa77b051c99053bb888e31a29dcd3011c311f4e11e87d324e54a36025928d14f6433a8b1c52b22c54a3602591d104ee01743d5884d25194ed60b88cbaa7674ecc7d241a782e212f40d340b1816201129d9d09b20624c9c70f44b38b9e12cc3e753b1897a05029d7c69b0aed0fa639183e90a7545b68b68676a63b4c7444153ad909a465c42753ab869e0ce29d4c53908d14cce17c82fb24c5012e025807d26663ada9d3c4510cb94cce025807d26654e969c59360a747) (q (ReplayFast.packedGroup 6 0x12a710c23d1815360e231932b250d35fe3d0917f2839102622184089acb0804a044d5388aa4bb21e4c62b07921cca1e3c3c70571354683d847f1f092da62b28b6897232e440374d4d897a05d42784d278e12495231dc1030c75348e02580909a3b323c95b4d17804649e2688c35d0bfd34360118cc982f249e2662c7dd22722082659c05309621f3c3d49378995706a44534ca588ae4f92260c4bf098210d422b87290c820c1430186330e0a4bda5e1c535265e213494c91f1269d175621c85d48ab300d45e1422d845a15642c84c9183164bc2645c08315891b2e1ad86950ef61b2a443c6ad0aa6221a644cbc10c71320e64190f90a4e434a641c5290a5a4322640d101219614cc8784c7b909a1eac9394c77a29a1efc2344c7188721c241824c2b82f20252601c6970d952ffe9ab91c28cff19bc33f82f705fa122406b4bc78042455a162cd750ce60b1242ec45725610b166158d7503ba2a8c6018273052621745e38c1317fe08f45fc82c518762f3690993d890bb31a49e4844718e245c411e885d17f22f32638cd0317f2311a632d3610f7e375a5ffcc131e0e2ffa619c5d108724d8a615c1471856020462c4c2b9aea0774551827318434f246124c178106012a601c5d727b525261499332828f051c4a492730f5621344418d1097f30bec17c9228929325246124bf58f2201740a1939097cb484c1634bdf84e62a8a5e9c535272e11fc20c938295470bec17c9386929307740a391d11ae92316221939691530f5447a485d847a2fe20eec2fb05f24e220a3cced03ba332459b8c5908922174454818b028e231413982fb05f2016c3d493ef04d12316454885d028e062c03087a922724bc468848a990ba2524454802f194a1124579814300c21ea43d59139109a231403648a9929200bc42e844905f60be4139828519662bcc0a18269052622a402d48c5a52e0624551932f11892a8e17c82fd2761252642e8a7b1a452176612808910ba11244a48aa3005e009c5ef4aa3a2720bec17c82fd00da01bc0c48293253605024a4caa3194921764258831129230945518ca515e605cc5e98be510ba44cc6914be5a26631c242ec86b0a6a11fc42e4bd3a2be360a4a4cc25154625246524aafa272212c9974aa3864e0cac09281bd184a062c17d82f905ee0a2413482d305ae2a8c55e8385155d2f3e17d82f927cd2cde3398cec95e70c9c19582f905fa04e498881b2940b4c4c3d448c585f20bf465592611afd19ce17d82f905164e1a241c29324c50e863868ac483bb33241d081dd19da020c46284830ce62f1c53d8a0517e9120e17c82fd182e31c468e91991a2e12dc2418af28ce730941948327063a0cac53d932723f2320c6448c81087212dc33948c5874233b417c88c519523094579c083099229ec5028b368ce713242218af30f5620cc9d68c650ce52cde6918bf51966051c8108af294a335d4502c2fb2841231661282fb05f235948fc9343088e231469343a180fe33b20eecced03ba01fc65282fb05f24ef452841dd8a5e33b40ee8a0504c2213442788550f564a643e387a10f462cdc9a08bcf00fe300c0ae81030742458c1c481e0979f020c5f44b73855a116c2e886430c6d2cde67681dd140a11149a18261109a20cc17d82f905ee0ffc23b86b914a3305c0248c3b118b0ab493141dd81060be417e8ca9097a23140a081770312309463d81430a5e016c3d787eb03ba040c5f44a0599da0aa403f8c2a8fdb1fb4230494982ee2312090c31d06560482462c4bd036521862b68bd285530aa4751400180024e7a42ec163285516062c090ca90af1a8c340479ba1ba14ac87245818a564322188c71b1409040603f810106220a049dd4311809240aa080ce8f009301fc0248101010636749b082a9909a05663d5828102be0182080c08300923862071c8332165028e1ec8752813315b4619404980fe0124071858100920264051810122fe213c8998ec482031604024809901464d74014844d08021574762932f109e1e84154831128420a2c00b8013001a4ae40c2813500f24fcc76440a3889a020c5b984c9005202bc22683ff0802157434884631096213c41e88130f42470c46291cf008e11ac1f581010412083c42b88610a5e028c9d384b5031a49aa051c0af01461e2c9fb864d08260a2c4a4409981c650947654049809229ec0af81591aa60262024cc21009105662c080af01320564610458180fe1602306c64f0c191606041858101322f946628c77264e30822c0c0830f36217452892451b3a20ec3d3858094a321743cd80831b3a5094765864d089a00a42c08e6f0f3e1e8408193971066213c0f88ec507fe48f4230855d08ee3b3c2928709179d2176747879b889a082e1408c6881c747e40298029264e2bcc3d5883300ba427c1ff84010f3a1e842b4820b107a213c3c588c51d46038c430460d8e1210a22c0c029250639ba23ac45925910c561b18140813301fc024cb370092026418a8eb7015e18340149035015e324402d87ad0f4245fc200855d02b240c432682a9062250841458017002600349f9842900f21b8c57e92b882b3016c3d6917f080215a41ff87a9107a2314235844d0d9a160435687a1102600cc029802908ea0562306c053005211348198d4d1aa243649a081610f2216ec3d487ad0ad2157c23c883d10261e848bf86cd118a) (ReplayFast.packedGroup 6 0x175c21e84368ec71d8c39940e9a26a03a267ec83122fe1c7c427852518d933e60138d7f0f72071a676c453053a1c6c30e4ce7804e451266fce791815328e1468aca98c30a4c625c28d1fad311e85b8c0a987715748ba4c218802157414690c69827192c91a4c098b9a16123dac02718161ed48a64aa7853a224444d8521000220540dc885311560b1c3a38aa697e7467c9444bf18ba215242a78be988ae19049584bdf80aa4f5a1f4c4cd039e1cfc1f44bdb816604348d6855690bf1a249d9885f0d7d2f1e1ad877b18052efe344846b01552e4634b9186966f037c0884b2583ea2b6e0328186919b14241db93b319f6216c4664aa38d32328a528c6870d811b5e8ad91bf0c09097612e8b371ae919f62ae84028ce713a424444e789ce12222c7c5c708aa212212ecd3319da29eca12825d028e022c67642fb82aa2efa134c1471a6509765e78c3a84b7096c13482fb04ba33f212dc25b04e62a8c12d82791a9d0bee5ef825a84d319cc6a7825d8506096e36b8b9114a21b5c12d8bc704ba022460e425d978e1b5c3398d4f15b6171c12e86d684b72f1c56d86d704b630743398d4f0b8e09769168d551a961bd43288d5c84b72f1c56d86d705f60be412d864d18a22f846a78455004e171c2b385eb112244e41448e8304d1096e12e858f0dae19f43378329063a2f6c36490eb04b62fa41478d4b0aca2c925f4cbdb04ba194a5edcadb0dae193c6a58d2d1a9d2f1e1628b91a3962b6e12e8d7a8daf1b5c699457d8afa26b236bc25d0dae2b6a544d13915112b6e6818acfa3a20b12544c84b26c11b5e8e582c48ae3178c0254001888e171c44888150c2e226c0dc9139053a22ac8a68071058e2fb41d580010a0e32bc36b8a8885fb0bdc17e8bc689070a445f543fd905646c4361425d984207746a78bcf090630845f482fb05f2097467c8bf11a96051c03e8c61004e11245f98c1284bb120c5f48c2105f60be412e8bdb19ce051c03e83fd188d097618e832904ba19f433782f905ee2fcc2b88563159e2b6c573806506f62912241cb911842302460b8cdf09062f3c623448385f20bec22784831895337e0448cde989734f489c884b08c62f3c6734b9198422fa46258087028e3424017844f1a9625245c84c4b984245ec03d8c5098432fe46128c2118963142610cbe9285a30946108d4b129248c25c8c23f17210ff624183fca85b2fe45e782fb05f2339c6238cdf09064d7a604c5e30c860b146734bf3847a0ca4193831d065608fc5f94be98c8e30246998bf919da2fa462c8449004e0bec17c823d1827120c5c84c098c8a18fc3238c13182e30248bd8ce698130bec17c9263052645ec6848d5d18a234f41eb8c08a2f7021c0a34c138c8e18fc6a782fb05f2498c5fc82931826339c60e8d0918a245ec33b4c13a85a4744609542da792312e98e8c4aa857083c59e51e1876603748ca41f1804e07c2201d1e108051bb63769146a1d743ac2bb541d884a18142bb4c898ba232229fec6e722a13b562b38ed4a7f3025c60b80929b0711246c153f184ee09e476a53ef803e48321f4c6d30a060edc1f453eba3621afa9f3c8f700392a2e9f38a8b150d4f9e9f38a450b2e291a9f3c59b0b3a2a125c6c42b17190ec63a183b0a7cb005c13843b18d7646dc1d85009887a17fa7e7d00902c6055c7e753db99fe40e2804d049029240229ecc04b01293d960b481571ec9108e21184270a3d320e0d1851a9903320c64053c1958a398a9dec425086213c26f3c1011bcd3a2e74c81011d154ece284858aa75b1ac4359877ea75713dc2a751c18d660efc9d54139827206f27b3d3ad13c939967b391c11cca055c73851c1829e47027b3c1651ecd2a2e5458599149104e69fc8138a763006c13853ad8b3a24e29d3c2dd04d5134626984d1136d33366668c1102c630b2666c16b02be3332694c6e31a510f1e2938c76844f089c03a83c6a73f220c9cbd32301e14e469929140a713057496d53878e1215329c1c17724f1092e0ca824aa6e344ec94b524da49a4a5a8e3d1c726c92f4621d828f17a24d760068f08a6b301b489c884b1d0d4d5e224883122fe44e441e884f25e24d3e078850108c14cce39a8634807b0aac01e517989ce122a8adc6e50e61174e32585d2854745e41514f0188b6456a637cc6f1f9633c478053278bae09b22e9d3270ba61c142b68428a64f180c302856d0ad64ff2288c511211208f47184511847e09146ff44a58a221292989c6690cf215da805c1950316402a988c32d063e095297bc28d1a0d4bb60cd8062a5bf11246628e86a5934bc43df8c6ca047408c27c52b990664b7a204c02908114ace38f843510f92506224894087ef1ab41a1822307ed4a6e0fe83eca48b4a5c3df8ea2835b06340d64d278872349a024c1c90091449615a9124a2df079465c409b8322026a67fc1c922dd2f6629a8bd891571154455488f8a824912239c0a7111d03ae0758cfe81e703cc2394cc1828e33026a7c2c51a9d147622b851ca4d71b9421b5261a34a016a557c443155e22f292ad1391921491625b9370a45344e441e93f0a3f3029c0b984c3031204ea06cc02f0e52115c31c8633052615ec06c41ada27a14bc0a28103035945c615a81b70ab133164268cc51095455e24b8462a1cb159467a50d9803e49e2430c56b10c1430e1468606a13f1f8c0d0502180fe)))) (q (q (ReplayFast.packedGroup 6 0x22e43cb81d906820bbc1d480dd046e1b820e6c0df1b121f443ec918d1176126432d86be83971abc18d885b093902e605c80b511b1070e47688f1042223fa09ec01724c5043605a8fac80cf22dc2c1403b85d20efc3b3940301f60fbc62482e523ca07240fe81f903d60cec55b803b0dce1b7409e81c300ce072c28a810d16a629ac5728a150166166c06e85de821b043452d89f5148203742cd83030bbd0436086868b1411043606e81cd15ae2d742cd86850e921b0445c8797021a053c80241cd81662f6c2ef87490b362bb20e5cb5b14e60e545c4406780761b9c17483bf0ece500c17291e501f607ac55b8c49039607340339216839b1b7439786550bee07345248a870422299a0e6c38306f62dba0e5c1c305d20efc3b382e528060fbc190803b0dce1b7433d91e501f607e40f58ab706760c8c0fe81cd242e13ec55b81c91906116432a8657057217dc2ca81cb06320e0c1bd8a10863327c44fc821113e5072e17886ad039628e41d780dd0632465445786c11a2a1a1c53043198446089451e41cb8632072c1bd8a5086330c6411182250c422b420e6c6e700cf18ac31480672501070e17483bf0ece0b94a0183ef064200ec33c86e70dca073436e91e501f607e40f58ab7067607f40e48c49123e17ec315862900ce070c21b45fb85d20efc3b3940318920b948f280fb039207f40fc81eb07de0cec55b8321007619e437386e5039a247c36e921709f619542fd81c3086e116415c8661155a283c56e41cd8c4a164a0e1c9010706278a01dc2e9077e1d9ca0182e523ca03ec0fc81eb156e0fbc19d81fd0392312418583c90e6613ec312803b123e289c2ae81c3039a1fbc3308b6a8fdf1fbc1c1837d14c51fbe5468ac7169a2864514466186f60df454641cd948a2b7201dc2e9077e1d9ca0182e523ca03ec0fc81eb156e0f24399806706160fbc19d81c9189200ec0e685f7038646ac571851516ea088c356859b16a219844fa868b872a2872330c2ef01ba34542ef88af0166478452c46218166177e68a91ad021914565548a31072a2ae20e6c5df039a2aa41088ab4839b073411186ad0c1614545c08b5b14362cd443382ef01ba198228ac60b0a2a2d54433868725fd145630582ef0c421452330c3b32239145611186ad0c16285c50388db10ce0ecc902888d0a2a202c0728a128c430bbc11186ad1a2a22bc44291e110ce2cca2efc6ad1532280c5758ae715ae2b4c345859705de08948f0888a839b166c2cc8b8080770ba41df876728060b948f280fb03f207ac55b83c90e66019c312860b061613ec1f7833b03fa3124359825b145a280401d85f7039a451c90285df27f907361858ab707921ccc03385f90fde07243058a2d0c424adc138800d0bee17e411186250c1613ec00b801b019e48141468e650a2a2a2c50589f7039900ee1748767077e500c62482e523ca03ec0fe81f907de0cec1e48733061613ec0f58ab70c1628b45008067007507360e68a0c8077088c310860b256e115c27d83bf0ece0fbc19d81c91892500c359825b04e21fd492d9281002e003401d851527fa033c32c87130b2a282c4fb81cd13e60e0c50841cd875e0bc435680dd10160c6c4468869039a160c0d08661024e126452f49f7875e0bc435689f701ba202c18d88bb039a0684093837d1a2a2a424fbc3af05e21ab44fb80e5063607340d0812706fa27f24fbca21144627dc35091b3143d282e11186ad10ce223457780dd01ca0844505406780ce17ec92d4a019402291451f837b149128fe1d782f10d5a165c1bd89f1147a03741128a6e940328fc5008ae115a208940e54a4586f60df452581c3148928b65238a2d06f62a5a523ca47150a0dec51a81c314712a165558a2f038629461c18ab2948f16644338885115e08445288ab0944f1ccc312830b09f60f2448f8a27153a2ab41088ac2944f289c523837b15b9289e5078211177a289c5a58a19150929be97a8d14941f2cc45b58a63141e286611081ca923f247c5ab8a19170629bc5748b7701ba2f6c3a48b850dba070c1088b7c956f1ba439a87b30e6649742618019285e481248fc91f156e1ba439a87b30e6649f4a17c0670bf60a42a01c34f07dd47be2d7840e997347bc65c4591845a16441fd801ca73b174431f8632890b14dca014133890a121c0994c3f87aa057c61f4f3d8a664e7479e542d89723c029ebc44923f92ede5db8bb90e962e52709cd270c96384a8fdd1fb0ced384e04c8e12a6b318fc9b3467d88ee19f29a9cc7b08c94b2e0c492c8a563171c3e75183847e460a91ac64326cd472e7cf8fb3182e3bbc22482b690c30c8c18f81c487631a2427f83b0897312e4216886091a70ee41dd827090531a7424445e98dfe1c148a34521906e458441c852102d21bec26d841f0bd10abe10182af1fad09b614685d708b60ad47eb826d0026006c03c81371a051ed634f830c8d8708f43da43fd813a12c423f9141106220dc89b8ad922c2234a124c02302e643ac04a4239887601a211bc6a9046e465441488af07ba09243614237846e08e41fe83dca33f0f5c13a82c6a2f711249ac5145a53210849a984d8a1d70a3c90650b7889222d231dc52b0c753a0e13f92cb1136494c33b4e798892455a6bfc28b085e45725c9c23d172535ee053817300464ae26aad4090c0934b60b98d168f7f4bc43df88829a07) (ReplayFast.packedGroup 6 0x1cd216ac2df0866006c16a826a8b1b0fec2c64a5f927a276c52dc21112f5179e4aa89d70bce279a52ccf6713ad29465288a5913a61cf44e84a598e861d244f74a5193d627b439f89ce949700bc63b4a4986620fba523ce65120529160f980688c4f0104208422f87f6189c1174a4199ee08341078974947f264451f85b1114528fe2d785ad142928f651e89ef0e8e274251ec74d0e82274a51cc21124de25ea513ca2713d61d3c4e84a318422276a516d19104dd139e34e84e6945327b43a089ea944f1d2c3a689ce8b1b18942c64a23864245f2510c50f093d287e35986dd228d286650c89aa8b37166c4d84a1d899a23f250dc04f082525764d889b30e7a26d2054c0a912b927864f0893c86df0fec1b74a198b2e26c250bc9e513be166c49c466f863a19bc364499b9336278a4f0c92f0e9624ea4cdc9e10e96266a50ac99113621d2c4d94a1393d227943a2899c93fb24e44fac21112ed228e4f389e50e9626723e5c9cd13ce1d244f247bd8866006c145826e8afb27a43a089e6812342b40488ecf1426057c02990d30886228a243c02f053a171c3de41cfa746444c0e78fe086df1a542ba4091812210c400c89f5206e35846ae857d210a1f2c03283f307aa23d40a4816302b63fe486e8fab027e44fc243836e8f9727f42bec9f50afa40847a090ed214210cc00d828904d60a4c69e91f70f6d15f64fa90a107f6285404487cb0c9a190c87484130b1a15f487747cb93ea28541478d5d1ac210cc21283fb003610ac30186050d361f2c53b8710942b0a344fed08513ea024481b83f307aa27f2509c091208528463db92b90f7128364b68a0b86fa25fa4fac9f5210a282c03f828f011228345098f331b7a00a4508883b22fe1e9c427928322663be46838f56942727d48428a0b01120a3c03f8a0d0892284c70b8a11106220ec8bf91390f4e213c4619287039e1182509c9f5210a282c044828f00fe2834508802f248a10c42158831107645fc67e91390f4e213c71f92f118da073c8e74a1193ea42145058089051e10cc21284010aba180c32682e70826252c507c20f126128360488433084a40a46fb8f0d004e2834200855d2236180c830864d26b6416a506c091205210c4215935719fa4152505ca0d13ea42140448a0b00fe10cc00d826b05260a0c7248cf91ec528364fa9085141610cc00d826b05ae2552505c9f5051242124a1c943128e0de44b6494386e60dc44a149f993f2250c4bd838112d527e64fc8945072626324fcc37906fa25624fac09113ea27e404889f52052110c00d8463109644e45058f13141a01ec6fb4a0d812227d48819028941700bc63081c69413062425149f593ea0aec50486590caa182c15d809107aa0fcc4c891ab0b72169c2da8999125e266c4cf931910cd2826007927901220aec1f983d500ca27f613a894693eb27d404889fd1e2640a4221846300f6213c9bd8df693fb02448148443086610ac231884b227221f445e906093f3474482f49f5857602441f983d513390246048807d13ea3ccc4fc90851e82021c8818dbc812302444fa8e63010236944fc8ec31d6a440c84249f593f242144fa859513fa021c2098259047e24c24fec9f5012239e476149f581223b3c50489f9210a02444fe8f0713e927f64fc90851412474404389fd1e0e39224fec087141a282c4fe4a0d93f242147228413047a096449849fd810e28244fe89f9210a3c1c7254a0b88661094215863f10fa20c46104a0993fa27e48428091086610ac8508ec321d243bc0438e2525f608f4876863f188d27f64fc90850d8611544fc9085012227d445e91391096118c71280871d8527e60488425011602340428ec31b4a398c4fc84010aba1c34771915f25263b9a048c09113fa01ac9e74599996a408c2cc8790940f001c10a4091a15a27f48698941140205940484a01889e2afa048c9fd21a625040a18091001e006423b80d11f6d024602c89fd00d602441fc811501de07ec0f781e7009a0064218842b0a36006c0078015134e26a448a93e70a0205947e049fd801e00644fe908514023ccc939827701021ec43d68e170ff21e84143823d0fa649ec23b80fd000a085417f80b701aa3e72501c55d049928067a6808113fa42148d18277263a38924fec059011a02146de93c11e6600a48ed49f99d6a10c4215935719fa3b7a4fbc47f157d27d675a80871c2d27ce13b931c93e326844bd837113190ff60a783fc92cf003c1fc8019022a2cfa48fc8f512fe0e0c4d0490188b24af2083c029228220c441d9139107a1e9c69e92f109f2011c02283b301ba088c08388c691b7037c1a691bb0d7d160667f858091b30c8c8f448bb8892118c425913925e23aaa45bc44b005e0654036929f0355222e27780cd09e921fe0b1940a8feb2a2445e445f888a117a3f7cc2d18224cf460346798cf2057c0b1815b1ce11e5e9c28d468e670cdc0e2472f96522cb43a18b208dcf4f9409f46e584fe0a748b641afa6e206ba370c6dd0d261d5c387468b8ee60d3c16a92aa8cf707e49524001800217b233ccc851cce05a474846618dc61c52054c9690e96259a01bc0370151196e7a380831c5118a67a480831c55188634486c08bf703741d491948bbf1a143a486be8a2b13ac24ec77123690ebe2fe887e863313b42b942e5826a495a16cc35705b20fba11bc74f0aae)) (q (ReplayFast.packedGroup 6 0x2a4048899f0e92265c086854c815302b4048899f0e92265c066896d06820bbc10f89a309f6143c28989951226282c07280ad133e1aa404888a3043e268c1fd83f90dd246441e283c90c161894054899b076608943e2831b1112216c9b9882713321a844c940cd843e02b44d1809107f60fe4937899f0d0a1d244cb80cd0222464448f4111815a0434937899f0d0a02443a48997019a10c421286a5275503360568091043e268c0668993142a28844ca81110cd21a8c56889991226039420780ad133e0244451821f134616542dc89e106961b048e288af09f622142d687308223267c50a8a21132a1aa445182f70d660fec1fc914723221b444bf82f1081e165451f85b90b4e26644f0899b0aa60d2c5df8ba0819b0fe406684e9158d043605682cb02222674086919d0b6a2642086c0ad02220b2c0868997133a0d0c4b682d505a10d0e1b089910b6a47d2168c96d133a003c00c88dd05a2264c06a84cd016e3eb2168c36f05a2266216ac0ad05960444086899d06de2664218842509de0b4634b835f042224ba086c1f5059602b40888343132610c421288f509ee134c0fd88f51326003c00c88dd01a20432165c111043e0b2c19383bf077215f44c7869906fa25f2165c2cb02220d6c1f742cb843e0b544f483df02220d6c16586010ec50b2e2198a6f05964ec410f82d513d2006c1e282dd113d044604882d10e92072410f80ad0d1e228c4d189970d2a1ba439a83c514c20f2427d850f0c4a244c054899513360ecc07282250d9604440fd88dc82231aa41a681110fa2463433191948d9701042088a148d2b02b4347809105a21d244cb81f5015a247a347c09105a21d2431581fd14a21f2c01d839712a118ae0fe81f311f90e561dc940285a3087c056899f13da0efc168834f07de02b44cf809105d207f43e542d192f202b44cf839503e6241210fc0ad01221c6410f8a51150a0b4439e899f0b6f07f42cbc2e907e516361a783b907e10b46048821f0e32294405689a103fa0b421d3c0d11cc90b46048821f0e322a1452880ad13420b4417491e685a3024410f871914a20b44218842527550b4610f80ad1342024438c8a8505d21c64048821f150a096c05689a105a21a942be8a51069e0e9a2bec43308620cc41dc86ec89230cb419082e9074f07f41fa42d18122087c38c8a8505a226cc1aac5b9081d0b46048821f0e322a1452f91ef12b9087e9378091043e0b4410686cb135e12444fe42d193ce1cfc4e6421f86de2aa410686cf041a307c2db893124de085e108896e841b02b44ce8a9d132102b604880ad0e321d04514857d153a26ca056c3cd012208344f78217114627ac1aa89db015a16542cb858d133502b610689ef0122085c1e689eb068e0d544ed8687015a4bfc2d640ad841a27bc0488217144e0f344f5834706aa276c50a8a21138e1a1c35480ad078a24944c683a905e20394407809111460fec10f83a70b2627844cd85b9044a195c16880a88b5b228c305862b0c4a02a44cd822510b10d5610b8091079a0d5450a43a79146088c110899b045e02a21aac21701220f348f788a2842f083410b836f13cd085e106821713cd0d0e00783f900322e4434b8c03151a0d545434217841a276c10b85b7147224f210bc20d233a2a42106c0910e9a0e3c4c5820d042e28f44e783c90cd20d7c47b4217841a0e3c4c585ad0d2a24e454e822f136a28841e486690da21ba48c3835f126226944d588df134e26044d6834304461a3c06f86af08d60bc41d382168d2b02441fd83f90d2a0dbc4c4857c841b0e3c4c58091041a24d42d689cb110e15f454e89b4910f10cc2158a2114c202b456886d113ea221c661836f0c6d27d6215840f153a16ac7f448878c1626bc49889a51356269c4c086250d1e11ac17888871359272e24889b515a219a41af89ae926b02443a689ca91ef24d447b420d871e262c048874d041a272e4e78d8713ea23de47b836f139527d604889cf126b16d44d448f7926a4674555420d871e262c4fa8d87071e262c4fa88f706de2a745078937041a49bc4ba45ad87f21a5c5468a8909110dbe2d6836e93eb262c49cc09107f60fe42be893913ae1a544c4d19106ee262249cc9af092224e493789f491ef0e3c4c58a9d11ee0e3c4c58a9d002a10ac03c81f515ba252a546c3f909d22a322d4c3fb135a16a4498498b81221d2c1e68015085624144518a2714522b4c1bb898b0dd20f2403c8ad712ae07d456ec2e100ca024a56bc43300363ba2569c0911452289c3a58a6106ee262a568c3cb1fcd27f64fe89d6958f1a9424740b9817225c405988e0958725fc1bd896c955b2ab44ce49cf93ce1d344e64725939e1c9255cc7b3156f10c400c813f14c204ea514ca290e961d144f74ab58d3a24861fc8488824f2484093898895670b5c1354ab1939a1d3c4f249cf9562274c3a289ce95631d3c3a389ec955b27a43a389cc95232a4452f4aab842225ca554c9ab153b16d42074a2187f2288254cc3fb041a083c4bd89db152f1a8c2bb4a91892226ca546c69709112a2e1fd86950aed2a260488431084a003c1fc8019120e13dc3a58905172249bc34b8a87819e1232542c9e513d21cf44f34a738e862792537c01b113d29ae0b9817507e2329c1dc8c8e94cf109400782dd00d10b7e16f83f294c710cc8bb4a45884a003c5224a618a26) (q (ReplayFast.packedGroup 6 0x138e48489050e8a23d2253c29d24cd125634a89e889231b2c3c3809087bb0f744e98491124d0f761ee891b09fe24621eec5030a12270a1dac0cf09150eae0b98bea871327bc4e3850912490d7604b80950c9640821a9c0f70a310d2e4ed8999071e23fa189c3fb07f21cf2177c3f926ed0b2e890826a842f0b3c13541d98ed202a44f341d78866006c5d5826a839b07d469740cb86ba192c98940c980ca4fe2063c69b143d031610b89a9019626444d782ef059626c43a78347012203143ac89b3018e20ac8d885de818f006c007801500320ddc8918981071e24543748afd27cd01d603a826a818b26444d482cb13621d3c048801b001e005400c8783018e075c0e881d927ce245446f80c505ca25bc1b88980818f26d41d589a913621d3c1a383dd105646c406489a5018e0732165c99106260b2c4da431384b60d2a177c9af04b6032c10b82ef06260d2e3af84ed01590c4e10b80cb135e0bbc4c889a913621d3c048875913660c4c1a5838906a625ba1a5c9b1136626441a389a90e9e10c421289a509de133406488af1172463444083d5134a26a41fc853b09f6127c4d38e692072079c48a4313936226444d4874f01221d644d986850862109400d800f07f2005400c88df03b20d3445c88810626269427784cd071e14ec81c93e709f6078c24f89150a02269a189c991135226c43a780910eb226cc1fd83f907120ddc4b789810d4a4642177c991135226d43a3809105961e0c4d489b5059626c41a3874708620fe421583d5039a031c4d280c9115e463417780c512de0dc44c082e50a3e245424f93b3134d0bbe21884250036003c00a801927ce13c41c3838b06ea25bc4a589810d3e17e433040c78036003c00a8019018e0d4c9f3838712dd07364d88347135226d43a388df05de1a744da89a907f203dc24689a7015e13fc0e642ef91be26c44da89a9134a363407b88af134e463427f92ac85971d1c048876b13660e24271896e8197032c16589af04b600ec50f894b0d361a7c4d5821312dd0b2e0658217135226d44d7877301221d0c6a189b0845f01a49fc422785a64e9a075c2d30595032e4d980a901961d9c4d740cb936602a439d82170862003c00a842b136a1b4c065893101ee14644d38227135a08bc4d8877f0b361a1417486bb115e47b425982ef12be24540f580eb00ea014404a422781ee26cc0548227045f1de44d74227936a26a44d384ff13661b4c054873b13621dfc1a5822f0bbe257c45783b50e45032e4d989b50152085c4d48231135e1de42d480f713621a14054873b134e13fc11388cb23621f542ef86bb0aae0d341898a1912de237c39587d701962692113c6d301521cec25982ef0b12257c48a860b044d085e10b89ae87eb097415d83f485df0edc2848cfa842f085c49885a90b8226c4177873b0efa1dc43b28991136626d41a386d30b3a12cc2a9895e85df085c49885c1136216a4356825b012202a44d985b7092a26ac50c89910d0e0d1c3a289b522522eac50f891512be1a7c25383a9044a25bc4d382ef01ca203a2e0c7771b0d1676054873b0d0a4fac465455387561b4c054873b07f21b6439084fb0c16127c11389a70a12245224ac77105ce1d3210bc7491362085c15d86c1092a26cc3b880910aa61d344c845538e8a0afc4da8bab12bd12563a489b11356167434386a904620fe4054873b0efa1d9472f8991136a22bc15f86d3110a47b44af86d9045e13ec2e089ad093e154c56f89a7092a35bc3cc46c18b6e26cc054877d13220b043604217842e16dc4d980a90efa26441c686c18712252c4b785f70b5919ce1fc86a10ce516de34d8576842f1d244d889ab0b3a1a1c1a5801b001e005400c86c1115e47b410b89b301521cec3be8765132226d410786d30db20eac4a5872105c211441c7906f18d24f9c0328ea0842f1d244d889ab04b61dc404885b713221d144da8a1f0d3e085a2dbc7710b6d1d360fe83f28e931ddc1b7926f042e26aa2b7c5f50b5e15ba3a0c693143e0c74631473d85ee1a7c3404385870a2512376c973070e23f2367c66104dd15de1fd85768d972ac44ce447187f60fe42388680874f003c00c83a711f11afe007801910d91a66192833107d911c621880190dc61c0409f84708d2b29cc4e644ed8d26287a273c3f909cd031e06384ec85bf1dcc16f44ed8d3a13b2347c69d143d13b61fc84ed091d15de2fa85768c2727a430989de8cc7159c84046258c96103a310c3f90d4a1222300c433084a4c142ff4419883227c22d6c3fb152d165e1fd83f905ee215a287c8dd12da267c4ca850f1325106620c8a0c8afb1ac435987808a2727944e288e712ee143c4dd40f788620fe4215849f034603dc28f450f816e236a260c431003205048b7813e869b0d3435f44b38c264dd2056c0ad0152268210fc0a9043e27ba256c91106fa243a248c501139110661c4837712d50fc61df857c87bf1df4248424f869a18820f2c1e5049d0f260118cc6844f0b3c11340a98dde02a21b0c41909590d7e17a878c81b3113c06c4343884e13021a0c15d17a50b56223923c85a31144259421d82c6327a106c2750439043602684108153083410f89e9015204341df83f1015204341a78977072603ec4aa42cb8866006c9d3420d815204342cb4111948224dc4958213125102a610680a8819b066c7e540a9815a) (ReplayFast.packedGroup 6 0x6c36782f7086610942f48603064a4c12061c93f12761d144974075818a104403a84eb03ea03140868431001e10ac00c804f156a153c2a480d503062c94061814124860be42f481d6818701d417284eb03ea153c3ba8019018a04340078ab501aa2c941654075842e01d406186e311e21c3c47a40c380ea1b8c10b8715158501d603a80c5001e006416780c304b6035c0679179024202e463a8c67028e07b4093412184b6240a06bc04d03f60482061c0c50822085c06382cd01ae024450980c5009e1a0400c800f018a01340678217018e0b3406b809109c6149406180b92395035e03a80c50866003c21580190ee20c6407c91470d3a1c1c06b8411009a240c73280b90e56021c7ba4319859e0314007801906320ccc19a832d228e17a434e870701ae10443b88075018e006460b8329027216242a44329810e291a18cc0c508220fec2c982cd0652006400780c5009a033c34d91470cea0cc435b804f0e760b341678075042e031c1c285fd075e305c18c83a58e2a15e21c2c43300362faa194c77105ce0312167c075018e031421983fb08560be416682cf01221dc48128639075a0cc419691470b261a6c173c40f0822013c2de42db811a1042167c2f9059a085c06384330036284c16782e115650b3e06382f9059a085c509873b00ea0314167902514c50b3e13185f9065101d610b80c7018a10c400c81b3027e04ec37183c303da0b3403a8263059e0b6c146804b05ce0c640488a130653164432a85a717190c660f687070a7e1ccc8a342e780320314218813b03da031c10b81b3027e1b8c03a82cf059a0b6c14693d9009a01042b9849d0cc21a0c173406780ce3f0a173ca13094a144a16dc0c7018a003c00c809727f201342fc80cf1426024448187090cf10b3e1668425001e0b8416d828b25a6284c11b809112060b3c383914706a2103a167c00f003215cc06b867880eb10c40d98019027e1b8c09d81ed0866109400d800f00d20b9c18c8075228e1a7434d870701ae09ac33c82cf038501d62188019027607b417383190ee210940078069036604fc37182cd0786149406286ef0d6a0cdc03a808f038a0134027853f019e285c56287ee80eb10cc21880190276006c03a4319884a003c0348431003204ec219801b06510b9e212800f00d210c40d98019027e1b8c166813b03da085c063843300360244509831905ce0ca603a809285cf199c173857702210c6610b80c7012210c40d98019027e1b8c1668a1309c6003c09d81ed228e1a7406b8425001e01a4219801b0cf209ac38582d727f10b363588693228d085e219801b03fa1dd41d241d7846e0442063c00f018e1acc36e8313018a075c027866f084a085c0258d23012a4c44034816f148a4bf416542178866006c10b42cb928625fc1c2896a83af1d04063866f046e075c194843307f6006c16585bc846f0fec9d741d7818e075a0f7c2e923c9031e33784330862109400d80c704b61d645d582e10d1e447c389872109e1031e33783290b2a1acc36e83130dde10cc218801b002a10ac365875d0eae1b840a1831900ca1cf469182bb05b60b3412e9147018e1c1c2de857b04e21ecc1728079011e2b140f7816d046e39dc7368e4d1cd6457c67e93571ce508de3a18831106e20f48b0874908fe13744b888e1137a264c48b823712651d2675584f91cb11d0e20091411da91cf637080650cde1b7418c81430d961acc18980c5001e00640268c1701aa1cf450f8c251a66250462c473d80ca1c1c148808d030d1b8636587570eba19bc19486b30dba0c4c06283fb001e0064370869d0d361c1c06b8411009a013c2de91210e460aec2ab8291010e48240e1872b8172058c7d64723982e003c00c80d7038602e47c293cf011239ba38ac70f11e20dd44b5470f870e0dc447946e18eb619bc35986dd062603142188425001e0fe400c871509e2043454346cb8cde1b843378329018a1b2c354804f0dba10cc1fd801b0e1e1c4c34e869b0b7a0a44890806504e22ae49de46cb8122031416e86cb059a10cc00d8411011a153c2758721956e1f22337c0c50cde013c20846c1858a34ca354c411018919be194843307f6006c1fc866f0ada17f4516466f8d661b7418981110bf227f2194c43300360ca43ac8bab04d616462fc91a68653006435986dd06260314209804d001e286c33783290d1e035406386ef14b2044413986a9182e16442b3915f00ce26e44728975106215ec05b883d1f2e13e477946a9818e1acc36e8313228e19bc52c81110032003c34780d50e0a1c2c04886a9038602e47dc93d502c639d40438f7a8d530194592818703e61b2a2c8c11104e6006400780d5182e439c7e18f6101724f240e180651dc1019e2b391811372276449b88e513aa171c2aa824f0446019a194c00f002a0064194825b04ba164450b8acf1a9519be34987570cde287a34ac433003617a437193f90d0f0b3413846818bea17e408843f58bc60244218825d07ea0b1466081b319420f6c0a488f48bbf1ac434983fb07f21a0437187bd07e5170662185488b6f256c4ac894f121a23344a645a9803610cc53b459d86620c9c2f4459b8f021dfc94d83f1864e0fc22c4c43107f210ac9d04579933e264c4ca89a3122615e442f45579266264c15f89608aa7245c47584d3124913b6190832d25350fd618e832707e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10cc00d8687223d03de17c86e30599000606280670866006c312800102420b3c032816f28110006062807500ce189406384330862006c21580010a3e078c172826f01930b8406440018002031403a80670c4a305c06380f701f60f740f18860800303143128c170e761bbc09c86450ca2000209cc40f018903ee06280750c4a305c1aa873b018e1bbc218842b081e03dc2d786450ca2146407d83dd000341f487f90cb21fa359c7a2827d000103ee03a8431018e10ac07b851900ce078c0df93f902e601943da811080d301a403381f3018a013c171835727b20fcc2ce83ec80d3019c0f980fb05760fcc34c80690b3a035c2f4406980ce07cc07d82bb00d103ee03381f304ba03ac1f986990bd201a69fc806500d1030e6f08e331be64b7c6dc4069846e085a033c075018e10cc00d80fb036612441138075018e03ec0d984910866006c46980fb120601d406380fb0366124406183ed0d7e0c841918425001e075c9fc80691cfa09cc34c80c527b2013c026804b03a61bbc21983fb085604e43718263228e18e434e869b0b2602e452c85bd00cd04e621883f90856006409f81390a3e12841ee81fb1f96053c7bc41fb82b605247b441d380ea031c07d81b30922030c19380d6836707ec07d81d7018601d4062843100321dbc11782f906560c9c12e81b31982051c65082bb27b2012c0268c510272074c481818b03aa235a117c1fb03ae030c377843100320b343718701027e08bc13982cb259a3f3a165c0fb120508be2d482cc83f703ec03a80c7012212546a18aac81f7075c06380c50856096c07d86930b6a1dac16686c90ca6196419082d7083903ee0eb80c300ea031c212800f03f6024439280fb05d208ba0fdc1d7018601d406380c503f60b3c60b82cb06261b8c380840f009a10c400c813f001e10ac2ca8ab501ee034428c87b5240631bc48b891b1246249c48883b112310b3e209865127b10b2e03a80c5001e0fe400c804d019e0b2c9de870709190b2e062804d00ea031c3b982cb03a610c421580f70a321602165c2cb059e03140268019001e033c0618fcb1eea0ff481c42cf886200641b5813e859701d406380f70595074e47e88e303a6265a165c0c5009a01d40638019001e033c0eb8c1700821dcc39d8355018610c4215851905960f740df81c5027e0ccc37186610ae61a6c20786450ca21c8c15c85572412160439588fc859710c4215851900320b2c0df813f0dc619842b986830a1e432c878903b0a6a1bb2165c019001e033c218813b05961a0c334869d0a1e0eb438a42cb87f2198424783a483f703142188075085648ec19883370d6e075c06180c7082235b460b81c507b9075e06180c5084a003c0eb825b06aa17e42fa806903f61c242f48325199a35a40e141fb83f603140eb83550bf217d403a80c701221c9410bcd73022107ee06281d706aa17e42fa85b50ed6467408841d7818601d406381d703f602441fa85df155907ee35880c308621c243b785e904ba06cc6608147101222a20ebc0c300ea031c248849501221c242ce80d70bd21a645338ccd1205035e18e825d05760fb2061c0c5174e01d4062800f07f2006406193bd0d3a043406b86b1091a033c189870124dd035e0618075277a1aa4040808d018a1a7423b80c703ae035c0488701228e344c69b8a0118b9035e06b872483af0fe417e848c81af4ef4086869d0866003c1fc842b00321cec24a825b01ae196432a85a70c7a123434580ce81af10cc21283fb085647341928a48818703140868075018e030c0628431085600642088967156a03dc0408519190226dc47e88e3024e02d409d8f9f1f264b2c77740c3818a035c1aa862502420234061869b0d3e073614881108187035c06286250242013406141218242104a061c075018e10c400c80c501ae1894330813f06aa07240078ab501a2399406184108243194469140d780ea031c06284310856073416d80d70bc61bfc38281d7092207ac28f81210bd21adc1ee862f12050486007867f1cca04820ebc00f059a0b1433f892118ea34ec732847f11f107362188019036604fc09d86e303d60b3424840d7818a031c03a81c91a46035c093c9671cc9035e026804f0187010446a88ed069223f44848ab501ee23e447d84ff01be2cdc8cd882680eb03140078019021a01d434f84e701ae049c03a93df01860bdc0fa8065039a0c9434a8312839b35a403a40499d163b040248ea6824f01d406293df0186139c08680c7001e006404881270f6a03440fa851501f6284a093c09100ea03149ef80c309ce1a7c08680c7001e00641a78a130a2a035e068830e81870314063807501ae049c0618019021a003c27380d123721094034869f0862284c048830d064a0c4c3718701027e291a061c019021a003c27380d123721a7c3b88a9d03ae02441aa80c3039a1d144ab820f13b107364ad820f13b9049e03a801901ae0314086800f09ce03448dc842500d21a7c06388f511ba251c4c980b5024e024490081cc83af0fec2b741cd9426103c7cf8f930b724d2c10780c2824f0064086800f09ce03448dc869f05ee0fe43b8876d133e049c4ca81a306460c32093c8dd01be23d439d8433001e10ac00c80d113261a2405a8d8d08d62ea446d88af039201048c68471012e023c24d80f90202323206bc1cd0ee201d434f84eb0866) (ReplayFast.packedGroup 6 0x10cc0008015016a1a842ff807500f200ec05480910efe0efc00d8069056601a40f983ed06ae044205ac001002a01d403c803b015202443bf83bf0d6611dc218842507f60fe48c88489091a32a427a817f028607cc06b85bb228e1c9c7478ec71d0227e40c682dd0a7a12b2048c075002a00042198431084a006c1fc869706b60fc424484f503e6089c1f6403b802a031401d835501220bbc310800114bd02460008015086201d421284f518fa25ec062803b06aa24f420785af146101e6218842518fa13d4310407580020314208840f009e01d40fe82e90efa0f7c2d788d90152087c4ed91c114b624f203ac015178e27940008015018a0434208804f0a4a01d404880791206239c05989768123000400a80c50822013c207859503b200ec10f873b0d0a1aec458884503fa09a4352834f0c42132404880b50dfa1b443008d770b2d02d62f185ac81230fc41a7821f0e760d448a386d10dfa179c16e929a80f300042198425001e0fe400c80cf091a3e4c7cf86a118da17fc42691f71f6501d6219842518fa19cc2ff811100d30b7488f403b8002279a00ac09101d600540fe80c6802b03ac09f803b0272165404883bf0d66000421887cb002a01a403c80fb016e0bdc1a78075137e26f44db88e111f21a1435d81d5117222041c1853b130613ec3748739075a0fb40d2826480eb024401d80eb000210c421284ef00d20efc03a807901f63eb448180b511cd02de03c8091077e03ac0348075000210c421284ef017240e47d6872b016e23e205cc3bf00ea10c421284ef003207ac09d87b303023eb405bc0b911aa02dc4784079827204fc075800100761f2c0f98433084a10c42778091077e01a403a8adb07f6005489083f907da0c8c1a78357034616f4a0e868300f2032e020851280f3000421984250c0a10c427780f700f243d481c8fad26de389a03cc00108661094302843109de26ec37d812080eb003c00c807501a901a60758091077e19ea00ac0eb018a0054215806903f201340f48079012901a65318001007610c421284ef01d602441df81b301aa39f456d80010862109427780690386032c4e888e903aa241a0e1cfad0172240a0d9c4310866006c00c81b2837b26fc4f5892511d2241c06e80b5175106ce0f981eb02761f220c0c9bf11f20e0c4c1413f812210cc00d8227189100ee09c80910ece00ec05480010866109406285b90b5e181c07b40fb819626fc48384cf13a1032e2688a1d11f1031e3b483f28123031420780910002087c062877d03fa031c06580eb27b24fe4025804f030204fc086821f0efa1dec219842b01f6179c2d1863309da4b420c0c001043e024406280c703fa03ac9ec804f00964fe4065810d0efa10cc2158181077606cc03284ed07da4b441a786330b46044206ac00f003239f406a41b3800210c4212800f0032034427b812111f10606000821f0122031c0fe80eb27f2032c3be8a63027f01944814121915a3eca07dc21f0e76179c4f285a301ee25944f489bb11ce277c36984b3236e363207bc93d15322562065c0910002031408681fd0862109400780190286034427b80cb14ce19e2065c431000210940a184f7012207f42a480cb1cfa0cbc1de858881970244000821f0ef603140fe8431084a050c27b80c70a92032c35a85a30d4e00041f8821f0ef607f4025877d0032035c2cd9147064648840de858881970244000821f0ef6031408680b90286109400780c703fa4f6421884f7003203443be852505ce157406540c78122000410f80c5021a1df40fe8525086610c4212800f003217fc302855d0ada168c16e83f11cfa035406380f709ee240c05c80cb819602440fe8001043e1df4219842b0c6613b433c807b25a23ed4309896909a6258207bc0010ada0fc416e843308620fe403280d70d32060496e912a8197006400780d5000210c42128143017213dc67a8fa0818f0244000821f086610943be860505ba07f41468096812303140868431018e000421284ef0032003c0f980d101221042063c001043e10c421284ef018e1dfc17480cb06ba104a065c0010862109427780c7027e03dc1f8821f0efe0ba41aa825b085600648d4869907da451c19180cb01f601ec090813b06a62182090c21f0efe0ba4218842509de0fe42158cb90a3e128409040fb8cf203ec0e140cb830e01940658110827f087c3bf82e908621094277873b001e0fe400a842b00320354068834f22de0fb428f832f0772431425084c1191e01e40328c6f0b6e24941c0891081ef0004218842509de031c07b834f043e1dfc1748431084a13bc1fc8015085600641f6832f077a0ee4862851f028201e4250818302430f74637855321e103ee00093f90cf2061c2fb890711e20e4c47740f7800210c421284ef018e087c3bf91ef0d4d031e000821f001e006420880c701aa024407b86c5081d03de000821f08221de402780c701ee0d6c1f883ec81ef0004219842505ba1814545811081230f342188019010e07cc0f5813b1cca0e9c31592af01222352063caa3001e0064a0b409192120fa4483407583e60342034c019001e03549048f75017223e2033d03f02063eca000c0c5018e01d4034800101221c945568be30b6a0dbc8ce859102210006034807500024f2c03385e30d8217a2033c075018e01a4000849101ee019c219801b04de)) (q (ReplayFast.packedGroup 6 0x222c01d4079818a109421980690002003c2ff8019215214940268411182e433c9648f48809b04e40008015015a0044362800f07f60fe403c87852322024402680a91279024605a809100f200640008015084a10cc034800f0bfe265c28090fc809b02d4048800f00f2013400c81390002005405680110d8a109421980690bfe10c41fc80b7058226ec4e682870912123428084f502fe3b6a05bc0b501ca02441fd8001002a02b409c80110d8a0fe400780790f0a464406285ab003202dc17883770752000400a80ad0e76278c4e881d107ed02de1d480e5084a10cc0348001001e17fc00a80ad0e7626144c381d10a02362c1fb40b587f2024424f800f1389024600a8001001e02b403c8785031204e400886c50afa10c41fc842b0a361c9c0d1832b228d01e60008015015a00443b0804d0312006409c86c5084a10cc034800f0bfe10c41fc842b0122124c29190fd0a1227042448545016a0312026c04d00f202462928425086601a4000800f0bfe006485480c50822305c8678f49272e31b203cc04d08ee0004218842509de005400780ad0f0a006409c80110d8a10cc03485ff0afa0fe487a8d75228e1c9c24f89c7099a270a026c18900320004212843300d2003c2ff84310856124c026851b21fa14044e6404d809a132424981890032000400a80ad002210942198069001e17fc218842b0ec2148c87e85090712134c03c8908809b124c23b81890032000400a80ad002210942198069001e17fc218842b009a02443b08523018a07d405ac411182e40fc87e81951e91024600c8001084a10cc034800f0bfe10c427790f4809b11dc00c8001084a10cc034800f0bfe10c427b90f48033159c034800f13ad004609c8595001e01a40008015015a0fec3c085bd224200644cc89db13b224dc4b182bf0d0a088400887fc8033159c007813900d216f42bd8001002a02b43c485250032013400d802f001e0314212843300d200042ff841100eb305c7a4404d801e0004212843300d217fc867401b888631b4991840a8033003c0008425086601a42ff90a88023189c062400f8272003c2da80c4801f031420780c506aa000400a80ad0e7610c421283f90ca2192c0258075001e00443b2849f00324fe42a484f702ee01942e085b718de01a448e820f12150066062810d00020054056873b039207d42a281ed037a006c0008015015a1cec0e481bd003223e447d88cd11d5006606284110862006409d8087024d006e4d1838f121100460008015015a191400780750ca2192c00a8001015a1e0c38c8431084a13bc40c804b0022474c231906f212a43442438f34802343d47a490a92212433c84090fd005e0f1a007c04d002a000405686510c96012c32284310856003c841906520de024478c400f818a003c00a8001015a013432586450ca201d41aa911f00960004218842509de02d400a80ad0f061c9c396843300360fe421580b700220ae4137833315fa320a008c0150002155c07b84cd002102de219843100360fe421581e30a36068c19982b91dd2110205ac431085643dc7a190a3219202466189360809b003c27d80750002005405686510c96012c32285950a4a1d9429f81f50172032405b8011802241bc96290ce80234fe4025806908d201340b980110cc64204141895280232134419801122be40fc7a48cc52001013609091d11aa1003e27d8075000200540568651018a192c02586450b2a10c4212800f003213dc04882cf009a034405a85250eca02dc05c920908fe35447da8eef1f3e2abc7c940b980d2000400a80ad0e7626fc4c989b9137a270434683470d7a46dc36c40b7a1ee41ec7a190a31496432205ac4310002109427b842b01f63d0c85190c90e3e02be4258882812310c4000842509ee012c0628015015a150c07d80af0122104483d808727e102be21883f90856146c07781fe812303140c484111e86432404393c9117501d6062810d001e0fe400c841100ea1224245880124be000400a80ad0c961944219801b012205b404384828123000400a80ad0c961944219801b27f203241d54075818a11dc0008015015a192c322806900ea1e0c274853f10320d2c55f8567219d01d60008015015a192c3288355086610c4212801b07f21d9427a8075091a19a4352809127f203240bb8bea812301a40be81cc80eb05ec0bf93f880d304e403485af018901a609c83f900d21a842468091015e01d400089e7002a02b439d80c50f1227940868a2108221a1447389c50082236a048c13900020054056878100eb16c4062406980020054056857d02720fec1fc80c50b6616c42d187890f02043451080690d46165c8c886d10e4e01d44f28139018a16cc00a8091125e02a61bb892c81231a142d685e30d460004062810d0272165400a80ad0e76003c00c8d8f1162211437e84c9061e034403cc1f50a9101d65da8001002a02b439d89a1137e23a449e89eb138e278c4c683470d120d3406f822305e203d2034c001002a02b409c80c50b621e243c0810d144200ec1fd83f923221a0c39d80cb082100ee00a80010831005603480c523de03142078015018a043403a8001007610c421284f5001e006403c83b4807701a401d80a9018a192c00a835503e631f4064811080d3000403a80c5002a10c4212800f003201e403484f5091604340674069884a) (ReplayFast.packedGroup 6 0x2bdc08c81e10476084406e86ef0de2043c1cc86070fb20bc42e286170cc90be629a8bfb17ee058c1ea8b9917aa2bdc0f0823b0466478406e87d1021d0bde02b931a85eb09d41ea815b1a010bce014914925063e1a177c45704e10ba6149885c85cf12ac2ec4045808a407a172c14f1f950b8622b82b8806f0624149851c8003000401b42dd8002240216dc0011a050b3e0008f00859b000494542cb800211d2160c00115350ae600092848567000493e42ad80021b7a150c00126c509c600085e084d3000474241bd8002457209bc001086d0076000801c809f00042e8803508b63c0415a84a3026e498c11686370c7a19041e58517009d01160de804483470aac00a410d97b2413207dc0010c7e174421c8f01021a12e43358587103a156a022c04501eb0a0498e404581ea09a407d80451b2a3a5c0418e4f0516068a137c0011865068e0008439088609bc74c8c332236068c749426fa5ce3a543268a0322e503d6134826f008a09c407a8df284e348ac64540f5888601146f6828102d647f44a08527183636ac6f7878f01e909be07d8e8e84d303ec134931d1d1d09a614082751d11099689a918a83d3192465240fb81f602240f440fb81f6405a12dc5d70886220c126884d0aba00246b28606846f0a749b4422f8a5a467c9238464845309345b2855d15f2170a113c58b052a468442c421f88fe135a10bc201042903662e880d881f703ec8e8903e81f703ec80f8217043d036632080d8843f110c8ab903c842f0a3421e90c7041f15749a54091833602420ffcb1f00ca29fa07dc0fb202d07ee69586f70a662dfa07dd01f01f63c343fa904083f33f1c6af40fb80fe03ec136804a81f715c403d8bef008a03ec6f941f58c9645d20f4c0451bd503ee00085d7051a10f46f28df522ae118c55f824d1be221342ae92990c0e180c377864b1bee03ec68384750e161c0c6e087311bde0fcc18783030e360f5c5b140fb9bda306c23f80fb1b81075e2eb8d5483ab00042e8843d1e0218fc22d8c33021a12e42c3900922ea471c9ce41cd880213642ae86ef2011011602281bda416407a0c0c0291096035c42581d5107a1ab48e140f78d6a4f4a022d01f008a03dc996905681ef01140de8181203e110c07b8e8f039a174432181e905022fcc02e91fd0f5244e441e887d25e24df422b8501209d073671b81d681ef01140c0901f01ee07340f1cb73045a50820e6d32d20b10116022903e827315ec7fe40458b2a01140c0814703c604e456281bd1d1d04e62e8864d08b62dcc07c8587021901160de901f008a04e474b93cd113904e60c0901f0272174432181cd03d23f24305844319a2333c82381d508c20984299904f01b2416a0f4d32d1e1d073609c8181203e2dcc0fa822d23b104e680f813903f2075c0f488c919a2333c0e6936083d307a474c41f9a03e060407b8e8b03d331fc44e4045a07e06043268595037a407c0f1860b0ba2011413981f503d207e40fd81ff158a506a0ffcac51d2107ee22191fd01da303c60681d51d2107e6221845701b221f43d4884b00ba118474885331d3507d62218b730af6470c41f88170f56213c02e84611d22506c299878f1d350116020808f0c9a00a4156845b16e64c342bd91c3107e210c3d588330f4e011c022823101fa0bac0fa9227085107d63ae8d7303ea19e402d8e912282399a0fac6dd200e101444f41e3837a01040f1808e83d32b1472741e3837a060480f8e8b232e220a058c84d1096213c41987a108020ffc0588046837b407c22181bd1e1a118c02a802908862134425884f106644e441e80d70f4234f497891c326fa011c11283b301ca1ab4120831b1016216c44681e30c1e1f3c23785050931078e4338400839b0154221884d109644e441e8d3d25e2470c9be8b3b053e183c15080e50482108473d81cc824f049c20041d980aa110c426884b109e20cc89c883d0f4234f48e183610c1e1f3a0ebcf0f11923c420eac0550052110c426884b109e44e441e87a11a7a4bc48e1937d008e08941d980e504821f0c40587e3111a160c2aa8421272612c40d041d38fa23a920e6c7c30962427a0e2ca0317f9070e21e9412837b01fc0c041b3808221344258833107a10043ed91c2834715749ab84008303405c881901e829b0f5c164413f851a31c209dd18f049904e682588c9208d049e54a928882274cac130411182d62262086c0010ba2116c21c942d23a903ee6968d171f96050c9ca40f78202407a07ac0831bce37d2077c07d1d6d03ae2eb827081af0bcc17a878a81ab08a42d28c4c81a300046bf40cb8e1210e45eb8273251a2fd421a8c3a8193066c2298155251d031e0bf8d07097a02da062c3031eee305205cc04b1e3902de00080a7004604ec23981c516323f3205acfed1f3e3cd4865814d1d6d02b643091c9038902a699082d480f300041e28c330e6901a651192d0809f000430f926b061501361a285fb1149004622180108077113c5a192f11a7a064c4634019847a09148474015a47e09aa008c1130815003e2e38aa70bd5000600086a9009e0312000c0150002003c05680790f0a03140268019027200443628425086601a42ff857d0862104460b8d4f228e1c9c01d84ef215243d487e8f49219e024629392c880770fec0008015015a04e400886c507f2003c03c8785232210942188489091a))) (q (q (ReplayFast.packedGroup 6 0x3c64348847b0abe207c90987a3042105061ea83d92109028e05185390a5e3d7c03d8e3e81470a3468385d7087631b4426885310aa207c419921310821e8c1ff84010aba15a42af81190c0e1bbc0e18141044e028c03f864d1b6d028e8428e010e36028a113c22726aa0bd46e942279b9638fc1ec830302b609d41d141419b7601fc0a041c3851a01ec9f7845d09ca0b6a0a0ce071ba211ec0a0413d851a341c2648325027a01fc127807f18da102411381030cbe070c77943278c9a0462192c4c909f60ba2127c5390a5e3d7a0a0cbfb17ee084209ec4c9027a0504221852f044e118a0a0c443081231b4081884d10a6212c42782271066210441e87a10cbe0ffc9be91490ad20fac84291bd07b21c6c458824e827b011c29c852f2231011e01484430812006c6368103109a212c4278227106620f43d0865f07fe4df40238569108d01d60228327064a01d2052d2f11a7a0624149813d028101d605280751d890c9e05280751d950c4e1a78306849f093c3aa407580ea0cac221804505061bec29a932f109a4a648f88d58818702248404075808a0cac03a8443265e212c89c8b431a7a20f4017924500aa14d4189801b1a9203c42af80d70d5a0894413914310ca12bc444832f168901d603a80c284e3177422b8271064d0cae90590f4818b09d406243258ace0c4a17cd2d90f2503160ad80c48497040c12540c3888601141928535118a44cc426884b106644e441e82f900d60154017924522f634f45a184f901e206240c982250d5a0cc48af8dcf01864d1c71d42f9808a0c9419582f886670404723432ba2662134419915f00fe3d22192c04505f20cac03f8f4285f30c9417c433188120ffc06b92a70b150c96899884b107a44e442688330096110c189915f0abe0ffc1928055005e491469e8b4309f203c406b88270d5a08948a18865095e2224210832f8b9e160a192cdb9064a3c82196c3ff08024524914879c85f30be4195c02f248a220c42682271066457c71942f980963d4c8e88f1a814b029417c832b065a0224764432d808a193404180892266212c19685d11cae00bc922887d08ae3b1a196d133109620f489c884d1066020c04484430626157c1ff8c271846395c1968ecc86570be4052832b1d92029432682f90656110c022913308220bf46ce432d80aa00bc9228d3d168613e407891430c1e12bc210432b865610f4147911b0aba0c4c022432b808a0cac221932f00fe3d1c8828e291ade35c40ec432b8c9a10f4022940106250bf642787a10052486c17e4313a66a44ca17cc0a505f2022476242fd909a212c419883d080229d420542f9814a3b14022807f1e86389c179c02f248a0ba61138882855b115c1568326844f00a4221884d1096213c419883d0f420ffc200937d239e4a0c2b493e883ff10040e6c55d023106ce0b18484823310f42eb9158814b011408c81b3014a025c89988550f46213441985350c163a8420083ff044e395c01a8ea114122bda052c04522662134419860b039a10041ff907f044e029403d8f46839b011431f81cd00f610f4899884d10664a644258535118a1744305840107fe157423b9009062600bc922887d044e115c83e41cd808a44cc4268833253217440ff84a90a6a058c0e641ff887a0b3c04a41b382323b14879863f0ba2011483d83d5036601ec7a1802f248a43c406c90f90a9e0fcc66d41b3a0f601141ea827508220cb47139149047a06cc3d28c6d242633fc17482c28233011408c90f31d920bcc83f41198232010402281ff118a14d4899885310aa484c3d182f91d9a3a846138c2319350be6899884d1066231417984011f0a420c2af807b1e3234b417e42f3a266213441984010aba10f44299213103e0f540b18b990bae0a3417c41ff9d8a41ec87b87f500f63d0a08cc097082201140ff9133109a212c4278833107a1e8408c8163080237f48418ceb19de0d842ae80292386011c0fd857b0462421432585be8233011420881ff226621344198535118a0bcc32581b308020ffc08c8dc68367213c3d08029243606ca179c54f07e60caa0ffd07b065a0cbc198864b109e1e8417981ff02b63722198c32d0c9607fc0a18d16865f4d8487b41ff84ea07fa196c54f07e648e4195c3d517150ca63d18af6864f115c07c9151026d039e0b180e722c50c969c59132863b09d418186f707450c6e11e87a50633484c5cc43138dde0c4c134830b1de2058c8b1431382c6136425484b1026e115c8b18f02814b10f430583130a6a44cc426884f253220cc3d0840107fe45242ae82271b6e058c16784a909b21bbc37b80a51c890c4e718851116750c36136809486170f2470a86b885fb44cc426883307fe212c41e91390886015496f802f248a2d0c69e84f901e2035c64a860f280a450a113d133109620f489c802f248a45ec69e84f9044e03c217cc39d0c0d084613a83d502b60c0c5cc8bd503560e640f083a3047608841d986d525d504662af847908fa44cc42a87a310a6484c426881f0a6a08446cb8bc51b462f2408c42118abe44cc42a87a310a62284909884d103e14d446284430422380c7038163051a008c21e8443241a05cc6ea8057096245140fd864b2109084617c828d042104660b183d517322f5457b811903c208ec119829b01ba1bc44494211804610f42ae8535241a050c13a83d51732) (ReplayFast.packedGroup 6 0x400219ac0b106690cae15d835300960d4c1958057010e10ec881809d1b721fd472385dd054238ec0a780ae86a7015c0be834f80ae220c8ff9279001a0a342eb834e865701f404380cf08860d4c19587a126d50d4e04380cf06c20d4c6e786c31f890d4e2eb835286c3015c043843b019e110c2ee82a106a6373c7de823d25d90d4e02b817d24f20a34006826b052634f43db8833069f50242f942f584e60bd21a3c363264d0d1629a8044866f09d4565432ba292369a0f3c18108c5015e02c83252416015a014c0550051024600681d680af079c7fd809103ce015a132c34f2291015e1328057005300a4058888284cb033c7d641e7811602440f383fd0082033c7d9932d06a23ec20f3c44313ee010406784431eda4cb41a8832a81bf033c1a88f8a8123022c04840af805e0992048c091010e0cda048c087012202bc03e8db08123079c067807d1b62037c0488e26866f033c22183451bfd0cae8ab8f6a83cf110c6f08ddb22ae0d446ef40af8fea110c0f38e351c66455c2e884571c6218fc43e80ae83cf110c4fb80cf0fea110c6e79157066e373206fce2f068e372a067c0df02fe10ec01192d3019d00fe03e803e819f482c195403fa42244fc05384bd1a0e05fc0118087034a079c0678b1924820074190803e86570d4c195908086bb01641add32d00350d562e282a086670164199801a86a7440c02c844322ae028c04391d1065638aa1a8c0590036037c0ec805900fa006a1a7c79f069b20cc0ff434787fa37720ecc1d91b62440c78c41d9839207641a3434b906245021a3c443066e1fd41a2c9f71b850cde146843d1f3210048a0855d218e374219ac32d18d90cce0228883047e0c64429433183161efa197c2ab007a1ecc31a42f5847e20b2123c023185649e206fc05901be021c19240fb848e011206fd20b01f6016406f801b06564cb471940fb80b20bd406fc32b01be03ec045932d1bfe474471940fb811603ec06f832b2222474484440dfa456022c0e4832b01f6012c1978f611b6e3c7ca1280de865f072419580fb065e07664418bff0f2a1ab40ec8180865b2f74196432f9c064744720432b9a1a0164192d22b00350bd600d80450886091e24b932e81b30364177871081f701642ca801b010e01642ca801b02f2008c93c82f5241603ec02c859500360cac1238e2a830301540c0431b80963d2217ad20b00b2165400d8179004601f493c8f4884b73c848a48db8848f07242ca888300aa182c0c04147809636b209dc04b1b61037e2218463109620f49be8bff109e1e844268833239e2cec06f8247027503ee02c85950036021c17a825b028e03ec72342f580b2165400d808b00b2165400d808704b6051c07d8e0500961fd46dc425b84b601642ca82f38116006a12dc0590b2a006c0a3942523a2021c703424f84b61eda0a3c0590b2a006c0458147284a093a12dd1f126a1093e8819082828f03ec0a380590b2a006c9d2808b2101051e88480fb804601642ca8cc9003501d621f82b28037011403a80a30036083a023c45b01f5006e9058ec9003614bc763826f1d95006e0a3860b0992006c023824f1cae116c60b80fb8ba218fc07c80fa849f36846c98bcb01f508a61378c16841f482c1074227813206f2107c20f014601d47658ecd1d924d2c2ae87f508724a4c750420f8146083c72b4211897a06f2107c0a3041e01d40518227042208a40418ea08453028c03a84c9008a08a40808ea0842301d405182272696157c2218abf0d2211dc23188550f46214c909884d103e01141278c2718463b1c737852f08f60842127c439008a3b1c297910f1d02332c9c38d4c8453368c76e852f008d089e76582cb1cad083e1078ee4814701d4051813f808a089c112920b005e491430590fd003614e409f9100844f011411385e3044a159c8e8865f017201fc7a242278c1613240228225049e096c32d84c90c16093c12d822925ee089a12dc0470a5e43ea127c43b028e096c12782f305ea05dc25e8f451d46213441983ff08ee138427b854d0e123d22127c24f0c510bd60a382f3037e3d14297865f0aba3d242e8863f22ea15340a083f318de2aea179c13d00950ba62e8914a84b7182c26480470a5e3d1409e90fc849f10ec137828f00fe022486392a91b6908a60258f60844f10ec137822700f63d6478f8ef31d4609d41ea830302b621343ee881f106644f41d183ff1e0a1bbc23b8cd6844f37346db8e39059e3a8c25e884d1bbe1f7489e4225887607562ee82a08387051c9ec8095027b174431f81d508b603e2051d20b00ea04f405140c3a4262f52051c0a30992011488487f505e6030c715413d80ea028c221813d0386089414780891a0e10447148dc70c9a0c0c11442258fea37f400f87f5005e015421d828d1a0e358c7c2825b013a3f520e1c04500ea00bc92281c30e1210ec87f85d5262a11dc0bb83ff2006495441841c3808a006c29c910a827b028c022802f248a011426482e8803700bc92292c918da006c0c7884d109620cc89c883d07fe100469e80f10abe089441391a10b05028e05181c3027a3d220e1cf4900520114884810103864202107c1010095070e18d927a827b305c199804a814710ec2eb828d01461c24107860681470a346838443008a04f405182cb1e9a36c462d8c571dde14e49d48089157e0934426885310aa)) (q (ReplayFast.packedGroup 6 0x40aa180cf3726923c2a00ec0a700390bf643e834a85d30ba4179c0111e690ba617982e9002201fc75f42e985e6012a14cc29905d2387a17ac14106ce4052179c26d05590ba614c823f1bf50ab60088eb6824f15940934299847a091483a412780223cec0938dae852b475c20042679f064ba480a425b9f4a4ba4818424380963c7a01bc435006d08de39d854c844f10e432082e881eb0ad40824011a4560042037c4390ba2190c155828b17fa3f5c91a8c710d3608b4102801a807750a4133855880370aac01e82ad2665004601d806f01ea006c008864d0082110c20882fd11050046008920b1d95079e22b92b28077004407a8ec8803703d401d80f500360234037413f801208048ee40e5844e45ca037c0e501ea01ba072c9f30022440c6ce82751106212c41e913910a6484c9a5855f03ce08dc02a802f1a7a4bc427c80f101ae0a5414c86ad01ca160c446813f101508de4f982370035079e00889f32206079c6ce42378022020472b41e793e6006c04087f503cd083e325941e83ff1c142ff41e78022395a0ecc7a90303204c2ec41478a5a4f5a09fc23b07a60b22090c16b281504162e88be881f709dc29993d681d7080407540df84ee4f5a037c0111d4100de0179139107a01bc01b92f080af31ec620403b80223672014c27f18d100460088059011200ec00d802900ae037c03f92e71b75037e02c803b06b5015e01480590076006c0088089005e4d6c9968e2c805300a421d801100ae028a067c43b01474d749694057805205dc02b403b8116004600880df007600a402c80cf014601f40228353041d028e0148057019e037c051401180f6004401d8f1881bf00ec00880df00f63c6206fc03b002200a402b84bd0876037c067c03b0022051c1ae80110076033a06fc2cf1e31033e03e8f18807700ec04380df00b248ac107403b81be00a402b8177097a10ec02c80cf0076083c2ca825901f6195c38484f50a4a439207dc595082603ea01dc02900fa00ea067c0cf00fa0d8207dc23f15f5037e01480df010e48ac09f40df8052015c25e843b01be01f4167836081bf00448818db0819f00448e88f48802300a402b81770022436403580950052015c25e843b002200bc0bb8443051a483c38b818903da01b42788d5b0f6d028e04a803b82ee12f414682db241e32ac22e40118022037c84040118052028c0438059003600bc008857f110621343f987c723e24e7c42580450f7e063c9af83b3248a4d6c02b8177003e08e4139843b019e037c01d8f8f1f120d5489640df8052028c02b8177010e016400d888310a6484c022801f05ea08e2051d22b019e03ec090908100b2006c02b8029087604143fa8e470146037c71d41058fea0412090c4431b9e3e348a486c3065a4cfa07dd1d101f6509484140fb80b2006c02b80290876028c83e935722bd018e11e806281bf110c7159149047a1e743d08063107a213c9a740a399560a842a081a901e6481a014d22b00b2006c0458059003601f4051802901be021c6d940df8052016400d807d0146440c78d40a38886037c07d808b0145037e17980a3a456016400d808700b2006c03e8029019e482c05183511e3e3bcc6db80bfa76e4502051c25b25c23bd2014c059064a022c905922b017e033c22180a300523e344fb908a8053037c06780291f0d037e020844313ee037a051c0bf0146033c09093a5020a3f12090c0bf00ae05bc0c040bf8242021c05f4121814600bc0908237010e391a090c02f00d6033c04382371c6a076472140a3a456028c8818120830349e40068c4b052634f43dc87a11c410486051860b0392110c09081e721150486051860b00ae10f41668121210e422431f935703fd048602081c900d6033c0ec818104c2423a082c02f00aa0cd2051c0a3087a033c2218121157d028e02b816f00d6110c04380a30566090c082863f157e11fc71842439c664e4471d4105a4f20464006855d1896100414991de817f380c6ff83511c09028e0678dc91b9e07646e6405781460cc402b832b017e0414045835c820b0cac02b8331014602fc044807f1b5102fe2f1804b1df5028e051932d0701028e017833100ae0cac0678059017e041402280a3248a220c9ad87bf109a212c9b4939f00223dbc1d9818f0f8e1fcc2bf803a820b021ca128de2817f0ccc017833100ae0cac06780590c16022c02280a3248a220c3df884d10964da49cf80110766063c3e387f30afe0e0c01dc6af227200bc02a856301ae0a9401d87ff020a0c0412187d50432001c41380be870702246df438186660bce02c82f286630e0402c80a3265a0cc21c0c08b06650cc619980890656015c1988059014616541998de106de4b9c6f1436f851e190c784834f845a0cba199c32b00ae3f52198c0870116375202bd20b00ae0ccc1a7807f265a02241988db080af0d3c195805706620e0202bc36f0656015c199834f07060e1403d92e71e450e1603d826f1e3a159432f43839922038e07187b686df0d3c199832b06de4cb4702436f8656015c1a9d32d25ce1594703865f04de3802199c34f03920cca1a7c045069e0dbc045832b06a60e060258f2086df053c04e80af0116015c19583532122223c1818477018246141ff434f808a015c0be832b019e0d3c0458f8c8667016400d432b86560cca1b0c2bb27b10cae8e8832b06a6) (q (ReplayFast.packedGroup 6 0x6fc79c8c71031a09d4064404f8022395460e80470872013a031c01100c641ba05ac09102fa0252031c017016a03640088eb702ee0044146920f0e2e062470c844f00c5036607382ac816b01ac05a80950ba2005c05a82ad02fa004493c80910822003431f82590532033406c8a42816b01ac21c8017002217441568087054206fc05a808f034502d60088017055a174421c82a100d6021c0df8ff1205e09d40c580b48347021c13a80b482a3454c10640e7803e4e0a06cc273072e502457f40cd851a104c56540b5803e02d493c409188720a34048927881930bd41f98a9f051a024a05ac28d18e2479417a8a9e811f065406640178192023c19680e702a2036405a81af04ee10e42e8805d050e459493387a9034611dc2ae8293227220f425e817109ee089c37392f109f201e40c4857b114e18d400b85f91fad02d60088f35002209ec9338949052601743d4913700b2057412d81e70169096e0ae9139107a18fc0b880a51a4e01e4987863482bb18fc216822b02b9079e02e87a922724bc40c4802f0022038a0d7c01124a23cea0d1c02f0f5a45fc3d49139002242cc86f918b1fe5060e21c85ff0cfa13ba0aec63f0872174415c863701324b3a0a8c0c90102039e19692730f5a45fc8598011219a0324047805901262fe402340d9819209bc04740c9802241bc00892730f5a1e848a48e18811f004483780e7017e008400a80d904ee49cc3d4913905e64bc40c48151022a2d0404782f3005e0044064408f8c7e17440474151a27200541798d3d052618fc5f881e7005e0044815924d2195041e182902a81cf005431f808101b249cc3d487af10261fac01a8011205620bc91981610312049c86987292196160422582e6818b08ec15f87c307320e8c40d86d506d102ae23d8481015502fe00890c9017e46640c140bf81b2039c06282ad002a05743058011017e33a467281071bf502fe21e863f002206bc05f8dd9096205440d141af887a174400882cd035e05bc05f8e1d0956096c3db8d3d05260996625800d24f1096e23f92991066351c2ae90090dde05a426d41af88fe00bc00880bf1c3a4e246f4415d8c7e00447c18dc5047a00bc0ae40c581ce00541568183002203147b28011087a06bc18b81a2835f10f42e88457026e12a40d1c28d030311fc31f9367218e1bbc2ae8796818b00440b4843d059a021c017847f018a405496d9072818b0044043843d059a18fc23f8169087a0a3408c93670aba1bbc6a38797107220dc25587f915b20314817412787b614dc0ef40ef8a523b0a073c0150c7e004407390711d723cdc03d82651c35039e0738127055a060400880ef1e2e02fc6d740ef802a01f400880ef017e099a077c63f0ba2116c07c843d059e11fc5f08dd91bd2027468f8e1d05ba03ba0c0c0150c7e00447c182651b8905760e68294824f039c00a8011024e0ab4043847f087a18fc2e8807b18a231547858eff013a347c79c845705de04dc077c4bf0301039e00880e7030603bc0ae807d1e6905760088f35087a0b3400a863f0ba2116c16780f9098a131c0ae4181a25604620aec01102ba405405f8de882bb10f4008815d25c637ec5f08e1d225632fc804860310e61bbc13988231a7103be0088e5501de00446cd92e31d19039e00a863f0ba2004409381a303023c5c72a8f0b087a11fc1668f3906060f5413a8cbf01ce21cc43786ef0ff2218c804855d0189060600a863f002200d403d8e8d22e23aec22584ab197e14ac0c0886a834702040438e54824f3bb403d8e6c802b005406cc0112191032686580c91fd9023e22b887c802b049c0358015011e0c04562408f835e0054093806b0022023c75e843d01120a3c045911b246a40c4124855d0d360364174408f802a049c12d833104b6005409385d1011e10f4147911b246a1a6c0d142e9a61200bc008929719223fc2047c06b011d096e0d780150c86049c01785d10022022412d8e8d216620c489c887d25e210b422b81891d7636648c58e7e84b7022432185d104b620c4859425b805e004489c887d252e115c75d41af802a049c035825b158a06bc12d812702d600448cc85991b8906be12d8015024e00bc00882e91f4a4dfc23f87a90f5e44e48b08d3d052606bc0469030835f059c0d790df020a121487442e984b60054046801119264efa12dc015024e004417482fd1d7a387c045825a85fb0bf4198c01101161c346cd42fd8c861744008833122820bf441d845706661e9c9448de886674b943fd8e1c86631c346e242e98022022475b4015824e0054008907505d21c346fd42e98022005483a812705d20ab4180c16b277d0ba60178011087a021c80a90b3106244e494b8c9120e60b347e941e3831607e2093c0150022049c83a81e31e75049e00a832d05d2078c09342e98bc60ba400880830aca0234180432d802241ba182d0cb0b0222da0c1c0111f3d038e8659297231640ac6cc8fec802b0044866801524a20ab200ac40f05760044146801504b20a6419b401580220a3421e840f27de021c00a8d2d01c61904182811903ae1c1491f40e38576479417a827516250056043828d27de10f4207832d057617440088183059a0cc4320830502321c1400a829301c634f2198c54923ca0bd46408b8a865b004486685e324a20ba2195c16118021ec43d792130fd60f6c90c43258a6e) (ReplayFast.packedGroup 6 0xcc0928015052a37e478a906719c2034214ac015052a0a6670683a11e510a5603c8ac484e3149c2228229850247f20ecc19b0a4e4cda0cfc0b108c1034601380550a4e098499b884d109e02c40ce819f10661e841ff8401181611e4120823504124ca2009c1bb002601ec06840f58aca167a068c013002a034411490a3034a0054009827101a2076413b8045006a116c14a80f521590a5629a832a83b3020c83240d1802609c402281a50bc60b1400a80d124e61eb48bf90b303b2429c02390a283b349cc3d787eb1b2248ca068c013010609c402281a501a2178c16280151fa2076408f80470f5a41ac8bf90b2820b041485642718102004a068c01322e209c400980d1002a076414a92730f5e1fac91981891a0a42bc2978204852b09c400980d103b200540418299006a3abc7568eab0c7e111429784ab246617640c4832910f5076600a8083053200d4833906b20d24b0c14a85350c7e076214cc565216620ec929829524a2197c7564295a0ce4d0474e41d989560762138c01301020112129cc5f24e505460a88d4683df42cc11f8319107106ae3f487e70fba44e49cd411b88920654297850a804312ec02d401d8042007203cd3252165004e00981ba80a321846534013802a004c79340398606056c52e40138072004c21e85e3058a07bc31f828d02324d642b6856b04e21bbc00f804501120054832927902860a3403c8c71214a5054028407999fe4294028c19504ea0f540d587e90fce207c89c839f028e29b2009c0151e4e00e40f781a50026011400a828100ba1ebc3d587eb109a01441378e87214501460af90a520ca065429781aa80270a2c01e82530c7e0aac17583b923ba00340098045002a02dc1b6807917e20a6422b8ca522d250542c6811b052a014420285a3200e10a203cc28b007a094c31f82ab05d60ee48ee800d0026174421c8c1322e601e408d86350b46014214cc28119fe4f5a14ac679030e0a04527422d8a7214bc85f41ef8376005479381ef002a429a102c3d5195907be01c8205002a08b400f927920ca0a3421e8275008a00540f7826f18e20fcca0a81410a9a2c520f7c0450bc60b1400a81ef059a0a5407b83f3282a05042a78b14852b346496f8c9c83df152467f8b210c8207bc0a08b14845b00e40228205002a08b414082751d3908b6832823f187e3aa2102c64305560a2c01e91dd045a08148b4863508ae2f0489387350e0a15d2133c32107d9096e2ae82ec84a30054832422ba0ce4b7c7e84039810e00e210fcd470d8e087a101d0d721d2503486f41ff9cba396c73181e78aca055e99a845e828f0a4c1a340398376055c00a8ea9002a0a0479380150072051c0f1c26f2149051e0a390ac807315142e886410e1200e40c141578376005404681e31d52005485180151e4e0a0402e87a92272178c162863f002a174483280fb02d642b40ab8fdf101a429422b854310ba1ca4149863314da161c0c4842304e215b40ff41579a1e055a0f1c015011a078c8318ea724a2426a0f1c015011a077400a90a70aca42cc928879122fe419c0b38155109e3e047e882611fb241a20eece531cf23aba0ddc0152129069600a8ea882bb49a47ee4157a63e1eac42682612149041e22284491e5503de2e88457068604da06ac23f04ea0c0c19e40d1887212f4167401b88fe0c0c50380c0802f05a41eb86f72546209418e4015802e0aec12e801b00de005205fcbd102ad006e068801b002e190c05f80110112104403f80d50492122c9e38b9e81ab02dc00b40d18036022c00b40bf803610f400b828f246a190c88d869b057609742e8856b18e22f4405f401b855a006c00880d1002a16540ae80170576097408380d5036e0a2c89240d58c860aac14591dd01ee00f40098203105e128c39a883504a20f9a068c01b00d600542ca8ac5002d006e008801b1d6d02962988c968037005c15d825d00de10e40ae84bd059e004479a81a502ba004400d8c9324220a040c48a0500b9006e140815d002e0aec12e80610f621ea441191391a7a0a4c25e84390c861744145917301a2029491a856d0ad60d8c377801b073e035495a41a5802e0aec12e806f02ba005c15d825d097a05c469381a50872190c2e882ab051645cc8ee86e7246a15b42b5820306d6006c35a80d506720f94175415d802e057405b8014835f113c01781e2816f190c155828b065e00f43d99295191202dc9f9415d802e0aec12e806f002e055e21c86430ba22ff45e782ab02ba0a2c2b6856b01a202fc91a4107958a395205fc03d00360aac05bcd2901aa0baa027c1571cfd005e02780bf002e343405b830d002d02de008906f009e005431f80bf0ba2005c21e8087020e01ec0b982cd15e64fbc05b84c7098a08ac895900910520c2a083c04f002e10f400a85d1020e115c09b84bf0345041e008804f002e021c404801100f63cd40088106834718fc2e8845701f210f40ee828d00c5039e8a287e8802f005c156406385de44ac863404f8872018c02784bd059e0bca06cc439061e1a9438584f6809f018c00b8011009e3a7c1368f16809f005c031804f01b200441368f3481b310e400885d11caa366c60e804705423af475d81bb08961e7441e86cd0af6032622d85d1056a18f431b864100f20b041e58670809f018c00b8011009e174421c82a1010e01ec1468f0b1dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x1114070819f034604f20d6cbbb242e2e520d1c445053a08ba0cfc03f009a3a82070c4450a5a0384296908301be3b3209ed3531cad038679193531cc100fe04580e11d6e038401f8ec708724f7422f40e182de038209bc171097a067a070c13d21961cec01f813d001606041408439026e03820cfc0d914d1060600590d081cb0a2c072413d827a05be2ca8ac482db0c0c5b6413d811a002c09e8281277638f47ae8fc9222904f60f38ac4826f456c39891bf1a210136222852d045100fe046803f009a3adc39d800b242e0f3498f82810f621ea40898823227204dc70e8f3921aa115446086f702d60a4c1cf828b068d04de14080e18e360a2c596404d807e3adc98f82810f621ea43d687af0ff2208c3d0886322c2013470d940d1c3901360058281022644e40198053039204dc6a28f3921aa115401388c10dee05ac0368293053e0a2c2eb932704d60bac1b1820104620e7c3c5804300360384026413782424322089c11321b500fe01f8595001604dc562828b027904de6bc8ac5026d0546140940c827b111c39d800b049a157421491bf1d8e1cec296871b0a8e2eea09bce611b4630f476b80d11db900fe39d8137007e493c0a841378e76002c09b813c82a3366c3868e54807f00fc1408ebc827b05445938465109a20cc859813d1b3d05468728ac4827b2b140ff8ed91da630dc61a80d0826f31cc29685331e9e1c34886412b8256294c585837b161d04ae095839106fe2d62095ca7106f22992089d40d21c504361df9364820f052c0d740f982da29aa07bc533064903d621c8c1281df1abc40840cd80aa4ac205fc6af228502de13d8c3e816b01542c7406f808a4072031c3d7008d004e009806300de49b48174079811e501c785401380261e6c81b406f8a6214a481640638a722f642969044809f013c294853320e5013e843852d20e1011e5b88b6106fa2e6a01fc2031d7900667f7804f1d71005675c80ef1d75004e095810c801700fc00a80190026002c023863f051a0464683856d1f220c3c18180bf20c609d42088b08808f006400a800b007e09bc84c80131c12426c12280f51e4a2b5480e808b20c6096413a80cc807f00fc00c8015212e3424005843d002603d41468063213212ac023814d00de3e42023c015003203d4792803f212e002c21e80a3016e050c023406f82d2060201fc019002a004c84d909700160a34136806f03c6418c0a6803f1f2101be00a80191e4a002c6968f9102d2011c01f9062808f006400a800b1a5a3e442e8843d04d242640098e09004e028c0b7863b203900fe2b281508033004c00a8e0b008e002c037863f0bc60b1409e8013002a03dc05a8015008e002c03780130bc60b1409e826f020e03dc03c803f047a05dc25e81c31a4e2cf400c8f32807f05dc2f182c519c63c5402a8027248a0114709803f210a3e04296819e81ef178c162813d04de022c5e8828f008a31c4683822d044e03dc047933680df002c0238013002a01bc12c80f91c2237e413a823f019903e600a800b008e09bc07a8107002601bc8ab825920d609d411e80cc81ef3bac0d68efc803309d400c4063887a174422b8137097e18fc07c806280f30944795404780f2011a05ec169043d01e60058079087a174422b8137097e068c00585e3058a01e405e80f50026005412c841301ee0a34089823d066d044e386906a81ef3c547968565047a09d498140bd887a174422b813705de190c14780f901ed01e607a800b0026005405e80790226419c7838f28822718fc00a800b041609440898ce119ba0342128cf0720d1082e79581cd267501e612c841300f208f413a8ca2817b005407a800b087a0a3c88d855d017a326479440bd817a02dc10542279e564ce47f1420b86de002a0f1c643069e227a05ec00b087a0a3c91a86ef002a03d407d80bd0377022c02240bd820e058c29a80bd07c6458a05ec0bd1f2903460ec80d080f3419c835807920d105360118c2b241903de07b814c834b487429393da829b180c8d78c8681f7008c0b9920c81eb09b4005c00b037503262b29302812f1bdc10e83d903120c541cf4047802a004c7054025832a057c052400b802600540058e0a80330f5c296924880170054754800b0bc60b1400a8019008e00942ca863f088a2b14140805d23fa1eb4292852d0f42032c7998e212109009600a81e30015006600c844504150066005806f004a025c137801880df178c162806e804b09bc012870d24a23c72012c0190049025e1378025019215ec07a4025a11e49cc13b87b122ca484c2ae8227029a445a005c00b002a428a005c013034a03ec12d829904e24664128823d24e609dc3e991eb0f620a1c07e8005004a1fe423b821505fe002c91b80968017004c00a8f950016462404b425b8c8602140228535268205843d787ab0f224584426828b04b508ae9a18105810a011207dc01504563aa485180150026382c1298f2724e61ea489c844901f6230414981052149044e0898e208457004c00a8ea90456383479490671f922b12115c013002a3aa414a82ab00662b146fc8f1519c23f44115919908ce4de2155c299002a3f247934299802a382a14ac015052a0a6478a906720d24fb48cc80451fb23e0214cc0150532005456290b30aca45fc3c8884f02c24e3402282ab0e1a3cac6878f328557383c6878e16852b) (ReplayFast.packedGroup 6 0x2c01281010e360f6421c85310e7608dc00586d7172e0704560818d1fb9014600c804700d2005411b8050814b10e436b8a3b09d649da028c28b00a1016e03c81bf00b6485c55d40518016009438d83d9087214c439d86d7007e2e5c14080511ca9016e03c81bf158100961ec85311d82057c0128f3f0106388c02d87af0fd632b40f08189031a040c7fb92111f5101a60238531002a1cec2a58063008e00641ec80150e76152c298800b014a10f414786d700d2436c38d8b9700fe3cdc028c19500a22b02034c73b00160f64298806902c602240058e230123024403f8f3e814b011c00c801521920294228871b0a62002c2558163281621ac43a881324a614340ca80ab02a20122055c16300b63952052c5310016436c76084ab02c61bdc3184091832a45ac94f80a480d31c6c0d64047802a0064815403f8dae2c8a00cc019008e0aec2968015007d013e2a68062809b152c0314047802a011201fc73b0a9a1cec0314019802a1cec005804d003200fc055804f008e0114222852d0e76002c0484047808a10e439d800b00d21c6c1f98141173a1cdc39c915b237e0c7c2ff9305008d02ae0088e9c807f005400c803f0089013e38d854d009d011e1ec8046809f14b439d804e812305041468d0700f63e3c703810302b61fb2034d01b088a14b47918195266e381c146801f032a4fbc6b181431fb6029425a81aa807f10e4a00865e8033013429680150e76002c2a58019007e0114031c3f302822e5201fc52d0e7600fc03140198a5a1cec01f84450a5a00648468f232036065423288550f46087200cc0191af23a648258cd91e2202240688df480c701fc766401980d2018c0448ed71cc206540b18019043901a6222852d08c221344259299227245ac43f8f5480c711142968da31c6a36ec1ec8163087a0a3c2558055032a039c0ef4025804a057c930403f8e362eec0d68739237e2de41bb8bb880331f94a054015802a432c00a80178022429200ac063002a10e400c8069057600fc38d80170e76002c0b8807d0c46069c1e28a8f07ae2e741ca83b907de2db41ac8091145602cc73640918772002c1e2827b02ca02ac16c8081160e08f46e2406380d21cec00580bd00c6005400c871b007e01a41eb8b9d0182024475b40c182fa05ec736830306262db205ec01900d200fc39d800b00c60f5c38d8b9d017a054c7f640bd83e62a3a00ac069007e0f5c05e80190e36005c39d800b00fa00542a381ac817b01a401f801704f6503484b91a30102386a031c7370e72485c39891bf063e19a4184806280d300fc00b808520dd00fe00b873b001600fc90b91bf010218242088bad175e1d2c5c74041a37e0c7c2ff930500c500fe01f80190a5a1c6c5dd81fd07ae2e7201fc019002e1cec005803f087201048ad91bf0bfe15740ab4041887214b438d8bbb08be21344298833108210042ae85d70bfe1bbc26f84eb0ea62a3c1c3837516da2e1c06c8623174900fe01f80410032005c040806900fa365a020c0190a5a114438d873b0016010401f845f109a20cc200855d017a10445d840bda2b646fc804842904e600448fe8e9c81571b5c59640699bfe04848b088511a55013e0d68bbb079a46fc3048bb68033060400c8017001601f4222852d26a63b3201fc085002d006600b800b010a420a00bc00b007e038400b90e31e7241cc14e83d704ea07b475d80871726387200bc03f0e76002c00c80170e36013c034817d07ae09940be8d21051a02445ce920f03d61c5a034c71b0e7606bc39d800b07ae02ac6908069173902ae5a792171671013e00b871b003210f4070803f0e76002c027817d051a345c04886d7241e3e0c25e88a7060603640f58137161a0e2c5b1404f809e41c4255828d0232021c2ae814d017a3e0a00bc01901c200fc0059079002e05f40438e23047a09d414685d71a2e49e40488fa9001a12f418183c101b22b2200bc00b21b6005c6868fa88033038439d81130e36070c00c819b1caa0f5c0cf829305360a5c2eb827700164c7c3d887a90f5a484c4318ba3059208ec0558eff02e212f40b686e7078a07ac5ce40ab80a60b4489b845102a619742e680ab0332027c95d40ab9b5e313c62981c9232a1f043e880ab1dda042c0bd811513f502ae181809d015603020cfc19f1ca905b625e8171001648449da8eed01b205b20cdc0e10226070c00c84510e361cec14e81cd07ae09d4614800b0312066c73f8171097a48449da80d91cda05b61e2816c83db09ec9c740198386044c07080191e6e054472a40198e361cec0e68eb9002a12ac00b86f7180a39b446888cf253244e4a0584d51bae006423b88bf1b35073614e84510e3600cc918827724e6464c93387b10f5208ec1199213114244e41638ced0c36354c1e886ad0aaa16140ce911c8387038401f81cd1d3e0a0478b800b00ba1ea420b81c31fa5073601f80e11d3e0544838411381c200fc00590791e7e3b0493987a90226105c7fb81c3897a11740de4113801609dc08940e1807e002c07081cd010e070c0f641ff853a2f348cf41c3888e070a0f6d0931eba3c1c71e41e7869a21320f1c1ed114d073607084450387073412641af8526068e21e828d0bae046430293270dc646ba070c0e11d8e00fc070800b21fe41f47a2829d033f49cc3d89213233d04f63a3873f0745038601f800b0a5a)) (q (ReplayFast.packedGroup 6 0x42542538f34804341bc75b90d3219e020479a8021006609fc01b815302ca01dc2e3829d0cee48b43d8838f17c901de7fb8fd91f51018625b81a919564c5c07993c2806f09fc040807700c100ce8678021010209fc68790951fda3cd40a987290a86113c057806103121ea401b88788043021c010402b8022429a010c02101563adc010c081007200840158033210a15140058111088a032a019c02b004203e401c85e3058a00cc6b691010a8a1c2408540338072111401985950022014c00581131e9a442c6be829d04ee49cc9a991930f621ea411d82332426228489c82c71aa60ea427e8503033a038a089c5e3058a151438493ad0217175c13d91750132060a07cc021005600e407c810a8223032c22493f482173d148808449021503e601c8445001603e408592e7220d042e2a280ca8057008405480210072002c0e4810b02221654008803321e235ac7a290ff08920a7413b927326a6464c3d887a9047608cc90988a1227244dc1638d53229a0ea4001802b195e202c46587e3111a06842588155196604c42e68cb10b0a1872088d0fb25ce43fa085c0210022094c85140ff802242aa07ccf4b1cf24412010c0810072434c83780f901fe3cd42a28709275a0084865829d0a8a10e4384931702223fb2010c54508721c2498b800b21c6355c7fb8e130286008207fc1811e6a432c14e80ff02150446939913b24c9042e8648fed04ee0bea07fd0c924e61eb48bf83ff233211dc45f8f9e81f33cd400580e7a1a20a7491890cc81c7202c3e7861d111a3022057ca0500c1013e054906e807300e402780a980224192027d06f007300e402780e080db023c03640798022394a028c0111e4d013e8e88039a19e02a49ec8017009e02a402893f9003e09f401c804b00f240ac7f68149101a20c484a856725e64bc405784770f6e02747cf817f204d00e69fc80e32056007c6b1804b018e12f40bb827d08a621840c481b1060e0f5458c8c290002154414e803881c74fe40bb804b018e40ac0ca8a3702b63e7a054d3b921a6013c04380171d6e012c79a827900ba1ea42a284170ace011c20186ef1fda11dc2794097810e3ada027c097009e038204bd0cf009f025c052804e812f013c00b8261109a47c42b3939880a3012c79a404fa772432400b804b009e3cd4028902a809f021c027801701561114054404f9d6e432400b804f212a09fc0258f35005e4934815404f802e12ac13f805d0f5e458402580530f52494c07c80e70b8a106c3d6917f1a4603fc13f84ab012e09fc02e87a92272012c3d6917f1e6a4bc40c49267052600bc3d79161009e20f4280840d0af618dc21680e31f3d03fe7928f9125e650640ae40f989563fac6928848809f12ac0278453019a50645ef8ff701ce4bcc9348fa881b3036406640e782ce489423f85e481c3004485440d99156141c6a940c19ffe0b2205ec0111f2502ce2978e8e8157004475440a9a3f6149c052c0112145025e0b58af50221024e25581610a561682048c15b04bd01de3d491390f622284909804880c74db470c4051832a32da024cd311a6a3cd402490d0809f014c79f927308a248ba026c0112171005e00b90ca801f09e42b3800e809309fc2e3829d08aa3a0c372914d115622f46a98bed0c32088c56f802b076e4472023c27f258e19da012c0110033002c85540158e76005400c804700260094817907307b60fcc1468275162d009602480470e76005429c804e8027011c00c80150e76002c0288d4521c635048178ebb20e6014c1ed8013087209ec1f9805d02be02dc3d887a90f5e29e404980252426208c3f5871d058e08cc30886150f9e12a40de8077157a013409281751f460c0c062813d01fe0782026d02f20e60f6c75d873b02be3fc4094839f0a9a1cfc03140138032014400a902f008e1cec009804c80a30064024801100160144756806982be02a2023c019008e432a02dc45525a9011e0238019001643fc9fb855d2541014600890bc808f005439d80130a96011c024873b07b22e5416981a2808f005439d80130032011c024805121aa3aec0b093410f621ebc41187eb22c21bdc0d9863108fe12a47d180a70502025a028c049008e005439d854b0026006400590ff088e0f640d680511da230bc0b186f715022ee40c3866d02c62a0438e83d9172a1cec00882d503f6215417182d309521e8c5818b4701f208740f0822106460cec06e84a103962eca028c15f0561012600a80192075011e00a873b0a96004c00c862f030a2a0201cc0391f5101060bb84bd27de483c04a871700ee0b6a012c73b173a1cdc39c915b0081006600c8015008e00940c0873b02821c6c298800b0a9a06b201fc6f3234a047a012c069008e14c400c80150e76002c1ec802501120a3c01f871b00fe10e4005828f0dae341c02484bd02ee483c06c871710c2329c53e8b1b07222d8a024c00b218201e40df80a500b500fe6838e231f52056c0484025851601a400a8019008e0144055800b004a012421c873b00161b5c38d83d90a6200cc0af80b3007e02f40da8281163629540fb84eb026a2c34597837d162102f61408aa4807f1b5c01f8b9715062b0409a81e516f60de45b340b388721cec080871b07b214c40c48197032248442a6800b0dae020c03582bb172e045c51282e305a62c145a482210692342c15140ab8516) (q (ReplayFast.packedGroup 6 0x1f1c3d09283000602ea06ed36f1eb5036e77a80d11de102f60458f0c8163019c03c808104ba009c05e828f1a0e02c49228faf0206360a058c28f1a0e022c06d802708920154058846281b731ac086864d01ca00542178f7e817b019c03c8081017a0a246838027248a037408193fb23c610543cf852510660ffc23b84e101b6403206ec027248a036c7de40bd837601e2033c051010201e4033808b051e341c022811f02ee483c92e818904ae040c05e406780f20a24040807900ce022c0408d07096e10ec17080dd07fe11dc8208fb50206478c20a9381200503762248831107645fc89c87a7109e230c94393e12081019ea1282891a0e022c0338d8281af10e40894079a79e01e406b80dc81cf002c76640dd802203e206bc0d70102046432684390892071206bca7b0022394ca128027089201540088a7b0ace457c66f81f1106208d4120913901ae230c0e380dd07660a943ff8c190f85020607f807f010103462b3865e8103034407380ed00220202076c11101fe022c09540e78222034400580ff0262039c045810a81cf022c07680fd0016039c96f903e81db009c0d280ed266e21344278d7b18dd04460688f43001604c487a40fd88924d1c0c48257118603f43db8d5b0791036e224856722be07c4418917f2272213c9f140d181b603fc0688f4b0116044478683411ddd0446079828f087a022c011824921d6050c0888447024a14d4997884d106610042ae813525ce3c1209ad29909621f3417b4125a5ce3c3a088c64d088e01140f3932e81e750947a440e3a5ce3bca068c0db01fe009c04580f301a2038c82981d904c23f2c426884f10661e848a081351ef9038e013834125be3a1c922900f109a213c6bd8fbe81a3009c07180d1024a0d0492281110e1a3eea088c2490221038e068864d01c6079c74340e381c63dd422489f681c709247e581d920750346071802701a24b7c7439245201a213442788330f4204d41a08fbc826b008c89840d181c6334c66a80d120a103ce07f80db011604d40798137027e04f4820413f8492410496f9002827b0d047da4137a0ba0d0496f86eb1f8a47e4809410ba07e0d047d940f381fe036c0458135026e004438680f31f2e4b9402240f38e1a00440858249024a4b7c07941258e1a11246688ccf0249042e0859057268e0624375413781fe036c0458137026a4a74200855d064e49c209bc0ff01b6022c94e84010aba04d4193903f25be1bac0c49347200104d6071915f22fe213c743904082632f748af40e3889201549b08cf3157e093442684cb23e250ac2f640db81fe036c07180110e1a42c206dc08b026a3d0c098802700aa2afc231824d167a360c42580b10aba090411a820922721e2c23680db064e36141af9048826b509487b41318892111c7aa40ff81fe002c055801114f642a2095c3450247159c67a40ff824602ac05280ff088e08aa094d2e71d5d048e091812907423d2a094c1231d990496013805508c6093459e8d83109a212c1208235041220cc89c80091186071c06d81288247048c9738ac48247048c7628125088e395c7478c271d960154013853506824cbc3758415109a212c0c78109106644e41ff81c708f20a4c14f835f027d04962238e571846309c0688ec7004e01540e48463049a2cf46c1884d109602c41208235041220cc89c878b024a230c0e3809f025347840e941259cde3f64740412394f60486a128ecc823f02f400891e31fbd039632680e482271c2432781128233004475841178022382a08ac00b1c55044e2eb940e82231bac7e4900a8217044496f810a82233f2482b410d9f923dea085cfc9202103e67e48eae81e73f947e48efc81cf002c80040979e6202060058f2e80c30a2c993405fa29e47cc6a9405d8ace048c02e8065146901760918567154101269a8829d113606e402f40478e76191401c403b806a06dc01d801c805306dc01482630ab100de1dc83bd07c100a62618d1c804300a401080a8805341bc010c081008e00a4024805d010e008401b864b010e01e404380111d6607fc75a405d810e018472b4049a82200a604b80210052011c0248f350c9609ec02e87b12426434414e919f21a5012604380e7009100a602380870052395476080871d7a30e475340478016011c070c0e1219d011e8e880871d6e021c010800b01ce0a440798645008d03ce20781230ace2c72073c27904ee3afa023c567008e1bd4869406180c23b2a071cf5525ce3d4202bc6590016195a024c05d0f5244e43d888a124260124867402981ce3cfc79291831e75008601080a920de0086014800b0042038c04080111e4e07fc008808700ae3aca071c029001602040438f3521a23adc93987a9227222f484a402981c600a407040e3a19e00a604380e3005202a2071c02920dd032e22484451cb500ce2b3803280ef110c15b4061984601da01bc01103b900a613e80210dea00a437a83d70e760a440308b2b162e00dc6a1810d03fa1cba030c29116562c5c6b98d2923ca04aa01bc171035232ec65584bd0a82018407986e31526146a014c0210e761c4c3a84021810e00dc01080111d52008401480af801603fc63d9360805300dc01080e1004200a40554077801e3b32014c0210102004493a8028806f02a4010c087004100ce23f85211a8d00868378eb70042002c040827b21a2) (ReplayFast.packedGroup 6 0x51490a82070011017e08c81770112013c08a92110312017a08ac089009e0a7430580c302ee0724088815b06060f5452e811514ad017e02f8d1701c10466082818b08aa0224027829d07aa045e13a8c28822b4b441dd826682274b5c683411188760c3c34f86a519ad003600693c680c70034031410d801a0bd2085c00d062d04160068fec8207003469940ff801a3e9207ec00d1a6d03e6006909c81e7003487040ef801a40ca076c00d1f4d039e006907681cb003481740e3801a3e8a06fc00d1f41036e0068e6c81b300347d540d1801a3dca065c00d1f05030e0068f9e8173003486840b3801a41ca058c00d206d02be00690d28157003469840a9801a34d2052c00d1fe9025e0068dd8812b00347ee408d801a3f4a043c00d20e9020e00690cc810300348184079801a426203bc00d1f2101a6006909a80cf00347534051801a4252026c00d20c501160068e188057003479a4019801a40ac007800d1e6a022c00c86c3009d006600680871c31005600690c880230034815400f9d6e003600c800f001a00ac041802100a2111c00a8044801f019c007852f00a2111c114400f801e01440338011088e01340579352801f00340158083001e0b2c83e4051801a00ac03d80aa809b003c165802b80a200ac00cc0110032003a015c06700d200ac054829d0892029499780c310a500ae0348067002200ac83280df24e609dc3d887a9242644e4026402b80d2019c0158077001e0044224806b0bae0a3407a80a9282a0204232407780d2019c008844908c6214c909809680574b9c0154069811a0034044807700ce1124034801500f101a603c80670022003c21c811300d242b2046c44900d6455c562406780ce011203bc0e7001d019e006808d0041003e00890a914f6003a026c29d1aa6074416340258876019a007c095004a013400780b300ee003401080450022305c0588ea3109a47c48a7856704f211147948f311e7a011c79940b3801e0254026800d243e10ec06880770022305c795852f1d46213442a91f110661e8c141856725e617c423b86ef19ae443c77e40b1801a02540078c171e8901de04a804d001e034400680b90a5e305c03b8f1480db3f2c0a7809d101a21dc3f887df182a1eec002806c801f00340268021008a003c224942280cf12f406d400f812a00940268449001a008402280111a3641a40078279217a011c11690bf08ca3dc49e8404d81b2487a012c095016203640068c170196038c059804d048600947a8404d81b2013406580e31d46212c059884d253247c43f9881310664bcc2b387931b02019a059c0cb001a03640108c17009a038c751884d10664bcc23b91f10ace10ec14185f10dde335c0df8f471d4621342b391f10be21fcc92293c50165038e00680212079032e026844501b2003460b942301c5013602680d9019642dc0f780b88197003401091d1203102ce0ca805c816347440594067a48a001414180b100ce305420f85c90b961be4077811a816703940068b69182e02cc64c8e508167003460b8095019602cc046800c816702cc15b40e5801a305c04a80cb116a3b6204ac0e501da0254012c5350049025604a80a481db01e405440e580f20346068800c81c700340108e791e190376010901681b302240064095896e036422b8095243d036606c942523a2004483640db82ee13d206cc00d0112048206bc28327a102de11f80b681a30084022408190a6484c0408f26815f14bc85240979d3a020614e8bd480f3004400680891d51010689c80d8804b09f45e18163054d00569a180a48027115c00a400d801a1124231884d1066457c01280130229009600980251c590036006801300820202009c0131e0e01e204ac43b057101e600991d1001a01e40094025804a020404b809517ce003a04bc00d01020aec02580251b6102560068e2b004b004c006802480f30aec18d4041857604ea012cc650576012c079400d822e009406b8013015e036c03c82bb012a111c126855d008a10e400882bb0bae0b2c14680d11a0e0104385870928120c3c1f983d5045a003411c84eb162a084c5af407981ba004403c823d0bc62cf403e809680f3111c03c936081bb002c0088eb326c2214c9098447157e11dc126855d047a4b9c13a8eaf0592083c1eb8eb481b7004c06d80450022002c06e90b5068a0f5413a924a81bb4d844299213188a011206dc0d700fa036c06b801300220aec0058f31216a2f748a082471f35036e00980d700fa00442238c65157e3ca423f8d0d1dd5035e05780aa81a3175c8614079957e213423b883302fa10e42eb828d24f201e42f940af815e004a05ec6ab0d5a1872056c023014e05cc9698427268a11cc05640bba3ba0b5c0eb40b185064afa040c013022d01e6907800d2812078c9a640158e52191431940138152005403f801280cf159c2f84013802a0204033800b05960414008881901ae08b4230884d02b200440058eb31d6a004c326812880cf00540338105002201e485d82a91d6101e60088a7b01a23ab2033c067002242a40088a7b024207a409185391d69019e0828015810201e403380b101b602f41478d071e8a197c751855d109a213c30687c70f4200549418003020602ea00ac00b1dee3be4071864d0029036e03c8289010201e403380b11a0e02f406d80bd02060374751884d109e)))) (q (q (ReplayFast.packedGroup 6 0xe25885c708aa031405a80030fc24ffa002c04f00360044061830307aa058c13a8013053a115400287f10fee44bc89c913724b2201c8a68d53168620841d18399011e00b40c986f105e20da440d80a90f85001618183d502c609d4009829d08aa2f5461488051006062c0c9818f103e44e440a83a30732453405e86f105e20da4002802d1036085411d87c28037008400d80270089006e0278013229a1edc3f987c7004209d40618045047a006a012c02100264d4444891391bae011200fc2830bdd00760098051005e007481a8082803b0074035816e803b000405c804f04ee129c0284013800202e2006c02b001a02e4009810100a1004e042800d80960034007801300fa0044027807b0bae0a341658d07023a018c13a804f008a08f400b80b913fe096498880f50e6e0c440574013801a003c03d804f04ea00740278045047a01f400f8459087a040c07e828d05b60abc25f85d30025007e02280c90105004e0278045047a004400a80af0a9e03dc009401d809e011411e807d002215242c0828d055e09d4009cacd04aa0d5c1ea8b14801b15c407080b900260074027801100b209dc93987a90f5a1ebc89b886322c20b2c00a8161003e009416580150022003424580c300be04140c380291499009613b92730f62484c16587a9107a00ec0828011002a058427d80ab07aa01442268cb30b9a173c63c80250c1e0b1a012c40b080e00c405f401d809e004c00880b9002e038400e8025016e020a012d2730f621ebc3f588230ff2484c3d68277015602a4012810507aa057c01980c306060144578809b06c600d41618215052603aa01ac2c7053601ca019c21102ea4c1a012c5d7020603f401f818d015e192c38481f5013208142928182803b49cc3d791610fd6014c00b87a905a21ec43fc921304ee02ac05480150b0232fc0b080931cf6030c23e84790b9a19943ec83d503be07845d1818d032201140878105006a00741a4833f042d007e01280448027013c010801f0089001e00580e08003002c070800114f6003a000c00100a2002c070808b009e008497d80448003014401c80070022003c0059291020a00bc2278075000248440c4815f251d001e01c84fb00220144017844f001603840558001000e013c01981051922062c3db87b923e220cc40b8037002a041c91180c502321b6c04f85c50b9202bc85992f3010602fc69f8012806f115c08180fd0016038408f843b096e17142ed813301a500ce008804f0002002c070806b02e6029c0898015244209e401b811b07aa1bec0b1862c800f00e402880110002089400a8033020a001c0834033804602240b980a7268e01140c4803280730044028802f0016038400b8039001e0a1492640398022005c0ca8051005e002c0708001007a013c0448411008a4c2c56a80390aba1584118857b0106191c2df403d8022005c0ca92970f6e1f743f98833007a32dc00a403d8022008c00b806b02fe341c0638273020a05242b392ef258100e6227802f24fd00ce0138a1125e1001e1b182890079000600580e1018629ec0038001001e020c6739167009e20ec3d393fb01160042003ca7b000d009600f804e800f001c000805125f6013a003c025000e115c0008051089e4504418883d02721b32012c015000e0894007400794f600cc071800701be036c01280012602032a012c001004a0be48b540338066001e53d8006803f468c028400780024c040038077000e0004027807900ce022c067806f012a02740a280e8800f000400380db01c6032c00f80258116034200fc1950ace4c2a003c001001e013c003801f0116039200fd2f927f5001e227824b011610ec05181770ace0a0c0364001808a000453d80e08003048c092800f0876000407c802f03aa008407780e701da01ac0798195252e1edc3ee913d014a05dc088815b07aa0c0c51781b1024d00060078021000201dc068802f0bba047c07192970f6e47c441980d72166036404880fe8003003c0108001000e037406a8080800f10ec0ea85670506001c0268069022a0f54060820c800f056c0038525009e22dc00b4007808e1cec01c8021003e0a0c0ad805d00d6001c1ea8057024e0b7c012400782b6159c05980870606065485992cd1166455441886ef083e001c89b8025025a023202ec06b1ac6015e06681bf00b9011e010806b00ae0fcc0a08047019a06fc55e404782b605dc53c4001801e10ec141806503aa0c0c2b3801f004201ac023810d01621bd406b8895112e44bc92c8c1507460e6c100812106c600042a88cbc80cb10ec0ea8021008e0fcc0a0812702b6008403580cd037e2a7c0328a32824f056c0bb811106062972092c0e10066030a091c089001d006606680188243056c17240338066005208fc43b054100de01180a7006e05cc438411b8ae60c2a08cc14b079e1f940934115847e01a2089c43b0566031a067c177019d010640a8040819b062c6784043a26e2c0402140c585ee1edc998405589620152039c2bd00e5010622a8040803705a400d40bb851602ea048c00b008d023e13a8bec80e70884062405f88fe073a02ac4550199010e89c913700e6051c0974019811e0392004c019001e017c0e48009020a044c0e4811d00c6030c0bb811101210026022802700aa072402d87b70f721e8408987c7008a018c0618043013a) (ReplayFast.packedGroup 3 0xd8c03082d705a62ff42ae821b06e22c5a00bc005004610f4044828f01f643ac0a180bb040200440098455002e13ec05480ab020a0114258818b0356010c013805b043a1fc40fc92230f7202bc1b2837906e6028404f8817284e076c2ae8109043208d44058869093203c40284017802611540858019002e44e402188c3012d005e00b886b0fce14ac0ef838d22c50016009804f053a001422a801b004200949a38189049e01c2012c021009e004c9a880250092224402080e48043001400d8d2d01c1006e027801300364d440128049112201547e5401b8026013c14e800508aa03840828d1702f200441ea818b022d)) (q (ReplayFast.packedGroup 2 0x22402292e50185000e0088013002e000c0828019002e006c37d80130b8e001422a806b014e02b492e818911861edc8f8801e803700140448044802f005c070401982e6041400b80130006038200bc005004610f4044828f01f643ac0a180bb0402004400b8045020a009c00984550962062c02181f90fe2) (q (ReplayFast.packedGroup 1 0x12c0038a7b0009001e007807f000300040154005800e000e00680018006005400080b9003a01ac0044003803a003c001808b0009000e0088003000a) (ReplayFast.packedGroup 0 0x1800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33198 : (runProg 6 (evenMask 217) (s33198,get4 s33198 0) p33198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h30 h34 h36 h38 h44 h56 h72 h82 h85 h94 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s33198 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R (R Z7380 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z830,Z4939,Z830,Z830⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z6032,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2801,Z6824,Z2801,Z2801⟩⟩,⟨⟨(R u72 Z384 72),Z3762,(R (R Z7670 u44 44) u108 108),(R u72 Z384 72)⟩,⟨(R u30 (R u18 Z1112 18) 30),(R Z5174 u56 56),(R u30 (R u18 Z1112 18) 30),(R u30 (R u18 Z1112 18) 30)⟩,⟨(R u34 Z2137 34),Z6210,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 Z2945 121),(R (R Z6925 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z570,Z4172,(R (R Z7826 u44 44) u108 108),Z570⟩,⟨(R u18 Z1321 18),(R Z5381 u36 36),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2389,Z6485,Z2389,Z2389⟩,⟨Z3187,(R (R Z7061 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨(R Z718 u94 94),(R Z4476 u36 36),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1509 30),Z5695,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2606,Z6657,Z2606,Z2606⟩,⟨Z3312,(R Z7229 u99 99),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R Z7455 u99 99),(R u65 Z63 65)⟩,⟨(R u27 Z941 27),Z5029,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6072 u104 104),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2834,(R Z6860 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z424 1),Z3824,(R (R Z7775 u99 99) u104 104),(R u1 Z424 1)⟩,⟨Z1168,Z5216,Z1168,Z1168⟩,⟨(R Z2219 u108 108),(R Z6262 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z6975 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4240 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1380 91),(R Z5490 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2433,(R Z6588 u99 99),Z2433,Z2433⟩,⟨Z3233,Z7115,Z3233,Z3233⟩⟩,⟨⟨Z747,Z4548,Z747,Z747⟩,⟨(R u30 Z1525 30),(R Z5762 u36 36),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2675,Z6728,Z2675,Z2675⟩,⟨Z3353,(R Z7266 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R (R Z7472 u44 44) u108 108),Z141⟩,⟨(R u18 Z1003 18),Z5076,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1958,Z6106,Z1958,Z1958⟩,⟨Z2887,Z6878,Z2887,Z2887⟩⟩,⟨⟨(R Z484 u2 2),Z3874,(R Z7791 u99 99),(R Z484 u2 2)⟩,⟨Z1212,Z5297,Z1212,Z1212⟩,⟨(R u101 Z2316 101),(R Z6318 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3076 u44 44),(R Z7014 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z670 u69 69),Z4316,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),(R Z5545 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2465,(R Z6609 u104 104),Z2465,Z2465⟩,⟨Z3268,(R Z7151 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z773,Z4620,Z773,Z773⟩,⟨(R u91 Z1590 91),Z5894,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2697,Z6749,Z2697,Z2697⟩,⟨Z3401,Z7286,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3718,Z7488,(R (R Z272 u2 2) u38 38)⟩,⟨(R u85 Z1069 85),Z5121,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6154,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2926 57),Z6899,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4088,(R Z7809 u104 104),(R u27 Z524 27)⟩,⟨(R u72 Z1243 72),Z5349,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2361,(R Z6459 u99 99),Z2361,Z2361⟩,⟨(R u121 Z3137 121),Z7031,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z686,Z4388,Z686,Z686⟩,⟨(R u91 Z1430 91),(R Z5604 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u34 Z2553 34),(R Z6628 u104 104),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3296,Z7167,Z3296,Z3296⟩⟩,⟨⟨(R Z803 u8 8),Z4700,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1641,(R Z5998 u104 104),Z1641,Z1641⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6776,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3449,(R Z7364 u99 99),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z3548,Z7385,(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨(R u18 Z887 18),Z4979,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6038,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2805,(R (R Z6848 u99 99) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z391 72),Z3789,Z7674,(R u72 Z391 72)⟩,⟨(R u85 Z1124 85),Z5181,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6222,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2949 57),Z6934,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z582,Z4188,(R (R Z7830 u44 44) u108 108),Z582⟩,⟨(R (R Z1355 u82 82) u94 94),(R Z5433 u36 36),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2401,(R (R Z6570 u99 99) u104 104),Z2401,Z2401⟩,⟨Z3198,(R Z7073 u99 99),Z3198,Z3198⟩⟩,⟨⟨Z724,(R Z4500 u56 56),Z724,Z724⟩,⟨(R u30 Z1513 30),Z5705,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2627,Z6676,Z2627,Z2627⟩,⟨Z3316,Z7233,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R Z7460 u99 99),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z5049,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),(R (R Z6076 u44 44) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2840,(R (R Z6865 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z443 65),Z3840,(R (R (R Z7779 u44 44) u99 99) u108 108),(R u65 Z443 65)⟩,⟨(R u85 Z1177 85),Z5235,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2276,Z6269,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7002 u44 44) u99 99) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z634,Z4256,Z634,Z634⟩,⟨(R u91 Z1384 91),(R Z5503 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2438,(R Z6595 u99 99),Z2438,Z2438⟩,⟨Z3245,(R Z7139 u99 99),Z3245,Z3245⟩⟩,⟨⟨Z754,(R Z4564 u36 36),Z754,Z754⟩,⟨(R u27 Z1559 27),(R Z5776 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2680,Z6732,Z2680,Z2680⟩,⟨Z3372,(R Z7270 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3670,Z7476,(R (R Z165 u2 2) u36 36)⟩,⟨Z1008,Z5085,Z1008,Z1008⟩,⟨(R u37 Z1962 37),Z6124,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2894,Z6882,Z2894,Z2894⟩⟩,⟨⟨Z500,Z3881,(R (R (R Z7797 u44 44) u104 104) u108 108),Z500⟩,⟨(R (R Z1227 u8 8) u56 56),Z5314,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2329,(R (R Z6322 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3100,(R (R Z7018 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R u30 Z674 30),(R Z4329 u36 36),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1402 27),Z5571,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6613 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3276,(R (R Z7155 u44 44) u108 108),Z3276,Z3276⟩⟩,⟨⟨Z777,Z4648,Z777,Z777⟩,⟨(R u91 Z1597 91),Z5955,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2706 37),Z6758,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3415,(R Z7299 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3724,(R Z7655 u99 99),(R Z298 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5126,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6173,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2931 121),Z6905,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4116,(R Z7814 u104 104),(R u91 Z541 91)⟩,⟨(R u72 Z1247 72),Z5358,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2368,(R Z6463 u104 104),Z2368,Z2368⟩,⟨(R u121 Z3144 121),Z7041,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4416,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z1473 u21 21),(R Z5639 u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u34 (R u18 Z2561 18) 34),(R (R Z6634 u44 44) u108 108),(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,⟨Z3300,Z7183,Z3300,Z3300⟩⟩,⟨⟨Z809,(R Z4720 u56 56),Z809,Z809⟩,⟨Z1651,(R (R Z6002 u44 44) u108 108),Z1651,Z1651⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6785 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3470,(R Z7368 u99 99),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,Z7392,(R u65 Z25 65)⟩,⟨(R u18 Z898 18),Z4989,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108),Z6044,(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108),(R (R (R (R Z1866 u98 98) u99 99) u104 104) u108 108)⟩,⟨Z2821,(R Z6852 u99 99),Z2821,Z2821⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3810,Z7679,(R (R u72 Z402 72) u104 104)⟩,⟨(R (R Z1147 u82 82) u94 94),Z5190,(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6233,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2954 57),Z6940,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4208,Z7837,(R Z590 u44 44)⟩,⟨(R u27 Z1362 27),Z5453,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2415,(R (R (R Z6574 u44 44) u99 99) u108 108),Z2415,Z2415⟩,⟨(R Z3207 u94 94),Z7080,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z731,(R Z4516 u36 36),Z731,Z731⟩,⟨(R u30 Z1517 30),(R Z5714 u36 36),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2644 u99 99),Z6693,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3322,(R (R Z7257 u99 99) u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R Z7464 u104 104),(R u1 Z103 1)⟩,⟨Z989,Z5061,Z989,Z989⟩,⟨(R u101 Z1898 101),Z6082,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,Z6870,Z2850,Z2850⟩⟩,⟨⟨Z463,Z3859,(R Z7783 u99 99),Z463⟩,⟨(R u85 Z1187 85),Z5244,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z2285 37),Z6280,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7006 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z643,(R Z4276 u36 36),Z643,Z643⟩,⟨(R u91 Z1389 91),Z5516,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2445,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2445,Z2445⟩,⟨Z3258,(R Z7143 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z759,(R Z4580 u36 36),Z759,Z759⟩,⟨(R u27 Z1566 27),(R (R Z5785 u36 36) u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2687,(R (R Z6741 u44 44) u108 108),Z2687,Z2687⟩,⟨Z3378,(R (R Z7274 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z191,Z3692,Z7480,Z191⟩,⟨Z1033,Z5097,Z1033,Z1033⟩,⟨(R u37 Z1972 37),(R Z6138 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2903,Z6889,Z2903,Z2903⟩⟩,⟨⟨Z507,Z3888,(R (R (R Z7801 u44 44) u104 104) u108 108),Z507⟩,⟨Z1234,Z5327,Z1234,Z1234⟩,⟨Z2345,Z6335,Z2345,Z2345⟩,⟨Z3105,Z7022,Z3105,Z3105⟩⟩,⟨⟨Z678,Z4344,Z678,Z678⟩,⟨(R u91 Z1422 91),(R Z5588 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2488,(R Z6619 u104 104),Z2488,Z2488⟩,⟨(R Z3286 u56 56),Z7159,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z787,Z4668,Z787,Z787⟩,⟨Z1615,Z5962,Z1615,Z1615⟩,⟨(R u101 Z2729 101),Z6762,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3432,(R Z7334 u99 99),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3746,(R Z7661 u104 104),(R Z324 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5134 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R Z6198 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),Z6911,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4140,(R (R Z7818 u44 44) u108 108),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5373 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2377,(R (R Z6468 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u30 Z3168 30),Z7048,(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨Z701,Z4436,Z701,Z701⟩,⟨(R u30 Z1501 30),(R Z5659 u56 56),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2589 u82 82),(R (R Z6639 u44 44) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3304,(R Z7193 u99 99),Z3304,Z3304⟩⟩,⟨⟨Z815,Z4905,Z815,Z815⟩,⟨(R Z1655 u94 94),Z6014,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6789,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3488,(R Z7372 u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,Z7429,(R u65 Z32 65)⟩,⟨(R u18 (R Z907 u2 2) 18),Z4997,(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨(R u37 Z1879 37),(R Z6067 u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2829 u56 56),(R (R (R Z6856 u44 44) u104 104) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z406,Z3816,(R (R Z7771 u99 99) u104 104),Z406⟩,⟨Z1156,Z5196,Z1156,Z1156⟩,⟨(R Z2193 u44 44),(R Z6257 u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2976 121),Z6944,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z608,Z4224,Z7848,Z608⟩,⟨(R u27 Z1374 27),Z5462,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2429,(R Z6580 u99 99),Z2429,Z2429⟩,⟨Z3211,(R (R Z7111 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z737,Z4532,Z737,Z737⟩,⟨(R u30 Z1521 30),Z5745,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2651,(R Z6722 u99 99),Z2651,Z2651⟩,⟨Z3341,(R Z7262 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R (R Z7468 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z999,Z5071,Z999,Z999⟩,⟨(R u101 Z1939 101),Z6088,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2856,Z6874,Z2856,Z2856⟩⟩,⟨⟨Z478,Z3863,(R Z7787 u99 99),Z478⟩,⟨Z1199,Z5256,Z1199,Z1199⟩,⟨(R u101 Z2307 101),Z6289,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,(R Z7010 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z665 u69 69),(R Z4300 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1393 91),(R Z5538 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2455,(R Z6605 u104 104),Z2455,Z2455⟩,⟨Z3263,(R Z7147 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z768,Z4600,Z768,Z768⟩,⟨(R u91 Z1580 91),(R Z5848 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2692,Z6745,Z2692,Z2692⟩,⟨Z3385,Z7279,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z247,Z3708,Z7484,Z247⟩,⟨(R Z1038 u82 82),Z5103,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1999 101),(R (R Z6142 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2911 u104 104),Z6895,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z511,Z4072,(R Z7805 u104 104),Z511⟩,⟨Z1238,Z5341,Z1238,Z1238⟩,⟨(R Z2353 u38 38),Z6343,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3118 57),Z7027,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z682,Z4364,Z682,Z682⟩,⟨(R u91 Z1426 91),(R Z5594 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2529 121),(R Z6623 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3292,Z7163,Z3292,Z3292⟩⟩,⟨⟨Z796,Z4684,Z796,Z796⟩,⟨(R u30 Z1622 30),Z5969,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u101 Z2738 101),(R Z6771 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3439,Z7340,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3756,(R Z7665 u104 104),(R Z352 u69 69)⟩,⟨(R u18 Z1108 18),(R Z5144 u56 56),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u34 Z2122 34),(R (R Z6205 u44 44) u108 108),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2939 121),Z6917,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4156,(R (R Z7822 u44 44) u108 108),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5377 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2381,Z6478,Z2381,Z2381⟩,⟨(R u30 Z3176 30),Z7052,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z708,Z4460,Z708,Z708⟩,⟨(R u30 Z1505 30),(R Z5689 u56 56),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z6645 u44 44) u108 108),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3308,Z7197,Z3308,Z3308⟩⟩,⟨⟨(R u72 Z820 72),Z4915,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6022,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2794,(R Z6820 u99 99),Z2794,Z2794⟩,⟨Z3495,(R Z7376 u104 104),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R (R Z7381 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4940,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z6034,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2802,Z6825,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z385 72),Z3763,(R (R Z7671 u44 44) u108 108),(R u72 Z385 72)⟩,⟨(R u30 (R u18 Z1113 18) 30),Z5177,(R u30 (R u18 Z1113 18) 30),(R u30 (R u18 Z1113 18) 30)⟩,⟨(R Z2140 u44 44),Z6214,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2946,Z6926,Z2946,Z2946⟩⟩,⟨⟨Z576,(R Z4176 u56 56),(R (R Z7827 u44 44) u108 108),Z576⟩,⟨(R u30 (R u18 Z1324 18) 30),(R Z5399 u56 56),(R u30 (R u18 Z1324 18) 30),(R u30 (R u18 Z1324 18) 30)⟩,⟨Z2392,Z6486,Z2392,Z2392⟩,⟨Z3192,Z7063,Z3192,Z3192⟩⟩,⟨⟨(R Z720 u94 94),Z4480,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1510 30),Z5699,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2616,Z6662,Z2616,Z2616⟩,⟨Z3313,(R Z7230 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3603,(R Z7456 u99 99),(R u65 Z66 65)⟩,⟨(R u27 Z945 27),Z5030,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1889 101),(R (R Z6073 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2836,(R Z6861 u104 104),Z2836,Z2836⟩⟩,⟨⟨Z429,Z3830,(R (R (R Z7776 u44 44) u99 99) u108 108),Z429⟩,⟨(R Z1169 u21 21),(R Z5218 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z6264 u104 104),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2981 121),Z6977,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4244,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1381 91),Z5493,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2434,(R Z6590 u99 99),Z2434,Z2434⟩,⟨Z3234,Z7116,Z3234,Z3234⟩⟩,⟨⟨Z749,Z4552,Z749,Z749⟩,⟨(R u30 Z1526 30),(R Z5765 u36 36),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2676,Z6729,Z2676,Z2676⟩,⟨Z3355,(R Z7267 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3651,(R (R Z7473 u44 44) u108 108),(R (R Z162 u2 2) u8 8)⟩,⟨(R u18 Z1004 18),(R Z5078 u36 36),(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u37 Z1959 37),Z6108,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2889,Z6879,Z2889,Z2889⟩⟩,⟨⟨Z489,Z3875,(R Z7794 u99 99),Z489⟩,⟨(R Z1222 u8 8),Z5298,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2317 101),(R Z6319 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3077 u44 44),(R Z7015 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z671,Z4320,Z671,Z671⟩,⟨(R u27 Z1399 27),(R Z5548 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2471,(R Z6610 u104 104),Z2471,Z2471⟩,⟨Z3270,(R (R Z7152 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z774,Z4624,Z774,Z774⟩,⟨(R u91 Z1591 91),Z5930,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2699,Z6752,Z2699,Z2699⟩,⟨Z3403,Z7287,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z3719,(R (R Z7652 u99 99) u104 104),(R u72 Z285 72)⟩,⟨(R u85 Z1070 85),Z5122,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6156,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2928 57),Z6900,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4096,(R Z7810 u104 104),(R u27 Z528 27)⟩,⟨(R u72 Z1244 72),(R Z5353 u36 36),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2362,(R Z6460 u99 99),Z2362,Z2362⟩,⟨(R u121 Z3138 121),Z7033,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4400,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1447,Z5607,Z1447,Z1447⟩,⟨(R u18 Z2554 18),(R (R Z6629 u44 44) u108 108),(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3297,Z7171,Z3297,Z3297⟩⟩,⟨⟨(R u72 Z805 72),Z4704,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1642,(R Z5999 u104 104),Z1642,Z1642⟩,⟨Z2753,Z6777,Z2753,Z2753⟩,⟨Z3463,(R Z7365 u99 99),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,Z7388,(R u65 Z21 65)⟩,⟨(R u18 Z890 18),Z4983,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6040,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2806,(R (R (R Z6849 u44 44) u99 99) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u72 Z393 72),Z3791,Z7675,(R u72 Z393 72)⟩,⟨(R u85 Z1125 85),Z5184,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6224,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2950 57),(R Z6937 u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z586,Z4192,(R (R Z7832 u44 44) u108 108),Z586⟩,⟨(R Z1356 u94 94),(R Z5439 u56 56),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2404,(R (R Z6571 u99 99) u104 104),Z2404,Z2404⟩,⟨Z3201,(R Z7074 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z726,Z4504,Z726,Z726⟩,⟨(R u30 Z1514 30),(R Z5710 u36 36),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2633,Z6677,Z2633,Z2633⟩,⟨Z3317,Z7234,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R (R (R Z7461 u44 44) u104 104) u108 108),(R u1 Z99 1)⟩,⟨(R u91 Z973 91),(R Z5053 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1894 101),Z6078,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2841,(R (R Z6866 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z450 65),Z3841,(R (R (R Z7780 u44 44) u99 99) u108 108),(R u65 Z450 65)⟩,⟨(R u85 Z1178 85),Z5241,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z2278 37),Z6270,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7003 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z639,Z4264,Z639,Z639⟩,⟨(R u91 Z1385 91),(R Z5504 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2439,(R Z6597 u99 99),Z2439,Z2439⟩,⟨Z3246,(R Z7140 u99 99),Z3246,Z3246⟩⟩,⟨⟨Z755,(R Z4568 u36 36),Z755,Z755⟩,⟨(R u27 Z1560 27),(R Z5780 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2681,Z6733,Z2681,Z2681⟩,⟨Z3373,(R Z7271 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3689,Z7477,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1009,Z5086,Z1009,Z1009⟩,⟨(R u37 Z1969 37),(R Z6134 u99 99),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2896,Z6883,Z2896,Z2896⟩⟩,⟨⟨Z501,Z3883,(R (R (R Z7798 u44 44) u104 104) u108 108),Z501⟩,⟨Z1229,(R Z5317 u36 36),Z1229,Z1229⟩,⟨Z2335,Z6325,Z2335,Z2335⟩,⟨(R Z3101 u108 108),(R (R Z7019 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z675,(R Z4332 u36 36),Z675,Z675⟩,⟨(R u27 Z1403 27),Z5572,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2485 u104 104),(R Z6614 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3277,(R (R Z7156 u44 44) u108 108),Z3277,Z3277⟩⟩,⟨⟨Z778,Z4652,Z778,Z778⟩,⟨(R u91 Z1598 91),Z5956,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2708 37),Z6759,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3417,(R (R Z7300 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z300,Z3742,(R Z7656 u99 99),Z300⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5131,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u57 Z2067 57),Z6176,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),(R Z6908 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4124,(R Z7815 u104 104),(R u91 Z544 91)⟩,⟨Z1249,Z5360,Z1249,Z1249⟩,⟨Z2371,(R (R Z6465 u44 44) u108 108),Z2371,Z2371⟩,⟨(R u121 Z3150 121),(R Z7044 u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4424,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u85 Z1487 85),Z5644,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2568,(R (R Z6635 u44 44) u108 108),Z2568,Z2568⟩,⟨Z3301,Z7184,Z3301,Z3301⟩⟩,⟨⟨(R u72 Z811 72),Z4724,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1652,Z6005,Z1652,Z1652⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6786 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3472,(R Z7369 u99 99),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z7395,(R u65 Z26 65)⟩,⟨(R u18 Z901 18),Z4994,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R (R (R Z1867 u98 98) u99 99) u104 104),Z6054,(R (R (R Z1867 u98 98) u99 99) u104 104),(R (R (R Z1867 u98 98) u99 99) u104 104)⟩,⟨Z2824,(R Z6853 u99 99),Z2824,Z2824⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3811,Z7680,(R (R u72 Z403 72) u104 104)⟩,⟨Z1148,Z5191,Z1148,Z1148⟩,⟨Z2170,Z6245,Z2170,Z2170⟩,⟨(R u121 Z2973 121),Z6941,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z592,Z4212,Z7843,Z592⟩,⟨(R u27 Z1365 27),(R Z5454 u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2418,(R (R (R Z6576 u44 44) u99 99) u108 108),Z2418,Z2418⟩,⟨(R Z3208 u94 94),Z7081,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z732,Z4520,Z732,Z732⟩,⟨(R u30 Z1518 30),Z5730,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2646 u99 99),Z6713,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3326,(R (R (R Z7258 u44 44) u99 99) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z113,Z3633,(R Z7465 u104 104),Z113⟩,⟨(R u18 Z990 18),Z5062,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 Z1899 101),Z6084,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2853,Z6871,Z2853,Z2853⟩⟩,⟨⟨Z471,Z3860,(R Z7784 u99 99),Z471⟩,⟨(R u85 Z1189 85),Z5245,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z2290 37),Z6282,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7007 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z644,Z4280,Z644,Z644⟩,⟨(R u91 Z1390 91),Z5526,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2449,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2449,Z2449⟩,⟨Z3259,(R Z7144 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z761,(R Z4584 u36 36),Z761,Z761⟩,⟨(R u27 Z1570 27),(R Z5819 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2689,Z6742,Z2689,Z2689⟩,⟨Z3380,(R (R Z7275 u44 44) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3694,Z7481,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1034,(R Z5098 u56 56),Z1034,Z1034⟩,⟨(R u37 Z1973 37),(R Z6139 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2906 u104 104),(R Z6892 u99 99),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z508,Z3891,(R (R (R Z7802 u44 44) u104 104) u108 108),Z508⟩,⟨(R u72 Z1235 72),Z5328,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2348,Z6337,Z2348,Z2348⟩,⟨(R u57 Z3106 57),Z7023,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u30 Z679 30),Z4348,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1423 91),Z5591,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2490 57),(R Z6620 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3288 u56 56),Z7160,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z789,Z4672,Z789,Z789⟩,⟨(R u30 Z1617 30),Z5965,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u101 Z2732 101),Z6763,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3433,(R Z7335 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z326,Z3747,(R Z7662 u104 104),Z326⟩,⟨Z1095,Z5135,Z1095,Z1095⟩,⟨(R u121 Z2106 121),(R Z6201 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),Z6912,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4144,(R (R Z7819 u44 44) u108 108),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5374 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2378,Z6469,Z2378,Z2378⟩,⟨Z3172,Z7049,Z3172,Z3172⟩⟩,⟨⟨Z702,Z4444,Z702,Z702⟩,⟨(R u30 Z1502 30),(R (R Z5668 u36 36) u56 56),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z6640 u44 44) u108 108),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3305,(R Z7194 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u72 Z817 72),Z4908,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R Z1656 u94 94),Z6016,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2781,Z6790,Z2781,Z2781⟩,⟨Z3489,(R Z7373 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3593,Z7432,(R u65 Z33 65)⟩,⟨(R u18 (R Z908 u2 2) 18),Z4999,(R u18 (R Z908 u2 2) 18),(R u18 (R Z908 u2 2) 18)⟩,⟨(R u37 Z1880 37),(R Z6068 u99 99),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2830 u56 56),(R Z6857 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3817,(R (R Z7772 u99 99) u104 104),(R u1 Z408 1)⟩,⟨Z1157,(R Z5198 u36 36),Z1157,Z1157⟩,⟨(R Z2194 u44 44),(R Z6258 u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2977 121),Z6945,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z612,Z4228,Z612,Z612⟩,⟨(R u27 Z1377 27),Z5463,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2430,(R Z6581 u99 99),Z2430,Z2430⟩,⟨Z3219,Z7112,Z3219,Z3219⟩⟩,⟨⟨Z739,Z4536,Z739,Z739⟩,⟨(R u30 Z1522 30),(R Z5748 u56 56),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2656,(R Z6723 u104 104),Z2656,Z2656⟩,⟨Z3343,(R Z7263 u99 99),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R (R Z7469 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u18 Z1000 18),Z5072,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1940 101),Z6094,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2857,Z6875,Z2857,Z2857⟩⟩,⟨⟨(R Z480 u2 2),Z3864,(R Z7788 u99 99),(R Z480 u2 2)⟩,⟨Z1201,Z5261,Z1201,Z1201⟩,⟨(R u101 Z2310 101),Z6301,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3073 u44 44),(R Z7011 u104 104),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R Z666 u69 69),Z4304,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1394,(R Z5542 u36 36),Z1394,Z1394⟩,⟨(R Z2458 u44 44),(R Z6606 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3264,(R Z7148 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z770,(R Z4608 u56 56),Z770,Z770⟩,⟨(R u91 Z1584 91),(R Z5849 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2693,Z6746,Z2693,Z2693⟩,⟨Z3386,Z7283,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3713,Z7485,(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R Z1039 u82 82),Z5115,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z2000 101),(R (R Z6143 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2917 57),Z6896,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4076,(R Z7806 u104 104),(R u27 Z515 27)⟩,⟨(R u72 Z1239 72),Z5346,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2354 u38 38),Z6345,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3123 57),Z7028,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u30 Z683 30),Z4368,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1427 91),Z5595,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2537,(R Z6625 u104 104),Z2537,Z2537⟩,⟨Z3293,Z7164,Z3293,Z3293⟩⟩,⟨⟨(R Z798 u8 8),Z4688,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1626,Z5982,Z1626,Z1626⟩,⟨(R u101 Z2740 101),Z6773,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3441,Z7341,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u72 Z380 72),Z3757,(R (R Z7667 u44 44) u108 108),(R u72 Z380 72)⟩,⟨(R u30 Z1109 30),Z5146,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u34 Z2126 34),(R (R Z6206 u44 44) u108 108),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2940 121),Z6920,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,Z4160,(R (R Z7823 u44 44) u108 108),Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5378 u36 36) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,Z6480,Z2382,Z2382⟩,⟨(R u30 Z3178 30),Z7056,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z710,Z4464,Z710,Z710⟩,⟨(R u30 Z1506 30),Z5692,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2594,(R (R Z6646 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3309,Z7198,Z3309,Z3309⟩⟩,⟨⟨(R u72 Z821 72),(R Z4917 u56 56),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6023,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2795,(R Z6821 u104 104),Z2795,Z2795⟩,⟨Z3510,(R (R Z7377 u44 44) u108 108),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R (R Z7382 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4965,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1782,Z6035,Z1782,Z1782⟩,⟨Z2803,Z6826,Z2803,Z2803⟩⟩,⟨⟨(R u72 Z387 72),Z3784,(R (R Z7672 u44 44) u108 108),(R u72 Z387 72)⟩,⟨(R u18 Z1114 18),Z5178,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z2150,Z6217,Z2150,Z2150⟩,⟨(R u57 Z2947 57),Z6927,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z577,Z4180,(R (R Z7828 u44 44) u108 108),Z577⟩,⟨(R u30 (R u18 Z1325 18) 30),Z5402,(R u30 (R u18 Z1325 18) 30),(R u30 (R u18 Z1325 18) 30)⟩,⟨Z2395,Z6489,Z2395,Z2395⟩,⟨Z3195,Z7064,Z3195,Z3195⟩⟩,⟨⟨(R Z721 u94 94),Z4488,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1511 30),Z5700,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2618,Z6663,Z2618,Z2618⟩,⟨Z3314,(R (R Z7231 u44 44) u108 108),Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z88,Z3604,(R Z7458 u99 99),Z88⟩,⟨(R u27 Z954 27),Z5041,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1890 101),(R (R Z6074 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2837,(R Z6862 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z434 65),Z3833,(R (R (R Z7777 u44 44) u99 99) u108 108),(R u65 Z434 65)⟩,⟨(R Z1170 u21 21),Z5221,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2221 u99 99) u108 108),(R (R Z6266 u44 44) u108 108),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2982 121),Z6978,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z618,Z4248,Z618,Z618⟩,⟨(R u91 Z1382 91),Z5494,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2435,(R Z6593 u99 99),Z2435,Z2435⟩,⟨Z3236,(R (R Z7137 u99 99) u104 104),Z3236,Z3236⟩⟩,⟨⟨Z751,(R Z4556 u36 36),Z751,Z751⟩,⟨Z1553,(R Z5774 u36 36),Z1553,Z1553⟩,⟨Z2677,Z6730,Z2677,Z2677⟩,⟨Z3357,(R Z7268 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3661,Z7474,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u18 Z1005 18),Z5082,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u37 Z1960 37),Z6109,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2890,Z6880,Z2890,Z2890⟩⟩,⟨⟨Z497,Z3876,(R Z7795 u99 99),Z497⟩,⟨(R (R Z1224 u8 8) u56 56),Z5301,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2320 101),(R Z6320 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3089,(R (R Z7016 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z672,Z4324,Z672,Z672⟩,⟨(R u27 Z1400 27),(R Z5550 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2477,(R Z6611 u104 104),Z2477,Z2477⟩,⟨Z3271,(R (R Z7153 u44 44) u108 108),Z3271,Z3271⟩⟩,⟨⟨Z775,(R Z4636 u56 56),Z775,Z775⟩,⟨(R u91 Z1592 91),Z5953,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2700,(R Z6756 u104 104),Z2700,Z2700⟩,⟨Z3410,Z7290,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3721,(R (R (R Z7653 u44 44) u99 99) u108 108),(R u72 Z287 72)⟩,⟨(R u85 Z1073 85),(R Z5123 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6158,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),Z6901,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4100,(R Z7811 u104 104),(R u27 Z531 27)⟩,⟨Z1245,Z5356,Z1245,Z1245⟩,⟨Z2365,(R Z6461 u104 104),Z2365,Z2365⟩,⟨(R u121 Z3142 121),Z7034,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4408 u56 56),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1450 30),(R (R Z5613 u36 36) u56 56),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u34 (R u18 Z2557 18) 34),(R (R Z6630 u44 44) u108 108),(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,⟨Z3298,(R Z7180 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z806,(R Z4712 u56 56),Z806,Z806⟩,⟨Z1649,(R Z6000 u104 104),Z1649,Z1649⟩,⟨Z2758,Z6781,Z2758,Z2758⟩,⟨Z3465,(R Z7366 u99 99),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,Z7389,(R u65 Z22 65)⟩,⟨(R u18 Z894 18),Z4985,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R Z1791 u33 33),Z6041,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2817,(R Z6850 u99 99),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z396 72),Z3792,Z7676,(R u72 Z396 72)⟩,⟨(R u85 Z1131 85),Z5185,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6228,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2951 57),(R Z6938 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z588 u44 44),Z4196,Z7833,(R Z588 u44 44)⟩,⟨(R Z1357 u82 82),Z5442,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2406,(R (R Z6572 u99 99) u104 104),Z2406,Z2406⟩,⟨Z3205,(R (R Z7075 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z728,Z4508,Z728,Z728⟩,⟨(R u30 Z1515 30),(R Z5711 u36 36),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2641 u99 99),Z6678,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3319,Z7235,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R Z7462 u104 104),(R u1 Z100 1)⟩,⟨(R u91 Z977 91),Z5057,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),Z6080,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2843,(R (R Z6867 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z455,Z3854,(R (R (R Z7781 u44 44) u99 99) u108 108),Z455⟩,⟨Z1184,Z5242,Z1184,Z1184⟩,⟨(R u37 Z2281 37),Z6273,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7004 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z640,Z4268,Z640,Z640⟩,⟨(R u91 Z1387 91),(R Z5505 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2443,(R Z6598 u99 99),Z2443,Z2443⟩,⟨Z3247,(R Z7141 u99 99),Z3247,Z3247⟩⟩,⟨⟨Z757,(R Z4572 u36 36),Z757,Z757⟩,⟨(R u27 Z1564 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2684,Z6736,Z2684,Z2684⟩,⟨Z3375,(R (R Z7272 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3690,Z7478,(R u72 Z185 72)⟩,⟨Z1014,Z5093,Z1014,Z1014⟩,⟨(R u37 Z1970 37),(R Z6136 u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2898,Z6884,Z2898,Z2898⟩⟩,⟨⟨Z504,Z3885,(R (R (R Z7799 u44 44) u104 104) u108 108),Z504⟩,⟨(R u72 Z1230 72),Z5320,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2341,Z6328,Z2341,Z2341⟩,⟨(R Z3102 u108 108),(R (R Z7020 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z676,Z4336,Z676,Z676⟩,⟨(R u27 Z1404 27),Z5579,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6617 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3280,(R (R Z7157 u44 44) u108 108),Z3280,Z3280⟩⟩,⟨⟨Z781,(R Z4660 u56 56),Z781,Z781⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨(R u37 Z2712 37),Z6760,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3420,Z7301,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3743,(R Z7658 u99 99),(R Z322 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5132,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u57 Z2074 57),Z6185,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2933 121),(R Z6909 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4128,(R Z7816 u104 104),(R u91 Z546 91)⟩,⟨Z1254,Z5361,Z1254,Z1254⟩,⟨Z2374,(R (R Z6466 u44 44) u108 108),Z2374,Z2374⟩,⟨Z3155,(R Z7045 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z698,Z4428,Z698,Z698⟩,⟨(R u85 Z1493 85),(R Z5649 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2578,(R (R Z6636 u44 44) u108 108),Z2578,Z2578⟩,⟨Z3302,Z7185,Z3302,Z3302⟩⟩,⟨⟨(R u72 Z812 72),Z4728,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R Z1653 u94 94),Z6010,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6787,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3473,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R Z7426 u104 104),(R u65 Z27 65)⟩,⟨(R u18 (R Z904 u2 2) 18),Z4995,(R u18 (R Z904 u2 2) 18),(R u18 (R Z904 u2 2) 18)⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),Z6056,(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩,⟨Z2826,(R Z6854 u99 99),Z2826,Z2826⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3813,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),(R (R u72 Z404 72) u104 104)⟩,⟨Z1154,Z5192,Z1154,Z1154⟩,⟨Z2181,Z6247,Z2181,Z2181⟩,⟨(R u121 Z2974 121),Z6942,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z602,(R Z4216 u36 36),Z7844,Z602⟩,⟨(R u27 Z1368 27),Z5457,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2420,(R Z6577 u99 99),Z2420,Z2420⟩,⟨(R Z3209 u94 94),(R Z7109 u99 99),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z733,Z4524,Z733,Z733⟩,⟨(R u30 Z1519 30),(R Z5734 u56 56),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2647,Z6716,Z2647,Z2647⟩,⟨Z3327,(R Z7260 u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R Z7466 u104 104),(R u65 Z115 65)⟩,⟨(R u18 Z992 18),Z5067,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1901 101),Z6085,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2854,Z6872,Z2854,Z2854⟩⟩,⟨⟨Z472,Z3861,(R Z7785 u99 99),Z472⟩,⟨(R u85 Z1190 85),Z5252,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2291 37),Z6284,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7008 u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z647,Z4288,Z647,Z647⟩,⟨(R u91 Z1391 91),Z5529,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2450,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2450,Z2450⟩,⟨Z3260,(R (R (R Z7145 u44 44) u104 104) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z764,(R Z4588 u36 36),Z764,Z764⟩,⟨(R u27 Z1571 27),Z5829,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2690,Z6743,Z2690,Z2690⟩,⟨Z3382,(R (R Z7276 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3696,Z7482,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1036 u82 82),Z5101,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1974 37),(R Z6140 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2909 u104 104),(R Z6893 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z509,Z4052,(R Z7803 u104 104),Z509⟩,⟨Z1236,(R Z5330 u36 36),Z1236,Z1236⟩,⟨(R Z2350 u38 38),Z6339,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),Z7024,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z680,(R Z4356 u56 56),Z680,Z680⟩,⟨(R u91 Z1424 91),Z5592,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2499 57),(R Z6621 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3289 u56 56),Z7161,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z790,Z4676,Z790,Z790⟩,⟨(R u30 Z1620 30),Z5966,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u101 Z2734 101),Z6767,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3434,(R (R Z7336 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3749,(R Z7663 u104 104),(R u72 Z334 72)⟩,⟨(R u30 (R u18 Z1106 18) 30),Z5140,(R u30 (R u18 Z1106 18) 30),(R u30 (R u18 Z1106 18) 30)⟩,⟨Z2112,(R Z6202 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2937 121),Z6913,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4148,(R (R Z7820 u44 44) u108 108),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5375 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2379,Z6473,Z2379,Z2379⟩,⟨(R u30 Z3173 30),Z7050,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z704,Z4448,Z704,Z704⟩,⟨(R u30 Z1503 30),(R Z5669 u36 36),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z6642 u44 44) u108 108),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3306,(R (R Z7195 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u72 Z818 72),Z4909,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1657,Z6018,Z1657,Z1657⟩,⟨Z2790,Z6791,Z2790,Z2790⟩,⟨Z3491,(R Z7374 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3598,(R (R Z7453 u99 99) u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨(R u18 (R Z909 u2 2) 18),Z5000,(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R u37 Z1881 37),(R Z6070 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2831 u56 56),(R Z6858 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3818,(R (R Z7773 u99 99) u104 104),(R u1 Z411 1)⟩,⟨Z1158,Z5203,Z1158,Z1158⟩,⟨(R Z2195 u44 44),(R Z6260 u99 99),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2978 121),(R Z6973 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4232,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1378 91),(R Z5467 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2431,(R Z6582 u99 99),Z2431,Z2431⟩,⟨Z3220,Z7113,Z3220,Z3220⟩⟩,⟨⟨Z742,(R Z4540 u56 56),Z742,Z742⟩,⟨(R u30 Z1523 30),(R Z5749 u56 56),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2662,(R (R Z6724 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3351,(R Z7264 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R (R Z7470 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u18 Z1001 18),Z5074,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1941 101),Z6095,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2858,Z6876,Z2858,Z2858⟩⟩,⟨⟨(R Z481 u2 2),Z3866,(R Z7789 u99 99),(R Z481 u2 2)⟩,⟨Z1202,(R Z5264 u56 56),Z1202,Z1202⟩,⟨(R u101 Z2311 101),(R Z6313 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3074,(R Z7012 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R Z668 u69 69),Z4308,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1396 27),(R Z5543 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2460 u44 44),(R Z6607 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3265,(R Z7149 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z771,Z4612,Z771,Z771⟩,⟨(R u91 Z1585 91),Z5854,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2695,Z6747,Z2695,Z2695⟩,⟨Z3388,Z7284,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3715,Z7486,(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1040,Z5116,Z1040,Z1040⟩,⟨(R (R Z2009 u99 99) u104 104),(R (R Z6144 u44 44) u108 108),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u57 Z2918 57),Z6897,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4080,(R Z7807 u104 104),(R u27 Z518 27)⟩,⟨(R u72 Z1241 72),Z5347,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2355 u38 38),(R Z6457 u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3132 121),Z7029,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z684,Z4380,Z684,Z684⟩,⟨(R u91 Z1428 91),Z5596,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2541,(R Z6626 u104 104),Z2541,Z2541⟩,⟨Z3294,Z7165,Z3294,Z3294⟩⟩,⟨⟨(R Z799 u8 8),Z4692,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1631,(R Z5993 u99 99),Z1631,Z1631⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6774,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3443,(R (R Z7362 u99 99) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u72 Z381 72),Z3758,(R (R Z7668 u44 44) u108 108),(R u72 Z381 72)⟩,⟨(R u30 Z1110 30),Z5147,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u34 Z2134 34),(R (R Z6208 u44 44) u108 108),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2943 121),(R Z6923 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z565,Z4164,(R (R Z7824 u44 44) u108 108),Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5379 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2386,Z6482,Z2386,Z2386⟩,⟨Z3179,(R Z7059 u99 99),Z3179,Z3179⟩⟩,⟨⟨Z712,Z4468,Z712,Z712⟩,⟨(R u30 Z1507 30),Z5693,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2600,(R (R Z6651 u44 44) u108 108),Z2600,Z2600⟩,⟨Z3310,Z7200,Z3310,Z3310⟩⟩,⟨⟨(R u72 Z823 72),Z4919,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6025,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2797,(R (R Z6822 u44 44) u108 108),Z2797,Z2797⟩,⟨Z3512,(R (R Z7378 u44 44) u108 108),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z7383,(R u1 Z15 1)⟩,⟨(R u18 Z885 18),Z4967,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6036,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2804,Z6827,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z390 72),Z3786,Z7673,(R u72 Z390 72)⟩,⟨(R u30 Z1115 30),Z5180,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2162,Z6218,Z2162,Z2162⟩,⟨(R u57 Z2948 57),Z6928,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z579,Z4184,(R (R Z7829 u44 44) u108 108),Z579⟩,⟨(R (R Z1354 u82 82) u94 94),(R Z5414 u56 56),(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2398,(R (R Z6569 u99 99) u104 104),Z2398,Z2398⟩,⟨Z3196,Z7065,Z3196,Z3196⟩⟩,⟨⟨(R Z723 u94 94),Z4496,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1512 30),(R Z5704 u56 56),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2621,Z6674,Z2621,Z2621⟩,⟨Z3315,Z7232,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R Z7459 u99 99),(R u1 Z89 1)⟩,⟨(R u91 Z967 91),Z5042,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),(R (R Z6075 u44 44) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2839,(R (R Z6863 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z437 65),Z3835,(R (R (R Z7778 u44 44) u99 99) u108 108),(R u65 Z437 65)⟩,⟨(R Z1174 u21 21),(R Z5225 u36 36),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2222 u99 99),(R (R Z6268 u44 44) u108 108),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z2998,(R (R Z7001 u99 99) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z621,Z4252,Z621,Z621⟩,⟨(R u91 Z1383 91),Z5496,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2437,(R Z6594 u99 99),Z2437,Z2437⟩,⟨Z3240,(R (R (R Z7138 u44 44) u99 99) u108 108),Z3240,Z3240⟩⟩,⟨⟨Z752,(R Z4560 u36 36),Z752,Z752⟩,⟨(R u27 Z1554 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2679,Z6731,Z2679,Z2679⟩,⟨Z3359,(R Z7269 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3663,Z7475,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1006,Z5083,Z1006,Z1006⟩,⟨(R u37 Z1961 37),Z6122,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2892,Z6881,Z2892,Z2892⟩⟩,⟨⟨Z498,Z3880,(R Z7796 u99 99),Z498⟩,⟨(R (R Z1225 u8 8) u56 56),Z5305,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2322 101),(R (R Z6321 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3096,(R (R Z7017 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z673,Z4328,Z673,Z673⟩,⟨(R u27 Z1401 27),(R Z5568 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6612 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3274,(R (R Z7154 u44 44) u108 108),Z3274,Z3274⟩⟩,⟨⟨Z776,Z4644,Z776,Z776⟩,⟨(R u91 Z1596 91),Z5954,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2703 37),(R (R Z6757 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3413,(R Z7298 u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),Z3722,(R Z7654 u99 99),(R u72 Z289 72)⟩,⟨(R u85 Z1079 85),Z5124,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6170,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2930 121),Z6902,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z534,(R Z4108 u56 56),(R Z7812 u104 104),Z534⟩,⟨(R u72 Z1246 72),Z5357,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2367,(R Z6462 u104 104),Z2367,Z2367⟩,⟨(R u121 Z3143 121),Z7035,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z689,Z4412,Z689,Z689⟩,⟨(R u30 Z1457 30),Z5637,(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R u34 (R u18 Z2560 18) 34),(R (R Z6633 u44 44) u108 108),(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,⟨Z3299,Z7182,Z3299,Z3299⟩⟩,⟨⟨(R u72 Z808 72),(R Z4716 u56 56),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1650,(R (R Z6001 u44 44) u108 108),Z1650,Z1650⟩,⟨Z2771,(R Z6784 u99 99),Z2771,Z2771⟩,⟨Z3469,(R Z7367 u99 99),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7390,(R u65 Z23 65)⟩,⟨(R u18 Z896 18),Z4986,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),Z6043,(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108)⟩,⟨Z2819,(R Z6851 u99 99),Z2819,Z2819⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3799,Z7678,(R (R u72 Z401 72) u104 104)⟩,⟨Z1137,(R Z5189 u56 56),Z1137,Z1137⟩,⟨(R Z2168 u98 98),Z6229,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2952 57),(R (R Z6939 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4204,Z7836,(R Z589 u44 44)⟩,⟨(R (R Z1358 u82 82) u94 94),(R Z5450 u56 56),(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2414,(R (R (R Z6573 u44 44) u99 99) u108 108),Z2414,Z2414⟩,⟨(R Z3206 u94 94),Z7078,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z729,Z4512,Z729,Z729⟩,⟨(R u30 Z1516 30),(R (R Z5713 u36 36) u56 56),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2642,Z6692,Z2642,Z2642⟩,⟨Z3321,Z7236,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R Z7463 u104 104),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z5060,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z6081,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2847,Z6869,Z2847,Z2847⟩⟩,⟨⟨Z459,Z3858,(R Z7782 u99 99),Z459⟩,⟨(R u85 Z1186 85),(R Z5243 u56 56),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z2284 37),Z6278,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7005 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z642,Z4272,Z642,Z642⟩,⟨(R u91 Z1388 91),Z5508,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2444,(R Z6600 u99 99),Z2444,Z2444⟩,⟨Z3251,(R Z7142 u99 99),Z3251,Z3251⟩⟩,⟨⟨Z758,(R (R Z4576 u36 36) u56 56),Z758,Z758⟩,⟨(R u27 Z1565 27),(R (R Z5784 u36 36) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2685,(R Z6740 u104 104),Z2685,Z2685⟩,⟨Z3376,(R (R Z7273 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3691,Z7479,(R u72 Z186 72)⟩,⟨Z1022,Z5095,Z1022,Z1022⟩,⟨(R u37 Z1971 37),(R Z6137 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2900,Z6886,Z2900,Z2900⟩⟩,⟨⟨Z506,Z3887,(R (R (R Z7800 u44 44) u104 104) u108 108),Z506⟩,⟨(R u72 Z1233 72),Z5321,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2342,Z6333,Z2342,Z2342⟩,⟨(R Z3103 u108 108),(R (R Z7021 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u30 Z677 30),Z4340,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1421 91),(R Z5583 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6618 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3283,Z7158,Z3283,Z3283⟩⟩,⟨⟨Z784,Z4664,Z784,Z784⟩,⟨(R u30 Z1608 30),Z5961,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u37 Z2714 37),Z6761,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3425,Z7304,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3745,(R (R (R Z7660 u44 44) u104 104) u108 108),(R Z323 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5133,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u57 Z2076 57),Z6188,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2934 121),(R (R Z6910 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4132,(R Z7817 u104 104),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5363 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2376,(R (R Z6467 u44 44) u108 108),Z2376,Z2376⟩,⟨Z3158,(R (R Z7046 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z699,(R Z4432 u36 36),Z699,Z699⟩,⟨(R Z1496 u94 94),Z5650,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2588 u98 98),(R (R Z6637 u44 44) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3303,Z7186,Z3303,Z3303⟩⟩,⟨⟨(R u72 Z814 72),Z4732,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R Z1654 u94 94),Z6013,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2778 u38 38),Z6788,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3475,(R Z7371 u104 104),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R (R Z7427 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u18 (R Z906 u2 2) 18),Z4996,(R u18 (R Z906 u2 2) 18),(R u18 (R Z906 u2 2) 18)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6066 u99 99),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R Z2827 u56 56),(R Z6855 u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3814,(R (R Z7770 u99 99) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨Z1155,Z5195,Z1155,Z1155⟩,⟨Z2188,Z6248,Z2188,Z2188⟩,⟨(R u121 Z2975 121),Z6943,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z603,Z4220,Z7845,Z603⟩,⟨(R u27 Z1369 27),(R Z5460 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2424,(R Z6578 u99 99),Z2424,Z2424⟩,⟨(R Z3210 u94 94),(R Z7110 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z734,Z4528,Z734,Z734⟩,⟨(R u30 Z1520 30),Z5737,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2649,Z6719,Z2649,Z2649⟩,⟨Z3337,(R Z7261 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R Z7467 u104 104),(R u65 Z116 65)⟩,⟨Z995,(R Z5069 u56 56),Z995,Z995⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6087,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2855,Z6873,Z2855,Z2855⟩⟩,⟨⟨Z475,Z3862,(R Z7786 u99 99),Z475⟩,⟨Z1194,Z5253,Z1194,Z1194⟩,⟨(R u101 Z2304 101),Z6285,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z660,Z4292,Z660,Z660⟩,⟨(R u91 Z1392 91),(R Z5532 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2451,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2451,Z2451⟩,⟨Z3262,(R Z7146 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z765,Z4596,Z765,Z765⟩,⟨(R u27 Z1572 27),(R Z5847 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2691,Z6744,Z2691,Z2691⟩,⟨Z3384,(R (R Z7277 u44 44) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3707,Z7483,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1037 u82 82),Z5102,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1998 101),(R (R Z6141 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2910 u104 104),(R (R Z6894 u44 44) u108 108),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z510,Z4056,(R Z7804 u104 104),Z510⟩,⟨(R u72 Z1237 72),Z5340,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2351 u38 38),Z6341,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3117 57),Z7025,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u30 Z681 30),Z4360,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1425 91),Z5593,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2516 121),(R Z6622 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3291,Z7162,Z3291,Z3291⟩⟩,⟨⟨Z793,(R Z4680 u56 56),Z793,Z793⟩,⟨(R u30 Z1621 30),Z5968,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6770 u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3437,Z7339,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3750,(R Z7664 u104 104),(R u72 Z335 72)⟩,⟨(R u18 Z1107 18),Z5143,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨Z2117,(R Z6204 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2938 121),Z6914,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4152 u36 36),(R (R Z7821 u44 44) u108 108),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5376 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2380,Z6476,Z2380,Z2380⟩,⟨(R u30 Z3174 30),Z7051,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z706,(R Z4456 u56 56),Z706,Z706⟩,⟨(R u30 Z1504 30),Z5688,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z6644 u44 44) u108 108),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3307,Z7196,Z3307,Z3307⟩⟩,⟨⟨Z819,Z4913,Z819,Z819⟩,⟨(R Z1658 u94 94),Z6021,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2792,Z6792,Z2792,Z2792⟩,⟨Z3493,(R Z7375 u104 104),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3599,(R (R (R Z7454 u44 44) u99 99) u108 108),(R u65 Z62 65)⟩,⟨Z936,Z5021,Z936,Z936⟩,⟨(R u37 Z1885 37),(R Z6071 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2833,(R Z6859 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u1 Z417 1),Z3823,(R (R Z7774 u99 99) u104 104),(R u1 Z417 1)⟩,⟨Z1167,Z5211,Z1167,Z1167⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z6261 u104 104),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2979 121),(R Z6974 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4236,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1379 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2432,(R Z6585 u99 99),Z2432,Z2432⟩,⟨Z3232,Z7114,Z3232,Z3232⟩⟩,⟨⟨Z744,Z4544,Z744,Z744⟩,⟨(R u30 Z1524 30),(R (R Z5757 u36 36) u56 56),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6727,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3352,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3644,(R (R Z7471 u44 44) u108 108),(R Z139 u99 99)⟩,⟨(R u18 Z1002 18),Z5075,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6102,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2886,Z6877,Z2886,Z2886⟩⟩,⟨⟨(R Z483 u2 2),Z3868,(R Z7790 u99 99),(R Z483 u2 2)⟩,⟨Z1206,(R (R Z5273 u36 36) u56 56),Z1206,Z1206⟩,⟨(R u101 Z2313 101),(R Z6317 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3075 u44 44),(R Z7013 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z669 u69 69),Z4312,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5544 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2464,(R Z6608 u104 104),Z2464,Z2464⟩,⟨Z3267,(R Z7150 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z772,Z4616,Z772,Z772⟩,⟨(R u91 Z1586 91),(R Z5858 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2696,Z6748,Z2696,Z2696⟩,⟨Z3390,Z7285,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3716,Z7487,(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1041 u82 82),Z5119,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6153,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2925 57),Z6898,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4084 u36 36),(R Z7808 u104 104),(R u27 Z522 27)⟩,⟨Z1242,(R Z5348 u56 56),Z1242,Z1242⟩,⟨Z2358,(R Z6458 u99 99),Z2358,Z2358⟩,⟨(R u121 Z3136 121),Z7030,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u30 Z685 30),(R Z4384 u36 36),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1429 91),Z5601,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u34 (R u18 Z2551 18) 34),(R Z6627 u104 104),(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨Z3295,Z7166,Z3295,Z3295⟩⟩,⟨⟨(R Z801 u8 8),(R Z4696 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1640,(R Z5994 u99 99),Z1640,Z1640⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6775,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3446,(R (R (R Z7363 u44 44) u99 99) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u72 Z382 72),Z3760,(R (R Z7669 u44 44) u108 108),(R u72 Z382 72)⟩,⟨Z1111,(R (R Z5153 u36 36) u56 56),Z1111,Z1111⟩,⟨(R u34 Z2135 34),Z6209,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2944 121),(R Z6924 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z566,Z4168,(R (R Z7825 u44 44) u108 108),Z566⟩,⟨Z1307,(R Z5380 u36 36),Z1307,Z1307⟩,⟨Z2388,Z6484,Z2388,Z2388⟩,⟨Z3186,(R Z7060 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z715,Z4472,Z715,Z715⟩,⟨(R u30 Z1508 30),(R Z5694 u56 56),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2604,Z6654,Z2604,Z2604⟩,⟨Z3311,Z7201,Z3311,Z3311⟩⟩,⟨⟨Z826,Z4937,Z826,Z826⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z6030,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2800,Z6823,Z2800,Z2800⟩,⟨Z3539,(R (R Z7379 u44 44) u108 108),Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33198 ok33198)
