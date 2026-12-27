import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s32794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 139649520484396) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862567457) (lf 806241099852414990) (lf 70922862567457) (lf 70922862567457)) (node (lf 13429734148749317144620) (lf 5903651735997144842254) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1206980094170578948) (lf 3473779) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130303739076749) (lf 8265105198911463276568) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101190345) (lf 792723702357032996) (lf 15101190345) (lf 15101190345)) (node (lf 2023669) (lf 7231970438291049119770) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 1116999921246863400) (lf 1269787) (lf 1269787)) (node (lf 11363716797751741530148) (lf 9150548925446248644652) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16980336797) (lf 1153057309192093790) (lf 16980336797) (lf 16980336797)) (node (lf 70926889607277) (lf 8191201142220318539824) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 18144022470681) (lf 1117015865977405536) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504365) (lf 9372063014101892137072) (lf 33539064504365) (lf 33539064504365)) (node (lf 125909316706469) (lf 8191237149027105013768) (lf 125909316706469) (lf 125909316706469)) (lf 141304224751841))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 11342749833) (lf 123157785346106) (lf 11342749833) (lf 11342749833)) (node (lf 141300197630113) (lf 1153019920428040206) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826572574823) (lf 9445453619753585475598) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745419407) (lf 9150593952646429409308) (lf 11745419407) (lf 11745419407)) (node (lf 1744981) (lf 846773490995847216) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 6936714450018637217824) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236557) (lf 1135014320159031342) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564851) (lf 9297996781644673400884) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 8707493781512778776584) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527037) (lf 9445615774628938547260) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123705863954585) (lf 1144052856904466556) (lf 123705863954585) (lf 123705863954585)) (node (lf 95509714830349899516968988) (lf 806232303356608520) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040911075) (lf 8190993956846249820172) (lf 16040911075) (lf 16040911075)) (lf 3326211))) (node (node (node (lf 13221798021) (lf 3162463) (lf 13221798021) (lf 13221798021)) (node (lf 128655344124076) (lf 123159530176596) (lf 128655344124076) (lf 128655344124076)) (node (lf 1026930679425286276) (lf 1112518860668239898) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855513644349823500462) (lf 8781496933888400261134) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295474329) (lf 14362894422) (lf 14295474329) (lf 14295474329)) (node (lf 11216124826914795126824) (lf 9297942731852075089960) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1108007568553951382) (lf 1153018270220443696) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547861) (lf 9445579730438756728864) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805813389) (lf 1080971125435793466) (lf 10805813389) (lf 10805813389)) (node (lf 4362543129) (lf 9298185939426093072448) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 6936669400828223897608) (lf 1843297) (lf 1843297)) (lf 2105473)) (node (node (lf 29140078370853) (lf 92369446043676) (lf 29140078370853) (lf 29140078370853)) (node (lf 103915996946589) (lf 1071955126732570632) (lf 103915996946589) (lf 103915996946589)) (node (lf 15369576617) (lf 8191075021639542636556) (lf 15369576617) (lf 15369576617)) (lf 3211535))) (node (node (node (lf 1188972292462395396) (lf 3178861) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11879686285) (lf 139654620758136) (lf 11879686285) (lf 11879686285)) (node (lf 1925315) (lf 882793492458659872) (lf 1925315) (lf 1925315)) (node (lf 17248952559) (lf 8191075029336124031002) (lf 17248952559) (lf 17248952559))) (node (node (lf 10268893319) (lf 1026927927893983260) (lf 10268893319) (lf 10268893319)) (node (lf 1080969475564880044) (lf 9150548923247225389096) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376087579) (lf 999906881429028932) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 9445525689442251440164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357582479) (lf 123158725681248) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 1144037464077221984) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 7231862342004387381256) (lf 15772459235) (lf 15772459235)) (lf 70926889394241)) (node (node (lf 6641602578041397330052) (lf 94569274638376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341883) (lf 999897532962947084) (lf 8523341883) (lf 8523341883)) (node (lf 15906726115) (lf 9445525676248111906828) (lf 15906726115) (lf 15906726115)) (lf 3195173)))) (node (node (node (node (lf 9518673074317735018500) (lf 3359035) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 10920724719606218129416) (lf 13423198254) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 96718788228421268288241712) (lf 1112492471583473678) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104396091627) (lf 7231817309306648477710) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95118293049477) (lf 3408249) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189316623) (lf 9150593950447406153752) (lf 26941189316623) (lf 26941189316623)) (node (lf 131956429406408) (lf 882795691481915428) (lf 131956429406408) (lf 131956429406408)) (node (lf 2007219) (lf 9445579727140221845530) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 878307491996762156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058213) (lf 7084360467899201519662) (lf 12685058213) (lf 12685058213)) (node (lf 16980287645) (lf 1153051258992459884) (lf 16980287645) (lf 16980287645)) (node (lf 17249050875) (lf 8191237171017337569328) (lf 17249050875) (lf 17249050875))) (node (node (lf 53328528793625) (lf 1117018065000661092) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221977645) (lf 135800423866400) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547845) (lf 8707863076682223829000) (lf 16443547845) (lf 16443547845)) (lf 141304224555201))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 12416524425) (lf 126456722931776) (lf 12416524425) (lf 12416524425)) (node (lf 9445602264933595480224) (lf 1112477079225761818) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 110620845065368920025317422) (lf 8707601871202370748430) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 113261375897743) (lf 3309953) (lf 113261375897743) (lf 113261375897743)) (node (lf 16040452239) (lf 9372062967922403770396) (lf 16040452239) (lf 16040452239)) (node (lf 1745107) (lf 882803945067020336) (lf 1745107) (lf 1745107)) (node (lf 8389566549) (lf 8781388857392947822624) (lf 8389566549) (lf 8389566549))) (node (node (lf 1279055281669775386) (lf 954870335466537012) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 1564823) (lf 963880283500363828) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664121374) (lf 5903597689503081414664) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089087) (lf 8781713131959281877052) (lf 2089087) (lf 2089087))) (node (node (lf 1008894837821505688) (lf 94568200896536) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139101174472891) (lf 806241099449761800) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023721) (lf 5903651734897633214476) (lf 15504023721) (lf 15504023721)) (lf 3211529))) (node (node (node (lf 1543626759) (lf 3293535) (lf 1543626759) (lf 1543626759)) (node (lf 33538393350181) (lf 136353804124246) (lf 33538393350181) (lf 33538393350181)) (node (lf 179227241136134) (lf 1153057304628690970) (lf 179227241136134) (lf 179227241136134)) (node (lf 1974385) (lf 8781532962685419290638) (lf 1974385) (lf 1974385))) (node (node (lf 954848893111255172) (lf 16107724912) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 106114751783085) (lf 7084387486198430908456) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120885333) (lf 1112496872717058108) (lf 8120885333) (lf 8120885333)) (node (lf 991351) (lf 9445615759235775758368) (lf 991351) (lf 991351))) (node (node (lf 1548445) (lf 109964250579008) (lf 1548445) (lf 1548445)) (node (lf 8120639513) (lf 9372026958916594040896) (lf 8120639513) (lf 8120639513)) (node (lf 8657838113) (lf 8781343808202534502408) (lf 8657838113) (lf 8657838113)) (lf 70927023841345)) (node (node (lf 55528894341157) (lf 117658213859356) (lf 55528894341157) (lf 55528894341157)) (node (lf 7084401006900703232156) (lf 806222408020246540) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16711753897) (lf 6493992581253686394892) (lf 16711753897) (lf 16711753897)) (lf 3326223))) (node (node (node (lf 110512261111943) (lf 3309933) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906218149) (lf 9150359763266782461976) (lf 15906218149) (lf 15906218149)) (node (lf 778319) (lf 1112511164489383968) (lf 778319) (lf 778319)) (node (lf 16175177905) (lf 6936714446720102334490) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671546503) (lf 878307491057238046) (lf 10671546503) (lf 10671546503)) (node (lf 434227) (lf 7084360466799689891884) (lf 434227) (lf 434227)) (node (lf 2056411) (lf 1112518863486812228) (lf 2056411) (lf 2056411)) (node (lf 8523833435) (lf 8781496945983028166692) (lf 8523833435) (lf 8523833435))) (node (node (lf 87421577519247) (lf 136352865214584) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001528627387) (lf 9150548947436481200212) (lf 138001528627387) (lf 138001528627387)) (node (lf 59930162520133) (lf 9445471630853560107016) (lf 59930162520133) (lf 59930162520133)) (lf 70926084087873)) (node (node (lf 8412526040113556504708) (lf 13423149096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 1071933684510515212) (lf 12953575599) (lf 12953575599)) (node (lf 16846282987) (lf 8781496932788888633356) (lf 16846282987) (lf 16846282987)) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 126455514972206) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691323553) (lf 999897533097164814) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104396091565) (lf 9445426598155821203470) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11544002701) (lf 3539321) (lf 11544002701) (lf 11544002701)) (node (lf 12819243183) (lf 9150666008041444212760) (lf 12819243183) (lf 12819243183)) (node (lf 16107962568) (lf 999889283538378788) (lf 16107962568) (lf 16107962568)) (node (lf 2056419) (lf 9445615755937240875034) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 1080971124496269356) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 9150422825756193669166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138553096568988) (lf 5239505895649074839560) (lf 138553096568988) (lf 138553096568988)) (node (lf 16980598973) (lf 8707863098672456384560) (lf 16980598973) (lf 16980598973))) (node (node (lf 10625756950164884652056) (lf 1117019164512288870) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311901) (lf 806221308240166920) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081079461) (lf 9445795890026731372552) (lf 134706081079461) (lf 134706081079461)) (lf 9482770506747171569856))) (node (node (node (lf 1122437) (lf 3260743) (lf 1122437) (lf 1122437)) (node (lf 12550774947) (lf 139650862661696) (lf 12550774947) (lf 12550774947)) (node (lf 1728707) (lf 792718200235491354) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 7231916388498450808846) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269907) (lf 13087604776) (lf 1269907) (lf 1269907)) (node (lf 62125695688749) (lf 8264916051025648255006) (lf 62125695688749) (lf 62125695688749)) (node (lf 2007253) (lf 999897535378866224) (lf 2007253) (lf 2007253)) (node (lf 7852433461) (lf 8191147090228696973344) (lf 7852433461) (lf 7852433461))) (node (node (lf 10537361549) (lf 1116999922052169780) (lf 10537361549) (lf 10537361549)) (node (lf 2023575) (lf 9371810782835944980538) (lf 2023575) (lf 2023575)) (node (lf 140202833862815) (lf 7231763262812585050120) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747966) (lf 8781650085962545086532) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11208532131) (lf 105563317338136) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 846775145363636232) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711999689) (lf 8191048000041778364428) (lf 16711999689) (lf 16711999689)) (lf 3326217))) (node (node (node (lf 10134560903) (lf 3375461) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 136354475212896) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646729) (lf 1112479278651703328) (lf 1646729) (lf 1646729)) (node (lf 70926084186161) (lf 9445732842930482954254) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 954862087519273092) (lf 878307490654584856) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 132504104607919) (lf 9298023796645367906344) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120885273) (lf 1062952878165819452) (lf 8120885273) (lf 8120885273)) (node (lf 2040055) (lf 8781713116566119088160) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165851) (lf 1026927930309902400) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622837) (lf 1080980472224153684) (lf 16711622837) (lf 16711622837)) (node (lf 17248821471) (lf 6936696422425988169736) (lf 17248821471) (lf 17248821471)) (lf 70927023743073)) (node (node (lf 95119098552483) (lf 94568603549726) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298010295745849426076) (lf 806232303625043980) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1117024664419893416) (lf 8707601870102859120652) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3490077))) (node (node (node (lf 900812293645844612) (lf 3285391) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915728511141) (lf 9150449835259330035736) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989263) (lf 1112518861070893088) (lf 6375989263) (lf 6375989263)) (node (lf 2105585) (lf 8781388854094412939290) (lf 2105585) (lf 2105585))) (node (node (lf 1253401) (lf 1116999920575774750) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 8855301941074556616748) (lf 1482931) (lf 1482931)) (node (lf 14967070875) (lf 1153029268759904324) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 8781532974780047196196) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365592719) (lf 1080980471888609364) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325083) (lf 8855446079352376918102) (lf 12819325083) (lf 12819325083)) (node (lf 13134604257418382426148) (lf 8707655911099364409352) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 141304359002353)) (node (node (lf 6912598055) (lf 98967589650476) (lf 6912598055) (lf 6912598055)) (node (lf 12819325087) (lf 1153057303689166860) (lf 12819325087) (lf 12819325087)) (node (lf 1941613) (lf 8781532961585907662860) (lf 1941613) (lf 1941613)) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 105565196386356) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197728433) (lf 1062927585371848718) (lf 141300197728433) (lf 141300197728433)) (node (lf 1135039063399415980) (lf 7231844330904412749838) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9961593097067773902854) (lf 3416479) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403519221927) (lf 6641539521041959993372) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 1071946878650048548) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 8781713113267584204826) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952629915) (lf 878307492130979886) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 9150620984139798331438) (lf 1564857) (lf 1564857)) (node (lf 69825498701915) (lf 6493884492663606050824) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249050861) (lf 9445795912016963928112) (lf 17249050861) (lf 17249050861))) (node (node (lf 88521357631641) (lf 1135039060579942512) (lf 88521357631641) (lf 88521357631641)) (node (lf 95509714830349899919687724) (lf 1112467182413004808) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1892455) (lf 6051171644292049518604) (lf 1892455) (lf 1892455)) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 15772115119) (lf 16107765872) (lf 15772115119) (lf 15772115119)) (node (lf 178127595151364) (lf 846775146571595802) (lf 178127595151364) (lf 178127595151364)) (node (lf 140203773485231) (lf 9445525677347623534606) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161240211) (lf 13087752250) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 8855401012569777553438) (lf 35737416605737) (lf 35737416605737)) (node (lf 778327) (lf 1112518862144634928) (lf 778327) (lf 778327)) (node (lf 16712114357) (lf 7231970441589584003104) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684861595) (lf 109964250529850) (lf 12684861595) (lf 12684861595)) (node (lf 3825639465) (lf 1080973874617516096) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194654) (lf 9445372551661757775880) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099734106302) (lf 9445804930211334963268) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (node (lf 139101174472885) (lf 999897532694511624) (lf 139101174472885) (lf 139101174472885)) (node (lf 16175112393) (lf 6051252709085342334988) (lf 16175112393) (lf 16175112393)) (lf 3260685))) (node (node (node (lf 747680011046158471) (lf 3359079) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 59926403915789) (lf 136355548954736) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695939) (lf 846764694902824992) (lf 1695939) (lf 1695939)) (node (lf 16175194349) (lf 6051252716781923729434) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838659603) (lf 1080971123154092056) (lf 5838659603) (lf 5838659603)) (node (lf 132504104607913) (lf 7896161319033439420456) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120967193) (lf 1112519962461585468) (lf 8120967193) (lf 8120967193)) (node (lf 2039929) (lf 7231916400593078714404) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 1135014321366990912) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12416524441) (lf 1135024767264325718) (lf 12416524441) (lf 12416524441)) (node (lf 17248821409) (lf 8781370829800298774536) (lf 17248821409) (lf 17248821409)) (lf 70926889590881)) (node (node (lf 99517413531813) (lf 123155906297886) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 846775145632071692) (lf 4362592287) (lf 4362592287)) (node (lf 8255283307) (lf 7231916387398939181068) (lf 8255283307) (lf 8255283307)) (lf 3211553))) (node (node (node (lf 106507) (lf 3457393) (lf 106507) (lf 106507)) (node (lf 130304812916909) (lf 8265096191712208519192) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695887) (lf 1153009474127421472) (lf 1695887) (lf 1695887)) (node (lf 1007733) (lf 8191147086930162090010) (lf 1007733) (lf 1007733))) (node (node (lf 10805780617) (lf 109964250382376) (lf 10805780617) (lf 10805780617)) (node (lf 1482805) (lf 1080973873275338796) (lf 1482805) (lf 1482805)) (node (lf 16980386011) (lf 1112518865231642718) (lf 16980386011) (lf 16980386011)) (node (lf 17114816699) (lf 9445732855025110859812) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843104910) (lf 1117010368419266646) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026805) (lf 9150621006130030886998) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789637) (lf 8191201120230085984264) (lf 15369789637) (lf 15369789637)) (lf 141304358969537)) (node (node (lf 15503581351) (lf 117659287601196) (lf 15503581351) (lf 15503581351)) (node (lf 17114325151) (lf 1112477078420455438) (lf 17114325151) (lf 17114325151)) (node (lf 62129722662957) (lf 9445732841830971326476) (lf 62129722662957) (lf 62129722662957)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 10920724719606218145828) (lf 98967723868206) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 35737953509409) (lf 1112485874513608718) (lf 35737953509409) (lf 35737953509409)) (node (lf 13429788193594314407980) (lf 6051225688587089690638) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1206988890263601156) (lf 3539315) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304812884109) (lf 8855401009271242670104) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174932169) (lf 846766893926080548) (lf 16174932169) (lf 16174932169)) (node (lf 2056437) (lf 8191201130125690634266) (lf 2056437) (lf 2056437))) (node (node (lf 17044376608787) (lf 1135014319756378152) (lf 17044376608787) (lf 17044376608787)) (node (lf 103916265447589) (lf 9298239971626505338924) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980386005) (lf 1071986461069115443) (lf 16980386005) (lf 16980386005)) (node (lf 70926889492541) (lf 8707709976285125509168) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 35736342749213) (lf 1135030264486920288) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860085) (lf 9372081028500401651824) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443613413) (lf 8707745983091911983112) (lf 16443613413) (lf 16443613413)) (lf 141304224751809))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 101716705222793) (lf 138550948364346) (lf 101716705222793) (lf 101716705222793)) (node (lf 7121298999747529801888) (lf 1153057303823384590) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129856897071) (lf 6936714440123032567822) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95668115988614) (lf 3441023) (lf 95668115988614) (lf 95668115988614)) (node (lf 16040452263) (lf 9298167905236374257692) (lf 16040452263) (lf 16040452263)) (node (lf 5704933445) (lf 846775148047990832) (lf 5704933445) (lf 5704933445)) (node (lf 8121131093) (lf 7231862355198526914592) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477275) (lf 1144021519413788718) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466535) (lf 9150449850652492824628) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 8781280757807751200776) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980549821) (lf 8707863105269526151228) (lf 16980549821) (lf 16980549821))) (node (node (lf 123708011454623) (lf 85772107743256) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187765) (lf 806234502379896840) (lf 106115557187765) (lf 106115557187765)) (node (lf 1108016365720846502) (lf 8707502790911056789516) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 128655344107682) (lf 136353669906516) (lf 128655344107682) (lf 128655344107682)) (node (lf 1026937276495052932) (lf 1071941381091909658) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9372026984762365821102) (lf 9445579720543152078862) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295670937) (lf 15033983072) (lf 14295670937) (lf 14295670937)) (node (lf 11216124835161333678124) (lf 6862999535715749363752) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 135254360342678) (lf 1153019922709741616) (lf 135254360342678) (lf 135254360342678)) (node (lf 16443547829) (lf 8191237162221244547104) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684894365) (lf 1116999922454822970) (lf 12684894365) (lf 12684894365)) (node (lf 8120705081) (lf 9371981922920320254016) (lf 8120705081) (lf 8120705081)) (node (lf 8657838175) (lf 7231817306008113594376) (lf 8657838175) (lf 8657838175)) (lf 70927023841401)) (node (node (lf 55528357437477) (lf 94568469331996) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971885) (lf 1112519958971924488) (lf 139100905971885) (lf 139100905971885)) (node (lf 16712081609) (lf 8707583855704349605900) (lf 16712081609) (lf 16712081609)) (lf 3244303))) (node (node (node (lf 9740061028098481635332) (lf 3195245) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906250925) (lf 139654889193596) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 882803943993278496) (lf 1925339) (lf 1925339)) (node (lf 16175194289) (lf 8707583863400931000346) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429659287) (lf 1080971123422527516) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564880040) (lf 9150593959243499175976) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8255135771) (lf 999906877402497092) (lf 8255135771) (lf 8255135771)) (node (lf 2056315) (lf 7231970443788607258660) (lf 2056315) (lf 2056315))) (node (node (lf 122606352326807) (lf 125357748936804) (lf 122606352326807) (lf 122606352326807)) (node (lf 11585104751533025091634) (lf 1117024662405972080) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15369789603) (lf 8191093033839028895752) (lf 15369789603) (lf 15369789603)) (lf 70926621089889)) (node (node (lf 8412526040113757855906) (lf 95668786282536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 999876091076919308) (lf 4228243487) (lf 4228243487)) (node (lf 16846266603) (lf 7231970430594467725324) (lf 16846266603) (lf 16846266603)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 117659421818926) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268288241696) (lf 882803942785318926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104127639781) (lf 8191048001141289992206) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 94568470126724) (lf 3424633) (lf 94568470126724) (lf 94568470126724)) (node (lf 61026184060943) (lf 9371954879332323426328) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034073288) (lf 882803944261713956) (lf 15034073288) (lf 15034073288)) (node (lf 2023651) (lf 8191237158922709663770) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 109964250415148) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 134702859460773) (lf 9150395804158429397038) (lf 134702859460773) (lf 134702859460773)) (node (lf 138553499271380) (lf 1153057310131617900) (lf 138553499271380) (lf 138553499271380)) (node (lf 141304224768189) (lf 8707746005082144538672) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 35736342732825) (lf 1135032463510175844) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 98418102820912) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547813) (lf 8781650052977196253192) (lf 16443547813) (lf 16443547813)) (lf 141303956119745))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 6789194545579406164104) (lf 131954281152576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933327044768) (lf 738675004706947098) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 110621361578709332567638062) (lf 8781388847497343172622) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 927837191354310790) (lf 13087473688) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8781505959783715618958) (lf 9372080982320913285148) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916741) (lf 882802291974373424) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 9445471644047699640352) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805813403) (lf 1008913530995081268) (lf 10805813403) (lf 10805813403)) (node (lf 2023615) (lf 9298185932829023305780) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424395685918) (lf 6051171642093026263048) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023825007) (lf 9445795918614033694780) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 1008911880453079196) (lf 95667712540696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 103916399665325) (lf 792708309194244104) (lf 103916399665325) (lf 103916399665325)) (node (lf 16712081639) (lf 6051225687487578062860) (lf 16712081639) (lf 16712081639)) (lf 3227913))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 26941055082509) (lf 139652339056726) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646789) (lf 738678303241830432) (lf 1646789) (lf 1646789)) (node (lf 70926084202605) (lf 9445615749340171108366) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 954862087519273106) (lf 16644595832) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 132503030849709) (lf 9297996775047603634216) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167513) (lf 999902477677985843) (lf 5839167513) (lf 5839167513)) (node (lf 1040503) (lf 8707863089876363362336) (lf 1040503) (lf 1040503))) (node (node (lf 12684861581) (lf 954870336271843392) (lf 12684861581) (lf 12684861581)) (node (lf 12953526453) (lf 9298276011418640646208) (lf 12953526453) (lf 12953526453)) (node (lf 1843423) (lf 9445426594857286320136) (lf 1843423) (lf 1843423)) (lf 70927023808625)) (node (node (lf 88253503491431971867082756) (lf 123155772080156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808194401697964) (lf 1112467182681440268) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1117024664420122792) (lf 6936714439023520940044) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3162395))) (node (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992653) (lf 8855220865286147522584) (lf 12684992653) (lf 12684992653)) (node (lf 909391) (lf 1062937480237834272) (lf 909391) (lf 909391)) (node (lf 17248952557) (lf 7231862351899992031258) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429708439) (lf 109964250300446) (lf 14429708439) (lf 14429708439)) (node (lf 483379) (lf 9297969755648862617644) (lf 483379) (lf 483379)) (node (lf 1794203) (lf 1071964470836232243) (lf 1794203) (lf 1794203)) (node (lf 8523833403) (lf 9445579732637779984420) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014032031887) (lf 138551888470140) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107355) (lf 9150593983432754987092) (lf 12685107355) (lf 12685107355)) (node (lf 64328745918533) (lf 6936768480020026228744) (lf 64328745918533) (lf 64328745918533)) (lf 116061638510497148122693696)) (node (node (lf 8412526040113757855876) (lf 123156577386536) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575583) (lf 1071955127001006092) (lf 12953575583) (lf 12953575583)) (node (lf 1958123) (lf 9445579719443640451084) (lf 1958123) (lf 1958123)) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 136351119769646) (lf 11879653543) (lf 11879653543)) (node (lf 141300197744817) (lf 1112511163281424398) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104127590573) (lf 6051252710184853962766) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 94568470126724) (lf 3187075) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879702671) (lf 9372026936926361485336) (lf 11879702671) (lf 11879702671)) (node (lf 5839167571) (lf 1062939679261089828) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 8707863086577828479002) (lf 2056403) (lf 2056403))) (node (node (lf 120409073901723) (lf 1116999921515298860) (lf 120409073901723) (lf 120409073901723)) (node (lf 466983) (lf 9297996778346138517550) (lf 466983) (lf 466983)) (node (lf 138553499222172) (lf 5682227753418909384712) (lf 138553499222172) (lf 138553499222172)) (node (lf 141304224719085) (lf 8781650074967428808752) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10625756967207516225564) (lf 1135033563021803622) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810925) (lf 1112466082901360648) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307497435301) (lf 9445804897225986129928) (lf 130307497435301) (lf 130307497435301)) (lf 9482770506746634698944))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 15772000419) (lf 14362935382) (lf 15772000419) (lf 15772000419)) (node (lf 1859779) (lf 806241100657721370) (lf 1859779) (lf 1859779)) (node (lf 132507192058031) (lf 8191147080333092323342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1728659) (lf 13087637548) (lf 1728659) (lf 1728659)) (node (lf 35737416622121) (lf 963880282023968798) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 999895882286219312) (lf 16443416773) (lf 16443416773)) (node (lf 16980582645) (lf 8707655924293503942688) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684861595) (lf 1135014320561684532) (lf 12684861595) (lf 12684861595)) (node (lf 9076653869361316282518) (lf 9298185936127558189114) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 122610245099679) (lf 8190993954647226564616) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887647) (lf 9445732872617296904260) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351843) (lf 13423018008) (lf 1351843) (lf 1351843)) (node (lf 139100906021021) (lf 1112492471180820488) (lf 139100906021021) (lf 139100906021021)) (node (lf 16711999657) (lf 8707556834106585333772) (lf 16711999657) (lf 16711999657)) (lf 3178765))) (node (node (node (lf 11208302727) (lf 3391845) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 139653010145376) (lf 59926672416781) (lf 59926672416781)) (node (lf 745551) (lf 792721498770374688) (lf 745551) (lf 745551)) (node (lf 1657395039200722992) (lf 8781713106670514438158) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 1237015) (lf 109964250251288) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 9371810772940340330536) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967253) (lf 1112518862949941308) (lf 8120967253) (lf 8120967253)) (node (lf 2089207) (lf 9445795903220870905888) (lf 2089207) (lf 2089207))) (node (node (lf 52229017165839) (lf 1035935129564659776) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526441) (lf 1008923977697722454) (lf 12953526441) (lf 12953526441)) (node (lf 15101321377) (lf 7231844327605877866504) (lf 15101321377) (lf 15101321377)) (lf 70927023743041)) (node (node (lf 99517145063587) (lf 105563719991326) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808193998979228) (lf 1112477078286237708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1117024664285675688) (lf 8781388846397831544844) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3359007))) (node (node (node (lf 7379454317793297612932) (lf 3309935) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 9371810764144247308312) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731087) (lf 1071944679626792992) (lf 7449731087) (lf 7449731087)) (node (lf 17248952497) (lf 9445471640749164757018) (lf 17248952497) (lf 17248952497))) (node (node (lf 2214797321) (lf 1135014319085289502) (lf 2214797321) (lf 2214797321)) (node (lf 1532083) (lf 9298023798844391161900) (lf 1532083) (lf 1532083)) (node (lf 14698569883) (lf 1153057307447263300) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 9445615761434799013924) (lf 16980598971) (lf 16980598971))) (node (node (lf 7010483411371519295630) (lf 1135023667417153620) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16845856923) (lf 9150593984532266614870) (lf 16845856923) (lf 16845856923)) (node (lf 13134568224772871192612) (lf 8781442887394336833544) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 141304359002337)) (node (node (lf 11745435815) (lf 105564659515436) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 693632411363393550) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930667) (lf 9445615748240659480588) (lf 68727060930667) (lf 68727060930667)) (lf 3309873)))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 138550545711156) (lf 11879653541) (lf 11879653541)) (node (lf 141300197728417) (lf 1112518859862933518) (lf 141300197728417) (lf 141300197728417)) (node (lf 1135037413930598572) (lf 8191075022739054264334) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961593105863866925062) (lf 3441021) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015240155279) (lf 900825489059872796) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 1071955128611618852) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 9445795899922336022554) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983818403986) (lf 109964250431534) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515687) (lf 9298194936729743179822) (lf 1515687) (lf 1515687)) (node (lf 53332690034719) (lf 6936606350433440595976) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224653501) (lf 8191237177614407335996) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 106113677910173) (lf 1144046259834699888) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899919687708) (lf 806229004821676040) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 7449927779) (lf 6493893502061884063756) (lf 7449927779) (lf 7449927779)) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 15772115107) (lf 16913072252) (lf 15772115107) (lf 15772115107)) (node (lf 1459221260487139332) (lf 1112496870435356698) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 140203773452463) (lf 7231970431693979353102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537345171) (lf 13087801408) (lf 10537345171) (lf 10537345171)) (node (lf 62125695672361) (lf 6641611585233067819048) (lf 62125695672361) (lf 62125695672361)) (node (lf 712727) (lf 1071953475719815216) (lf 712727) (lf 712727)) (node (lf 16980549861) (lf 8191201133424225517600) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805813389) (lf 954870335869190202) (lf 10805813389) (lf 10805813389)) (node (lf 3825639449) (lf 1135017070146060352) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161129118) (lf 5903651732698609958920) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099733975230) (lf 8781713150650979549278) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 24741763391523) (lf 138548666662936) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557073053) (lf 1112511162878771208) (lf 106115557073053) (lf 106115557073053)) (node (lf 16175112361) (lf 6493974566855176880140) (lf 16175112361) (lf 16175112361)) (lf 3293453))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 138554572243056) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794255) (lf 846775146974248992) (lf 1794255) (lf 1794255)) (node (lf 132507192107185) (lf 6493974574551758274586) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838725143) (lf 1116999920173121560) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 8265096200508301541416) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1549304248285167640) (lf 1153024870713393212) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 13872528070710259515448) (lf 8191147092427720228900) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88521357615255) (lf 1144021520621748288) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622825) (lf 1144031966519083094) (lf 16711622825) (lf 16711622825)) (node (lf 17248821409) (lf 9445453616455050592264) (lf 17248821409) (lf 17248821409)) (lf 70926889590849)) (node (node (lf 95119098552453) (lf 131951999451166) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523358271) (lf 882803942651101196) (lf 8523358271) (lf 8523358271)) (node (lf 7449960547) (lf 8191147079233580695564) (lf 7449960547) (lf 7449960547)) (lf 3244321))) (node (node (node (lf 122891) (lf 3482023) (lf 122891) (lf 122891)) (node (lf 130304007577741) (lf 8855392002071987912728) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1153019921635999776) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 8707655920994969059354) (lf 958563) (lf 958563))) (node (node (lf 12416458905) (lf 1008913530189774888) (lf 12416458905) (lf 12416458905)) (node (lf 11363464596172608782372) (lf 1117002670294368300) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 15101288605) (lf 1071978764487606323) (lf 15101288605) (lf 15101288605)) (node (lf 16846119099) (lf 8781713118765142343716) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627843072142) (lf 1144031966183538774) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026797) (lf 9372026971011221946454) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789605) (lf 8707709954294892953608) (lf 15369789605) (lf 15369789605)) (lf 141304358904001)) (node (node (lf 8486285992611741450374) (lf 123156845821996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 738668407637180430) (lf 1581121) (lf 1581121)) (node (lf 68727060930605) (lf 8781713105571002810380) (lf 68727060930605) (lf 68727060930605)) (lf 3424565))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 10920688686960707141640) (lf 102266258800686) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 70922862469153) (lf 846754799298174990) (lf 70922862469153) (lf 70922862469153)) (node (lf 13429788191944845590572) (lf 6493947546356924235790) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206988891270258698) (lf 3252619) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8707709976289488437388) (lf 9150548914451132366872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16175079631) (lf 846775147242684452) (lf 16175079631) (lf 16175079631)) (node (lf 2007267) (lf 8707709964190497603610) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 1144021519011135528) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685090997) (lf 9372026947921477763116) (lf 12685090997) (lf 12685090997)) (node (lf 15101239453) (lf 1071986465699643500) (lf 15101239453) (lf 15101239453)) (node (lf 14020102025499227619388) (lf 8781496952580097933360) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 53328528793629) (lf 1144037463741677664) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860077) (lf 135799215906830) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 8781532959386884407304) (lf 15906676933) (lf 15906676933)) (lf 141304224686305))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 12416589993) (lf 13423345728) (lf 12416589993) (lf 12416589993)) (node (lf 9445602264933595545776) (lf 720660606197432346) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826438291503) (lf 7231862345302922264590) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 113260302033030) (lf 3473791) (lf 113260302033030) (lf 113260302033030)) (node (lf 12819226767) (lf 9371954881531346681884) (lf 12819226767) (lf 12819226767)) (node (lf 7852433477) (lf 1112492473865175088) (lf 7852433477) (lf 7852433477)) (node (lf 8121131061) (lf 8191093047033168429088) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025421) (lf 878307492533633076) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466519) (lf 9298023803242437673012) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664186958) (lf 9445363544462503018504) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980484285) (lf 8781650081564498575420) (lf 16980484285) (lf 16980484285))) (node (node (lf 123708011454621) (lf 86871619387416) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187757) (lf 1112479277041090568) (lf 106115557187757) (lf 106115557187757)) (node (lf 16711999717) (lf 8781289767206029213708) (lf 16711999717) (lf 16711999717)) (lf 3383707))) (node (node (node (lf 1006706695) (lf 3244383) (lf 1006706695) (lf 1006706695)) (node (lf 128655344124066) (lf 123159664394326) (lf 128655344124066) (lf 128655344124066)) (node (lf 179226167328774) (lf 1153006175592538138) (lf 179226167328774) (lf 179226167328774)) (node (lf 9372026984762097385646) (lf 8191237152325639897102) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14295670941) (lf 15302418532) (lf 14295670941) (lf 14295670941)) (node (lf 11216124835161333678120) (lf 7084360464600666636328) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135254830145686) (lf 1153057306105086000) (lf 135254830145686) (lf 135254830145686)) (node (lf 16443416757) (lf 8707745996286051516448) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684861581) (lf 1135014320964337722) (lf 12684861581) (lf 12684861581)) (node (lf 3825541145) (lf 9150666030031676768320) (lf 3825541145) (lf 3825541145)) (node (lf 6510338081) (lf 8191047997842755108872) (lf 6510338081) (lf 6510338081)) (lf 70927023841393)) (node (node (lf 29139809902597) (lf 105563585773596) (lf 29139809902597) (lf 29139809902597)) (node (lf 139100905971869) (lf 1153019920025387016) (lf 139100905971869) (lf 139100905971869)) (node (lf 16712081577) (lf 8781370831999322030092) (lf 16712081577) (lf 16712081577)) (lf 3260687))) (node (node (node (lf 1188972293469052934) (lf 3244397) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12684992677) (lf 7822194189957278826520) (lf 12684992677) (lf 12684992677)) (node (lf 128657491869890) (lf 882793495881351200) (lf 128657491869890) (lf 128657491869890)) (node (lf 17248952557) (lf 8781370839695903424538) (lf 17248952557) (lf 17248952557))) (node (node (lf 10671546515) (lf 1116999920441557020) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564863656) (lf 9372062974519473537064) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1827035) (lf 1112511166905303108) (lf 1827035) (lf 1827035)) (node (lf 8523849851) (lf 8191201135623248773156) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014166282383) (lf 126457260564582) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550665754) (lf 1144046260170244208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8634112179769926238370) (lf 8707601867903835865096) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926621089857)) (node (node (lf 8412490009117514285188) (lf 98967321215016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341855) (lf 1112511163147206668) (lf 8523341855) (lf 8523341855)) (node (lf 1941739) (lf 8191201122429109239820) (lf 1941739) (lf 1941739)) (lf 3375401)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 123156980039726) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691421873) (lf 1112496869630050318) (lf 106115691421873) (lf 106115691421873)) (node (lf 139104396091621) (lf 8707556835206096961550) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10470137988) (lf 3449251) (lf 10470137988) (lf 10470137988)) (node (lf 61026049777679) (lf 8855464059666025971736) (lf 61026049777679) (lf 61026049777679)) (node (lf 16107815112) (lf 882795694904606756) (lf 16107815112) (lf 16107815112)) (node (lf 2023635) (lf 8707745992987516633114) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957988797898440714) (lf 1008913530458210348) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16443220149) (lf 9297969756748374245422) (lf 16443220149) (lf 16443220149)) (node (lf 123159933780124) (lf 1153052358504087662) (lf 123159933780124) (lf 123159933780124)) (node (lf 16980599021) (lf 8781532981377116962864) (lf 16980599021) (lf 16980599021))) (node (node (lf 53330676293661) (lf 1144039662764933220) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311925) (lf 135802302988339) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369543845) (lf 9445732839631948070920) (lf 15369543845) (lf 15369543845)) (lf 141303419248833))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 12550791341) (lf 136352327729216) (lf 12550791341) (lf 12550791341)) (node (lf 9445602263833815416992) (lf 806234503587856410) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 110621361578709332299202606) (lf 9445471634152094990350) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1204243) (lf 13087506460) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 7084324430306089467934) (lf 1450033) (lf 1450033)) (node (lf 16443416773) (lf 1112496871911751728) (lf 16443416773) (lf 16443416773)) (node (lf 7852564565) (lf 6936768493214165762080) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914654638235) (lf 1026927929504596020) (lf 103914654638235) (lf 103914654638235)) (node (lf 1368215) (lf 9150449853951027707962) (lf 1368215) (lf 1368215)) (node (lf 140202833862871) (lf 6493893499862860808200) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023726687) (lf 9445804925813288452156) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1008911880453079192) (lf 98966247473176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100906021045) (lf 1112485874110955528) (lf 139100906021045) (lf 139100906021045)) (node (lf 16175128777) (lf 6493947545257412608012) (lf 16175128777) (lf 16175128777)) (lf 3260681))) (node (node (node (lf 122887) (lf 3342687) (lf 122887) (lf 122887)) (node (lf 59926672416805) (lf 126458870415456) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 806234503990509600) (lf 13490495625) (lf 13490495625)) (node (lf 62129856946225) (lf 8707863079980758712334) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087250788484) (lf 16913031292) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106114751783081) (lf 8486367057400671240232) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967255) (lf 999902483382517820) (lf 8120967255) (lf 8120967255)) (node (lf 974951) (lf 8781650066171335786528) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 963877535526600768) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 9372062987713613070400) (lf 12416622761) (lf 12416622761)) (node (lf 17248821471) (lf 6051252706886319079432) (lf 17248821471) (lf 17248821471)) (lf 70927023808609)) (node (node (lf 88255274414894044026257412) (lf 131951865233436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697948) (lf 806229005090111500) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1080990369708572840) (lf 7231862344203410636812) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3195163))) (node (node (node (lf 756688309476966532) (lf 3211631) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906349229) (lf 8855247886883911794712) (lf 15906349229) (lf 15906349229)) (node (lf 647183) (lf 1062947929088426016) (lf 647183) (lf 647183)) (node (lf 141303419347121) (lf 8191093043734633545754) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429642887) (lf 1026927928028200990) (lf 14429642887) (lf 14429642887)) (node (lf 417827) (lf 7084387488397454164012) (lf 417827) (lf 417827)) (node (lf 14967070931) (lf 1071964475467087940) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 8191237164420267802660) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218076303) (lf 139651400097918) (lf 122606218076303) (lf 122606218076303)) (node (lf 16845873339) (lf 8412724221582542372950) (lf 16845873339) (lf 16845873339)) (node (lf 59930162274341) (lf 7231916385199915925512) (lf 59930162274341) (lf 59930162274341)) (lf 116061638501487749844697152)) (node (node (lf 3154452519) (lf 125355600674856) (lf 3154452519) (lf 3154452519)) (node (lf 17114341567) (lf 1112519959240359948) (lf 17114341567) (lf 17114341567)) (node (lf 1925347) (lf 8191237151226128269324) (lf 1925347) (lf 1925347)) (lf 3522857)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 139649654702126) (lf 11342766217) (lf 11342766217)) (node (lf 106115557171377) (lf 1062927584633184270) (lf 106115557171377) (lf 106115557171377)) (node (lf 1135039063399416036) (lf 6493974567954688507918) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 16040468655) (lf 9372062965723380514840) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 1062947929356861476) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 8781650062872800903194) (lf 2056371) (lf 2056371))) (node (node (lf 837756402579759250) (lf 1135014320024813612) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93696104730989123072213014) (lf 8486367060699206123566) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1826911) (lf 5903588682303826657288) (lf 1826911) (lf 1826911)) (node (lf 17249050869) (lf 9445732861622180626480) (lf 17249050869) (lf 17249050869))) (node (node (lf 10625756967207516225560) (lf 1144040762276560998) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570810909) (lf 639585917299965960) (lf 68723570810909) (lf 68723570810909)) (node (lf 134705543946405) (lf 5682236762817187397644) (lf 134705543946405) (lf 134705543946405)) (lf 9482770504547611443392))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 15772115117) (lf 15034024032) (lf 15772115117) (lf 15772115117)) (node (lf 1613893) (lf 1112485875318915098) (lf 1613893) (lf 1613893)) (node (lf 140203907735759) (lf 8707655914397899292686) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 13087653934) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 1144024267119116318) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 1112511165563125808) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 8781442900588476366880) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286299) (lf 1144021519816441908) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 963880284305670208) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194702) (lf 8707502788712033533960) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358756543) (lf 8781713136357328388164) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15235063971) (lf 123155503644696) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138605) (lf 882803942382665736) (lf 106115557138605) (lf 106115557138605)) (node (lf 15503794345) (lf 8781343810401557757964) (lf 15503794345) (lf 15503794345)) (lf 3195149))) (node (node (node (lf 10134610055) (lf 3457381) (lf 10134610055) (lf 10134610055)) (node (lf 33538124849165) (lf 126459138850916) (lf 33538124849165) (lf 33538124849165)) (node (lf 876623) (lf 806241101060374560) (lf 876623) (lf 876623)) (node (lf 1657395039200706608) (lf 9445795893325266255886) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 2080579607) (lf 963877532842246168) (lf 2080579607) (lf 2080579607)) (node (lf 132503030833321) (lf 963880282695057448) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510256153) (lf 1071960072789655603) (lf 6510256153) (lf 6510256153)) (node (lf 2023655) (lf 9445804910420125663264) (lf 2023655) (lf 2023655))) (node (node (lf 52228882915343) (lf 1080971125838446656) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 1080981571735781462) (lf 12953526425) (lf 12953526425)) (node (lf 2105569) (lf 8191075019440519381000) (lf 2105569) (lf 2105569)) (lf 70927023611969)) (node (node (lf 99517413499043) (lf 13423067166) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592315) (lf 806234502648332300) (lf 4362592315) (lf 4362592315)) (node (lf 1925227) (lf 9445471633052583362572) (lf 1925227) (lf 1925227)) (lf 3490079))) (node (node (node (lf 900812294652502150) (lf 3342703) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304007577765) (lf 1080973871933161496) (lf 130304007577765) (lf 130304007577765)) (node (lf 1827023) (lf 1071955128343183392) (lf 1827023) (lf 1827023)) (node (lf 1974449) (lf 6936768489915630878746) (lf 1974449) (lf 1974449))) (node (node (lf 10805780631) (lf 1144021518340046878) (lf 10805780631) (lf 10805780631)) (node (lf 1466531) (lf 954873083708735532) (lf 1466531) (lf 1466531)) (node (lf 16846119067) (lf 1062971565098647603) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 8707863092075386617892) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191075032088930599054) (lf 1008923977362178134) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224227824150620029082) (lf 9298167937122211463254) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134604257418382180388) (lf 9445525674049088651272) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 141304359002305)) (node (node (lf 11745419427) (lf 13423181868) (lf 11745419427) (lf 11745419427)) (node (lf 12819226783) (lf 720654009127665678) (lf 12819226783) (lf 12819226783)) (node (lf 59930565189677) (lf 8707863078881247084556) (lf 59930565189677) (lf 59930565189677)) (lf 3326257)))) (node (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 105565599039546) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115288670369) (lf 1071955127135223822) (lf 106115288670369) (lf 106115288670369)) (node (lf 1135039063399366828) (lf 8707583856803861233678) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9961593105864873598986) (lf 3539325) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131404458762415) (lf 1144024266984898588) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 1153019921904435236) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 9445804907121590779930) (lf 2007157) (lf 2007157))) (node (node (lf 981886983952621714) (lf 1080971124630487086) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515671) (lf 9298276001523035996206) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 7231754255613330292744) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249050813) (lf 8707746011679214305340) (lf 17249050813) (lf 17249050813))) (node (node (lf 123705863954589) (lf 1135043458626453624) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919622172) (lf 1112473779482869768) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7449927719) (lf 6936615359831718608908) (lf 7449927719) (lf 7449927719)) (lf 3227907))) (node (node (node (lf 1351813) (lf 3342667) (lf 1351813) (lf 1351813)) (node (lf 102266259734690) (lf 17047289982) (lf 102266259734690) (lf 102266259734690)) (node (lf 1026937276696404162) (lf 999883785980239898) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9372026984762366017742) (lf 8191201123528620867598) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14295441555) (lf 1638595) (lf 14295441555) (lf 14295441555)) (node (lf 62126769446957) (lf 7084333443002902364200) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631447) (lf 1071955129416925232) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549845) (lf 8707709967489032486944) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684894365) (lf 1008913531397734458) (lf 12684894365) (lf 12684894365)) (node (lf 8120639541) (lf 1144024269400817728) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918370892693662) (lf 6051225685288554807304) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881518900173848766) (lf 9445795937305731367006) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 29139809902627) (lf 139648178307096) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472877) (lf 1062947927477813256) (lf 139101174472877) (lf 139101174472877)) (node (lf 16711983305) (lf 6936696424625011425292) (lf 16711983305) (lf 16711983305)) (lf 3326221))) (node (node (node (lf 9740061028098481635332) (lf 3424615) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879686309) (lf 139654083887216) (lf 11879686309) (lf 11879686309)) (node (lf 1925327) (lf 846764698862321696) (lf 1925327) (lf 1925327)) (node (lf 1974511) (lf 6936696432321592819738) (lf 1974511) (lf 1974511))) (node (node (lf 10268893331) (lf 878304192388087836) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320616) (lf 9150539916047970631720) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1549304248956272664) (lf 1153057306910392380) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 17249018101) (lf 8707655926492527198244) (lf 17249018101) (lf 17249018101))) (node (node (lf 88521357615247) (lf 116561655914580) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622809) (lf 1080987069293920352) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483)) (lf 70926889525345)) (node (node (lf 125906229502117) (lf 138549069316126) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341807) (lf 1112496869495832588) (lf 4228341807) (lf 4228341807)) (node (lf 8255299691) (lf 8707655913298387664908) (lf 8255299691) (lf 8255299691)) (lf 3277089))) (node (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 9150539907251877609496) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972559) (lf 792723697793630244) (lf 14966972559) (lf 14966972559)) (node (lf 1007715) (lf 8781442897289941483546) (lf 1007715) (lf 1007715))) (node (node (lf 12416393353) (lf 1026927928699289640) (lf 12416393353) (lf 12416393353)) (node (lf 93091568025198314593337380) (lf 7896161321232462676012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980336853) (lf 1071978769118249054) (lf 16980336853) (lf 16980336853)) (node (lf 9372081034554964132026) (lf 9445795905419894161444) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140077751713934) (lf 1026943873429831776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026781) (lf 9372026976508780085344) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307497681093) (lf 8781496930589865377800) (lf 130307497681093) (lf 130307497681093)) (lf 141304358772929)) (node (node (lf 1384489) (lf 131952938975276) (lf 1384489) (lf 1384489)) (node (lf 35738221944865) (lf 806234502782550030) (lf 35738221944865) (lf 35738221944865)) (node (lf 68726792429613) (lf 9445795892225754628108) (lf 68726792429613) (lf 68726792429613)) (lf 3473717))))) (node (node (node (node (node (lf 286727) (lf 3424567) (lf 286727) (lf 286727)) (node (lf 10920724715757726105608) (lf 105564793733166) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 96716463925156082222497824) (lf 846775145766289422) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13429788193594314358828) (lf 6936669404126758780942) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887652997285959254020) (lf 3375481) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433647) (lf 9371909843336049639448) (lf 1433647) (lf 1433647)) (node (lf 16175079625) (lf 1112492473059868708) (lf 16175079625) (lf 16175079625)) (node (lf 2007251) (lf 8781496940485470027802) (lf 2007251) (lf 2007251))) (node (node (lf 85231410240267290920763402) (lf 878300894926897196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622757) (lf 6862999539014284247086) (lf 12416622757) (lf 12416622757)) (node (lf 16980385949) (lf 1112519965682810988) (lf 16980385949) (lf 16980385949)) (node (lf 141304224768237) (lf 9445579739234849751088) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 35736342749209) (lf 1080989267981631588) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860061) (lf 135800021213210) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676901) (lf 9445615746041636225032) (lf 15906676901) (lf 15906676901)) (lf 141304224686273))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 11879653513) (lf 123158187999296) (lf 11879653513) (lf 11879653513)) (node (lf 9445602264933595545760) (lf 806232304564568090) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 110621361578709332567834702) (lf 8191093037137563779086) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 113261375774854) (lf 3277185) (lf 113261375774854) (lf 113261375774854)) (node (lf 16040583343) (lf 9298275991627431346204) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 882802288551682096) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 8707601881097975398432) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477261) (lf 109964250480692) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564839) (lf 9371810779537410097204) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 5682236760618164142088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345131196) (lf 9445732868219250393148) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123708011454617) (lf 92369177608216) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187741) (lf 792708304630841352) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504023753) (lf 9445372553860781031436) (lf 15504023753) (lf 15504023753)) (lf 3178761))) (node (node (node (lf 73735) (lf 3277151) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (node (lf 179227241070598) (lf 1153019921233346586) (lf 179227241070598) (lf 179227241070598)) (node (lf 9372022478413690945710) (lf 8707745986390446866446) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 810733705035399300) (lf 15436636262) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11216124835161333661736) (lf 9297969753449839362088) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510272597) (lf 882808893070671932) (lf 6510272597) (lf 6510272597)) (node (lf 9298276040562678857908) (lf 8781532972581023940640) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286285) (lf 1144021520219095098) (lf 1286285) (lf 1286285)) (node (lf 8120639529) (lf 9298239982621621616704) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329633) (lf 8707556831907562078216) (lf 70925010329633) (lf 70925010329633)) (lf 70927023841377)) (node (node (lf 55528894308389) (lf 13423050780) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905906333) (lf 1153057303420731400) (lf 139100905906333) (lf 139100905906333)) (node (lf 16174882985) (lf 9445453618654073847820) (lf 16174882985) (lf 16174882985)) (lf 3293455))) (node (node (node (lf 1188972293469052932) (lf 3260781) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11611185293) (lf 7895981166252251250712) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 1112496870838009888) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 6493992588950267789338) (lf 1974509) (lf 1974509))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 14429642899) (lf 14429642899)) (node (lf 1466419) (lf 6862999537914772619308) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 1062957276212330564) (lf 1794259) (lf 1794259)) (node (lf 8389615675) (lf 8707709969688055742500) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606352326799) (lf 131954818703472) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819341499) (lf 8265105231896812109908) (lf 12819341499) (lf 12819341499)) (node (lf 1876069) (lf 8781388844198808289288) (lf 1876069) (lf 1876069)) (lf 70926620958785)) (node (node (lf 8412526037914533249156) (lf 105564391079976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575611) (lf 1062947927746248716) (lf 12953575611) (lf 12953575611)) (node (lf 16040943843) (lf 8707709956493916209164) (lf 16040943843) (lf 16040943843)) (lf 3408169)))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 125356003328046) (lf 11342766245) (lf 11342766245)) (node (lf 106115691421857) (lf 999877188910473230) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507057823917) (lf 8781343811501069385742) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11543879812) (lf 3473785) (lf 11543879812) (lf 11543879812)) (node (lf 11879702695) (lf 8855473066865280729112) (lf 11879702695) (lf 11879702695)) (node (lf 16107962574) (lf 1112496871106445348) (lf 16107962574) (lf 16107962574)) (node (lf 2023603) (lf 8781532969282489057306) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897410068490) (lf 1026927928967725100) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16443154597) (lf 7084387489496965791790) (lf 16443154597) (lf 16443154597)) (node (lf 138553499271324) (lf 1153057310265835630) (lf 138553499271324) (lf 138553499271324)) (node (lf 139105067180221) (lf 9445615768031868780592) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10625612834976808796184) (lf 1080990367493259366) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311917) (lf 135805658841139) (lf 68723839311917) (lf 68723839311917)) (node (lf 134706081079493) (lf 8781713103371979554824) (lf 134706081079493) (lf 134706081079493)) (lf 9482770506747171700960))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 15772016813) (lf 138551351017536) (lf 15772016813) (lf 15772016813)) (node (lf 1614019) (lf 738675009270349850) (lf 1614019) (lf 1614019)) (node (lf 140203907735787) (lf 6936768483318561112078) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237139) (lf 13087522846) (lf 1237139) (lf 1237139)) (node (lf 26941189365801) (lf 900814494077648926) (lf 26941189365801) (lf 26941189365801)) (node (lf 1745093) (lf 999895880608145456) (lf 1745093) (lf 1745093)) (node (lf 7852564533) (lf 7231916398394055458848) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805813403) (lf 1080971125033140276) (lf 10805813403) (lf 10805813403)) (node (lf 2023591) (lf 9298023806540972556346) (lf 2023591) (lf 2023591)) (node (lf 123710025162911) (lf 6936615357632695353352) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023726655) (lf 8707863109667572662340) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1008911880453062808) (lf 102264782405656) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 103916399599773) (lf 846751500763291656) (lf 103916399599773) (lf 103916399599773)) (node (lf 16175128745) (lf 7231817308207136849932) (lf 16175128745) (lf 16175128745)) (lf 3293449))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350157) (lf 131956428636256) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490495625) (lf 738678307805233184) (lf 13490495625) (lf 13490495625)) (node (lf 70926084202545) (lf 8781650056275731136526) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 954862087519223940) (lf 17047249022) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 132503030849705) (lf 9150449844055423057960) (lf 132503030849705) (lf 132503030849705)) (node (lf 6510272537) (lf 1112511166368432188) (lf 6510272537) (lf 6510272537)) (node (lf 974935) (lf 9445732852826087604256) (lf 974935) (lf 974935))) (node (node (lf 18144022454287) (lf 1008913531800387648) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416622745) (lf 9372081002112122585152) (lf 12416622745) (lf 12416622745)) (node (lf 15101321377) (lf 6493974564656153624584) (lf 15101321377) (lf 15101321377)) (lf 70927023808577)) (node (node (lf 88255274414894044227608580) (lf 136349911810076) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808194401632412) (lf 1112473779751305228) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1117019166727536808) (lf 8191093036038052151308) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3244315))) (node (node (node (lf 900803497552822404) (lf 3244399) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906218125) (lf 8855301930079440338968) (lf 15906218125) (lf 15906218125)) (node (lf 7449862223) (lf 1062937480976498720) (lf 7449862223) (lf 7449862223)) (node (lf 16175177905) (lf 8707601877799440515098) (lf 16175177905) (lf 16175177905))) (node (node (lf 7895918115861830975622) (lf 1080971123556745246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417811) (lf 9297996777246626889772) (lf 417811) (lf 417811)) (node (lf 16846151899) (lf 1112519962998456388) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 8707745998485074772004) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606218043535) (lf 1008922877850550356) (lf 122606218043535) (lf 122606218043535)) (node (lf 138001394393243) (lf 8486511197877514797142) (lf 138001394393243) (lf 138001394393243)) (node (lf 13134604257418382426180) (lf 8191147077034557440008) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141304359002361)) (node (node (lf 6912548903) (lf 139649252048936) (lf 6912548903) (lf 6912548903)) (node (lf 12819325103) (lf 1153019920293822476) (lf 12819325103) (lf 12819325103)) (node (lf 2056427) (lf 8707745985290935238668) (lf 2056427) (lf 2056427)) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 102266661453876) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557105825) (lf 1062947927880466446) (lf 106115557105825) (lf 106115557105825)) (node (lf 1080994218402152620) (lf 6936696425724523053070) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961448981879698046982) (lf 3375485) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318524477583) (lf 9372080980121890029592) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 1062939679999754276) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 9445732849527552720922) (lf 1859763) (lf 1859763))) (node (node (lf 981871590655615122) (lf 1144021519279570988) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515699) (lf 9298023799943902789678) (lf 1515699) (lf 1515699)) (node (lf 53332690034775) (lf 6051162634893771505672) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224719037) (lf 8781713125362212110384) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10625756967207516209176) (lf 1117024662070427760) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95507501207548606221221916) (lf 806222407751811080) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9003074083391570215076) (lf 5903597691702104670220) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 9482761497348356702400))) (node (node (node (lf 1155205) (lf 3162443) (lf 1155205) (lf 1155205)) (node (lf 12550791331) (lf 15302459492) (lf 12550791331) (lf 12550791331)) (node (lf 178126521409540) (lf 846761396367941658) (lf 178126521409540) (lf 178126521409540)) (node (lf 140203907735727) (lf 8781442890692871716878) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 13087703092) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 8412679154799943008286) (lf 62126769446959) (lf 62126769446959)) (node (lf 712787) (lf 1062947930162167856) (lf 712787) (lf 712787)) (node (lf 16712114389) (lf 9445525687243228184608) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537361549) (lf 878307492936286266) (lf 10537361549) (lf 10537361549)) (node (lf 4362543157) (lf 1008916280579457088) (lf 4362543157) (lf 4362543157)) (node (lf 8265145767599913156766) (lf 8781289765007005958152) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099734106334) (lf 9445795923012080205892) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1859747) (lf 131951596797976) (lf 1859747) (lf 1859747)) (node (lf 106115557138589) (lf 1112496869227397128) (lf 106115557138589) (lf 106115557138589)) (node (lf 16712081637) (lf 9445426597056309575692) (lf 16712081637) (lf 16712081637)) (lf 3244301))) (node (node (node (lf 11208351879) (lf 3539301) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 139653278580836) (lf 59927477723173) (lf 59927477723173)) (node (lf 1486246157188972554) (lf 1112485875721568288) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16175194349) (lf 9445804900524521013262) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838675991) (lf 1008913529116033048) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607917) (lf 1008916278968844328) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120868889) (lf 1071960077420576828) (lf 8120868889) (lf 8120868889)) (node (lf 2023639) (lf 6936768495413189017636) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572614550798358) (lf 1116999922857476160) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711688377) (lf 1117010368754810966) (lf 16711688377) (lf 16711688377)) (node (lf 1843361) (lf 8707583853505326350344) (lf 1843361) (lf 1843361)) (lf 70926889590897)) (node (node (lf 125906229436579) (lf 117658348077086) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592303) (lf 806241099718197260) (lf 4362592303) (lf 4362592303)) (node (lf 7449976939) (lf 6936768482219049484300) (lf 7449976939) (lf 7449976939)) (lf 3178785))) (node (node (node (lf 900812294652502148) (lf 3441009) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 103915728511117) (lf 7896161310237346398232) (lf 103915728511117) (lf 103915728511117)) (node (lf 1958095) (lf 1112519960582537248) (lf 1958095) (lf 1958095)) (node (lf 17248952497) (lf 7231916395095520575514) (lf 17248952497) (lf 17248952497))) (node (node (lf 10268893321) (lf 878307491728326696) (lf 10268893321) (lf 10268893321)) (node (lf 1466515) (lf 963880282963492908) (lf 1466515) (lf 1466515)) (node (lf 15101288661) (lf 1062971569863491678) (lf 15101288661) (lf 15101288661)) (node (lf 17114816731) (lf 8781650068370359042084) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140627843104918) (lf 1080981571400237142) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 9371954913417183887446) (lf 1548349) (lf 1548349)) (node (lf 15906676963) (lf 7231970428395444469768) (lf 15906676963) (lf 15906676963)) (lf 141304358969569)) (node (node (lf 11745419399) (lf 116559775957036) (lf 11745419399) (lf 11745419399)) (node (lf 17114325167) (lf 806232303759261710) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930661) (lf 8781650055176219508748) (lf 68727060930661) (lf 68727060930661)) (lf 3375413)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416524453) (lf 13423296570) (lf 12416524453) (lf 12416524453)) (node (lf 141300197695665) (lf 1152999578522771470) (lf 141300197695665) (lf 141300197695665)) (node (lf 1957999) (lf 8781370833098833657870) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044522893318) (lf 3359103) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221903) (lf 8265105201110486532124) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 1153057305299779620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 6493992592248802672672) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 1286173) (lf 1286173)) (node (lf 2023609) (lf 7084387492795500675124) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 8190984947447971807240) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549869) (lf 8781532987974186729532) (lf 16980549869) (lf 16980549869))) (node (node (lf 106113677910169) (lf 1144050657881211000) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714816837451367415836) (lf 720650710592782344) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13208400242012121219110) (lf 7231763265011608305676) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619))) (node (node (node (lf 1613957) (lf 3277145) (lf 1613957) (lf 1613957)) (node (lf 128654538801314) (lf 117661971955796) (lf 128654538801314) (lf 128654538801314)) (node (lf 954873085387358340) (lf 1062947928685772826) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9372026984762366017710) (lf 8707709957593427836942) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537345157) (lf 14228676692) (lf 10537345157) (lf 10537345157)) (node (lf 62126769446953) (lf 9150368779262130241576) (lf 62126769446953) (lf 62126769446953)) (node (lf 135254830145746) (lf 1112519961656279088) (lf 135254830145746) (lf 135254830145746)) (node (lf 16980549813) (lf 8781496943784004911136) (lf 16980549813) (lf 16980549813))) (node (node (lf 1319069) (lf 1026927929907249210) (lf 1319069) (lf 1319069)) (node (lf 4362543145) (lf 9150593972437638709312) (lf 4362543145) (lf 4362543145)) (node (lf 9371950412022486253726) (lf 6493947543058389352456) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9408965512754617893054) (lf 9445804952201567518828) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528357404707) (lf 86871887822876) (lf 55528357404707) (lf 55528357404707)) (node (lf 139101174472861) (lf 1071931485487259656) (lf 139101174472861) (lf 139101174472861)) (node (lf 16711983273) (lf 7231844329804901122060) (lf 16711983273) (lf 16711983273)) (lf 3162383))) (node (node (node (lf 1188963496369373188) (lf 3539303) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12685025453) (lf 138555109113976) (lf 12685025453) (lf 12685025453)) (node (lf 1794243) (lf 1112492472791433248) (lf 1794243) (lf 1794243)) (node (lf 16175194289) (lf 7231844337501482516506) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671562903) (lf 954870333855924252) (lf 10671562903) (lf 10671562903)) (node (lf 1080961229026328744) (lf 8265105207707556298792) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794139) (lf 999906875724562483) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 8781442902787499622436) (lf 17249018041) (lf 17249018041))) (node (node (lf 122606352326811) (lf 117661167542358) (lf 122606352326811) (lf 122606352326811)) (node (lf 9150449853405299277976) (lf 1117015866312949856) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 6936714436824497684488) (lf 15504023779) (lf 15504023779)) (lf 70926889525313)) (node (node (lf 125906229436549) (lf 139648580960286) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228341791) (lf 999876089398845452) (lf 4228341791) (lf 4228341791)) (node (lf 16040960235) (lf 8781442889593360089100) (lf 16040960235) (lf 16040960235)) (lf 3178789))) (node (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 9371900836136794882072) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040714383) (lf 806241101328810020) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 9445525683944693301274) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 828750302635278472) (lf 1080971124227833896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363716799950966136882) (lf 9150539918246993887276) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698586269) (lf 1153043562411065438) (lf 14698586269) (lf 14698586269)) (node (lf 2072701) (lf 7231970450385677025328) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 1080987068958376032) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 9298276037806919712880) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307497681061) (lf 9445579717244617195528) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751857)) (node (node (lf 26940786663433) (lf 136350985551916) (lf 26940786663433) (lf 26940786663433)) (node (lf 70922862567473) (lf 792711603165724686) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788193594314408036) (lf 9445804899425009385484) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p32794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6a865c02b1f2143261a580cc8f9b22543e650578bda415a863c5d30ba2157c2d150c58dba1e5a861c4a90d3510fe217843ea1831ea485fc8950f6942f62028a24a17710c423250b9a0f6289a85bc42f0082110285ac2451e8b0bcc7a250b389ca1432858c013014942be37b873a9f273e4c16150ad854a0cca83bc35520ee03fa855c7a900bd42a636b805509894216287850d0de61af4842437585e60fc41ba50a7808e008c84d50a59462289c3a68a2ca1470bcc1ba44c38dae130a850c69b20ca10cc232509f826a143a84ec3fd0585426e3da88950f524266079805ea12f17bc34d5095846a1192849c1b304852176446885c8feb20543fa5091835606a41aa8424a11f0c1c0f0508d8bd61c5a43fc87f0cfd422e01b81310162033a844c01503c91f5642787d4a10f0be406350858952420e837869aa103159c300507f8a92064a83ec40520f728ac2438a24a0f303cc03247ab82da408a033c8850f560196033800100c941de1948422a0eb12bc21790749f33037c7cc5075807e110a7e8c6d71fa141ce32e8488a06f14d436b80eb098514fe29f8537014a125481b50718366079a837c4330bda1192836c5ef20d717b434d50698ce21222833c2a920713fc62728ff09f9f1b5c7e750658bd2179c34d506387fa064a830c13f0a1d417e272902f111214ea82ec13f0a19416e2ab848aa0b3006c2325057836e091282ac54f1f5140ee01c903aa0a710cc34d50518032031a827c1b3047941362a2904b81e6065a565c1b303c12b1e5658379158d41261aa8422a08f156c7fa504581f201ba821c42f089a3ff2820c26715c540fe0278f48901f21c440747bd902a1ef281ec4a1019203c402f503b84ce024a3eec8710fb9403e2f58245201e090281cc5eb0c8540de02a84c2a06b17ac232503384ce0782818c4e50a7540be27287330a9a14ea816c2a90bd62dfa815c6bd0e4d40a6058842ca04f013c052439d873a0d84812c5eb0489408e058902189e2045a80fc1410119407601180828a7f1b5c369853ea0371b5c3698534a033050c0d75017853e029a80ac02300c1404e18181e6a0230dac08c500f83660a1238bc1b304891c2e38587170d3540361b686fca01709940d981e4a013401404142db84e20b6a803c2f705ea007a802cf4b0c05400e10081caa0030aa405347f390961fca7ffc1670a6d3ff601f84af087d05860b0816506653fee0f781da90d3212c434453d86b203fa29cc53d08b614e231ac45d08c614da317c6350c5e11927fcc0e709813ede36983f31f6d1cee369873a9fef0ec437987269feb19842474ff380be1efe3df88930f4d3fc62a7850e907b20f422b4fef86a2031a7f6c3ed08493fae44287aa9f7b1284285489f9f7a227a431c89510c53db63688f6c9fd30d747b64fe787da1dec215436585d604141b24fe585d60d920b9c31d063205ca7f1c8a1113d3f86270815502113f7e194842a9fbb06942144fdb9f96020a7ecc7c1104722544114fd78e4a143a7eac7cb0f653f4e0158fcd01013f460758fcf892a130a7e6c4371f971ef440a88289f9320bc44287c28ff722343fd4809914220227e3c5770d353f160bc82fe9f870fac2154fc186a60fb416c84249eb7080c18a8f5b0fc920062c581e68f471e8c40042ff85d20bfa7dfc6d30dda1cda7dec8a1110d1fae43d87ea9f77206c445c88d11152226376872682f31fe4444417582ea0ca40bc4fb9832221f63da88950fb120763d1881c8f4b1e9443e867e8ff322643fc4fb78df21cea401c7a510060c523f4c88d0fd12166450885890f321ec43c4fb5902e101a188c2f1076a0c427d9c2f30da61be434d4fb185e20c421eec3dd1f5f1b9c1b1c2eb06c53eb642c88a10fc93eae3768738970317945bfc1b3047d10b62758116885310b418c8428968b2d145bf874917013ea609f8fa7895e14327d2c15f1f4702c408b4fa1807602327cfc77d07da1cea7cec13b1f3700dc0464f9986aa067c07f441f883e104c199428185022b8e01c808e95c32194412c88510492b76193842495b700dc0a3808c95b300ec2204a7d94fa0ca439e4a8984e6023a53ec6d309821a4c39b4a7994f229f454284c715112a065408ae115c6131c56e4a8195022b7c2648ada950313342698ad894f329dc54084c914f129de26684d314ed29fe54a8a87099229fa7cbc0290496020c7cac2c11f271ed444a87f09f23020c3cfc7b70f3e209421c4f8f8ada10e27c6c56d005a10e27c5c4970d353e262f284649f0f177c2324f8581f2031a7c1c66f091d3e060e688270fc7212c3f14f7f8cb2177c30b4f7d809a3dee1458f6a9ef311e42464f7789e211927bac23b08c93dce23b865d0919020e03c80829ee3199c30b4f6f805a080402380609edb1acc3704f6b80f6026a7b4c261011d3d9e14980a69ecb00540078f63844e01c27b0c89910fd20ae449882a8fc301843f088950f513d7e32686009ebb0c543fb8f5b9142200a7acc04d01353d5e11080709eab19647a9c477091902fe1fc86ed017d3d463d98f4f91261efa3e5c8930f953d363e688950f813d2e434884b0f753d2623c80a69e8f117424540bf8da614c43b9873a817702ec05f801e9e8b0fcc37c83748c771b4c31d81f983f2168a7a1c55d0ae13d06112821306652de636686cf16f1076e2ae859e83a311840e881db003d) (ReplayFast.packedGroup 6 0x46fa8f0c4e50a1544263d490bf2211477e25e849e83af075c00f51dd863205da8edc15109c204227d6c1ef1f5a21ea8ecc0452135475e07e90e2a3ab00540f351d3a1823d828e8c14d0131473e0a98545239206448e6c7dd0f89472e3d38f4f23913fee09a8ffaa39311c40a98098a38f0134236814f0242471604c8f51010143e60d990f8a38712a424f51c18e3e12c428851bf869e03fa8dec0f320bd46ee3cf80809eef17ac7bb51b9847e090c0f983ef055546de1378092a36b1efc03051b38496020a8d8c7191ed946be0db8564a3071ae48c151ad8b0a3fe28d5d1a31eb10a3e147823ea35311c40aa809c83a702c406381d3003d1b1606386c50191469e23f9000a34b156428751a38f82468685f80828bc7178c8cfc5e10d35467606380c923371b147d85199904644ea8cbc7190c31465622382870b3219028c9c7bd10794646866869b0bc611928c7c3291f5546361548244a317201c4215189885e11928c3c4f506e6046a8c2c2630c2d45862389160a3070d4437051818166127a89bc473226e3daa8b1c20101a3458c86840078046092c100901d0f761edc3f18feb104a40540328437000e03c425081cb05f2032e068800d019545fe13481e4a2fb13a427590a2a2f7092c100901d218240528bcc1fd21d945de2f28263047d45d61238082a2e74304041517185522e028b7c85b109615c28b6c61522d71c7c85dc70d219a42ec34d516982ba444a8b3c03d03ca006406451478bbe09d48a3516584963dbc8b1d0c1203944f63e087c3217e208c7f5913d203945860aa8098a25b1794131912ca2bf179430b45938b2641d28aecf511eb1456e85f80868423084403651598e3218528abc7c1217e02128aac04500c1454e1f986f90e7d3f1e2c18fc6a2a315c442a8836a29f117430b514d814a0154199514b892a13028a4c5df228f196c30b511588e644528a2c2931701450e2229141886e44fe4158820a27b00ac86881c3087144ee2b38438a27319a42c38616a26f0a1c5c0513587de428a899c5272263211c418512f90561e9a896c6690b0a185a045c03904e6022a399c7330a6944ae37d8374a2530ccc072c0e501d2007a893cf4f0131449637f8604a247004c037512184c243527bbc47b1eed447e012820100c144767b790fb0871446e25c87a71056111288cd0e300d9445e130808aa22b01147bd5067836a419a889c12b1f4544461488332a21f0a4c054510d89561a6a2cac5810b2a1a6a885c033043201b2878c41121e144260118080a20f00ac21b5105808a0262881c2532039421607a80fb0665419e2bd85a10ac9417e022805ea08f01147b5503388ba08fa817c4b508893fee05880c89fc3139c27485810d353f4e0268f5b8972111253ec28b1eb129de0aa887f1153001404c42238bae0a2c31542118422088c19948a7809a1112450c0450f663d3c7b5489980463d6a44ac2f32109224e01c90328a7f11f429f488d88f6417a442c0791fa5220e12e9102910311dc823487f80fa3f8243dc6cd1ff521c63698a7c909f136453b41db8d9a076a2cfc6cd0b3d1b6e36486da8e631b2c398410f80fa043a083c07d020d043603e810c821701f4085410980fa042204ec07b01390bee17482fa85fb0ba417e430185d20c0204bc07b012d027e03d809e813301ec04c408180f20202042c0790109021e03c8086903f11fc833481588f640ba3f6c81f0fd90c5644683148f4320543d04813902a204a3e4c8150f91201e44a88068013225400447d1909e1f4242ac87b10a9214e44c887e9097226442947d391421f4a420c84b115120464258810907f21c4453483b90e220fa3cec8850f3920be442882e8f37224c3cd479991261e6241cc893108119fe441867e906f220433f44579076115a403c83908ad1e6e41b8456862b201c18a40098f3600223d0c7a100111e763ce80088f331e640044f5988da01ec7ac4ff9806a11027f4c6d11fd13f0624e8ff89f571b4c7d5477b8ef63f027cfc6d31f3d1cde36987368e7f1b4c39f47398da61ce224fc431093d1cf6369873c8dc31b4437041f98daa07e22d1c6d50b4515962198564887b10bc21e4441885e110225fc6d7097d130636b84c0898b1b5c2624443885e110a813c479204d2e061348b8096f31b245bc4ad9885e2b62881c29302ba02a422e8b7ea203137c87fc4a10a19211e438884684630064118811aa1fb09745bf50fb90461ea287cc25d03c942ae10d81e48f6b020c3da88952155110e02084ad0b2a110a866c4e92199158e2b1801e90e7116c2864297852e0cca2c4c84b10e515e62bc85890d3543de12e8293036608f45bf845d0bde0dd405450f58e5a18aa7ffc47d09ca153c7ff501788fe405a879c13f01f206ba878c41d21c543be2b390ed836643ae01e81e48137013403d87a90f8220b402f80610132026c22280d707c607b47ad50e9805609642b68f90a1cf1bcc12150e580f61ea43e0805f013203c40a681a8a1c701440298332a1c3175c3154f5ba02a017c1a28f5a9f5b3eb410150df88722b8430050dd805e023286dc4cb00bd3ff62178ffc8f6320543d850d9825e10b203bc22700eb01d40058076a1af1aec39350d58bd60a5411f50d38aaa123a868c04720293d860239098900b0c5433f8f61100907ae10f833283c707ac00781e2a19f0d5406350cd89ce)) (q (ReplayFast.packedGroup 6 0x16442bf869aa67f054c95f533d86d6090282cc4f506de4162453c46d114d4cee333848ca6731c942ab81430c36143c2c8857f21994cde13490928bbb175c2ee9150a32b01347a7882b232a3daa819c293011e002c0079033014d4cd60f281e3036a0c2c34d533385060242909cfd3009a484c41a5331808e12e48998444a65f00bc135808ea65b049c043523f829a48fa995c027086d4a8e2278ff8914f20ac7a7804d114e026425a92a2a65306cc1b58242a64f118c3048510a64b011c22353238a96122a990c25301054c7e20292fca63b4334285531ba1321ea485f882301024c6621b90ff823e43fa98bc495262b03ac26053138b0e1872988c0f1035d4bde7ea8080a5eb4bdc97a530f94ee1eca986c47509814c2e023805ea61311ac22253078032003c0665305836607a2981d07105094c0601391bca5ff15242a18ecaa5ef100497b52fd8a92065a97dd24f06014be60e38438a5ef0ffc75952f59d7a101478152f383863a9a978c55d10094bbe090927aa5db0d5421352eb81c6130a974c329063203fa82cd0590235475600591d48f6b01143da49cf939e134c4e552e7807a0334972c01903cd4b8e25a92e188da229a033c0670f6d4b7e0aa9104a5bb095404352db8292032a966c5310d930fe439e43498d920d2406a8314a593130453c52bf808a3e9403050c585e60bc49664af3a5924afa577d2c11bb92bb638a90c495d7050c1e74ae795ce2bcc575837915dd2b9e5738aed07062ba2573c37f071a2b9a3dac0230f694b667a28642a5af037c0be40dd81c2037400f52d5804e017a969c02b01053fce0228ff31ed50a9e15182a706654b460a192cf8e3a144a966c14308361c741e652cb827e144a964c253258146a67238f2f1d1a29de3e58f4f08e229da8adc567237521fe2bb90cc800746a443f87c10006456a8ddc02b23754b1e073801ea58b0bd40db90cca587096c12c8ed6a5834b0478182551db94b06127824b1dcd4afe6e58de71ba309246e852bd93f627e426689fea577011404b52b987ea0fc481252b7809a025a95ac24f255d372e129824d04a2372a959c253255d4836352920ca563222c43b48979012225a957c02b1fb610da7a6c6d50da618f25b9c03d018d2dae22f8b69864a01648034b67858648d47ac487fa3523d3443f4a7994f2213c267cb67099e132c5b54b6796d213545b9484f89ae213c2688b66a55b438c03952ab8972376a954c7b301054a9e23b866109114a96129864d0c054a8e0a68536915322a408452a1809a111a94fd28320394a7616187f10fde42fc7a780830002025a94dc12104a60212089c4630226091294cc37106e61ce294bc0e901be01ba94ac02f23fd4a4e23c848aa5231cb42945005a00a021a947c26f251b1794121528b88d212e48f7528981f610740d7528781f200c42088417083a467487180af04214a160ae80a4a507008c02290470132405402f83e301aa0abc0f68898a5031eec3e380830002026293fc019048549f60238444a4f700ac0405279816249de1b5811aa4eb1cf439b83190d061b827cfc6ed0a5a3e7a939c01f200e07d419946f18dde1bc42325271801600540f4526f82ca02a2936c5eb21f949ae2ab848ea4d30f9c85147718ee20fdc31b8faa88171d241ed840aa4cf18c439e52658c5e1ce2931c5df0c314986376873aa44b199c2444f8f80f60554270922501310d163db90bf104a3e3c1a2843888f7139423d8464a4bf01040d9858d2155497601490f784b2020a441c88321ed496e12e81b308c613ac2748b7f04860a4485152598e5a2df292bc3f90e7d4956286851309be1bfc929c79b10c2180a544c0391511494622e86350a6a0fe439c4345808e1ea4416805f00c2111c1a28faca49f1fac3fe5201a4023e8a3f3c2030fce15c291dc4e5247549362318616a49704bc275850c90970a1c7ac47e790961f9a924c4630a19449e36d8fbb0811443601b8147012512ce259910c8e6711ec3994fa5a24e1e9a095c12b1f49491e36885caa33f187430b86ef233d49163ce87b6a48711f40b380a4a4831c642ac850f08c6185291fc287015148f621082e4a47711f429b5239804618047a58082a46f060c16152359e9e1fba919cf4f243148c60098072a45f13c40bd522d8f8248ae4118436a453177c3215227904240f2912c7c91079488e013846d220a3f6421c52118d8648428c6c5eb23193dbe0138f6ea4431bcc851521f804a446a90ec1fd05bd485e0b780a49edf485c7b751fd89de47f290dc02d0ada10ea90cc04d08da026222bc82f08ad40f6013903d086d485e3d4856d104610e290ac54502a611c402684b90a4e2134909c7c9239148460ee8fb0a39f03cc8e751ad889e46b2907c28b01393dee2398f7aa41b0cf436d520b8a1e143435e86ef0d3548263d088290871481e2869205894210da901c14d220948061f8811aa3ff09ec04751fd8bde11928fdc14f2209473e02291cea3f316340f351f78ada3d7a8fac0eb09893d7e2eb8f5ea3e7013c7b351f189ca3e228f7c12109c205442938843108a1f344178109000a111214bc0a5052e029a8f6c79f010d178e25485e2a2ff06cc8bf50ad854242b28f5c4cb032147a60b7817106650a5e1fa8296893b127426151e7850e029a8f2c1350162046a8f1d1091ec1446e7b0804708d2446a8dfc0cf02d2) (ReplayFast.packedGroup 6 0x13ac84580c90a221afc1a782671f614f46058903ca79f4e443d353cd848e2b8a90ec44b1ee51636225858ca16f0a1c90e458d8b1a42da9e5c00b1e914f263318f52a78f190431f83f90bd24f16298873a887b159c21e412b89e204aa9e1c0471eb54f0627284751f11161601f844b0b0a11029dfc0470f6620ac7ad53bd8bca08fa9ddc66f09194ee61308090a76f11c404c53b58942441a89dd13b0c2d4ece23a848ea7633e746f553af88963ff29d6c67509214eae24a84bea73f198c2268f52a353092c04349e588ea2792322c04f204e46a481f463f8c8a117431f4179a73e05e49064f5b88d23d6a9d4c73d1f6e0fb41e7526d852a49b29d3c1f10c46076a9d2c3470db53ebe4048faea24f0cfc3528765224d4e8e34f86daa7431aac17f539f8d4a0bf29cec34b27371afc7d853998f060d5c7b65397834e0b929cac6e71fc94d761fb873ca1ef11cc9ae4fcb805643dc7e5921aa727491404151098e3a143a025c023008a442403040498092012c18a435186a21ae47d8539188da46529c7c3c30a21203e40787b888a7114c04c5389850e0b8a9c0c5570a194dae39286189faf050c7eb534788624baa94bc8c3003d3dde3b78f6c813b0d5c3bc8fec80bb339c674805d1b060274723804f204e40fc7bb845123530fd40378071252e03f40f983329eef01740188d82813b025433a8f0b27123b143388f37080a3ddc79781530a8e4d1c6f7809d1d1a04840c991a90fad027604a8f7727123b147978153268e37bc3388f370cea3c2c202936b013a3c74214824f13e502769b580951eee4e247628f2f02a64d1c6f786711e6e11a433a8f0b080a19241b59381013a092c7779329271b118c93c5381850e0a2c12085eb1e694dae04a8f7727123b147978153268e37bc3388f370cea3c2c2028649048e4a74145936aa68f19d478593891d8a19c479b840500ba360c017808d011e4e144e9813702e93dde7bb86751e164e2476286711e6e101402e8d830c92197479a84730516027412393469eef01746c184510c9219d478593891d8a19c479b84051eee0a1c7ac87c70fe60b0c123805d1b064d1e9a693471bdd3dde23693891d8a19d478586711e6e101402e8d830c923ddc79a828b1efa281c3e384290fe64cbc16193811bdd3dde9c48ec5029e3a3445e8f76a71700c40385389a71211e472386751e1611dc79a84671efa11d49c58f2ea7134e2482d538b8f8620bc7e9484d8f9221329c4c05d08a2360a9c3c54314894e161dd8428813b027491a82c2a70700cc181821d03c14e0602e8d830cea4d1c785537d9e3a093c6f753118492427293bc06f0b8e01b28dac0292365404627592768fe3052428746358e461a6a162d1b52229017633a8f0b0ce23cdc16283ff1e3a101476281430aae0fec32e8f350c6a391c88a87c31fd61f0485f804515b637bc011808305724c4402e42c58cba3cd433a8f0b0c6a391c14587f10c920b1480882c2a3cf139423a936ea02319d47858adb1bde093c78e824726f93e5e09080808f5f13ac09c90108c6b11e433a8f0b15b637bc32486350f5e3bbc10091e71f2d1ebe3d78f1d04ca18d423c86711e6e1fc433a8f0b0c92029c143938120b63b14202937d05894e063d78f1d04ca16e42e390138612078a3d7c63508f219c479b87f10cea3c2c56d8def0c92093c1ff91e7058518d63388f370cea3c2c6738ce90016005402a80570c6a3c749c083fb080a3b140a18557252606ac3d785b90b8e404c0b053818fe22b6c6f786751e1619246738ce926fe3bbc1329371066642b41b3823ca6ff080412582c68c6b11e43388f370cba1fc433a8f0b15b637bc03c864906ee093c1ff901d05861ecc14386350152005c00a937f08ca0914895c4eb22554dfe79b8f351e5e1cb423585d50bde1e6c39b84e114623a340ae84288c6b19d47858adb1bde093c80e87b3105619c479b83ff0cba0ddc00b84790a9613948fe84650c6a05c40b38f470e7210a4817c5c3214918d600b847909ca11942a5865d1e6a11ac021902f0c6949e60999278a6fb19d478581fd04023bbc9bdc309007a2b2a9b6c309007a06cc9bb47f1a6da2b6c6f780230cea3c2c3f890bf0366020c1278f1d048e4de6184803d26ef07a42dd81e0a6eb143c28684650e461c442549052a6e7048474653718606087c0f0536f8a9614ea9b6c7f1217e19d47858adb1bde008c8d98eeea6d7197479a534fa69e409296fc47125bd4da691a82c0a6cf05147cd49ed807209f4047464788c2191a4f5cfeb20f127962a9848a8f5f27ac2e385b91dde1ebc6f786751e160094100864923663e5c3db82871fd6018402180451e92391a3d7c6751e1608047ce8ec513da4d9c03287af0fe627944f383fd031a3c740a289c093cb19d4785864907f60b1c12382490392024478e83b713c927ae2e389eb1ddd4d9e0798ec493d719d47858201090e27aa9b2c5eb0c8d4d769ae8f6aa6c706cc230801ea06709848194fa59f4a017a9b0c0f900e94d7e3968a3ca113002c844535d8f8e1624315535b84c244329acc46b26494d5e01990f8a6ab00bc7b45353838e3bba9a8c48714a14d3e7db8646a69b00bc0475019882e40629a5c13721b94d261cb8761073d056e05a815b022d4d1e01882470496093c7778f1d036608849a2c30903c12dfe1328b7ea68708340d881e0a683))) (q (q (ReplayFast.packedGroup 6 0x11d42a98f8291bb153c17591f10a763d1409f88dca7db4fac3ef4fd59faa041a3efc07b0fbd4fae090812518b14fa6275812f0a1d4e5e37f8510a5ab1014161527f87d20aaa922c5e5244f1c9430d5209809a482289bc64d0c513d4e8d9824b039b1eec3f181cc9a071c942f2861899f7011489b4ceb844201d2639c07b05de0bb46394c9986d649fc08a4c738f3a1f0c7bd4be9849e3d4a5dfc29505c12e3e3d392268fc300f481e47df809a126617782ed0056491493d445388a201dc33a8227272e12420afc7e117d201ec17782ed177e33ac015815f24f64b543d9415f8fc22fa45df8ceb00561f7c03d82ef05da047c02687990f3a1ecc3e1808308a6310c5c7814d013211c467d815f18e6049c66a854b09312e3e2298c430162047c21644538fc22fa45df8ceb005601ec17782ed009a1e743e787c30f3220843d9812118e6155c229815519f6139487f445385de0bac229810e893313ac28787251a0614345c782e704b2326499485ed06d6482c24c811aa7cf12e49c34bbfa7ce410c5df53e78fc22fa4011804500f60bbc176846d0f3200243d3909918e6155c09f90e4a7cb13949c9c54f0a190846058811b1f460fc401880f902b608429a2c03d2689073617682e90052073287fd10721fe49ea822c66b0c311f8688687df80f61f7c65d87e1177e0114822824705de0bb40119392a3ef04d4814504584c22fa23f0c7df19761f8412e8c988fc31f7c65d87e10fbe32ec1308be90052091c17682e9208a1eec3f191f7039941163ef8cbb04c22fa401491748fc3098c68147df848e41141338c990fc22efc3ef802d208633aa3efd04504de340c1338c99048e1f845df91f700f60bbc17682e9039a1f7c96ac04d0f3147de2b3856d254633aa3f0c045004a08043f09002a08b091c03d8be9208a2efc02291f70f7640728fbc023048e1f8c8018c9904d247dc681500385da0ba48015045a08a2fa20e5c2ed05d200a40e54f5385d60ba40938f52a08b091c8228c9904d2340c03d804d23ee410c0158ceaa3ef0bbc17692452641411603d82ef05da00a402693929efb1e047f44f5387fa0e5a796c04725a93cae12691f69e4313ac09c85109c87097c1b38291047937ae23a854b112935fe2a284b908d2149a66ec54b091d336e018904480cf019c6bf845119ba336c0188deb0c8a390a6f5c0671afe11447fe8deb1e413c1e228848c9bd72b6c6f58f531e0e3bac01580830f663d3c2368f7d1e5a17ac23b865d23293bae7a98f0715b637ac0338d7f048e094c1258f2b1dd64f8e019822103664e2e2c381e49ea7019c6bf8451044e4e2c66e80671afe114411380750cea014c7a990c706ba4f7e37093d58d0a1ad499fc5a30b993fe6228822700ea19d401a8ff9267e10fc9cf86c100a6431c9d8c35d0dc14cfe01a844f1ec5481600e823e9d8309bc9a640bba1b61112033c0bb1d824ec405d8ec10aae019a4e7c82110523d3c3d8928280cf019c99f93d500ce4ebc79080270cce273c2478823240a21ca9eac0bb027e3b0299fce4308f244ee333848e939f011405d8ec1275e3c8401390e508ce11cc9ea848e80cf4ebc79080bb1d82009c79590e91dd6273c08f913b00ce128499f910680cf00f4289850d09d21c9c35d86bf0196033c078801903d2079c12381fd00ce020a99fd2af1046094c783926d11063cb4721847322f30114872513b8176155c76049cfa75e3c8405d8ec1110a155c05d8ec1094204fc289850d09d21c9c35989ce9e4f13e42324e8989424aba05dd3af1e422b6c6f5802727be02ea24fc045239102ee05d8f2b275e3c8456d8deb004e127c04187b7104a3fac9d78f2115b637ac01380f321d210e40328eeb0ace45e224fc0bb1e564ebc7908adb1bd6009c66e825304b23c1c77581b3093e44ec2b391bb023e0484744925b0162046c44a854b22363c9a89dc0bb1e562b6c6f582591dd606cc1298f07007a42aa24fd3af1e42009c233847908ea390c7938153267e488c0fe82338ace43aa05dc0bb275e3c8456d8deb004e337466d8233048e179489d86170c3220a435d85770f7a020408f81211d121c3486680b11f461a6c21884a908ca127c23a91f4846702ec9d78f2115b637ac01380830f6e2094119913aa7c33d2405482df05c201541f58f40a2774ebc79080270bca44ea119c2331dd64ebc7908adb1bd6098c8b28f06a7af09d42f291388467179405d93af1e422b6c6f5802719ba336c1348b81266e185c30c828707de159c35d857f0de610e48dd90cd0d36428c410811f086202e47a7811708ca053423c92bb1c8502ee3338f2b15b637ac9d78f21004e4f8404187b327ae175c03c80bb09be13943cd846f1e4d02ee56d8deb275e3c8479593e1255e12849eb802701061ecc7a785d70c9219d478391151c8611e43dd88690c061bfc3db8feb0a22142c24388bd13ea03cc84c84651366010c11980baa7c32b6c6f582530cea3c1a9ebcf2d0cba4f5a9eec46520a710c482953d79e5a4f7479585df275e3c8456d8deb004e4f5c41484390ace185c9efc24727b54f5e9d78f21004e4f5a4f5c9eb0f6d4f769d78f2115b637ac01390e91dd649b4783825327b7474c80e507388ee41ca9ecc82927af1ec47b051cb808a472c84c53d58cb23cb284ac13709d611e40468091001a004484a811aa7a744340a380370162) (ReplayFast.packedGroup 6 0x9b423c81070aae3e0a0e6c0a304da125c09381cc8f3b098c629449784c632821cfc5e50c29043e408810f073e09a4648439f8146091c01580830f761f8c8018b9f092e08445d741cd8146091c01580830f76204417582e90bca098c650839f0dfe07341ccc6670c29043e13680a38f3a043c0af855701462ffc5c38c05049e2e14173802b0bca020c3dd87b7102220941cc861b0ace3d4c21d8bfb094216442bf931c87330bac17486ff0e320e641ff8c1e970f1e74051815f021e2ffc5c282e705da0ba401587250286155c287851308c6128499c861b17f6159c1258f81087523762288cda8f3b028c0af810f17fe2fd424b8c050e4a1e745f992f702a2303c407c54b09ca1fc23cec15f021e2fd40518bff092e502c60244978056203a1cdc12f02ba42c42164397836644d2087c0a305de0bb4015807908f20e5c087855724d6041c1cd8567092e18347a991bb0872047c41088290a1e1f2c3cc87bd09ce13a4021808323660294127940487370e5c23c926b0cb219ac051810f020e0bbc175802b0736490c052814d02ba059439e879d11ba093c0928fd50105237666593ff19aa4ff4033479d986e31146218c3d049e4ff224bc5671ea60bbc17382ed005601e40ae80a50026010c3ce84990f6e047c0418117022a093c27986fb171a4d04641439b821e0bbc176802b00f2002c00a804300aa1e743db8083049e2372087c39708f2028c17782eb05da00ac03c85570e4a050c289850f0942125c23184df09d613a421b92af0c3620843e58799008602940a6810f1862092c8d94397970e0e6c1cb85672376159c01593eb17d2501c62c4be9823e159c7a9847905ce049c5c685e5190630dc2c884eb0162119408d837320a50e5e1cd8b8708f20bac174802b22be19ac61280810f762044660824f17d20e5c1ff8c78998300ac04087b30f960bbc17382eb171a179430d870d0e3e414c23284df09d6043461b4c2581462e1c8af866b08520e6c23c93eb1982309462c8c7909d6093c1ff89091f1133065c393eb023e028c8af866b085219641cd8479024e30dc2f2806719aa13ac3d5861b080a11946658fbf0e5a256a1cdcb87014600ac6508c53024e0e6c0404c9199062fa4625439b8f7620442f2915b05d60ba430b861b0cd61bfc1cd8cc0970f11e405192450ace4fdc5c391ba971305242884b878ace1c947a9940b192215fc2c882e7170e04845c490cd266e3e241b6843126812e1e2bf859105ce2e1c86693371f120db421891b2992300ac6258c2b02424bdc04081510f6e3244412854b09ca3ef421d53f78ace314c9fb940b89d649e2a04c0b1026600f418480ce973f08445cf5407849e3e429fbd3f7186107362b38ca1039a161c63e5135848644d411f540585de0bac0a68167021e138466553ff84961794641861b17024cdc386913491bb2e3417391b5190650145c0410785de0bac0158ca127fe30c409280810f661f2c083810d029a137c2708caf08fa23729ffc10109d64ffaa02c1e9060e42b2a01c16d23ed32662f28c98a803128406553ffa2d230c2407c24f17d2203c0415305807a0c2498241b1807a07a2051c66f0146057c2f281b1172a0bbc176802b00f2185c2b384391042011c3cc53f988fa059c05452f785de0bac015812125ee041a181c30303c549a63618fb0a29b05848a652478daa491a1cdc4010735028e2f28293047e0054120866901460b7c17083eb044a4fe430c86f324d2057438c8426a7ef04848dd524d8f321e9a7f8c72502863fc287ac46f21e9084623c8451267506c6337815f23e608440d88bfa9a07049c8dd421182be47cc5c28d03180a0bbc17382ed005601e412a81cd27ee020c2b3811f024a049c3d9924d17e62fd43cc804304214ff63968a00a7f71cb452e4d038cde340a8f9c47923e54fe62f282930c3209041d482e0a7ef00ac04087bb10220bac1748255039a0e7c2b386ff0c393e3e2388f8e83a700f40e951ef88d247ba9d4cfbf2751449e15f9126a66311a4998521388da484a9fac0272131088e3268222836309d40d84f6388a23d8a801c025200505e619e8178a6df13949b753a38eae4e8a7e9c46d1fa54cb6011932ca587094c961484f81e2213a5b5c32316d54fce33b90d2a27309d489c53e384d24f8a9f8c4511ec94d0e0199342a54311b4950532984ca4ca2968c55925a1497e12e925ea73b0ee49ce53378bca4cda9f6c03b087d46be2f691aea0cf038c7e745e78bce419a7e0c6d71f814f0622e861882bf057c904c26d228f17948a351b385ce30ac5c39340a28f1c94814c6670c313d4e0158f5294c72984518875b14c5153e20b82e482bf057c2a7802b00f60bbc176804d08da1e643ce84990f661f0c08f80831eb2026412a8287029a40a45c08c2a8363089c33480330b0e078c8a381e5036206d430e87190b46460c2e541cd805609540e6808298e719a4113845100ea4cec16f82e50922114c3e7c45d07d24bb43c4861882bf1f3c650804d005601ec17782ed0f32057c3d991748fbf037c0bd415f805601ec17782ed0f3231cc3d9815f23663dfc2c38c828f9f179413186690c2e159c015807b05de0bb4904454f805601ec17782eb05da1f7c092854f19960554270810f0f9e01343ce454f8fbe04945c6811f27da0b9c272854f1fe24704286870d09521a6c21993c0a7df)) (q (ReplayFast.packedGroup 6 0x5176695804728b9521e72893c31a7151f633a847724d52efe12f8bbea4b319d405e821b113251f4123825b1dd60b7c14a81b31c82192c2ab926b08ba11d41218fb71c7a150c92c547d8cea02f4a3e855724d6124422d847508ee1144a298d331f7e34dc69c8b7d8a861cb43258b7c80ef114407c8076977f197c5df54858ada42747c6548380564022a3fc64b26c951f633a821b113200aca3e947f086e2084415926b08ea52069e18e3ca8ff1284a3c547d8cea086c44c80bd0be200aca3e8821105220ac3de8087023e04942ab926b28f2116c23a84b10a1e1c9c3798be92786382aa3ec21b007a00ac21c947b8ace43e2a3cc55724d604fc43954778ada320e3258c82a8eb15b4865434588da0d12a39d01d2182417aa38c1af2732144aa37c28d2039226620b8898a8d7159c7c8545b8da21b4c3ca5233a4661eca9c4c271202506b60d6824705ca0b840fe828727110a3623980450f661edc7a78feb01323dac146805e972b2e540d75389808a012c80a811f0f4e06ac7a7945a835b00ac80e80450f661edc7a78feb00be018407881fd03592e5606f81aa8e1719dca3444bd84e22e5205ec0bd0ce61144a3440bda71202f4339842128d62204a37824704b2096c5d28ba31abe156ca3482e105ca0a442e485b50b823d043ca8797235e1bb4385873f097a11d427681630a6d51be87486730ab6434c22d84752632358c4168fd2a8db20ac7e9546ba71202f48748d2aa8d3156c248546788a21242a32c7c328c720bc7e954618436432ca2fc56721d706cc12e90eaa713086ca2b489984e20b922e9c3e30d76174a2afc58b0d7e078a1f1c5d30ba2157c2cb41ad835a0b8c0a6828725750a3606a83e3051a226205ec6730842156c869846708b602f49c49419a17e208c87f5389808a1ea43e09015208e07f49c440bd8ce6156c2488421017a091c12c825b05ca086c2e494191c4502f633990d308ea116c440855b0922514c09f80bca8bb3d6c71340bd8e1219cc21081ab035e143492b87950b920b8c17280bd07ea08b408d92d6a63300ac85f88232632021aa2dc14d012d516622c848ea8af1084339825d05c94a9e2aa92a6a8ab04840a88c30a8a700ac285850f0942047c51054518ce2434a313c6cb0d9a189aa27c4eb0272143a84bc0310c89307e1848c1e9eaf013c7ab40bb808e02ea834c55520d1309609a8c24a0af091482b9096a3c3152c8f0544da03a512e95787b30f6e20ac7f590daa8930c249f550db839a011c86d544788de149a7c0c5451f0147ae26391eaa88b094c86546df83d61b7aa21c5db284d510609281211d794b3e0a492cea87f11a40e5543d9ebe50ee43594398f7a4c82a1bc86b0f7a46d2a1ac433036a007aa19c547080a065296ac65125a950c6275811ca85f1aec2cb489f913e1cc27cacf95264150b68168d5c8bbb050c28945db8bb61772a15c8231f1950a62b390ca9eaf00cc7ab542788de072aa12c46f18790466994836b025a118c08c532b89424caaa11c80710d950867a2900ea83f09947a2541d8eea3eaaa0dc3d3045a0f32a0cc71d0f2d505e1f48424a82b10e45708604a82720ac9e15411829a47daa07c6510e061daaa06c36d0d35501e00c8b72a80b175c235879aa7ff175c23588068f1b1e3421453fd945629749fbc3ed0e794fae02f806125cf03c40fe92e6a00311fc0219000a7a71cb45b2538f828e14329c6c1b50ac91b7e36f85caa6cb175c301534983ce00640675341819e00640f4516f8aba45bc2cf532788ba029a98ec30725cd4c4e2b38c5290a7214c42d887aa60b047c81e52f790464caa929d38d2651491623f86d30daa0aa49b252178bae193480151e5829a46ce1fe8123188613540c7518580fa461266dc0fd19b54616270918b0a4d42c61e081e6a13b209c4348606a11f0fac1dd8422a1170e340bc5003805a15b412690de9fab0bc417a81e6843b00c407b80af0191083610e820d06653f36258869a9f7b04cc08d4f818972149a7a9c0df0665336e1838b7299ab094484e4ccb836609949a24cc182a2310a650c1490a193246132902c9907175c86f4c79806608748474c5384ca4c12622c30925b5310e0919062987b175c32692529027204c4354c37a11604c4275910d271e4f4a05ac0df016a10b2618c4050a8e064a0f5c20f03d5309627585108a4f0544270852696931cb45a44c1f816204cc5b94c0f908e149a0e5c07d039530162c5869a97ff0fc40bb4bfb8ada09343004bf5a41611925f9c12703252fa627591e4975f10040c941df853602a41f582e083af077c0eb4b9f80aa485a5cac309027a105c1e94b8d88c6186214bc057052d2e1e14d80a8970b1874993861a94433f3404347cb883a0894172479d84f21c9430e44978bca4612177c27926d50bb630a84630a150736235927c839713843cd415f8cd24c4a087c2f105e60f42086c2f705e6046a083c15f020e028c086826917f5043605182470056020c3dd87e3020e057c2f2810d1ea6400c0e58567172a07f433384510ba618542488f7d00e9043608380a302be098c5ff4107805601e417682ef0146091c04187b30f32010c3e587bb102211e417582e904da041c2ab839b24d60294308866b255e1284289850b023e137c895810d144230dc9a48c44820f028c123802b01061eec0878107014607343ce41078146) (q (ReplayFast.packedGroup 6 0x8cc1b9439d8aaa1e4a1b9d461039d08ce1b980bd0466073c123825b0cea086c16e90fd08ba118c1ce81b3047a047c1f38ccb29322ecc2aa889486e71b140e7821b0522091c11980bd06e60e7687791ba86e7086c12d8247023e04841ce8bb31762496c6a08fa317d243b40588deb06e6162c2bd817b0d3603ac8e146c5817a08cca5381ce873b086c9bd41cf8d8a08cc05e802b10960e747c688290f7a021c08f8479052602a47a480130016015433a8f8d104e1f8c2b681ce873b08cc362884b0cea08cc5d18ba5210e1b1423c802b05263d2400a80551a56021c3dd886910223d046af90d31ad21004a4e8703073a359a7a0c25f1c863ba67a082de9a57049c0908d5f1a7a097ca54484b88f2091c12c8ba5174619d49f046c59096421c7cc823300561b1404387b30f6e20947c68d2b0cea3ba48448477219317ac9c84ee9846600ac04387b7104a3e343dd88690f6601e42eb84730f36137c7748d5f293a35a47a7804d2392358c23a8551114d3ba6119802b010e1edc4128f8d04be3ba2844d0e91acd212e8438f99046600ac36280870f661edc7a788251f1a212c69546c5846602f409390e90d8a357a843c233264d3e6611980bd0056091c12c825b1a9a357c69586c501021ecc7a7884b1dd300ac8e394a91a791b166a68121281634f204bc04520be060404b4311850e384c823829508e63aa20e7c31103fa14f484381ce86230b7c1718f99018e1b141a58310868b07f48444233868a08cca304e238bee28ea1a2c02b0466020c3db8feb255e1284865856721d202f433a834508f20a4c7a480a90026002c021805700aa405402f81fd01e20b8c1f593f50cea491c62690c906650d160158233010643a41a280470056020c3db8c879fd64fd224cc29520490d1605e82ad0056312c6278e1328de0d12119c233093130be015938906124d142b3801908722dcc41480f1171f1ec482f4233848e19d410d949b043606cc1238b8f046646ea5c7c21b2966096c12380bd023e04845c780450242047c0d9926d005600f49a290f90ace10e441088291e9e1ec48e4905f0302441495d8473050e33647438f25047a30ae2758dea971f086c0d9803d268a43b46038e071812162c92d80b123ee2fa48c39053003e0fc40748deb02f5126612d824721d202f424c847905263d2405480130016005402a823d07e20bcc33a82df05c208947a080ff2962321a24cc6752966096c12390e9055a00ac711804509322e3c77484770bd6435400c800f08da0d148ca80810f4e20849824b8f855a52cc24c824721d200ac5c7834501012e3e08f81212816011433a8e7108ee17ac86a8019001e11b48ca8b8e8933096c874802b0bae11cc24c8121185639a4313d1f7029a52d224cc5d7008a43a40158079093202048dd85f90c4d30ae09084730056502c6158c2f051a00ac03c8c2b185e1044411880709be43fc2a58e6d02a652d60798fa49c4743a40158e23008e52d4a5bd09b010152d6090940b1c0552ce12394b3296a19d410d949aa96b02f4874825b2966086c4e746278f76162414684730c4d273e01e802b24da43e466585671c2e3afc62c8c5d087211cc4e754b3848e43a405e8c4d18a219d4a598e1308f24f8614993e0a967011405e90e90cea313c6258247055a00aca598ea908ee17ac86a8019001e11b41a28411232a020441187a7260952ce02280bd04b643a47508c4f18960ab401580790bae0a3423984111046201c26f92791cb23e3c87f854b1d4940e614a9038a9630e8ca57c3a7018d517ea2f8438a95b0734a55c82b0f6552a693c84632679064607985490242064443e8080a64f02f48748d4ca113097414990fd21124c9aa53c25b0436332c6a850eb843643aaa50c74302f152660d9803d199607841838426a6b31c0c20083a085b71ca4852874f0eaa29420cec82b26b102f605e94a105b6528433a80bd08f202a47a4801300165264171822505c2097c0ce848ea933066ca4c42db84360b6aa52c2f305ea09120cec1a1033a4672a51c21b0ce60b92a50c2930179527e37f9452a93b1c0ca3f53fb8c964feaa4dc29305bd220e2b6941485b7220c20b82daa933105c20e819f2339525e12f90d4a92b165c2e75357875a090a885c21926ad427684e84388ddf06cc92d855721ca143435e87270dde1bcc92c50f1a1e2442a915c5d70c9617fa872c5570a1d3e960228fa4a0c3155c8304e2384b2096c7114eeb8612501a5dfc019001e033a208c7a90f824a0a0d6c21b199502f605e8bbf2916091c12c867508a61044775841705c20b9420b86750aae050c0d68b9503562e945d183f51e813bae12d82590056357c022855724d604fca3c846709422df691590e4882319d4123845304b6086c44c82e505be3bac20882870aae49ac233845b08ea11dc39e8b7d208e524ea0c87c096fb35e45be8d7ca9230bc417983c8a91f116c24653c988a24f221f1c6890dc20f8aa46c25d05bd4d862289360a91719d4a44ce8928f1521e12e84529003431c8c188010dc1501ea039344a4b30974121434580560d12641c4e5114d2efe05e867524b2320c123825904b6114c7168e23082e2efc1708e2b050e192c2eb93191c4e43d4437882f28b94c662a993b29907496433a80bd005651f42ab926b0922116c23a8451263220b4a43945d0ada320c69b93c31c9d) (ReplayFast.packedGroup 6 0x27ae8739134939f1dbc29a484b9fd24e640d7480184c61862051c031043a033c17b83328097028c337804a8f9f139409f93928f4351e409f926b096212a422d90e50e1a1a6c2bb84968f3312e4109c5430e5a2dda025c02b0096020c3db882504251bbe2318510814703f405142cf85aa0b3c11f454f81f243c494340fd844e00c433a84511ec601d402980fd0823124471185551ee64f7c86341038cea11449f88f631472014c18c84910aaa3dcc40040a38096040c20881cf0056020c95787b30146355c20c8453a426362220cc4750a96320a208c02b28e640743d992af062320ac8ca41038096073c0158d350206021c3db8feb104a10dc0e780a31c3a06ee0158f608207073c081948b1c39028e25080a28207049c8a78e3e814719d4a3c40978cde125a025c09700960ddc1238c73012e4f5c02580970cd2028c09391c28147025c123804b04aa040c33485e5092e18642bb858301462e945d18d4d28f21c3486140a38056025c24b8567087220847a788230bca091c051804b04aa30bc1888c4f189a31449de8411219a0074233846482074f5c334802b092e159c21c88211056040c6818e1282074fbca2e4097809609541bb8247039e19d404b8031044e11442298f6305be0b94711807500a601441f48355109632548714097809609540e7802b012e049c08191bb0ace43ac04090bf0f41025e0258255048e073c0dd8419012e19d42a7441986ee387409f8418837719d4025825506ee091c0e7811f0832153c10d82470a9e00f40e7802b24da43e42b38439104220a47a787b1037631bc6358d571da211cc941454f839e3a9c6178d64883319d470e8e29043606ee91e86ee8207073c7148097807a086ca3d91ba809706ec3378103009605fc1238097044e114416f82e500ea4eec3e78490812f06ec081804b23ae00ac08f812108324f5c12381210cde00ac2f284970c32159c21c882110523d3c3d880971766350204bc11f20be025c0788181050e43bc9de939d0032003c06344199a5e30247038be909d637ac88d8e3c8377040c0258247039e334c71f8cd10cea10646bd8227037510660158045296e334c08f81211d0a2fa48fb84eb029a37ac0798f2307c711c47d2410382060f8c123866f0062089c2a743e38206091c21a83e2882b047c8ad43e3844e19d422893f105ca388c9a2840d082a10641f18a388207442c08181fd0096073c01589cf18b2012c08181fd139e073c3cc49cf839e00ac69a914f13d60202081d10b0096040c0e7802b139e3166a0591c71a8d273e0e7804b0f32040a3d0c46d192d1e66022802b0292502c3cc8121296d1e6602290990f521e9c4118f4f086e47242508e93037f152c8594103839e00ac69a914f237602042b387b727123fac71481c320f1012e12381bf0096040c62f8c5b044e19d40ddc45105be0b941f48a388207091c229404b837e073c015804b03fa040c6a88e171d7a011433a919900c1040e1238f990cea125c2e080ad8aae1242025c1bf048e073c01582ad0f42354470b8ebd18b23174056811f2376012c040856703860a348a48ebe815b06fc70b80ad0372273a056c1cf1d7a19d40228c5b18be091c01580791d42179424b86190ace15dc2c18439237620844148f4f0f62455482f81bb01e21e6405690191d7611c4823810301320a1c72e814d05ba4ef48c38fa3273a3e2c983501988da4864081814d204639723d0c2470cea1e847ccc675039e38fc6178d7a8f434fbc3d04c2f805651e493584a108ce42dc21b47a185be0a1c01584970ace10e44108f4f10561e8423690471fa635e23d0d4811a5d06fe0df8031048e089c33a854f88a24fc47b182e5082a3e62109c4390ace125a0dfd10b0426073c0df811f027a355c02591bb03fa159c0e193891d4d06fe1098675048e073c0df854f03fa012c6ab940b2031153e12381cf0a9e355c617804b25e646ea0dfc213039e00ac03c87a10436502c33a82472032355c0df8ea6a033105c2ab926b05c206ac80c847505224b5a3d0c675048e073c01580790a9e355c6178ea7281606fe731846d020701140df8439104220a47a787b10132455408181bb0f4106fe0e181bf210d475e33a91c3a2b6125a109c1cf2216084a8ccc7a90f97466424b42138cea091c60b8e1d183604f420b87cb05ca0b8410982910666155c5ca51a1875a033a8cac4cb25c1453e090940b1c1942de41088291e9e1ec48aa90b7208d442e33485e505dd325e64b8c930822359287ec669229d43be02292bb00c20a1c0fe82dca1db44bc992508988e613840aa9290a10f011495f806102064932808c725170931e67a78bb2947300c403891d700e9212e69582df05ca0fa420f92ec8ba70fb43214299805646820e7c5d3039e28e414c45d3839e0a640198227048e34ac33a845127e23d8c16f82e51c4631e41f490e28533073c22886751096073c11385f1086a174a119c2990465212e0e782270be210d433a8451109528e6a14910a8ba7124403a85d314713e6602982271c46097c86a8e4305ca431c87184190d121b82711c6d50da2174251cd0cb1c4628e27a0c4df28a534ae17882f503c12ece8fb814d2431212e03a84911096174e7be85d2909728e42fd8a3a84670a7419941cf839e08cc10d8675052652323f1c13920211b1625091e086e73d6431192a08467))))) (q (q (q (ReplayFast.packedGroup 6 0x15e60dd8ebb1f3a379409f8557199e333496588730a1a13a427391e31af23b9478d857920e93b9602284630dfe06ec75d812f0056461c7808ee50f761ecc3db88411e9e3fac41291151ed6455482f91071e4a0acc15a84d709aa22043b680669dcb40748da82471dca06cc4f551e38aae04fc28684e701f20874a3892c8a30f06ec75d8557017a3e0c79141bb95b606ea84ac473241d06ee6f281bb1c7a04bc74190951e3645a601591c6a12b06ec71e812f1d06053c7fe844d08da35e401194b4837704bc7418121199e33340dd8f1b1fd235e401191e28377333c66681bb0c4e35e210bc40501e64bf20ddc12f1d06048493d87b71fd606ea097c13509d6085c71e8479199e2fa444a855500ce15048fb814d275e3c6c84a8de5005604bc75d91691af2011c07990990f521eb441187dd220e06542508405230e3c0414993caa2d3333c666862788a2425a10bd3af1e3604bc27580950c4e35e49a58de5005647dc0588135240205340bd9219042e0872313c46d275e3c6c0978ebb004e189a63cd4111f4904be0978c78873711e41cd4c7989d6155c2868f9d095e45a46f28f1b18f238f28a5c52f22955316228867128d1448e0069122a12709948494afb84b6093c78c4af595ea2bec2648af6a9874f8406654c1a306031a970c02901053f267e492e0a97f0e9c12154bd9cee3c240aa8e30a16342c40f252c38c6e4b061fb873897074b0c9604b4ba97201725a3c4d714e92d165318b4b168a2e0c5a34b4b8e961d4c3a28b4a97071d943a78b82968f1d2c3a18b4697071d6c5c154bb864a1a642604b05859a0d4ca0b4b0395e22c0c3a48b04a97309641298ed8a96f01746ec824d1b994da69b48f6a986f12bc61b4c87990e1f0a898c4eb283113d627581350a190dbe27a836e9aff3d6c8988d7ea343468479051a58e324692971d0f70f861ca441792e30a6941562729054a36f00dc8db413b806e04ec8db4ca18a963282a59c44d26450a363d98f4f222a0a3266ac64d19a94c8e23a9322a45b48b404c4b8589ca2e123f8c54b09ca1c943f854b18cb2123aa53c0232235526e3dc87dd19831514660549984de4432a4ac023010d52360a79218a343052405891a117d144ce23884b922664b82a45c3570d6a1e2c370508b8eb6422a927c2fd249e081aa40c33b0601214e366855d10a551eea3d824f04963b8aa3dceff04aa3b62a37c03d061207a2070c0df01c20292a30c2db14a531e6015812f0a1a128421b8c791041205623c93f28e6713943998fd110295176217847aa883029c1fa80a486c71bac1b15431824a093c043542988f2123a9dbc045276d4f8635b86e0a7bf0fb41f386fc9f0b00c47c2539385ea0bc401e81e6a71304bc926537b8bbe11ea9acc32306424d629a0c28705164d029acc5e5055652928c6c2f505e646329a0c2f505e640946824bcd9792053c5e64c2da49a30b261cc2f302422fa461c5327848e4a32992c26d251b0bd4179928ca60f0ff445d490987fa2422982c32306420bd4179823d048617ac1554a1d85e60bc450cca19143a0e0c51752f39782080464d5235a46a3352947c2f505e64a3a96ec42f0076401a917c2f305ee50c2703c2731c0d126617a82f30931043e0a4810e979b053417982f717922f340a9811d09e22f8208ac321064a0bcc17b8115245e043296bc2f505e6098c946529184ba381a8fcc2f505e247e2703c2191c0d043e392810ea50f0a7c23f85df0cb61902941c4e12661408e0279022a4e704e4926c4eb0219467e064834f019d18768cf871f0c39475e138872502bd470e2c191909f7b0b7418d8327084d0dbe058836f1f7946fe37f9008a333096ca4e5187816247dc09a91bf1ff521fe2c1887ea2ef47a45c38332a0a3008c184803d008e434402f81fd01e241449a24f7586aa03fa433c01d1ee920fe01290988ed71c0ca4e876b107e219a8b9c66d22e50bb638c82eca2e71c6430e515ba3a64cb28a7c5e52311452623e91f0a1ff11ac25c93c30e5a43f641888470a4943c60588fbc88af115c9e150ef829a443a0b6c16d221d41ae012906aa1d719d424650c3868e080a85bc479216719d42475087a78637e283cc64b0e5a2a4a835cf6104b245ca811c42f006a401a060c46b0e5a150c25c852a80df3e84018806f01824fb280cc12500524b727f4c035089a1912483c907038e243a7ccc6930e4d038e07184c496c32d844388b529027204c9ac4b8d84b6096477141098972054429384e10246210c42287cd105e2e340844b9f88fa2e7a5e7cbcf179a0cca7c5c29322ed3df63968b7a9c0f00cc6954d518a8a4a2a681c0df2339325e28280cc99073414683833298e710842ac81ae98e31cb45294c6d98da31c419945d1805642fc4118081087210dc08f85d098df037c0bb468b8e3a513a31ac7110c691a0636886d50d021a2ca4a4c6b84be08fa62fc4a9016603225d2c309007a2e9262ec40120fd3166a208e85024e398a628c43709421f3a617c3c10199302620c854b0f66208487f4bb388da3e9210bc4a12459082e10b820b06652e9621c84370ace12849a04b858a9650622e8c56709422e1216fc66905be43f49e085771efa07e42e840b98172046a5c6c0051eb507de93981f70665105630e8b8d082a143a575d4ab1fa50066275814306d62bac08d87110e46006405c906b0485) (ReplayFast.packedGroup 6 0x423c73a45919bae009c041824724f6047c71790a9025e3ca43d3882120be455421b843901e207f4250856703861642794cf4f25be3ca49db50a9981238ba847ce2f0f661edc7a7882525be31440974ebd8aae1edc4128ebca023009c88d4fff88f249aa1f1c15307c53c963338f249ff33d448e44ff58056468c8e44fa79f4e3f1656d8dd69f4f529c0978f879f0e3bfc2a584e51f4e375c257938e9f4f3e1c77f854b09ca008c7b087a9217e020408f8fa69f0f011c2a584e5004e2b6c7c34fbba7ea3ee620c87a69f0f4c6c6eb4f57804e011c29f8ead0a96139498d453f8a9613940b38cdd27f2479c29f877123c13ca60a691f71ce93c9666e812f08a2124424685550aae11e40338ead1c5e3c760a980c128c62112604c4e5181127ae2ab8479091e19ac033839b1cea32647828e3f1e4604ba2c8d1671dad15fe9098e2e89e7179413493370366185c30c85910afe27ac37990530d3613cc2324f1b804e1e7c80e4f198bbe0a7c94385a70152190c05f86149e2b11e47c1400f801e44821c9c153212907660ec83928d431a8436d4f0f8dea1cda781c14920213c060f982aa9dd311fc7c34805a1520292120c5e504811bee37d91348b3b3f4c89f8f8c8b37166c2ce8804821311a40844ee79d26054c7064eb788962b62297c52f23e9220e01688829c731a0c34885969bc3037c2988176963f2c7c36d4d7587aa0f5c50248a58c422292662cfc1003e03b426248a58e62194c43c88a4998715449d94145828a4cca11bcadb1986331471c82370c4e35d238fc4510c89182638686090e3e4f7211bd3af1e1e08dc78a8e390a9613946f0802b28321ea411b8f151ec238fc75b4e399c72378411b8f1509ca4ebc6048f0e9c7f11d42a98167173e02a424785391c7e130a305c4e520ea12bc2178475194247848c486bb0de2182c3934e7f824239fa770d2e918dd39fe53b87b325dd2bee0a881211f724bba11bc23715b63782289c49f0f8620bc9e142378a2a12e42898eb70a8a529c6ba8031242647bc71c8e7f204e40fc02780b123ea230400f823717d1144e28993af1e1d144e03c8469005604fc2ab8ee7105a42fc41194190106441c21c84df09d6128440385130bea3b8457d4ee78aae4f0c7e98f5b1aea38e4021803101f211e493b848e9dc31c9478c44898a9611d42444ebda76a492a57dc067048e095457d8ee10e1a0e5e2f283969d0b3edc8124e3f8d2613b4961853a8a7314dc29c84ef2585217642e8876963f4ac43294393869a4e6a1c2c393070a2c7a594c4b9165137ae3528fc52419379e2048fbb24192c861bd838f07122c826e5c41f1b962e0c6eb457d885e15f48c84c9988ee52c20cdc19b211d213e1368c98899f213c267422388e6088a6bdc0b1240130e60938c3899a701048fc43e18d6252021b1c3e106c533460d9925898b311447ab415f84ea057a24ec347274503ae075914a81cf039c24e409b88da026a618c14926e9303e13f933896c33f5499a49e588c6482a44ac6f508c9157e3e090bf2369107e20f8f1d1ffa107c2258f1c885b1afc981855e883f2b6c6f389e51d7a107c62c927b0f6e3fac742802b19a633448e38f611c7e189c6bd441f95b6379c6698c0f023e13ac5f4841f09ea2254250847916c1107e4f28adb1bce303c669811f09d62fa48c38deb025e10b475e841f00561554033842925ea30c488d8d7a986304bc22891f509722cd2607c9e51d7a107c7818adb1bce49ec44287b909421f7427a91f70a9615540a6812f1862019a4f2cff50aae3b9c71f89e51af6009c09f8ee909421f3c27a850d025e3a1426f847102aa4b7c7d287c509aa132c6074ee99dce2d8671f9107104220ac20c8fd3025d279622894c513ca3dcc033812f1e521cb42a1855709722d82773c47920b63b9c2288d7a9dcf11e493594511e4a04bc2729243173e059c9fc8fff002e130c9b7869307ee4992385c87d24f5107e20f8f1d0e1635ec8f9804b26aa379a385c41f1e3a1c2c0258f1b1bcd1c2e20f8ee91e39107e3858ebd083e35ec33a844b0b1a12347738475004a3c0220fccd319a200d42268ff90cea3d8c113805300a2107c171829114711c2e3858d7b1e4a4154097470b99a611343858ff8a3873d3ca465187816231628aec51f025d3c960238f5b106a1f247928e3f24324b7c0a691f71d093c9679280231feb2b6c6f34f2588f2011c7ad88350f6212e428a911b00be3af40788557027e49ac82d81a90b8647d452284d914913c8e2a184e121fd3c6e78d8f9d1d793c6e33a8a891dce009466e8f01a23604ba66ec47519b93ba633a802708f23ba475e911b19ba04ba774c4790cea49aa32fc5772385077e80b8055053e197c0ef8ee89dcb11dc7fa4ebb88a23dca741c267269938f64168835217e1ec43e491b5253d379612392ae9af310140334ccf8bae4a92666c28b22b92df622e86148af311dc32e926a837711e48d385eb0552005400b8465015244ac812412f96fa15e471e847903763aec93586490aae4a4c7ce8de5027e04bc741807d089619d432e86671e363c047928f2304a6175c95784a124a92df62bc8e3d08f206ec75d926b0cba11ac792457988da06ec75d8f9d1bca04fc2ab8579094212bc78d802b16fa35e407c81a9029a01349164b7d83763aec7ce8de50af212bc78d802b094204fc2ab804516f9)) (q (ReplayFast.packedGroup 6 0x366100937f0e921d6c57240098ce200240e88323064219741558649062e03649ac82230b72112c2128645038a2f041458362838b1a2434a8727038a3e9c686422381b2121c00481d106460c8432e82ab0c921a6419285b90896170c2618b790c8a088c5de81c51a09088e19183210556088c5e08bc5176a0a2c2eb843d20062e444f68ba284470c9434c84c3038a33b495e82231ede09f464d422399da009c23682e717d64abc71e919528e50716022828b1bd6071416182010445191660e8c171816175c801939317f910f62eb8a570879088e88a87c10f8e42fc4318589203a191464e8c95080a088c62687550aae2832322c6450bae088c3f48bef2102288a3f4c74928fd19166848be707fe00e420f827d1a55036600483210d2a197439c81d106460aac3248689062e0bd417982f10cce036498282450baa19141459341178234343f487ef17d6224c13592f3084a1c9c66b870315a11fbe5e080232012020c38187bb19ae1fcc13292f3058d1fa615983ff19ae09ac5f5802320121d244f7464586460c8432e82ab141110f65d1802920124b843dd87f30b120b0c3a4822286c72ef45e286950d120c8418b8bb1084a1c9c52a41c5808a0c8434a87390fde3d3c88a92bb1ed6053423891e719f90366190865d06460aac18b80d9084a10ac17a82f3260a09141de83bb037b118c87240d98cba199c3248c1d06460c8415586950d120bd41799305048a3d1c06c8bfd04ca28da06cd305172e009460b86950d1203645e4826b146d03662eb82f305e2402404186ff0f763f144348265079a461c7af8505087900260e8832306421974155869505ea0bcc5558abf0ce2199c39c8245001230842288f470cce19c422886970d1201242e78597006a10fc2818a2514761d24531400986421a5439c845106460aac004864480931a2418b86e080130a2c03d805b0d2e1a2417382f305e2281c03a8a031422281450a89e3067e35d41bc86cd03de0d8c40587e900920c541038f7b038e07140de87c1141e00242cb80d9006a10fc8338a0a8c8b11742288d0d0c8a42f463a4abf83a20c8c190865d05560c5c2288671085601d40d38f4729492aae02d81d10cba00cc8b38d2b0c1e42a45554abb94060de45024aab83720c8c19082ab0d2a1a2418b82f305e219c42db84250e4e2aac55d8abd16122c3c58a8b1706721aac5914abb85e60bc455d833f157e2c345898b1d16360de43528ace957f0cfc17982f1157e2c645888b0b03de0dfc355924e957f0bcc178875b2116019c1bf8b0695772aec55f908b15812aae55582b31586335c1458c0695570c8434a873905e60bc45558b4d164e2d3c5988b4315a60d1c34f8b2387062b3e0f7924e95572b3c51781ed05e60bc45558b23165a0ce43558383249d2aae34f8aab0e861fb444893a4959f0bcc1788ac515922b3c5688383294142a60e8803304ca34aa7d3cfa719ad295e132930494ab0ffc3818b16946f1c9c7e241d18c9219742d785bb0b8e19c43338a3704420c8c19082ab064a016417a82f305ee4c140e88244946f0c8c18b822b25460c8434a873903fa0aac1928a5514ae320c64d8ced0ada28da52bca0f14ae46342b690a917f946368548c0a94af42a460b4a55997a31fc6548cb70ada283e52a8a0f0c4a295a8c4c6110e8625628c3cbfd1e56302a8b3c0331fa9452e1ff82c29f0b0bc417b8f84a27f32141008bb0a26b31fc2b68ca8a24350143d950a9809a37ae236828b26d115fe2bf8704958f0cf46f54ac385e60bc456382f305e20dfc1c68ac2a09f0ffc2028c5a9fb708dc34a868906420c5c17982f1084a1c9c6518703143628725a0cbc51f4e2ec2599d18d26092cae34a868906420c5c17982f106ee1c0c212872716822cac1bc8b32944700e47ea4a1b94360de45114fc59842301c7d3c3ff14393e1e1d190929eaf00ac7ed843a9e531bf48294f258dde4daa782c3e905a210aa76bc3ed0e753ab61f687790855085610a8a38852f0cbc14b461b88c2186a73ac8c9116a0ad44584e2f89a6232a1b2c3df06c9191e22c86469ad7016c07f4aab868e07b41034aa98eb21d1c554478d834e1e324efcd6b0a3e277c28e89d68a3f147c2908a4a954b0fac0bb4aa38e9a2aaa550caa115461d0c5524dd78cee123a6e5c127024a397a6b5ca53148a148c4ec4ca584ba413a3c7c6d10da61e3a638c1a701fd2bde230801d0489237625c88c0912f4df412882531bc516462c8824f04b63c422c8cddb04a237d20ebc1d724d115fe44b836280d301a49d78efe80d33f1403f80691ad615fc75688dd0b2127ae2a18c7091bb2374097857f1d5a0e6c73a84e11ffe01a46b589eb083e01e446e812f00d235ac9e1865d1e0a20b246ec0691ad615fc75688dd1dfe3e746eb8f570afe3ab47ce88dd1dfe01a42c88d6a91bb15fc82a8eac80d301a42bf8ead08ea1916228905a80d301a42bf93611d5901a611080690afe2374756406980d201440978adb098a12e479282851b962bda2bfcadb1bae191477f8ca5194638bc09794a71ad63fa42bf4e2fa9663e1c6b546458c8a3e9c6b546459f8a3ca47178ca519460844228841f0c8a43a40198ed6a11f11449914f2995b6423c6eb4f05a7fe3c12792cf251e5101be227804f00dd423e6048f55a42604ba794cf551e093af60a693b68b23375c01385911d7a) (ReplayFast.packedGroup 6 0x32c49e1882d106a208c3d881670942441c56d8bd682cf133c02f414b80124eca01cccdd0013002433a803902ce32dc0d88c7f04b2095c5eb814b00d106c6004824705ea0bc40d88009048e0bd417885bb007a07820ccc1a3014900e60048247251a066401c8009038a09341288bd5190a052e0048247029507160cc80390012091c64a8be70492107c0a5c14b0121066601c800904a6092c9938c9480730024123928d001200e4129824f083e332c2dd8c528073002412382f505e200e42dd81b0807319d400482470c920bd417982f103c2078c66980210072159c2db85b917b62f9c599823d04862fac14385d50ce22fbc2358439104e21a42c485ff21c243d43a1874717c2152c5af4167a64e002633a800881b30a1c044c8a12039012601f842f06462da2004c667001211e432e869506421a6419280891a0a012433887391a1203640b393f90aa6130c29c40d98d320c9467b84c101471cb425c8a4a809302240e2804917ce0c841928323062e31b400486490ce2342420293af00ba00ac04187bb0f6e1fcc7f582c3050e40fc7b08bbc811319c40e280090cba192419083170112066421580a31a1a31ec06c87bb0a0103662eb886901b2408c62c8cf117f6327206cc2231789028e18b832108561a5439c86970646028c2028a3113e614043dd87f325aa0a1c81f94a50baa168c1b187ee81470c8434a873906460c5c34782f118ea03643dd8827203a2e848118c5918c6313401580a3243503662eb8317064210ac344832305e60bc443487f3199e46647af86ff18b6159c1e58265189a2fec63192a304562e8437080d88a034a6c9708085023e30e4a4882651859088e8539102833302240e280090332155c1118bc522061ecc4158e3f278633fa111c47903a3114424541998aae0024044865d06421a5439c81c50c921a5c19182f1033240fca528f490baa3d1c2d1800b03a216e422585c70b8641c432280230a02402411186250e8e2932322cbb520062e8a280c0232012294c3ac8a6083330024044865d0332074634c83251c7e130c9f38cfc83330a1c00481c508f219242eb81990f5220b443690f5252611442258e3f19c22ee4957802b21b5066685f88631046407466791990dfe122c228844b17622ed49da85dc8113197402481c5001211e43248beb17de175c04482870332155c0e88be121ea21bc417905b08a24f0c5c841d1a486002c0e892928333012419086950cba1ce45f78beb038a002423c831708562f442028199090e4c8c5f0872d167906665f7848b080a40ba044c0490cba07140048089207e2e445f585d717de0c8434a873908f21a5c19183171e9202a42d1800b03a206642158bd1080a28c41b1c625145106660a6832306420c5c192816702ba2f845e784e10331074632482f10b72112c2e3907117b6400c5ea4089801219745f585d717de071423c864906460c8418b8325015211ac044816702ba2f845e784e121ea01f4a11419988f2122c050c541266102265f78321062e10ac5e88405140d01269b3910d1f36197400481c5062e410423c83210112005c05080a9045e119402481410845012628083230cba00240e28049062e08ac0cc8a1d227e279a0ccc5010646197400481c500920c5c115819907fe2b0c3388b41040232720ccc1c50ce2019c0a0904e8143197400481c52082022419186970b46012418b822b0d2a1a2419080a1033619c439c87270332074456180671f3a413a0e8c2f305e20acc55d913e8333066450e913e83330bcc1788abd15922b345628ad315a218941c18cd6811302241918049062e08ac23c86970d124b7405290070b2e066c462867103320d8c2b68bbd083e0744684436399e22ed466381d187fe080447b41998d121a543938c95190a32741ff870312b1012634b86950d120c8418b90272046013c9a6802f21ba066c803826704d6165c46283630ce249dc39c8c9d0e4e066402481d086c71a5434483210ce249dc39c8727033201240e88d090ada33c20e8d04f12ae25643a1895a838b002432e86970d1207440e28bd706c6408c9a68ca9251e099c1358cb718fe165c65186710ada2cac11b43638cba07440e28bd7251e19740e881c517ae0d8c5d48649196e410463f80250c8a437c65446458cba00240e881c517ae11e47d0844b27da141424543638ace199c65b836315b232a42b6843da08231fa1b1c5670b8e112c511913483a332f42eb81d0838b002432481c506c610f430081d0887b408c654802b06460c8418b868f05e2219443588250f7a10ec051c0870942047c0514363838a19245d48667247232da0e2c1c503a3199c65b41c5801207148118c59226907162b381c5272631fc2b69075195107165d481fd01a1002632e869506460c8417a82f305ee0aac0e88009197a300423981c506c62ea4022843d0c8a2f5c80e87b31e9e02640a6824508ba118c08e8c3323f64b7c62a8cb10aa614ec33887388c8b159c65b8a2318fe15b475b8ca8887b002432481c5196e197465e85d706c62ea491c8bd7260a09ac3388fda86c7197400481c503a2192422883631ffa32a21b1ccb706c632dc65e85d705ea0bc4300886b0f7a10f463f889325a62f5a21eccb70c0221944128f8c86c7159c2b6916718fd071632e9358801307140044223941a284c3a68a14838b0c8c32e86970b45))) (q (q (ReplayFast.packedGroup 6 0x51616f8e5b0076115472c824d028a398a22ad3cd0075110601589e8850351040bb40bb8502396201dc03b1cb227bc3218d3b008e00ec16f8e5b004e11046d492af01a2020c0ff87b30f6e20ac7f5882500be10e435680bb0996436c224d16f089102ee3218d3b004e11046d480830f6e209421c85671fd64abc25080470076396405d94491cb902ee2208da905be396c3218d3b004e020c3db88250872159c7f587b310561eec40880d1255e1284023803b1cb202ec9e184551cc24fac0df91e105f2047c37f83a1057e4012321c03b1cb23a0c01d8e591b52190c4f7c58d1cbd190e4f78e65005600ec72c8c590cba11dc70091ab050e06cc84685eb047e507c32149ef805600ec72c82df1cb6020c3d98f4f18b229f470044418076410472c406f87fe41ea01dc4411cca11dc01d8e630cae3c1c03749e9a7224aa2037c03b1cc601bc69d479d8ace4562227c665232d110601d8e63088234ec8d68e5f005a0b7c72d82111c020a2c8d58ec11b510b1602282c4888300ec731806f85be396c0378da922ca161472f406f80765264731403b85be396c01d8e5f0ada3e3441388691ebe39940378ebb1a7501be16f8f6f1cb500ee0378d3b008e0b7c72d82010f3a36a401d844b08824874732864d1bd6380423c848d0b7627a2037c06f243a3992037c79d1b52113c0378e00889f1e746d492a30ace113c16f8e5b0516193453e87c10f8e218c3f9932f269a181c1618e5d141208b41bf8a1e8f3b0b7c72d879d22c634ea3cec9ef0f3a39924f7d4751cbe00a46148c271fd211dc32e8e01010643243d9479d80521e7472f803505be396c220856728791e7601482df1cb650ec795465b8bbe196c17742df8f3a0b7c731844b14091e763ce8ffd1cbd1e7616f8e6313de1e749aa8d3a8f3b1e7472c82df1cc643ac23a8e6126b636a49df8a0784b24072502ce5f039e281a4f7c1cf1b511e765448da905be398c2c681cf1cbd0b7e4f78d3b0f3a28143378451044e124403a826305bd27be5098e5913de2832509c79d1423117489c49ef8f3a11e470089ef140d1e76503879d1c02283e7c58293002a3d223ceca0b1a761e7472c89ef141b44b472f4a0b88a24eea3ced3bb0f3a114469d479d8f3a4514700479d95124eec5028e650cde1e742258e5e8f3b36a467d87c11046008c50584390ace1e72505cc29184e13ca502ca0508ee19bc90e8f831cbe012c6d4827b0122141c9314a07a6b636a2502c4770cde3c5478c8f789407162487a49ef812a012c8b28e5a93cf08846654441889611024e2c70f0d3527064e089cd057e27124f1c2e907b23d7443249df87ce1e241d48426939f0d5c3c593e091430c2401e934891270fd4894486f87ea3d4a432c6ab071a0bf235bc6b7276120f6277853481db03b496347ef90aa1ff2103c6af038e4bec1034699876648822ffcf0f1f7e1862280c54321fd126601c804906c6002434a83210d320c942ab938924d651f47ff8cdd261a1cfc0be89df19c10d8e2ff849900720d8c28045ff893208f401c832306420c5c19285ff177a012c23c87ef18da20f4a53854b19ed20f6004848e8fdf012c0048ffe8d1f091c2b38f568bff4b5c01c4501a5ae2f9a24cc03926b6126401c81cf17a208f45c885ff05e21fbc5e48bcd0d1e488c2b385008fdf00e40e7849917a208f45c880090d2a1a2419083170d320c9440a8cdd0dc22fbc39d80ff09862f8407984b9150e2a143f4c74b1505126601c80bd0bfe0bc424c85010fd1126611e8039017a2e4400480270bfe17c402486970d12159c2cb84390436226441382e517b221a42108bef09321c0c9158bea8bff00e412e80390bfe02f43f4cbd50ada08f401c80bd1722009c21c8821105600249e1931917c11a3e5c88bd517a22f242b68bcd244519162eb8473107917fe11e8039039e2e445ea8bd1004e14e69ec8f8c8a03086c0f1423d8a0200e496b823c8a034a4401c423d80921a5c3448597007208f430f80090d2e0c8c2288227267d10f60a69232847b08f400484751e0d0d8e9ad8038847b114400480ad007208f424c8c74847b00e411e803900920d8c9e48cec86c70d8c21e81530d320c94260803923e60c840bd8501009200e434b868906460c8418b832517d6381c94a84b90b2e326c641856d156d140624c8038887b00e48f9935b17910d8e909803923e601240258c0a8093410c02442f582a626fa024c04900120b9e2258f78847b126467e42239ea24eda0f0c121029e26fa01cc32306420bd4179803908ba11e423b81678556091201cc009091a00e42288ba882974c3c0414039807231fc01e816717ae078462a814b1952009c02d8039171600241738fff0aae30045b59419013507860a5804702ce2f5c6548027294e426465881c5970a1ea20b3c0390879052e01c858d18fd00e60a58c0108f200e20a5c14b06460c8417a82f3012a0aac122845d007300e40048f06829700e400484771e0d00e60a58ca900723ff20a5c3250d32130c5d48039004a0c8c0dc831704560bc40a58cb127862ca425c882d15aa208c97c414b8072002424440399752112c6548047029616f40b38f5b007232c20d8c47509ca273c8f041678d120c5c3708009105a208c7c68cb70bca45620a5c3250d32130c2258ba9004a052c5d485570a96315488d8cb082972ea40238ca90296) (ReplayFast.packedGroup 6 0x6d46a081bd1a86110c69f824f291219242558d47036a35042218d3f049e2e6c5ce8557037a350c0158079097a439437f865d1a92175c80444bd89be13946a284bd0cba352225ec46f187a1c0c3388d4a8957199c0da8d41088634fc1278b9b173a155c0de8d431d1221cc279444397362e742ab81bd1a8602f46a38a111f0506f683a8fa908863f820dacb9d173606f43218d47036a02f425e8d430e22165483a41b5973a2e6c0de8d470c860c242ab8d3f036a1924328864d1a963524968871d08361e4c2f384b11f660f320dac26503690da60159320836b2e745cd81bd1a8e0da432184ab0dfe1c4431a893f036a350ca37802b0ace4272255c6430aae4394965845b08be12c42a6826f8af6314a0facb9d1736047c01d81271a8207d4184826f1a8e1c9413f83d307a20f9c177866f0cd610ac1a98355280d0bbe39288ec84df4c4c9d78d43288a073c69f41f59a824ebc6a18b9d173634f4177826f0ada351c33387250c2a07d4377426fa75e09bc6a142ef9a7a350c6a0856704df00ac21c88290f7a12ac5ce8b9b039e351c337827905de07d4137493fa0ea190c2ca48fd89d21bc428848eda6d607d479244aba36a34fa1b4cb9d1736091c12982591a7e34f405e8c5306da350c2ca84ab06d123862ac86730f2d1cce2ac91088e434694332887f24811c4e26f90e48d83079430a465f8cce12422e8c5e504da4daa0dec725037a303a2a6d0cd17e90a8e13685e51f120794913427d848e174213dd26d1cd509de18e831902f509be3928f2484d730bc0644261807e12bc8d041e589ce116c32f417389ca1534399850a812710bc70c81730ace1c8470a80931b2e02ec865409383ca09ac0f2827b08c2007400894bf012507961378e1d0022079451482611475079670b80111c2a09dc6cb81e5011d09de1378e1d04a205cc2b3842f219638620f2ca151c2a09bc70e827b085e386400e8f8d104e21a47958e1f04ae0794211425787ce0fa481241e582e610bc13784330372165c36186c104f6004400d8355019905ce1378e1d04f6004400b81e50e26384c0b98e1704fa095c48782611c2a108c824835311fa08040368d2882e700440b98e151452365c13b808e82e710bc70c826f1c3a1c4c7098f8d104e21a40f2827b08be0074008801b17f22fdc1268f2b121e387c1dd83b5074a4094470811b127e0a8c01d810511da05cc43780c68e27288c13287129447288c008801d04f6287413e8422944728a45448d96943b0d2c1a981e684fb09ec139c461003a28720f2c26f1c3a09ec2178e1908c20074008856d1c2609f40f281e704e60ed41a58a2284fb10bc70c826f1c3a15b4709827b08c200741a9821b04fa288e2118a1d87ce1f561f4824484fb09bc70e842f1c3215b47098713048e09f450e8d968e2709ec230801d00223e1c0f4426f88c210cc22c8bf917ee199c8b6866708c210cc00e843117f22fdc13786190d761c4a137c42f1c3209bc6cb802b0faa10e441487bd22e91f56333856704de365c13d842f1c3211845fc8bf70c2e18541de8707009610a2137c26f149909ee2178e190faa384c016827b14461c8470a8a551b2e09bc9a6911d1a5129563908e1504f610bc70c87d51c2600b405d8f90946f1c3c30c4a239446387413d87d51c2622ec2178e1908661c8470a824d290a28dc6cb8a55130e24442cb826b0d86385c1c6892e94ab38743ea8e13085e38643908e151f1a209c4348f2b0cba387a51bce1d0faa384c21790e91c31288e2178e190faa384c70e84590c921c8470a8f6f1e0e34a2390c01114521c8213dc42f1c321f54709856d1c3a199c3ea8e13085e38642b68e1d0ace22ec2308bf917ee185c30a870f0e0e385c71083ff1c2a012c13d8d968fab288c51b82671b2e10bc70c802b0fa909ce1398a291b2d28de5118567085e38648868d97005610e441487bd146e02ec0414a239176288c6cb8267149b00440474a3b811e365a511ca23017628de5148e149447288c514c42f00963862511c01d0022385450e81e70612385c1ff8e21144628740688d2908a223e2511ce15057e287e33888c8943b07f411080d11a5128561338e1284c310bc1308e188e27439c34d47078e0e1c4c82947219ed2365a387c70f0e42414a130c1cf04c2365a509c201004a0b12506c6f120552826015872526d618543eac24728d514ce2999314856b07b415a90c283b707c431281da82af0f7c7f281570faa203209bc13727710b9e33a82e68417082c1714a0584a63d7c430886b1e9e1ef47bd8001264127be09a84eb23ee35ec0bd49e9826246da3bcc7790e711036373836486d30c2401f8bbf019e51bc9a280b3015e1654105840d06d20f224f3c0bb048e370c4f3841f04922b8c75349e781764d9c6e140bb8176094c127841f04963a9c62982530176092c75389e70b1a3b124f3c2530176092c753824f083e279c05d802b0ace092c1298ea7049e107c6ab8439237620a43d8811f048e41424e2cccb015e08321b6c5ef06da424a321c0b3007a052418484a9019d115623a84ed08c902ee05d85870496093c7508247228d0b7e3338583138a186205dc247017507d623191c10bc502ee2f28f70807702ec01d824705be396c6d4824b04a6093c72c8e631cba06cc2c3946e828b07d415540bb80760b7c72d81451cba094412480bb1cc5)) (q (ReplayFast.packedGroup 6 0x97c96987b71fd600ac035801100361c7a049c24704be4b4c3db8825276a024c090824704be01ac1bb811d1eae237c1e383c107760ebc4b98929129624ec353833705fe0f54360411d84be00ac12392d30f6e3fac008801b00d609ac078930b0126048422f8433086204745e38bc50e210476008801b00d609ac08e8093048e097c96987b90fba10c49759027029a47ac46047118c6a2e2208ec11d04be01ac13682651caa43a4716411d8126091c12f92d30f663d3c015806b238e48640a6811d04da099474d90e91ce5047622f811c8127091c12f92d30f6601ac0868711012609b47694093821a024c7a7846108b2073c11b8ac515791c46086824704be4b4c3db87111da601ac7f5802b0022006c95790e909423aac62c8d5b0e3f011c02f80f104d51c46136806a84bf01ac217825f1e721c4456d8df3048e005c04287b30e3e469c725471f88c2116432e93908e2310bc56d8df319e604347648cf108be1164090871f1d2215d43888f208e3f10bc56d8df3021a3b242308459023e048482c8e9084bf10bc035825f04da3cda12fc42f107a361c12f823719e633c400888d50e3e392a46ac64d085e2b6c6f9806b048e00440268deb140a29f40fe85670f82402c85f91b51de520f6086842f1d922b6c6f9802323a610bc56d8df3048e407212fc25f00d7091c086842f0022005c033806b11aa20f47648f63159d20f600b806b08b220f446a43739e9e20ac1b94ad188b21232566c04d1fe92b260118ff291ab01ac00880171ec62b6c0358ac90c9210cc00b84591a4a23546d38f49014a405ca2c81f9259a2b0c6ff48d595922b343d388d4959b192456d846108b23d3c415939106e637fa46acadb021a371c21793011be501ae0338adb021a08dc2148acd15920434214823700ce091c983810d085e3b2496987b71fd61ecc7a7864908b21234a2c88bb057e0adc86892af11623d646ad85c91c42409c03588cb0a5e2352564cac9046e19d44644acf9b0e008c8ad4ac980ce2b6c08682ad08522b24566d3071b8d2b26464810d055a10a4033842f15924c1c7644ac9821a0ab42148067048e00ac96987b30f6e3d3c4158feb255e22ec1fe8ac5117a019c08682ad085222ec1fe8017234e3b5422890db1ab52b16086809314fa197476a4ac3918e18844674ac18d7e079a55fc011011e0eec0464abda72229f476a4abb916e0de445c4a898c2e18648738fc6946f118413c8a36907b3d9c02545638aae5162086c10d027e158a388c433085e10c46788cf30c69043609f85571f3a20f455d846108be10cc217845921ca12c43888cf11b0e33cc0118c312176414c0338f370dda043412d808715121ecca098f328e23117c8728f9d107a128455e871100ce04344424abd89423e7441e802b086e20a43de882710d212c422f90e50aae2af422c80670e4e04347c18a3b010d2af637f84590e4a49ac00485790cea414c11b8d0b199e343a41ec13f085e37cc55d8d25004e2fc45f784a108c2117c21984590aae43942588c3121761c9c3768437104220ac41e90869577155c0e8c45903a12ade717929691ab132426b88d48ac7117c9c0410d8036117c0928ab706ee2aec08d810d085e116487285570de6143425086bd20a61c9c6798f830ac52aee230845f086610bc22c8e911892311c01590e50aae143425084b1220e42ec02588291d3650e411b4ab7824a117c217801708b24a147488c49188e439493585570c12143474d84a1017a158e95a823683af0bc42b1940d03ad12b618e8fde894f139421784ad094e1652555c6871f3120f68f3883d02c63f3a544c54b23ce3f4441e411d8036045c1d7811c950b11a402681530132473483141098a8a042252bc50b018a143a52ac66b0ab650a251dc067049e08da2b1c4330ac528a69e18b8f1069110e32682531bd60a2c0008f9483bf11dc0ef435986b2110a511c6ed0d661dbc39343b987721e1c1a582d1282d287624c83630092318a50ac1b304ca4e0a508c9210eb6247a49fc3eb07d202a2476c0d507b2200a44dc3e9059a10aa3f7c2fd0fde3d0a34cc7f9060114a63af82bf08110fc68c58528822304441f8869883b30f0c0ec485d86960ed421146538c464e9c42e865290df139428747fba72a04a43e8880c82af04140ab47cf86ae1b823dfc70511361fec9d047938036004406346ef8b162872360cfaf0fed19ee1a583b50849181e0148255010516568fe90828b1f502c20f4575895212c485045738f7e455221fc5730cf615d201ac035087d15f622d848a8af70a5463544bd83ca3ba2255c5110dde07d622f86c0836b047c0da81f4888707cc43741bd807e112c21f41b5973a2e6c03c8557036a34f40de8649097a350c83a84af20aa110c2b392cb1a8a351c37f846904b2181c92a88610bae20ac2558d491eb6400469344bd837a19240da8d3d0aae12f469f824b0af64b2c37f86671a8e15b4a1b86068af706f40da857b0cce351a2bdc4a11a7a12f469f824b0ada3d5a25ec66f017a351a255c82b1fa610646a241bd9ffe06f469f9479095e012c6a141bd9ffe349c0da8d3d00522e745cd824b037a351c2218d431d12020c3e787b328da3512221c55720ea12bc7d4858f10e6139c2be41bd9ffe349c0da8d3d00524c843d9882b037a350c82a8fd31a8906f60da90e91a7906d62ab8b9d1736) (q (ReplayFast.packedGroup 6 0x804647456f817e07f42d9810d00d610bc2b789230c1a3bfc2028eb912d303e4008801708a201ca491c10d00d61184219842f08b20ffc656916a8c2f32a45da82011915183677f8d7704023b8a2d9c01d0022161c0f3456f99520ffc66340bf8b6602fc296c6d108c210cc22c8f6d04e70c5c8b540bf924616cc05f85f100d61184219860d04e61dc431d83f70c2e172c930822d03b215bc3b3876512fe14b44bb84c91053140c4b8456f931226444a189310aba0cdc1bc86af0add09ce03589230c1a09cc1e08829159e24042e38968959f1d3c48285c712d920a623086170b76265a306c9230b6609cc035860d105216cc309858308c210cc00e8431146f3ecc12149238b6602fc139806b08c210c447b8923161228dc36987710dda185c9468fc6946f0f044aa85c71291248e13988f70b6601ac30889551246252c1e0492384e616cc47b861112aa02fc03583f724c2248c4ab894b86b63db2491c763129e14b44a684c90a06252a2d9c27300d616cc586891f875e171c13c4919933e1d244ce45b384e601ac47b890311be1d7c47f85c311f102fe13980bf11ee01ac230801d294a08fc1228acf123218442d988ff0eca240248cc06b120628dc3af8f4511fe195c94c45b38da216a6230843308b245aa05fc46108661164a5280bf0da217142df916c817f2b3c230801d048a08fc139806b086610c405f89570b663d147db8fb32532195c2d489550d7a1d8c4a5894f0a5a2b8a2d9c9570782256c8c48954817f09cc2d98461003a08fc03580bf078216ec4cf89970e9218444ce45bb8eb61d3c4d08611133502fe5678461003a0914086806b08b23d1494c86570c8216a42da896708be10bc3b28769056e260477f80bf222616ea2d9cacf08c20074122806b08b2246458a89231e8a4a6432b891d0c821d942d9891e962b1d4c3a7891d0b8a247a589c3f91f552c460358ae50eb61d24966899e961f01ac4ac89570e861d644ad92cd129d2c3623085c50b7e185230dc5bb1dfe101475c45bb87fe10047574273821a118400e88b106a62b64458827304da16ea2d4c46108b2195c32085a90c2916ee23086190b76186a139c8b106a60434230801d04e62c2e21283a987520ef41214b0988c217142df8616960f1d6c4654ae58eb61d844c0456f8ade215c3d182fe95c713244a64add88c2007456cd417158a109256ac26d08492b4e00b8459014d2b3e230801d04da08fa562c3e704892af6047824895130c6c56e4a3792061d244824a118a5a12fa49dc1a7018d219636986ed20a51dee19b88648c8f2c143bd8646849351ec6f18dd904923732494c96912d61d0c4b649219422246246fc8df1205242648e891f0eae2482388c7111325237e47b875b12011c464c8875b12a509e64a489690eb625aa086c06b0cd2043413c9325146d09e623082790c321b4436987110782266c4cb874f12a91c461d487108e3f118421886170e3e1bb47e348dd88c2117c1ab93df084d0ebe1d78999132e1d6c4aa48d5802e116416480a69137226c4c089830eae25fa44dc89b13321d8c4ce489b8eba1d644cb483d92c225ac3ae896690530f044cd874f132d1e7e495875512690436035879f25ae04323cfc01123fe19a42309139085e1b443698bdd191e332412a82630e3f245c488874b12251c46230801d04c6090a1e0c3c10ea61d944cf410d8cd2098c08646c18d821d4c3af89a08d83266c3a489988783256c3a58956875f0c2c4ac875712ad0c2e3b2875f133907a63b2898083bf01ac0e8c8cb0eae2332086c461003a10c4544406b88c210bc00e843100d607a40e88cf119e63cdc0868669151104362178adb03a237cc0868ec903d23cdc6798cf100d611841e0870f205107460f481d100d6043400e83af0d82364476981df046e0f048b283771dfa51bc9a283090b8216fc4938ac712d1077e38883af03d21b046858d0900d610cc00b845900963d240ef848f11920c2c05247118cea07a436083af03a204347698d9100d6007411b83c122ca4de477e46c18cce0ebc015806b08c2185c2b3879f075e1b0411b846100d6185c2c38619005646d40418c9d193e1c3c51d46c1875e00747c5804a875f07a40358adb08c200742188bef17e237f45448adb03d2199c6fe430b83f23cfc9668ac283d30c2c0f481d1021a10bc1d78ec91b0e008c9ed825b04b2019c0d68ef2875f0c2c0e781e8861707a40358adb085e00740088df30616159c2b690ab1ba90c2e2178adb1be607446928027087220a43d8842f15b637cc0e88d25004e04347b08dc683d3074456d810d085e1b046f98dc71a4a009c0f4856727b210e20f4cadb0d8208dc0e88d25085e37cc7b78dd517e22fbc035801d002207a41d7825100ce0c2c38843af80d6007456d810d1b8e51bc1d7471186da414a360c23704a601ac45943c194760ebe11b806b021a0f0403341d1875e07421e0c42912110ebe0088017075e3d8c11b43af80d6043445e88b3090e232415e82b1057622ec45a88b106a6226a12fc4311196136426688ab25d6230208ec4e12265024e00e8011002e006c94b406b80d6052456d809300d610cc2188bf117de18d422f850f0a9612fc56d854b11ba37e2049c06b01260474250845f0022006c87881330756033a08ecde504bd024e049825f048e4abc45e84a1023a11446a5411d848e) (ReplayFast.packedGroup 6 0x261c1cc898c86171bf4035830b13161d7c3b089870e3f25f42438962861701ac05f81670dfa0ee418585ba8e1f0fdc31b8f008dfb059c45d46efa306079a352c3af12ae1d644a78633890e252230bc01d002216dc2e290b08c272c1c035461191fe174e2e489668b5310c450845978d86165a21fc42f060210fa2c1c01708b2029405386372599158e42c864b10f50ee6219842f07710efe4c8801d0022460c0f385c912d50ee635a85968733002431a8a2285a701ac22f80110036239c288875b11ca1adca6042c9899625da0e8c99713361d0c4cc416783a2059c2b1428380d6004400d80c7019e069c35b889a83a307440b388c883a30a0c0b38461003a0744169839907720b2446a945919ba141c1df824487a3007400886bb15810efe22f801b07ce1bcc85189df04ee045a1dcc0bf02ce1184219801d047e090c86a82cd03f21bcc86b85ca8733074419ec461003a0ea2169d39903a307448c181de83a301ac16981d085ff118422c83e90ba50b4e16983570022006ca6142d386ae0b4c1418011002e05242138f6325d10b5e2fb890e85a71e4c1418167017e01ac219842f002210c400d80cf0d6e12c416b87570e8a24c44cf83ed1f664bb41e882d304e224042cb89890bee4d4a16bc06b086610bc2188933133a0cf43a586a513420fb47d992ed07a20ddc16982c904e20bfc48189090b2e1ff44c587eb038e0ad2141c011003610a41419385076a0e9416b90cf08550b5e230801d0fa90a0e230801d050610ac1f4823e850710a41a5835508c20074008801b295e090a0b3c1670506059c008801b06260ee4782835506960b5c9c280c685af059c1dc8f0506960d541a98301017e0b5c189842900d610bc00e801107324dc448983bf122a1d643a1890d122e10fe96184871c72173a1dfc01100360efc06343b982ce0b5c189842900d60ee49c2843e85af059c230801d06ae3c142c182d7047d160e0b383571e0a118400e8ac508550a0e0088abf011e09ae16b842882cf0a0c0b3835705ae2b742e1801b0022116424589cf034e09aa141c461003a0a0c05f81670b86160c00e835708c2505c11f4583949a105c1cc890a82cf02fc0b38a4d0b06105c4598399885e118400e80110732424c1d193768b07059c230801d0506059c52680bf085e00442c18b05282e0d2c56583991165160e0b383b988c248120b3c0bf00220b5c2d48a8902ce155c32e83b924fe407c230801d00220a1412283e71fee1bbc21243b985ae0044569901f25262c141dc85b9260506669ce80c682cf0b5c2d48a8908c2007432e8167034a066493f824507ce19ec2c141678cba0b5c544806b08c2007400b81c107da1ce49fb86f92486059a2d4c3bb077a16a2307c637048916a622f90e48b07004400d893a887f0ed41de80110036232c4668743119e031c1aa8fe6878314c47db4399969652da189c2d708c20074141c2d1047d09ce4c385fd133107060e08273130a1d0c4c142738e9a1d644d041c1933a267c3a389808333005c22c8198833f0e8c12140bf8cce02fa086c5c3117902fe1cc8461033e18542c187cf08c2067c30a85830b0e18641cc810d00d610c444d8273017e07047e3832b15a90706035889b050610a47d881a7038102fe1cc80bf03fa04342178011002e0c8430b842b034e01b2141c4610c320e941dd83b500d6226c22f801100361bf41f6893b085509ce230861907320434008801b06aa0d2c0e083bb018d0706035889b0022006c7ee80c6833f02fc0fe810d00d610bc008827306260f040cf831f062e1c3c55e871e833f0e649ce819f017e0434217843f122224bc15781c1123a322c6478282878309cc05f81fd0626067c1e0843f857622ca1e0c39906ae1b449ce819f017e04342178911125e0abc0e0891d19160a0e387941684e70e640868461003a0ef4139835715b109ce0868399077a2a2405f81fd0c2617c4035843308b2172c13985a324520fa4a0b867b066a0f04141898d130e1d2c4c443c1925e24c43a5893484e702fc0fe8613248e0e641de810d08c210cc22c83ed04e610921ccc3c111750c4e00e801127150c06219863303f10a0e0e386af087e215c3d1830084130414740419f88c2067c1418398840b082418982048387241c0e081c312590a0e217810d195232b42d4419f885e04346568ca908c200742188fc7033e184c873419f8b060f040358461086600742188611033e0a0c2db860f146e24a2141c06b078218440cf8967107a522c0ef419f885e0434218858300d6118422f84330022006c2de85b90c32077c4cb89990e86266c1f68fb30cf6250449783831dfe0a0c1dd8dd911c6046c73b8121020a031c757819f11dd18464a489230b7a0eba1e0c06b07f60f044b489230c2126462de896a8b77248c2dd4969878211841cc49238b7216dc13c4611875e16f44b5875f12cd183630689a10eaa260a306c7610e9226122ddc3af0b7a259a2b7cae5133a1d9c4c1452d8022006c06643c1817e0434035842f0a5a15bc17886bf0c1a248c82986ed0de60f0415c8eff06f6250c3a7894687830fec1e085bb122618444cb45bb8e9e16ec48b4923995a0ffc664460d88c200742d9c3c326ad15be05f81fd021a01ac21785b30ade183449189690e1e32a42028c6292d332b42028c66924707f44b4460d885e185c3878cad176e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x506035875f0d6a4ec42db86c112e223642d482c881b7030c309806b0ebe036c0c0810503060504360848712d90506035875f08c211642d483c1259a0504371818b030e16942db86408317116424385b1278d061e30f896711f225744b1895f127218c4354849305d6214c4b241838b9217144b3418180d61d840c040db8c2601ac3b080db030301ac0acc1670b862582082c50505a5036e3c9861300d61d7c21984310d82247447785a907ae25dc36780db020a261c2df86b511fe4ec47d9833f03da0acc46c8941030e0bac1bf88ed1f690416035875f12ce172447f9183067e07b449781c713c5030e035875b07f6004400d811f07220aac1d7856f0386072406180c711b60324104818b12860f5408288f107f214c493381e88187047c03582ab0ade070c0e483fb075e0e443ad818111e2060c16583d90186419c49881a112f20ba419b93a112861b3c06d87f70ff21be47db88030fa62064961851502b2101c14489208597060c1c8811f0022006c067820912860f54082c1050ff50aae08f801100360aac35b9183019d0aae08f8011003653020f4c7110d9a047c035856f038607241fd83af07221d6c219843109623ecc4a182eb07aa068406188db0682062c3fd810511e22c44075863712f2248406b81f1062a202c1ee41a18722047c008801b1262031c19b93a10fee202420688f103030fe40d08de082830fe49e240bf8c1a256c4ac8747129d022e05f808b0282047c008801b019e1adc063416782ce26643b4898282cf1d7c3b0897e817f460c045c16700d6022c1d781e912ae25643a1895b0556050408f816703d201ac045895912ae1d644a7874312b6072405f842f075e0174380870308c200740c088e90c1e2c3a0c0c937023e117c217810506ca3a0440683cd0a221f440948181018623420f4c06b0116070c0b383af03d20aae1f986f90cba1ce20f4c2ab0116050408f8167079a07a2155c141023e01ac045856f038607240b383af017e08240f483cf06120c1418692cd06fa0b2c21f83f703e60aac813822a86fb070c1048af6861b118400e860e83d3050408f806b011615bc0e181c902ce0ebc0f4865d259907a6217830d0eb6250c0f488f0861b10bc4a281e911e5082621984311e8a0c347d941c988be006c08d83c1022d070e48c875b0e9e2682045c1c3041202fc16a814102ce01ac45d82f10d7e219400d811f08be046c21780110e9e1f3c4a3850306fa03241a781c91d0207a47d8808b11e908260a0811f02ce01ac008801b019e031c35e90670a0608243b387650f9e25fc185c6d30dda00248294209929a13344a741e986fa08220e1c141023e059c03580110036255c0e18503019e01ac0a0816712ae070c28180bf05aa047c008801b03d2032216ac6bf0de60eb439341e9869e1afc0e1811f08be10bc00d811b12860df40e48fb11d020414478808b8342186c75c808b0242378a0e4c461003a0f0c12141c3823e004400d87cf13021b4c37681c90012414c35e86bf019d05060b3806b08c210cc217801d086222b437e814103d2070c18585070a121f3c36986ed073226040e480090ee218d482983d104360b521ccc06b02ce22b437e814103d2070c18585070f9e1bb436987670eca25fc004905307a2171c4b0430b803a00441d7891f1246079a16ac61b249642d20e1c6fd038607a60a0801d002207a416a85b70ddd0b5616a86fd115a02fc035830b0a0e288c3cf87690ea62612185c1e902821bf40b3806b003a004418581e7077e1d7c2dd430b80d61bf436082d5028222b42308433085e10c435c8fb3027e334430d41e980d6171437e81fd0c2207a216ac2d50dfa01ac45683b902820efc3af8167003a00442dd90b085ab050445686170dfa01ac1dc81e982820efc3af85d2828322b40a081e902920d420f4c1410dfa070e45680bf00d6232c3ad88cd00d6141c1e286bf11121f3a0a0c6fd115a059c05f806b086610bc218830b0ace070c0a083af0ade017428286c705aa267449889190bfa1c0c7d989130b06052477181c711be118400e81e885ab050403586fd0eb623320f4c2d50e1e09120a0c1c30dfa22b40358507028207240f4897e83931da43b38996828301ac37e81c3115a141c3e786d30a120c2c05f8433085e10c400486350faa1d9c4988857038e07241cc891305aa0a140a0861a90af1f3c2178ee308020de4751894324963d123eac96f1302135c26488d7268e25d23e7c7cf130a1d3c4c047cf8ece1d544cf439991f61d9c48041c38dfa22b405f806b0732141c0e183b9144618442e288fb0eaa2412308c8ad0a0e1bf4035894b0c211e7e4cd875512fd184647f876911f50ee63688433086218d418b8f6c83870e6435988ad0a0e0c2c2b386fd017e01ac21783b90d2a322c39383c703850ee635986d1086610bc218863520a6288c379879f038e3b8c1bc893d0eaa251a1ccc30b073224cc4b583b90b92240a1dcc6fd066e02fc035842f038e3bbc2e185b11332264c15f864b1f590e6618586fd115a02fc035842f0ec20e64308805d0e061e4c1dc892a8f27121c45e43b9885e0ee2308c75f085e24bc1c683b9838e052477143998dfa01ac3af86110dfa01ac3b085c511f6121c47c430b8dfa22b405f806b061610cc2178507073250bc4be876713110e6621984310da20ee44be87690eaa) (ReplayFast.packedGroup 6 0x7242198423064e034c17f86c30d72168c2e5409d83e222c4466808d03e20aac1a581c908c2117c4648e7505760fa4459885d076a484430a8233045a107c45c8387115a03140d2850a811b23340498741011a232c45b8ac7013a07c445888c9057622cc73a88b7119a0e0c11688b8813b02340f888b1119a23240e888ca811f00ac8f6408d851a02340f8801d0022079c23086150392023c13c8edc811f07c40e3408d83e2007400881e708c2185406f837703920aac1ab809d017e1e2c0479303011a066c0f481c7916222dc0e388c483d3118430a81e904f308cc46641e988be116429d8017003a004400d8ef5119e4a5c29088ae811f07c400e801103ce118430a81c9011e07a413c40df919a516436881f1039210cc217843101261ddc3c582ab01be01a415986dd0d350ace230845f20190aae45888c9057e22ea146c4590b7a1232144c8c90bf622ca141c433085e165a13cc8b3083e2e0c6e88aee83e3233404981f104e711648694233918a17dc4644209913e4832103c3ef266d080e00e8011002e006c0f641f18b8e22f20f6c25f252d02fe04980bf134107a60f4891505ae24420f4c2730bf617e44c541df8ab651620e4c1c9119a024c0ef88c90e820ab422c848d0b8217242da88c51196231c2fb86530caa22d443b82cd111622ec1a186a083bf118400e82ce83930ab445888cd0126072446581d10cee23220e8c49d1122207444788790c921a7c1a380930e821164a2c848d163e19542a8861f0bee23142d38ac30efa454c45d81d1117107260498741055a116433988c928b212343c587770b6222ec46781c9118d076e19c820683a30cfc1ea837f0a51072637283db1149070e231925083833e142a740d387da034a0d3c1430e6506862188454833f11e46eb418b86aa31c20c3c38f0709060e2348f80830313946504167805610e201ac44d0069056624d8532820b0fb4a0e40df86c632a2049c6ff0125026e011809a81b7008c1464019a712006206bce23218d030e466809380d6024c061801d0022005c00d88cb0eb24a5a061c8bd090e030c03587571191030e04981df132d024e06b879301860d5c3688093017e10cc06f88dd084e0c8419383ed07ce0bfc8299183126a251c2d1869d0d6a0e0c4b685c901b5037e0618357012602fc230801d06ee2b442e485b10b7a460c370869d0d06036c1f68ead0af61de206dc99b120a26544c689350bee0ce40e387ee81af01ac086883d0116024c061835700d602fc08681051d5a0ab41b183ed0da2118422f843108b2035c97586e10b621a0c76b87390a6e190406f823281af030c1ab93e1012601ac05f810d020a0fb421380110036035c06d83b70191036e495875d125d035e17c852c8187030c0ac80db02b2030c06b89250d5601ac3198955129217242de85b111ee25444a98339038e07bc2fb855d0fce193c8b7415980d6030c352415782aa00ea06bc0c32306255c035875901ae253a06dc94f00d61d744aa85c31291024e06a809302ae069406d801b0022069c0644157812602fc22f843108b2055c194832107da0fac1f380d3081e26144a388f50a761ae4260893512f60e0c8ae415782ae024c2e184590915055e0ab809306ae1094230801d02b2090c1d38461003a067c141415982ae024c1ab8425077619ec141415786265162082c99b0eba261206ac0c31175024e06188bb00d6232c3ac80bf003a004400b801b252e01ac3ac8093023e1d5c0bf845f0036068c0d38117119222bc46788ab01aa041445c40d581aa0fb4035875711920bac373838707be0d940ab880b0a2a0d249fb92670c6e231c0a0c1f11169024e04981a5115904167a28461003a1be41d292c3047d034e230845f06560f9c79440bf817e01ac39480d303a20704243892881a71d2c3a2899c817f01ac05f80d3020a036c0ac918302ce24cc358948b028225aa0b3c06b01a6041406d81590d521d1405f948b12ce05062e485b1028105664b9874512e10506035814113162664499890313260ce40e3862110f61a6442d41418d961d14372892f130e23fc4c782e90672071c2ae8141268e25dc24987a50fee214417e87030ae10506250852c820b04143a2874712fd04164cc87511305034e2e1896b0b6e01ac3a3871f0b8601ac3a380d312c2036c4ae40d380d61d1c05f83570d9610c44b085ab0b8a259447c81ef2306249c1748339038e04144af84c3268e14bc06988d311d60f841f28f5c820b071c19c81ef00d61d1c4b086a70dca124c08287a30fda132c17e820311a60ddc156878c820b1574365885f0cfe076c17482eb1236249c49c82d10746505a05fc729018601ac4ac80bf0e8a18cc4aa40c380d6030c3a488cc81af035c13c40c380d60fec0618279018601ac2b783fb01af121c1d740c381862644061806b1316035c0b3899901b625cc356896b0b9216c4481918313260cfc15f81ef126615740e382030fce158c3f240db8022006c35b93e10a0a3fba06bc0c30b8625aa061c06b0ec2184c0ac80db0186184c08281410302121c180896d0b524b0c34186e30df24ec42e288f912ba258c469895f1272259419f81ef0d52035c367849305d60f549784181828201ac3af84330d8225c44c385a90c761aa44b38977131e172436784930aba23fc8c1892f05d2071c3bd87f70ffa1e9442a87010ae1)) (q (ReplayFast.packedGroup 6 0x134a32916084ff0be41d042718ee64982024c27f1efd01060588049008209c4184836f286a1604938435984b6094c03442e1835606bc1ac82e0876f05340a791f71d190dbe1b784b328110ebe08f927a875b12c42f143678c8650241b78fcc851305340a791f71b6103be184803d036617ac1329093142a2dfc9a18367054e0a2487189c501ba03b407743a9999604ba1ccc51b0a2e0e621d3c26922bd003600692e4874b126c25f43a38bca0e8a164c01505910e8e136933c87333f2490c438f9cd604ac77643898ace059a1c3ce6d295204ba072c0e502f50ce619c915e870b096412a841e85af0b5c7334383a25e0732007c00f222d0df62f593ce86f719cc91e43798e321e3c390437389be0792169c2d31cf50d9621482eb14490d2613f9012868f13c48a7434188fe09aa19fd2131b9d074623f85df0cae3d340e8433da3ee344a19cc87f04190cae8fb8dac862b47dc6da431389d60832186c5e504da489a185c4eb04d50c16272826a860317ac11942ff895212c483642fd88522cdc175c2cb046e100403442e9a35a392216cc4e508fa079216bc4df24f10b4e05890211e210b4653e828b24690b3e0069230859b0dcc3d342cb87fa35e2164c2a9047d0a7638d904484af0a7412b82e283af1b5436885ce802300440eb42a380220a8a15bc01111f90ad60088594856700442a642ab80222832146c0111e4d039600880e48513004444941f7802207da076c01101d9037600880dc85070044662427980224522139c01123e109ae008903484bf0044803424380221bc2119c01108f508c600891fc83a700440e9420d80223e22104c0110c5d07960088464803f004400f41d18022195c2ef8ee903a2079434285a1258a1592101c0a900aa0fe40bb41f180224dea0f6c20d223107a637d8242828b090c1fa814483cf19948ac41dfa02e0054a4b81ba82e71c740b941dd8046009c6df41d986e620820e8c0110bbe11fc25e916c8393118c3ce41c781764b4a01bc147221a13ac01b4117a1f63e3201bc011016200dc08b8d7b02f608c407241a58a0a140c1e9419b84ee340c0bd41418d561efa086c76f1f55037e00890af112a1cea06ac1210185031600884750a961194837901b13c9030e8ab948c817f1ecc92e409d88ea129a049c41b0f2d0236a55901c80d7094c00ec28b003700ac8d54017a4362b845fd4011917a004424380168023006c0358011011a22ec464801d0eca232c3598865062e3dda00ec01b00d6004445d88c90ea6233a00dc017002202342308433086211643a087850f021dcc00e80bf0b3218f4062834300360bc435f80931192233c56183db018610241bb80d50e0e1a6c37186f30e6222e4451837b111622cc350809c81ab0c7c65f939b0436528c0ee85ca8187205c7f1881b111600741ed80c5068602fc04680170f0a1d0436d86790d461cc431088288127006c00e808d002e1e1400880c28037005c0468773119e031405f8599003a005c04687730f0a1d041ed80d50126006c37588c9116e2b0c10440d5818a1d0406a88b701be228c445920c81bf00741ed80c5068602fc2cc8017011a1dcc3c2874111922b0c45c8731241a379c33e888707122164459859f045a050206ac01d07b603143a088b706860de46f340c5802e02343c088ca817f005c04687811196287c46386d5017e031400e8017011a1dcc3a084330862233c45b88b107b64834893888f07122aec3f588b305e61bcc116869b116a1aec0e382b4818b005c046878508b216d424640c38556076404940bf811a1b5435f843308620bc4384869a813b02744624017802e516200dc8b9119208b415b88b4802f005c035808d0efe080a00bc011003622ec00b88c280370234359801b1185024e45982bd1191022e12889e6803b004445d401b802222ec04687690eaa232418588ce802f1d9c4654011817e023404988bf0116004400e80170036140c94b80c501860c6456e40c5803a006c0088017018a0232061c0bf011a024c45f86bd011601ac212831706ae2194465874d119d02fe19e808c8117023404587870f125162045c2ad011a022c1b180bf0d7a219446780c31186023428180be81a71e1c13540bf917e024e049808d086600740088431002e006c05f806b01a61b4c37683ed01be4a5c08688c901aa1d8c34d86b31195043604686ed0da610cc21880090d361acc12f40df81be1e4c46440df811a034c7cf88c107da02fc37686d3012610cc21880d50d361acc26488ca81ab022c046831706c60ab415d8425077a22ca069c0bf00d6023446780d311921d2c9cc88ca81a702fc06187931185030e035874d0ea2232c08688c8817f023400e8011002e006c3c48783156d024e046801d0022005c00d88b10126041446780bf1192030c062c7890f0607b2061c06b0e96232c2e488bc817f023408288cf0f0e171403588cb117a1d3424388c2812722c40468461003a024c2d787870752191a049c8b108c2116405f80930c7902fe17f80bf06a60234230801d0eea2c2a05fc46108b20b641668641012716d445e408d811a23343388092813b0774141408d811a09cc06a408d88c2023405f83b50c320e8c00d845f076e046c55f809d0392030c4668289115a3acc6ee81211cf5030e20d80c2817f02341a581c9018a077c7f680be818b02341a582f103e2) (ReplayFast.packedGroup 6 0x13542678b530b862dc219ec5570cea1244a3c844b09424f0c6cf92f7105909065e485e2813f066404f833c82c7090429b409f827e155c30f8163013e116433385db24d651e422d93ab21ca1834425851f06ce17de30b8df88a3f4aac6ed8213046d11662ab813f0c3e058c28f861708b1147e30786110b1a37b222cc61f027e058c23985572556376c93e8831108e147c11b867128d251e422584a11bb2009c22c451f9bb6150c06085f71489027e1568a1d0c3e04fc0b1867528f24eac25086230cea49ac22d90e50aae1244225861f02c6027c25c8fd3148a20c441a883b0f92136c9db860d0a3d188e09f867524d6116c872861f02c651e49d584a90aae176c386860d0c4618a625c821317e2025a311cbe5012f3f1c04b409f8dfe01146f68df5004e10dc413882110d23d3c41592a10b32027c6fc884b2456159c2b685cb0436373a04fc47308420b840d58247029a4d94311809e867b04fc30f81631a3e3f4c418883510761f243148d1905164adc0a68155067918a630f813f02c6347c25c85570cea49aca3c845b09424eac872862909b710846398709035603c492b84db0db21e52314c5570c3e349430dc60d0425058e272847519ba5144333860d02c5185ea328a7c8c2719342eb828b009a4b8c53e46119bb610946fa460f9bb6284c6e7460d8aae439458981050355182603e85f989c2175c22b43e983ce1c642de83e8833311442ab857d027e00c407c90f321ca33ac8918198884b009c88a87c1104617e421245fda1b610da2fcc4df240d17de0a68ddb1f82055486c8dac8bc704fc1b0c1bf09520312120cb130a69042e08f81350076055c270810b256e0d8414382408bb719ac8d2845b24d5070609f81c08827139423a820c82c7152c23a84e523ce14d40b18fcf0986159455591e08383070487942dd829a053c8fb8e6a8523104c14882dc85c3108491e945b05c1174e12587e31cdd17161238ba48b770254025446588ca36522d7c0371cf10c566fb9161062916ae6cb91151b8916a62f5934e89e313c40f245a78026010c8e890208a574bbc0a7852a8b4b04840da43efa66e2e0410683ef22f915ce157855c823306cc08c8cca85630ac415d8573208d15762d285db100e18ac31486e90aba45422d2c6cb0d9a18b22cfc1250369165e254859589620ad22c1c06906b2049c7594581980632d496f8c348af70a6c9374571836609a499b820d054607a41b8917c8adf0db46298643180915960a193e48ac7502c6bb455984b6357a007c147001d10fe5b1843f14e915460908e90867319a419c423f8e3219b411f454f8cd21564390842128b515360ae910e88c3055c230423f8bca20020dbc1b7047d14ee0fe8eea8483098c120429d84da179414e42d18c9a0b42299c3fb16cd14c61278253083d14be24a850a8a5b094c66680828a573d4484a43f987fe0fe20d1c24f1f26021208cc5e504da46e205cc4b91ef90066132814309d604641b580b9265200642f681a313c914a695784a125951486145864d049e1f043e388630fe6333c1c882c28a2f17ac96c900e8a1300a48d443dd87ba45fa276c24b0039072638c94530392023a260d233010912f68fb8e7a88bf04d422f44b3804e472a253c45b034d12761549421103d126e0908dcb1d01124e6df8dcb1d71122e0ba83e513b511ee12682531b9911c6058943505dd11960d980e581ca47da230cd2902a2349a1e8c1570131048e2a28122827313ac09c91f71af61f7c60f40e589d600f409a8d7b01c9048e23884e102460f4462140178bae005a22fcfa31af608740bd445788d2115a02cc3250646016412f4459a2823f4a212c425222911562128a7c889b47d4402443f89a22d52049c5590e3a024a219c0f30f6910c69df9102885f15145ae4427829e310a159c4b109520aca212c7c90659108ea088bf2881f515443e92ee881b3c3c39b86f703c910260a691f707c90eee1dd81270e15101e423852a880312e45bd43f9849e3e4c96942238446407219cc26306710fd68a9935d048104b696f884d211102e609680b887e7036c80e43dd9702081e1038f0086cf0d9c1ee8a590e9a29721b3ca5314a21d2c52742efa4e60d9a062c4e50189043e08782ee8093161c02441e988c607a214bc323052d034e1de80d2816f13b405b40118d86004216fc57705bd0fb6004860885df052417742a3a64a0a8a1f4c42111c10cb603d86448363152c0d84297865a0a5a05bc0b723bd078e8c18f6d043e078a1f3cb51168e2d8a006c00d16e50f961f28e451d86053c74543e582ae38640a88e0887b70f6c1f2875f0eca297a1f2ca2d0eae28ba16dd0a505b651843b38a6087c3296452e874314b50f763b1875114c10e061c083dd0eca1d4c53043df89ae27da1eeca590e9e29721edca5b14b21d6c51543d987f2037a1ebc02b14410e365508aa915462a9a1bfc37f00ce0b6c5314381945628b43a58a3086ff286450d837f071a285a0c3c3d715ce061c5928381165d0f5e1fd8b2115cd09f613e901c87ab3b6c127812e8777054c09383ba85030a0405243d18fb21f5c3e68f4f11510f3e2148aac879b0ff45f941ed84aa092c034415b827e03e401984eb0162056c6bd8cdb03d90f069d584bf09ce14421dfcd11009634c21ddc547175d0ee621489d28593177c8d3826d0591055e0a9815686df))) (q (q (ReplayFast.packedGroup 6 0x51e49359289094212a49d5845b0096439426d83990a9e46c43868fbf06ce33cc04b439988e6008c8bc90bf0732281c79784b914522914078854318e63cda1ccc07b1dde3bb49ff84b90732291226dc61f1b02013425c8f5b106220ec26d8d871f7e084a2accec50a5a3aba29ccfd3099f13aca0c882c861f00ac18744ad9cce0dbc76d446580463e920abc14d23ee055a21dc4d709aa1db21e8c09f0096354a1e3c2590f690ece76c852d1ddd0ea66b7836f1a7d0c3e6ae852d1ac90a462ac8d6484eb096c043420b892a058a0fbcadb0059078e9ad814702fe30d473b84b30b5e139423a83d081db053c73c40b3a4263b6a04ec04503ed00b604f802d013a02cc0768d110b1a199c6cf8cdd004e446c6d040ed813a02cc07684130b1a0134105415f8cd6434a076c0b302fe187c33782750436161c0af913923ae45cc0f185e101da172a0fcd2131bd903b60fc8fbd0b4502ce04e80ed1a2202cc1488da10b1a40446cf42d1881a4d7a148cd111b3605fc07984750a9651446d384050a92289c4da84ad1ee902ce0768da30bae02cc6d0846f1b4215140bf83a8820b13ac072886717d103b6082809d0b1a0134076820b8416484c6ed81f71bd9082e21d8d1883ef321c88a40ed99ba4c8c2e3847528a2187c01e80ec820b163404e80b308e605fc0d981ad01ca041407985392426009c6f641059a3e346c0848d12816702740bf861f00b306cc12e854b08ea139480d8675043600f487c8acb01da01642c58a57060e0a4415a80dd095202cc05b8c5f03ee04120c3d11b1bf1037606e80fe82232d140c38066820b11d4118854b09ca406c6528111076640c486b8735020a19dc105409d813a11441688d9b099e0b446d185d702fe11ac1878da10a8a0ea625c918508c90c3e110845100660ea2168d3e305a10bf6187907085a3088422882d105f90f162aa868a8753187c23a906901db152c23a84e5036608c40f281c301da130c7e7868723c206fc39383c5078e2b2a168c5ab0c2e37d416883a88b570a2c27284750a9612240f286490baa01349718f5885fb0884228809d0b5619c411b82fd1e3a376a17ec2370a92152c665817f05f90a260a98288849b1bfc362409d8c3e086401984510cea3d8c6758053021500b604f809d049a00b46cc8d110cce337490f8da0805b093401685f701e6199c66e833f004a0f8c30745f79a32199c66e843b8c2e347a126c02d049a366c6cc8d111b46485c90f8d9f0b3a3682126c24d01e60114308802508764ebc1f185f68c230cfc21dc43b0b3b112c991424d9a32345c69093af049907663388d24805b07640168d11082636849e18831108e060c6ca91f7047e05340608da68a730f8c7d28289829e36c2016c1d9005a104c19f802501e611cc1f182891f4900b6026866f1a2e104c68f912d1a3a3d6c01687cb105907662ce8d991b4614e46d08d11278620b44118f8d03b114e668880250cea122422585391b3d17de6f68df5022e373a2cec5f7067e4ebc2ce80f3004a417c1f187a91bda50ac6fa459d9a4234742ce8d1e8bef19d4244844b087701342a5847509ca10ec45385f6822f045c9fa45f78f4e208441f8d211f1a347221dc04d1a2e3eec6e6409d813e03f4228809d1b3610ec267c667091236842a2861f0972133c6d384050c9e1cb459c93f716c9133e33384890aaa1c648348b5308b64eac285443b813a366c6d18d99242e07669d78d9e813b02743088451235a199c24481d920d210ec32785f68877184c26741d98cce1224267845b08ba188c32785f70cce12242aa871903ce142c28785670942047c0ec8153072615143e287dd03260fec15f87970b7e2b5a0ecc1d90875188e26786670c270a2c7ac87c70f861fcc41793111fa61744097443b9bda00b421d461188a2199c2d545fd8bca083443f916c8b5712241ced2131bb5027604e8451275e4c8c267824d0c2e37d2126c64d049a175c145804d1eb20b445b390f70f820fec202872910c62fec6f18df30e3a0e72267c6171b9d02766e48ddd275e37647c6859d104210646ed4035813a00d222cc4eb08bd10462a5886e8217035c1ae8410813f027c08542ab8a9606fc155886e802f193400b410b95b6042a1e8c597037d0e76338839c867b0dbc758410b9b2e042c19e8dc30cce12246e08473009a3f4c41a87c9243250441e84455881a4f4a19ed3af1b7e115468a81dd067911566cb810b08b236ec30b84551b82137c23a854b0c251166113867500ea4c8c24880e31b82155425c8dc70c962d52085cd97275e36fc2288d1503ba0cf46e18667021636ec66e86171b81042e5e884591b823f4c4168831106a1f3442387c90216133c2a085551b8e422428fc0c1282200ea267c6670c3e123c22d88730a1e4eac254870d0e323efc314445997a22f4c19cc47506710cf66cb861f067a36ec2d587c10f86208c7f5882f0bf90cf619e8db9043611646e08fd3105a208ca2f4459867a36e427284750a96229c410945e867b16747c68dc10832208204fcf9d013d0906239807b0bae3e3444188210dfe1c4c3cd409f833204fc04f8bc917963444120833d1b46199c3908da71b4204fc2ab861f24d651e422d93ab0972186a19ed3af1b3e09046d0813f0aae175c19e8d9b0c9a400c6cc803d004e011c9e184b9105a20d441187b1086e40f479684a11f82) (ReplayFast.packedGroup 6 0x95450040bf82060254025861f00a619d408180f9017e4ebc6c18d81009a3fe492e40bf8912112c6c18419017d08668e38d448417187c08180950096014c9d78d608353484c79741a7870a0a4207cc10300fe006404a8075034e012c07c93d71d8903e600c81a7012a040c07c804b00fe01d46328c61037206b418d8eb881f3069c081807f012a01d400c804b01f104ae10c812a81f30ab450e8c6701f2354a0d3c103021f01fc04a810e82fb0b347b040418082307c198831f01fd056e2418481149d05564db812d9366121c4da412b8cea114471180f882074d6c04a802c81f3086401e810280330ac407c817f012a01fc03a80190c3e031207cc01902fe0254158807f27ae01d206cc821220d031601e858707b9024e228865e80333e7400c817f012a01d40dc809301b2027c23980c501f2185c04a804b1ae2155c09f812b0a7239ea095c0450056055411191c508ca4afc123812501e207f4775841e81f302546c48cf50256012c78840d98416024c0bf809500ea0064062809f01b2185c04a84991972155c7e9882d104603e409f815b21e6441c0d483eb094208740be40d9812a05fc04f8019018a3c442ab8a7d0f825064228857c812705fc04a80750482024c00c80d9012a05fc04f85d708e6155c09f807b1fa620b441188072202441a06cc09502fe027c015852d018a02540bf809f037212646b78cb3195e32d419c4093803205fc04a80bd013d00667ce817f012a043c00c82e1018a3cbc239805d1b0649ac22d8fd306de20d474687c92406444a00cc2b101b205fc04a8075021e0b84062847304d20dec011837f012600641458253011100660bf809500ea043c65682370032150c0968e76812719c42ad841b28b6431425381a701262bb483484630b6216f49c690cc86ff14b4784437b976a0d9e5db826e84d30ac406c817f012a01d40dc810f05c211cc1ac8001203a02241458cab194e036a000c35908e635dc6b6830f199a0a2c00080850a423daa06cc2b102fe025403a821b0cea22640dc810f05c20314239836706fe036433a855706f609a4033864b0a86293a1bdc82d27850366210837b05c6091c06c437f818a05fc04a810f00ea06e433a821b11320d9c6bb8fd3105a515c134436799c6360466f831b025d0ac60bf8095013d09f6011917884d3218c85f825b233240746c3424182fe0254120420b82fe0254a438074818b3e7406242078b0e0e9a095c02b051611cc03d911501120ac43e087c71046162421c8367220d031609580c48343175c89b40c5812a00b40d0836d09ca0ab42a98475012a187c00e82470a624c140a18565034e0314105850e834305fc04a802d06da043c03a82e1040e199c2c3826900460b140fe9247034109a65db81a18cce11d42f28269251a13cc0d0827c840f05fc04a802d06da043c1708207222a008c3e090bf2642339c2f14207976a178a095d3ef08ea05fc04a80750c3e04ac103437981e214ea1b6c4990bc50ce606d81e704df09bc2b7431b84b60fca170c09502fe3e7412042ab88ea0aaa16fd2d7067101de96b807680334e2400c42db83da0f5214cc2ad15e50a5e18d8296851f1e441bf427d85be3dc2118c1b3082e0db4721873905b5081e0d98b8104d208c41039345072d090603a822126c1079e1ac901c819b29e407380cc821f163403a410b8ab619dc17040b580520964a3b409b9a4a12e43278f7c811b448404340778bca098c9de828f222101d604f93af00ee01d4046809b016a284c8748eb30cce043a05ace9f189e312c06d81c681373a8c5098eae811b01d403b809f011a026c27680b50cce353c22884891d623f4c4168831217e208c42381670ace17942e881e700d208dc80c851e816b13b48748eb281373a7c04bc0bb003902369d78ea31aa63abc014803108a2092c2ac8667091202343e08409212902367518029217e021c08f85d1092613ac05891f71af609dc0bd80b5233901d603b93af013e11cc03a804b1d4602343d98a071d8a442c3038eb8811b4ebc7a79105029a47dc20c83e480eb187c0298077275e0f42029c67500623d8c113845100a6042c03a4077a75e027c03b80970482199c04d808d021f284c239913d181244140a691f70b0209f4123810f03d909f6957901d0f6a132ca56408d9426199c02284130ba23c240f6808d1eb5026e011855708e60a64083809b051644541628ac90f821f1c85f882304fa210480e91070dfe1c9438c82bb057210ec51d409b9902026c604941909d612b214cc0231db23234644861701b63bb41c78ff128623b8a120c09f00ee025c2ab813f275e11cc14c83791426090489e8c09220a3c440a6836f09790de604f8473142628747858a070f663d3c882814d23ee0d84a5e4299804611cc03d83b305320a2c88a82c5084a1f043e38c93217e208c2c4901d02ce441c15d8367894612942ae4299808a287476e8c8118fa175c06d901d1706502c7338f8f06c23b6a04bc1990aae04fc9d780970cce0d9c1bc84ed275e06641bc8667181235bc2e88fd303da0a6441643799ada157c53e43679aba2e8c6b0828b06f235a42e8864f07f2357a04bc199027e4ebc04b8029061e09042768d7084830964120430f9ada14b46c14097861e155c76c8d611dde0a2c87994b90c9a14ca03bc557027e4ebc04f861f055a19d403b8a1d19ba)) (q (ReplayFast.packedGroup 6 0x7206dc01f00a6187c04a80db003e179404a802d00d6000402980190c3e031407c80ed006200741c987c1217e49ec61c805881db000400f800d00a603b42a2815307261f043e290bf0fba46d41e68d5e81db179407c801d85b6007206dc1330bca09b41b583a3028a213a035c06b2412007a035c095005a01ac00f80530c3e036c062801f0826014c000801f00d2049c0188019020607b407682370cd615540e440ed824e49ec3dc87dd077603b462e40db812a014c00f861f018a01ac02980310072006403dc09500b101ae029801f001a187c04a8d1900d603146ae406b801a014c000801f0cce174466e81ed159a35ba00fc09500f6000400f8095005a14ac0358139029630fc620826f01b5052e8fb814d212a1f0485f92d324a614c209cc001003e0254016852b00d604e42768e6e827347dc058814d212a1f0485f92d30ba614c206dc531003901ae04a806b00f701fc0fb406b8002007c04a806b0059007e56d8095005a000409c854b09ca524c029813909ca11d40f2807b01b600c404a802d000200ac00f91c71cf504e603d805324263c4203dc053007201ec09c811f06c104e603d8095005a000493d810f88321eca00fc47317d204d4058823b0b4e007a03dc095005a00042eb80db0062014c00c847300f6043c08f8121024e01a409c81030ada096492e8fcb0f761ecc25088690f36181426f93968273014c00c80950272484c73c410f812a00b400085d701b6014c00c847300f649ec3d9882b0f36137c08784a108be3f4c01591c71cf1043e0008095110a00b2081c039012a3b6c73f80591ccd036e00680530032025468c8d71175a036c04e8d3e81b745a4000409da81604d4072806906b20a1409389c281131144912400388a241a2000c089012a0004029861f018a00042c28667012a00b404e8019000600c422881030912036a081c095005a027400c83930f821f1485f8847236a322c02c81831cd5036e04a8eed19c229f4014824b0f8242fc043812100b23a2a001c0010b0a199c04a802d013a003420985d11b0235dc2a2812715090006044809d001a014c00c8095275e00b408180011b060edc84a87c70fe633a402e822108a21224797828b012a332c072889701b6126c0014001820600f404a802d051611cc3268253140a110c0a5856703fa06847ea8599000211442e685cf0ce2460c838400186ce0002081c095005a040c018810f19ce3bbc1db8029049642543e090bf00b24dcc043410f812a00b422184730516193423d814b034207bc2cc81fd140a159c081803108a2043c2e685cf03b6002433891830292025402c836107ca05d494e8a99080a15420a5c86d10ea162485f87f5250248dc042410f8206114422181fd140a159c23d828b08e60a1408781a10b3207bc2e685cf03b619c41a882cb08522ba2087c47310da162485f928124ba0b72081cd1d1ac200a4187409d95b60272044c07f01110276029861f012a02740628053001a027404a802d0b0a35b400c8ed9005200c401c809508a2199c2448f0900b2174473b82490936052a07cc47509e10276029800d00320254016809d0b1a32b478580e51cee32b401c826f06b2035204ec039012a4ebc6b68ed9006200a402c91c71ced0166a0591f717d202c409a837106c2066a006c00d012a056c006805300b2187c04a80c500e90036006804527ea1ea441190bf01e6027402c8053012a03e401689e9020503e63da927b02ce441c12381270ace1284781806880b303e4087801908e602541458059013d043e07c8095021e056e03f809e821f003400c80f900a63acc2eb8c57008a025403a8dbb01ca00ec7c78c091d6103960d98be9026a30ac07240f9801a01149fa87a9104642fc013847301e63e940a7814d0f6212cc04e8053003203e48fb8103812a014c006809d004e11cc0798fa5029e00e421a81e281f3009c04a802d24f6407408f82470b060b4c5d28f8d05ae0cb206dce8119aa3a3205fc475068d00360068089812a07da006c053003211cc04a807f0046022403a81b9021e3abc6338c6118ca1564631828b01760b1406d803d159252540fe80f1023e199c2c38349001a317c66e861d09260754072408980a6008c23980f3237a0f8c5648fa50f520a2c0a6814f217e4ebc7848e7719ba104c3d781e700b9016605d808880a7014c01e815b00b2090408180f9012a0974025821b035a4f5c56590f924b635dc6c182f90ace049c12d85d7017e02146c387bb0aaa21a48928a5682b71634029405981f203cc029824102060064239861f012a012c0ad93d724be0254232805907c9056e08180f901e605f2029c255275e014c08180f9012a012c0ad82632216339c7468121239e3cbc134c14906c1098e04a810300a6012c12a93af01f211cc131814f20d639aa131c023008a44148e287c1024242fc5038e6a82b702540818053009609549d780f901e6006424d91cf04d219d4148849725ae1794131844f082615dc672815b0bf9095607c805301e6040c0bec02308e631e20adc10300a6008c07c812f1dda3ccc12a854902fa056c57c429180463bbc20f825523b24cb2134cb8d0f69090602d8053055a08fe11e812a843b049c12d820b8e06401205fc25b10264662029c20b0206025405f804b0c3e19d4209823f04c617fc885912d00a6361c6c08d770e5a) (q (ReplayFast.packedGroup 6 0x152c076854928a237fa076ca2720ee26d2061c0f30a8a054c24f91cd032901b603680b3006e003400080ed08ea04542988123024e04c40618e988263049c1fe84750262052c0c484c08297049c04287b90fba1eec42083fd08ea00042138193029a000c8f38e9d0e52503a098c0850f721f74000818f263e053c0018e9c82470004743841f029e048494d87b90fba000c165907f00cd045623a80011b6a37a408a8549000637fa08ac42723861f5a076c06d016600dc006800101aa410c0768531022a0ff409380850f721f74831818f0a8a13544428f30822b3a1c0978e7f1e3d03b60008db51bd2048c6fb406d80da025409a80ec80db04540598095006202c409a91f713de1164063827701d2466c0e9806c822b025407b80ef826a27bc076c11506c1036e15689d90aaa0b2c1dc40b3a6ce00dc0068095281603b40ba80ef000203540a489bf01b604c40f08e9501663a72098cdf71bfe02ce2a28651016503be0a4871d0aaa143c22d945081db05240c0841109521c74272854b08ea058c04b918f1f9d036e6fd81211d3103560a781531d2900de1808adb001a03b406a812f07fa0ab42c880370082003404a8175004a10cc144402580b60ab44e99077004903562898037a43a035404a80db1d76484c6c48d811ac600dc6a2948d1fb23e3206dc0d501da00341568299050a036c0778d1f1b1236048748d6281df02540a989d1008205d206dc00d055a03b41428299012a00c4077841f01b637d477a8cf7024e00a426091c700b23b9a06dc0ed001a0254020817501b503be00682ad01da0a1414c8477012a01040ba80db025e0ff40778127010a1ee43ee865d000601ac214854115e2109c3288e9681df0a242288aae81b70ab42a281531562155416583ce81ab0354077904308a503560768477026203bc00680ed083e010406a81231bea036c79740efa43a03b423b80ef0263099c0d9903b04d604c40f44123829e048a077c00d1d7611dc020826b01de13ec32e848e81df02540ba80ef02050516156835904a2346a095c1e1025504e627d826a81db4d9c07641339396121c4e640eda43a03b2095c1b505ea3512076cebb001a02540a48041060205d4081801f01de03b2081c09502ea0f944df81f90242350c07cd4a71d1503be00f8253005610cc10c81531cfe06d44df40ed8082052423b8305012a05d40f08e930966351a06dc02b238e03569098e92816727544ec848713b5027e25f80e318bd02762a48154812f152c272807ba06e479a00ec5eb0881003e2a5806a801b2b6c006800f003a00041808dde803b003c006839c801f4d6c007800d0002007403d93af1be101ee00080fd1a463ee4980401d8002484c6fb400f801e11dc18280fd0039007e144801f01e6009c5d9402581e6269200cc4b9003100760068041003a007e68f8d1309c2485200ed26d0cc611dc19f802506fa3d82006c00d003a007c785921318123c4200fd043003a00346b880f300460f8c8de8fb91e21007604a804b001a007400f8663273e33740d4401f80023cd4a5992131e75007600693af1b06008ca538f611f723cba006c00d0056471c00e801f012a114403d8221012e19742448e232426039473c4097801a007c000921318123c4a03dc01d08a2003400f800100f6197424490e9016501ee8748ede803b0034000801d25de39fc3db8feb003e4c046b983011add0076006801d08ee16ec2f5826b046613ac73c84b31a7d010623b830a803f16ec006401d801a00042dd8e7d1ae613ac02293f509661ea4a0c854b1e25003600e8097003e003411e804100f632b406a94b901de0d6203dc14f024211dc04a866319ba123c0ba848b137e141c4ee85fb01a90106006823d003e025c00e8e7724da0102006c01f012e0074006809d00f635b204ec09724da025c00e801f001a048423b807b1ac249743d98a77060a3602006ce771a86003413d401fa086025c00e84af003e048403a809d0bd649b4a2e83a8813b048403a91c701aa484c01481a71ac605cc305401f8bd6517400f8d3f294e39e200fd26d003e34f4909925d021e027200fc0f3004601d43da83e3023e049c1238259037e007a04ece6d20d6351204bc01d00024ebc7478f0d000201ec6c28ced238e00a40958ef080f7048403ac02323b20202035c45120e5007604a801d00d6163411f8cad01c901ae00e8031047a01ea020c66308a2089c7b2868104ae28e200ec07f012a0074020921d195a0272020c01d00023c346b9804104c201aa020c001003a3c3401c809500a5007600e926d000202540208cef01c901060008095008201ac5e180e480d7000404a80f30f6a096c66c80e480a700fc02c401f852a0e1a00ed3af003a35848fb843d24b90076022802321364074a058b8c80374fd486092ee80331114418883b09b9003607983c68003000404a809f00fe01d4029861f018a000404a809f00fe01d400c858d001a02ec145801b017601fc04a8c6718c6333404280e504de124a006c01900a6000404a809f001a01fc03a858d003a3abc0158eb308e602542eb8c5700720394137803b06b201a409280870f761ecc43481cb293a3ac411b8475000500766a780971aa5000600f9499003e482406d800100d60254016852b003e014c30f80c5003a15140a983930f821f1485f87dd236a0f34734401d8826) (ReplayFast.packedGroup 6 0x49d45ab4093a64600047198093046e1554a628671085e3852049c0011c66150c396874108de187c25c810323ee381403e84e10a4a210c0858e150aae024c9ff8e348217000471984b902a22acc4388ab48207000471984b90e5a1d0430f86c923ea2d6a077c04f08f2409c81f932320b64a4c246814d050e1554324823701de0cc465a8281018200dc42485d5140503be11e90968113210c43680c1247e0222076c4b921fa3d6a074c48716b5035610f8302817f02fc0f240c5a6ca2b8421b40bf838602fc29a40c38ce2330a03dc69309de01ec05fc4ef0dea079203ac64b0e5a01d2059c64f169102262eb8088813341b40db869a812b02147a58cce8113192c87a4075a7fa29741fd8fbf24ea0f6a026c4df283101162a2815124f61ecc3dc88390fba149c8f58884807f138422b401d8c9a4012008c65104a2452a001cd4b0e063502000c0010b0a0072000c04d0022000401f8075012a000c7788f0d040243443d3882b08324f0c7984003808a004400180010aae02248bd8c091dee4f0c1b7882d226239c2044c0450022000476f846d227a302404c94110111025603a801d0022025406240898022000405f8f1280eb00740088003000219bc9f780751e62155c056926b08b6117482e83e909724eac9c38f3880eb16ec01fc01d0022000c000803f027637c201fc03f009a011400e80110006000401380751f3a374c6ef820122aa1e9c2098f4f1bee3af418a4075803a00440018001055a19bc24c8f9d17da1e82026c01100063e7400080751a46361401f8d67012a012c6b991b50f6620ac7e98c091b1500fe00e8011012a03149eb801c806b41b401b401da75e00747ce8002803b007401f8011000201d401a8f351b0a008c0268f0d26421ecc41584191fa63cc2026c001002211b40118ced0006155c09f827d217e281c0418ef1048e096c0858f1f1e72212c11840358022000404a804b009a3c5c6c78c0922ca3cec01a8efa809b000c09f8557009a0da412987b3255e20ac25081bf249602cc8ca87b4809b000400880950006012c2ab8d7306da3c4c02684cf018501d60cc8002809b00440008fd31e25007600880011bf637c400180751bbe00740cc8d22803b00040088003004e3dbc6e9813f007a01346fb8419003901360008011009a3f4c1b7882d106a36d441187b127a101d600080111be219d400080110006155c5f68cdd1bee3f4c4168823038251e49958d22807f00fc03a800901120044000800327d23a3c2f1836f1e610226044803f01d2022401f8003017a066406a40e98022000c00093e918123a641b78f3a81ab000c9f48c090002004400180b301863c4c1298528818702fc9df8368817f0044000836f1cf902ce00880011a920dbc6c54089807e0044001800127d236d41b78df7027e21ba03ac00324d6116c8304035806a20d47e9403f8aae000a01ac7bd075e009c3de87b1203a455482f824706f214c200ec82118a100462bc8002801b082404b8535155612548f0400395b600442ce8011000200340018dc518123b1a008c003001a00047668003001a000401a8ec71b8a00746ac8023002100d6000800d0006371400e8d59012a055c11180bb00963ad200ec001001a000c63a8c77003a00fc01a8ec6807f00040068003003a30246e2401d80020034001801d000200340018dc51d9a03f475a8aeb038d00768218ec680074ebc001401194520dbc078803b007e12bc7fd4003860202cc001800d012a010401d80110096007419e80bb038e4abc3da83110f650076006836f1aa9004600680be8007410c0068095008200ec23b800314160224007854100ea004432c85df003902fe1b78ec2803b003400e80bb08810076006833d0075000e0208477001a00ec04a865d01fa003c001806b02ea01d400e8eaf1d8a3b0c1f28ec90bd609ac25c8651051a13ec1e08ab8803b003401d833d0176007203ac00d00e902ce020800d007617ac119807586de3702008cec307ca0472006c00d0b0a004200fc5e506e500460068413001a5264008801f012a05d403a8001003e004406a80b3017e11b406140bf800203547478f31243221340c1407588a2000406a89d4803f003400f8c9880a711dc135401f8a960034a4c800d0b0a003464c84770272003475d80950022007c0ba86590bbe040c0958a090966014c03a401f803e07e2036c28d0c29014e093812e802300344f48011001a02fc008800d012a01b42c9805280db0c94190817b245d0046006841323ee0534000806d00220034059831308ce030c79885131b09030e000802b242652d46c540b38002348c6f884b31bed004604a84eb00220ddc05980b1026a47dc0188d7b08ea03bc13b87df066203948ce401189d6003404a80b308ba02c409a8be923ee00c46bd847508be27bc13b87df09520cc407480c700223d541d59226816713ac106800c80db00342ef8477006f13ac0f24025828e0d82006cadb0186003401b80b300da03b40938531010a1ee43ee810f001a0ff40618115012a01b40598037000205d406a8bf3004a15146c54115801a01b40598037018614c40768127022a043e0878084822b030c0068037016601b4076812707fa14c400080850f721f7421185450866362a076c531000210cc6be40c3801a0ab403680b3006e00046918de901e60ff40618df708ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4d9c0878195010a3ffc00f40859b0634740428d810506350c2708151053a35b494d87b31072060a14ec0851b0200846c28195202e010c6bf4283804201046c24233832a00840dd8d84821f008432e8d84816711e482d408580420c046c240838e5a0ac2010c02115b63472010c1950106350c1cd8020810702146bb82831ada020c6c1819508f22edc5da81250166360427280950dfe165c8f040b3832a11e4a2880851aee020c6c185d71b0e4664a1f8860810b020c6c18079032a11e4059853f073602146c08d431b0e1384044d3ff011102ce0418d830bae0a0c6b6801f0042350c94d87b30166509c6c040b3803e020c6c182831ada00846a18121012a1bfc407408588f25142041c19508f2083413c84eb1a860214059855514aa020c00f40b39aee36041418d6d0c3e065423c8d87081a0ffc3338fff085202ca042c19508f22edc1514083850635b4090861f032a11e413c8d81010635dc1f7810f1ac1020e0ca82790ba21c94136829d061a05241fa8d870b6e0e32010c2831ada065423c84eb0042094c1068d828043065423c8037003e2edc1198d8305ba1eec042808324ba049c0108d6123ee35dc60f830902d211c4177853d0ac2475216ec2331b060a0c6b68869199e1bfc16e8d872332158a16ec4eb0aaa427a141c28305a319d466e4283832a11e47b3819508f242cc2aa82d11b06361c3258d811b0e1cb40ca80150016187c23c8283097219d407742d1802a3e2c0ca427382e22e1a119c19508f20c4a10dc415048e4b4ca2987b708c620941c4861483df52640f7401f80ea086c23c913b00ea095c6aa82331ab2086c23c801f0e5a057c6ad401f8a8201d41198d5904ae3554237821b08f212e4139801f0a4909ce12b8d55097209cc10d8479089a121c1198d59108a20bc7ad80430aaa356c077864f1ece353a03acd57043611e41398075091e19c41198d5904ae086c23c8d551ab610344f540758466356412b8d55090e155403a8d5a84e7095c6aa82331ab2086c23c92930aaa0b446ad4257a646095c56d8d15043611e41398d572646337432482d90baa152c272802b039e353c05d900328a6353437f90050ce2171c08f8ccb055508ce2f582dd0466355216ec21b08f214540bbc26b02270aa48d380a9002a015495c811302ed0ac65298a3d090e297212bc44b1aa509368c58524847b11e420641f79e1a14046b641ed9cf635c47918f1683c736cc6fa8d211bfa3c8c6fd40ed88d203b20edc3f701bd075692b873f07ee02a20e9d35b0325045e431882326ca093421b41158a8a15240ad40618aaa3b92016c1d3022e00b40fb847700c207f408a81e30bce09ac866858b05f9074e01e811682a7162c391842c80c301840f78ebb05b9018608b858d03b6009c023815300c21ea43d3882310564f0c0e9802718a1054e08b802d03ee1974023858d03b6009c15880f300c61e9c41593c305c1045e16e8117243a076a08bc1ed022e03f40f7411785d20ac40a98047047a045c0ea423d83da00b40fb847705d20ac42ef865b006e08f412b81090466074a174c2dd28fa07b616e8579056207b40a982e903aa485c7b78f8d03ee07bc41084770cba114441c85eb0912074c0c1803704ad0ba616e85df08ee199c158803704ae33740e981750a8a13840a8810909724cc411e81ef08a200c40a4809f15650b8666e81d285bb00b40fb400180020efa16dc00105d10b5e0008c1885a7000460a42cd8002305a165c00118350b160008c0c856300046cb429980023042148c0011a690a2e0008d3685130004723427d800238d213dc0011c39099e0008d2c84c7000460542618002390212ec0011c11095e0008d9484ab0004707425180023812124c0011a4d09060008e02847f0004705423d8002367211dc0011a5d08c60008b9884470004712421b800234a210cc0011c4108260008e1483f3000470c41f7800236920f7c0011a2107b60008d9a83c700045e541e1800238320edc0011b3d07560008da283a700046d041c98002393a0e0c0011c6d06de0008e56835b000470f41a9800238ea0d3c0011c2d06860008e4a833700047244195800234c20c9c0011c6106260008e3282fb000470d417b800234ca0b9c0011c89058e0008e4c82b7000472841578002394a0a9c0011b31053e0008e2a82970004714413b8002384a09cc0011ca904c60008d3882570004713412380022e5a08ec001182504560008bc8821f526c284404588de0112085c10b14ce2c0426b8afc8217042c53284d115fd042e26584c914d102de198847d016e0ad2063c0130016031a081c4c501c612fc9d5831d0d0e1b841f340ef881a2dea04ac2530129024e04786490922000432484890c9a193c2aa8e551ca211bc0498ec10059024e0008555235a392c2448e51015a3884049811f0a0a141c0228c251c21024e0008555235a392c6118c21015a388404984ab0e4a019c21482eb024e2a6a049c0010aaa308c61084a10a060eb430a868f0c31023e00080ef0126023c8218e30811f000432480ad1c2a19247838001020619242448e330c3e116c0858555046e192c3968e35021e14445be93c1023e159c123808f1d82366a087c0010aaa141c7df872521ba2a7403481271b35042e32484908207192424880010c921224719861f0aaa140c9d5823709722d64396875716b6) (ReplayFast.packedGroup 6 0x151425c9185096212a401a8d12821b1cb454340d9894203bc0008d7101ba35cc2eb80b71ade11bc257802101b2007c56d8d1904ce11e401c8bad220e2084a13800305fe00da06ccadb01de346413380b71ade0e6c69f81cb01b1037606e84a1021a4874010410da55e03bc0008247021a0a446b8902d04963592086c24701de094c12c942d04cd039e05b80ef000235c46c4840f1b21037656d802d08f203bc68c80b71a3e2e445c980011a42037432486511a4a3ffc2aa801f2756151423484b9096212a48328037032a344c27e91850be62dd206ecadb005a03742aa86612851037656d80b71a3e34942a18adb005a11e405b8d1f17222e4c32e93ab09722dc427b85750bd2065205bc47509ca09ac56d80b709ca2e445c9847501ba165425480dd95b602dc06e81a301de3464691864d005a0b6427291e10dfe04340d8871d028a4d94430882b007a039c8c041b1821a2b6c05b91e1172200041348aaa821b0b8412b80dd15b602dc8f086ff09ca11d483781a301de3464691864d17222e4c0008635056a346c0a283fd26ca21ac3fa82c703fa00f40a940dd851a2b6c07780b71a32068c68b92171a4503360d98057041e0a840fd40b781de068c05b825306b200e413440b7834611d4991844b004202dc1b492af0f76128443480cd0302514418082c905150336991844b004202dc95784a10362068c1b487b90fba1eec40890cb0ace43a4000808508ea500c27282d923c2175437f809520121944066826b1b25033625082e104ae06048f0854b0006000438a80cd1ace357c8f2888c819b0b8412b84a123c21bfc0c0854b000611d4077800115b600f414e8d7d07fa46cc1d0814d05f240c40d990710e6a043410f80dd019906c608f81be816f0b8412b80ef04ce02dc08f87ab0b4902de170825701de4c8c225802109ca152ca29847500f60004042808707ae1ee425087dd037e052405b82370e4e0bac21485490d662cfc26b8196816f139423a826b01de0b8412b932308960084272854b28a61c5413383d72806000c16c85d503461bfc4418d5d007a000404280870f6620ac25184a1282a15a42b58475174e00e45d58bad00f235cc05b940509c620dc3f5820501ce14dc0d8817103d62a02073c4b501ce4c24021936283470b8412b80ef000235c456d8d21052211d466e854b09ca1924a018d470b4a16740109419110a1f6425081bf0292107c1fe91b3247e068a077cadb000203bc69082910cea20547ff8cdd1b22007c97f8d892516351c020800101de0a4433a8cdd1b122b6c6908fff003e20546c892ff2516351c23c8be91f6e12e422682dd1b1d03a6074821281df19d410d82d115b603bc1198d1e81df086c173821b102a077c56d821b0042073c692847905a2348c396864b089a03ba10dd3af04360082181c01f15b600b403c800308c213841f8428da75e008213cc04b005908ce17381cf0041086e56d81cf005908363968a30813719ac0f740018002283c04d400181360004896809a80032b6c00041ef8aaa1c6410d419588f20792087c43f27560f9a04dc66704f22b6c0ca8479021e2e440e88cdd21a6348c11e844d0136347a087c279021e065423c8667091e4cec869801f04f2179410685d1006e0a341cf84fb085216942e089c0832b09e4087801f0cce07bc2c2819483df07bc66e817b097215149458249062647dc09a845d23ea272450481270475043e33382e10b0a008408781ef02f612e493585570af2116c14582330476093ca298719027e51e4098860d2756084a13cc279003e043c133427984ce11e42f28adb1a3209e46b78545006e4a2c69f427984f2099a17ecd8908f2514432e844d1b220f643cc8d8e85eb132c22440858056008c04242ef89ca11d480d81bf092a2792174c253293e4022170c5e300124c62164c131293a08ea0dacaab0a5d056e013914282670e0c86840f1826205ec396828a80bf056c6808cff00be189c6c6405f95b637e40998f3d00be08dc0e793af1e65017e0998f3d15b637e4011804702b611e4881825322f61edc77c8feb0b1a3d8402f8f331d9e03c495780b31ffe155c250844d0b8629e2099c15b026608446c64133826652646fc413382663b3c0ad847900463d843d48313217e3e5c74b413382b6043e3338ffe8183324468b4003821e344c16493af004203040878d1302fe092494981331a7e3de47b986711a92352c2028d3f242e34f44f6903b000610a42838b3a826740cc124410f81824ebc010824908f2043c69f93bb039e351a087c1b5275e008493d87b90fba1eec42080c1049211e444284a120d2352c2a48405263e03c426b810f1a8e43a43288d3d0eda3114001410f849211e48348d4b1736074491286671a92152c32784551a890306124810f1a7e20546a5847902fe04cc243854b1a8a0b847a480a9008601540a68aa507b23d6c17188310b6a211c31f80c11a910b860878d3f0266152c6a2824908f2205425c844d1a960a7c9ae8d4905bb1cb45254133a16e0922087c10f1a8e0ab4124847902fe51446a584050ca2152456d8d13036a04cc0a484292171043e1248b9b03a2199c6a4824908f2057c66e8d4b1a8a113408742c9a932351a14ec4790cc20aa46488516850711e41f6850a8467155c7eb410f8c9e1cb4077c4b901dd00860ca80211b0a08cc16480858466)) (q (ReplayFast.packedGroup 6 0x5162ab80b12496128495787e30a6104f6015817d04f6071c05d846f0bae19343d992af2012072c25086ff0263309401d41278006009409280010056049c0b182532896440a093c02b2235049656d802c82471ee43ee87b310721514a2a944703424a9c0cd411984fa092c0a54109836e066c207825481eb0a54742903881e311442aa8671092103be04781c0801b33742a584e508ea3b9400640e781be2d1206dc451064e0c8c1978214818707e417081728183012c0b940b78bae155c33a93ad089605cc0d0803f0972192c2a1825d16e24eac925409984c6407412d8269035100969d782d100490256a4c8278811b175c174402588ea000c0008adb005a00940c9854b09ca514405f9419096a20b40e640258002000c209802515b600b401182e10bae440c129864d0f6e40247f586ff0a961394a2980899ec207e2012c2e1000209ec144854b09ca03cc012802d28321ea47964025859a009203ac12b05c204ea01ac12f05c2069a010c2070255007e02581f88007000c016801f26ce098200fc001000600b400f819b26b607040a3949902ae3dbc81d814e803f3e740d68147186e12bc12a81bf02120722001c0030382012c9d7819a8007000c0ab8075035a007c1308001004216140cd4003806a000a03ac0350392529c0004035803e098400080750f5242fc01a407585c206b40118f60806b440c3f88156803f00d42a0801f035a15142a481c9018606da01ac24f000200d40d683fd265a049c3dc87dd209500d62ab801f85c2072400093af03360084130824f255e128409f801f249606dc12a8543024a272a010c13d055a001c0a780210232055a010c2e10862072200fc01f02ae19ac2c281ef0335007e1708003839210c4000c0210aaa000c56d802d00020a44077826704a601e405b817b006a007c09f88810516175c326846f24a9007e0108555006a13d40d180ef0006099c05b817b003e11840ba854501b500860008adb000600b40448021011a08ec0778267026202dc0bd8123046200d404a84770bd609ac02084e70492103c03a8557028617743918635258a16cc06580fb01ea0a9c2d085a8812b000c046823b00020a4407782670262194456d802d04a601e405b817b006a0a2c2eb846f012a052492a4095816e000c0bd828b08de000414885d701e2022456d802d010a023411d80ef04ce04c43288253006a15042ab8303237e3c82046c035011a000c0008291026202542eb828b0cba11dc07782670ca22b6c01680b702f601041358249074a103c2a184b900ea155c5b8409580062b6c016800105221c0c077826704a61944301886b0f7a01e401a8095275e021413a821d023e01d42ab9254812b02dc001846902f502360de8020811300d40de4045855211e4054815d0cba145a001c479016e026406080030aae3ffc1cd8045011a02246c58d7d0b3e19c42268d930972150c09f8a9e811b03bc000853106b235c2044d3af013203040018fff07360114000808508f202dc0448d89083e351c2cf80870f66509c2ea819509d20754a2880b7000236242ab8d91074a1e62044cfff0736011432480b70bae19c4044812f00be167c10540898bae01e42ab803508de0222022c0b701de000456d8d211a3e346468d8d1300fa1384046870303b1000e0608099275e11e405b80ef00022b6c00f80450a82155411e82eb085202540018d211a32348c6928d1b028a1934396876a8007155404a802101de000404280e71afa363c6b98d93081e194410e80030baa00da073c0ef0002039c6b88069046e175c325821c81cf03bc175800101ce08346c840e78c9a41ea04ac0b701de000456d8d1f1b1235bc0978d8b00be02142eb864d043901160608099275e00d405b80ef00022b6c02281950a1a142c08f86ff01ce347c6c48d6f012a362a073c0350a161bfc286801f01ce13d400140e7823e175400f800100fa1384073808d010a14c404387b30f72509c3ee8182811b000456d8d211a460514a124045803e030404c93af15b6137c2758003011a039c02281091a35011600f80c101324ebc0108001010a048429880870f721f740228183998235f2022c01f02420112073c07d01de000456d8d191ae201a46b980850242175c237919304e9023603e80b701de000456d8d1f1b1235bc6c58085024214c404640d98e060252060c1bb013311e401a80b702920adc0d180c10aae3ffc2ee92490a1a002404c86d70da649145e18bbb0f322f1a04cc4e70e464b142d992db01f603d404c40c1806a068ca0593af004202dc56d801f0006039c0d88d1f1a4a151c0604099a15a03641d88098818302dc56d8d1f08d2008425c8183230a210c2eb88231a463e3406041b1a75e008401a81a3003e502c00180e70242354405b91bb21d2159c6298d6281cf000456d80e71a41068e2aa92ce81b3139c96290ad20ad022609f9254806b00d406c84a1095e00849598088818b441c4108079018a501437f8f40811302dc0008d8908d20a4423c8035095e008404284a10972450c021808900ea155c7ff82fd01490226044802081bb137c8904089806a128400088850b4a049c2c74035800200d403a80b715b6347c016839b1a26138403e8fff01ba348c56d802d08f202dc68f80011a4202240ec403595b6037469180b71a3e11bc0008d210bae00b423c8b911726) (ReplayFast.packedGroup 6 0xc36886d705ce021c026873d010a47cc00080f30a92025404c8cf919ca073c09b8be481331b5c023846909721fa400c4095952629fc54a8a8b0eae140c54b4093800647cc00082ad064a0c5c1b18499143a33b407f8ce719c233c40799078811750a4001408989720432043c00308f20a6c0b580a8810b283c0014077a2e2000a03ac64b136d01ce76381cf1da101ae243806b26a2131c521406b899213345204059936e26c415f89a680a32e7c261404d800611f40b6404b8526000a024d4030005007e209801d85a200a456d82e1003a007c6dd8bd1011609a46de401f85c202ec1b18eb304d20d6200ed08f0002009c1708049003a5134768401d8006152c272804928a61bfc8478001004e0b642ea82e1003a31d41b1864d20110076001854b09ca0124a2986ff211e000401382d90bda175423e82e1003a02fc25a82ef023e021c80287b31056073475a86511da90076001908f0002009c2a584e50092514c37f82d90baa50542b3888308fa406c1708715056a4074957941920121eec25087a9105a20440df811f003a460425a81cd1d6a3aa4068801f057e09fa024c003211e000401382d90baa11f4272854b20360b846e28dbb1b862f443268117242e437c023846b105a36e42b39309088e12d42cc923b017e03340b8816f0ce21b7c8f4403584ca0352016c003173e152c23e84e528a202fc0da84c2803b000c16c85d505c247840c081bf0dfe3afc6de841f00d2047c0158359003900a6001802109ca0d02012c00308fe198c2474021800615e423f8176803f03449738f2c801f1274001c0031d76000c228800f0cce1614a4c802d003e008428a8025009612e40e080ad035a026c0db8109080a47dc8fa82771f862cd2012c00308a203f404980210a2a000c2288031001e199c25c8b550dae131407193ab020652ec18e8329021e155417685bf25590086007801f000611443338021091202b407781c902fa03c4049805f080a2ce42e8842880430254007401f8006114400786670b0a007c2448172803f003c00184b90a2a007c16d84510cce024c0788103148d007e007858504c60b14001845100623d8c9f8822700a228e418c80768007003c3338585293200b40008021009600a40128003018212e4a53801f0aae04fc93594790bb6116c9d5861b034100a6000800f293200b401085850052529ca3e801e8053003ca4c802d0042012c2c282c505be05ca010c001004200a401a800f293200b4011804d0f5220b47b093c304120b840c440358c3e011c0079499005a008c2f89165009a1ea44168f611e5a43449e181ff00ea012401a824f255e3c6c25282f4809b003ca4c802d217e208c9698167048e159c7bf4029801e00040239499005a199c2c2819322f600a2010c001001e199c2c29499005a00940018021032605cc25c8133040200a610382228043003ca4c802d0cce07bc0238021031208dc0428f5b0a02155c026882c8043003ca4c802d0cce4594010800f293200b48b2810708d6011c03c85f109723d6c0ad8133105a20cc25284a3217e208c2c4901d02ce0aec2b9400fa75e04940148059033203f4228820901de0104007806b04a206242a0928a80b301640148001009601cc042818906020092042d4a7041101ce025827d05c206242ab8001005601e402393c308d212e48a1882d094242fc41184f502ce094401f85f520390166014828903a6064c07e802d0cea0004042807900b205fc1708557027e51f4061819b24d651e42eb845b2756115c25c80b721ca291428d851913ae1c2492b8a4a80b303f400081f900b203048e9809880b3529c0fc4029824a01cc144811900520004042901d0f661edc4158feb00b205fc9e180c280b302240004029858a098c0cc81f9005201640cd80f10342039413781a90936036202cc19903f21144020800f04ba05cc94d84b9024500a60fc8451044649743dc87dd0052066c020800f254e09740b99455034100a6156822324ba1ecc01481f908a200c413180f10126175c0d0821d03520164134825d284e05ca039c11d0332047475d8127023a049404f80f1020a11440398157035a07240db81090ca203aa039c451020a03c404f8125055a024c075807304f6078409c840f02c501ce04f80f1020a1144156809301d61504092811900fe036c06b918324ea01cc110822927c23db4a47851102923f7407b82851606017a039c03127aa4ec403982cf192e031a06bc0d7044203dc90b812a81ef485c120928b027503ae8fb845913de09dc07593e101ee10fa082d467013f049408c8671055a1144324803100f204542a08485020a4abc1b284a10292103422c809f138e0ac40ba8a3302422754291823e820b06b413d821902fa11ac90b85d70e5a12e409d824d020a138401d411588a215f496987bb10d228d4a2981150dfe06b4667827a824f423c08e408d8c9a023208ec125023200ac1568001255e407425087b30f6e20ac7f58127027a3dbc08e8f6106024f0c0be411d88ee00042ab813f0a1a4b2c15b84e727860b8403f811d053204ac01e85e70d3603440fe8152827b00049e18f6102c60b8413d4127824a000408c901d0f7621a43d992af094612942508f1b004a000c093813d0aae04fc003814525961bfc66782d305ae058ca2181e082330ab412382530a62046498282cb04dd))) (q (q (ReplayFast.packedGroup 6 0x21fc036848e82e717940b6412588a2049200cc17f02e606145138019136905ce4e989a5003305141aa80d4801f00640074003847a000a0b8c1d50005044e089800282df00640f6416d832a000a059c0b3000501160018019008905ae16c800282a700640a941698506000a0b3c01903ed023e00c808e82cb113400141638032079a0b0c2810005057600c835882af0744001414f80320baa0a5cc910005051e00c832a828b24fc0014039803200e209ec805000504ee7ff8002827300642c84069803201a209bc019046d04ce1cd8002825706ec00140e181c2000a093cb9f0005049684b800282474534001411d8422000a08cd2930005045e00c9090822b1eac00140a7814e000a087c019197502ae0558002821b006473c405780ae000a084c47f0005041e00c8f0a820b0064759410380323c4207fc0191d6103f600c8dd881f3006475740f7803232d207ac019195903c600c8f1281df006478440eb80323ad2074c0191e19039600c8e7681c7006473e40db8542000a06cc2a90005035e00c842881ab006421540d180320a12066c2a50005031e00c822a809f013c00140c380323b6a060c0191db102fe00c8e9e815302a400140bd9e92000a05cc165000502de00c8dda815b00646ef40a588fa000a050c4790005027e00c8649013e08046ed823700ea377a04fcdd31b9e020c6ea409989c203b2028c00300a21132035c06b148a28fc2698a48812f42b4001408984962782043c0031f9e2e7c9d540858006015c0f98f4880ab000c1ec81db0151012e00c8eaf017636fa012ca5720e100660018a0f00060ab4012849908f20a5c056808505c2015402580bd010e0064044914c8033000c0258079003247cc0008ce519de17e461d40898006009433a841d013101d63968083080100960438003102a021402581cf0006012c00c91f30002009401d82d101f10096001847921de021401282d10006012c8f98001004601fc02f819100e90096044809f0a8215140128ec68113000c025807923e617e400040858006025c042808905c20b9c7974089800647cc000804b004602243db8feb1ec20282044c003011247cc000804b00463e5c05040a3800611e42a584e5017d028600180850141025e02a8003010a025c1738f34812f000c042804b23e60004a53809701430b9c7624097800647cc000808909c2140404280b705ce3cda044c003010a00641738e8c810b000c00c82ad06c6021423c829700aa02246208e9927e63a6c04b8e93173e45da04bc00308f24fcc025801923e6000428a85430e5a12e4a53844d081a2ddc2ab803a8113000c23c8297010a0ab41b18089173e09cc199868d0da6025a044c00300aa11e48f98001011233e468384e10a024fcc685408980060a4c0018479055a0d8c04282970152058433a8088813f000c8f992830001022600180a3003211e405491f31dc2053402a80010096008c04f84e10142123a042c003014a1d04042867508f20c6418e8435009601fc00c8cdd091e025414080df100a02a4009800b053e02241ae835501ce141c281919e814b000c042867508f2012c00c91f300024fcc66e848f1da63a6c79e854101e62bea042c6750149012e00181df000640cc001847927e60214025801923e60b440f140b78006156c0cf404b8cea012a056c00308f215ea025c0031ffe012a052c41d00060266149822505c5018e03e803e80ab077c001404b8006015433a935b08f24fcc66e848d091e012c6fb829f0152018c2da93c68097000c02a867519ba4d6c00c8dc108f212348f9800101e64fcc02f861f0c96103402580a900c63b842da8a9314d618945474063800611e400c809880ab000c03184e100fa14548f9800108ae175402a406380064d6c00c91f300020b9c6d78027008e00ec07993c3105a20d441187b108723e340318567068a36aa051c00308f200641018f4880ab000c23c801905263d9c054801500aa2ffc12240999e920b8c05480551549025618e91dc8127268c4da818d1361021e17380028033000c40a801880eb01d4765404d88d24f0c25c840710610066001804d003211e43319017002a03d200cc6750031020e39684b901d101ce2a180828033006400191f308f20264247818b073614f45f482e3045a0b9200cc00305ce021c026873d08f202640428093066a02541cd81371ef2123c2628089003201cc03acdc1039e3b0a039c00323e600040798073039e01d4798407397c637dc5ef864b15262a0c397872b096e12ec0398a91230616c42de8a6d151e2a34357859a80e71b6426483e10a0629ea00cc003011211e4247854123e600049fd807301e6011c23484b900322a0c3a58a868113000c8f980010136009c04f8089014601ca044c0f3294e02246fd409f9d963cec07989bd1ec226dc3d386210339026e7628f2f294e37ba039c0731b890256026805f0126000c173808523e600041cd8137012a3b4ca538dfc812b000c8f98001278620b441180951d92529c6f94095839e3e346ea80b1060e04d45b940938006021402680870e7a0b9c049847901320a5c199809519e6342c0e7813717e10256001847901320a5c042804d010e1cf41738093066602542a686d718da31a463b864b017102560018479012a0266001805502d2029204ac003010a0134043873d05ce024c23c82970666) (ReplayFast.packedGroup 6 0x1b5400e80a1001217f200ec6d50d2e1784036816c800301bc000816b09ca028c66e8029003a01ec05b8169010e070a000c03118d2000476580a1054600c405080011d9603fc1f78ea522ca0472000c021006203fc05d806f005601e476692171d4a000480e80dd011901be01880090aaa152c02f8c6901fe01bc765865100523b3490b85d71d4a01d4381826f025d01be2a5803100de0084766406f8bca152c2aa805f006203fc3278077025e035c037407782da13dc018854b01fe02ec05085d1061a09b424385b700822bd203ac03101fe02eca4140638062071c3dd8869017619349b286ff0bae4abc25087b3284e04c202bc031005e02ec02b4053814a014a022c14501a900d60a2808e806302cc071803115b601140bf801b027600bc1298034808b0b84050803900c2011417080a102c90186050805100c2037a022c07500c601140dc817f00362b6c017813b110a4abc12380770a6101d625080b30276170c035406382fe006c56d802f027619242ab82e100c6047c0a1927b0a6203443dd87b713f228044fd87f31fd6147402482011de9018e0bf801b15b600bc09d864905c2197433880071dea3bec03a8efc808b41040a5804480af4abc017403580364b4c3db8feb0f761fcc78d8567255e128403f80090142192402481fd006200d402b803900fa075c4fa812300c6034203ec2e10142170c0b2806a806b192478d85670012028432e807d00ae00e401a8265024627d436b86d1090e4af203ec01b25a61edc7f587bb0fe6012410087b310564abc01393c305c2436c77b4077823e0b84324867127524db477e8efb00e63bd2031d085263901261609015050e010c05e404182b204f2017c01b003e00bc0074039819a02e40544033827e025a017c579005e37dc2348047014204ec0598557007e015433385c70b7237fc0b2854309722b7c0ad8033013d00be0138009014200c409d80b30266155c01f85c70b7200bc6fa8be5242e373c0198437104201f426f816d05fe0122019c4a1009100be050803f00aa00bc6fe86091b6d00c6333813a801f007c00d8dc1008e003c6e18f5b106a1ec4018911f1b7100c65e980a10ae1003e0078dc50036485c6dc85d70be2007c6e08469008e12e4031815b0076128401e84f5184a2fa409a80b10aaa0b54067402f81420594041400f803600bc6e180411ede003c6dc402f803e19642ef8dc108d2011c00d807701b236e4056911f0b3243b2007c65d0296003a004c0090116002409d86950d120c8418b832505e60bc4050854b0aaa1cec37080d50062013c017825f02c200cc275924d24e605cc28380d1018900c6004813b0aaa0c842a58317064a035434486e105e20bdc050803918f6030c2838503006100e69d7800902761554190854b0d2a1cec01c8027062e035434486e10702446c02f4039862e0c946b5832101aa1a2437080390012318c67880f3080a29cc537874b14e100be027802f04bd00c606580cf1ad600c202bc05701b602f203ec82b278636c46fb807d2809039e328907c81cb3b143268ec6805b0dd47a291e6801b337400686670059031e1aa8d6a800300cc07280e3000101c6050804f014d016e02d80c6800301c400040e584420002071c451000100be0178000806300c4000403380660002027c04f000103161e5811081871d04073406b890e01aa006c1f100190226044801a809b02c402640a588b6044a03dc0a500f5030623d8068817f225c03440b78142057a05ac9e7020902be05090d2815b04243204071809e01c2051c0a52035026606c908c811f0d4c06a4051814205c42f786f702d9013600980af02c1006e00d80a115b600fc014804d016e049c051854b09ca33740288fcf0cce06040da404d80362b6c01480ad007e04dc023872d0a86013404c814d028d00fe05094508037006c09d8649016604cc2ab82e100d2009c050816528a2199c2bc85ad0b8e16e409b8055011e01d401f80e2811f04dc09d80b30b72171c3338649027e155c170807f014201a401c80f7020603c405a80c3007a012425084a905660314348824716c20572024c03d027e0adc96588a102a61c9a01fc04700d201e4013805b08d212e42a1807502de00fc8a18b6f15be2db408785d90d5a128c429401b80d2011c0478049003601a4013911b1ec207140864049811e0284189804900d2009c05f911b020641ac06140bf826a0124034802722363d8408187a9217e208c96985c502c5023e023806901420304080813501620c4c0478105278643a44168835017e208c3d887e08183011c050803b018203ac074815f026e199c07240e9820a175c07440c18602030407480a10baa044c0b640e980d201e401d803f003a03fa072c0a119ba123c07f854109c21cb407640c18072055a047c08f05c2012401d408f81fe04cc0864069a75e039407c80691d760c0400080ef294e03f2034c0fd01d2023c0008125020e175c07280f9014203d401c802328a204dc325821d20d601a413780c0811f114404740e58142514409d865d026e0b84077813301ca1384059845102cd049620980ef0142057c0b2813700aa049407c8557193205d2092c41301de049407e41758972084c0744125a94e047207ecadb01f9047608e800081f704940004097972a06ac0d780b901f6421404b8057017901b623180a10cce)) (q (ReplayFast.packedGroup 6 0x2404c80e4801300f400e901d0f7621a430090090ace1bfc0124001802200740138007023e2b6c007808100021ecc41593c30039001e008801d000e028400b800d009a03846b5834f063e0024009803717d20bfc11c80cf0016029a009c011003a001c0508017001a013400980e11ad60c7c0048161001600548cf81e905fe05b200bc013000e007400880a101c235ac1a78319018e00241e483d306c2502c026816118de002c054919f0472005a009c013000e007400880a101c235ac1a78319018e00241b0940b004231bc026800b0152467c117941b002f13f40f24013800e007400880a101c235ac1ae834f06322b6c063800301a20034009803d18de013403080a9233e08bc11681e509fa13dc1474007802e0074079802915b6004400e800f00124ebc01582650032001c763836100a5001e007801b003e014c0038ea88033007400d80090022000c30f836100a200bc00c80071d4d00be30f801d00364ebc008800301ca3b0c039803f1d9100ae0148adb00220074007824700124ebc050800301a204ac009803b06c2013401e80c909424abc04d8ec70c123b0a00cc0630001004e05084eb006e08d4117811b0026029a00bc0290142000c0158243002e26b41e186bf007e1c9a00bc02b134600a4008801706ee0e2c4d880d701a602ba00bc02b003200a400e801b000600fc00b82ab00ce107c09786510a86055200bc03f003a006c1de89b11366005c4dc85c30b92016200bc01d00364ebc0088003002e1d947648ed31ede05e200bc01d00364ebc0088003136e055432e876709a63b547648ed3002e05e2015c9a3005226ec208802f135a0e5401f80a10022007402a89bd006226c401580d680631b9419b8749028100be20889bb0032268c01480a1002200fc01783770722035c4d8402f80aa460c4de89b90e861b9434f80670e0a0ed444e89b1103a0d0c20540198052007400d80a1002200fc0188377003226d42a58055137a00ac4d88405005e26ec37280330756460c4d789b90d3e15fa019c03f014200644da854b00aa26f401789bb0dca007400d8011005200c401589b1080610141bb8141135900be0088029007e00c400c89b50786140c065402b86ee006c01a804506ae0ed41de89a7137226b44dd820129410066008803f0062268c01480a10a82063404580930032034c022886f289e0252014c01d00364ebc0088003012200a401589a9017e14c4017800d006215544da8545027204ba018c0d7029e26c2015c029003a004400d8091275e000c0188531138600cc01589f1007e035c4f9838b1d72500402b402b807e0074008801b0122000c018853100664ebc05080d70556460c4f9805513fe28043a78ec909ae015a014c091005200ac01c801d002200c402080330612007400d93af01420044751801f00ae00fc250918302ca042a020c01b037208040448085069a016a01cc01d002202440148031003600ac1bb80a113e2010401c81b904020224042803500b627cc1e9831906b627fc56384d90e9e27ec500854b04e101062aa80af023227ec2e184d913fd00e604880290056270c01989f106ee0cec17d87ff0fa204a4080803907a61c8c02086e113fe13644fd81a507bd01060508011003a01044f0835b13fe134426c89f913f6152c04a813c808327cc00d81fd057e0d7c4fe85c313e900e60508011008a0d5c4ff84d909a2135c4fd89f913ee152c98b813c806703cc00e4029805226a2015c011003a00ac018c0f3001d00ae00e801b002203cc05d402986ee024400e801b0142004401482bb05720abc4d889ab006202ec015803f008900ae00d82b913620aec100802a806326dc00e801b04020ddc008800f007e3c14015c357069626e44d6809d02f100a64d18091003a006c00889a70052094c01f800f0036028401a89b1057a06340aa40299346000c048801d0036004405a802900ca1eb43ee802b1b6604541e287af1bea37f40a6943280570074001801b00120d846fa81510a8a50cc09680af1bf900a60088003016a007400d80090142092c090940b1cde0c245b983610099004602793af0052000c018801d00360b84050813b016641040b6805d0cba010401f85c30056094c88187bb0fe6028400180310276017401c816d09be02cc32485570012007400d82e100d64af427f8265022e44ac0248717050e0b0c00883fb19e600ca027c04f08c617549d78029000600c400e801b0276155c0599041017a192402e85b90056002c2e3802304a641c480486ff14ad013e00193af005200c409d805d045e192482080b30aae118c2ea801d003600ac011825320121bfc28582e12756170c95e402980624ebc001802900ba04ea014cadb00510126033812f0a023c7a014c13b0c920304014802b8cba37c41708ded014200fc0b28055010637ca014c01d00360b8488187bb0f661edc3f9882b1fd6012410093c31dd9007600e80e30165007600e80e3023100860538161045e05aa00ec0710a96028400e804f01420584198800901f5007601b823917d1000e33385d1003a002400186d10bca07d40b6400fa75e003c6df401d8052022a001c01d0142002400185550e321e3c01085fc8007022c001802989f205ca001c00902ae152c001813b01ae047400d93af168a52640b9820700da327c679916517e100862bb91ae803b) (q (ReplayFast.packedGroup 3 0x2ac8f382430c724b02001c001003a00fc004802715b600340018549030d000e000801d001600fc0798adb001a002400880d7029e001c08f8003032e1f643ed87cd1fd64fd40028013001e37d409a91db1b65004e01f8001000e047c02f813523b636da007c14f01ce289a005c01b003900260038149000200740048069000e047c9d78adb001a378c6f683fd209a504c3eb400980020074003811f275e000c03f8023001202fc8e99494801305240034001800e04d400093af00222b6c025801d001e000c762801b203a1edc7f587b3105607740038047278643448bd8ec303fa3a8c0b584e50a9601ec0a485d5005a) (ReplayFast.packedGroup 1 0xe0524000801d001600fc0048007023e02840a780f30006221493d84a10f6e1ee47f587dd27ea085c826818f0086017c0a6816b23c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32794 : (runProg 6 (evenMask 217) (s32794,get4 s32794 0) p32794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h46 h72 h74 h85 h99 h102 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s32794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1001,(R (R Z4812 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1622,Z6122,Z1622,Z1622⟩,⟨(R Z2776 u38 38),Z7053,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3839,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1140,Z5029,Z1140,Z1140⟩,⟨(R u104 Z2042 104),Z6355,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2930 121),Z7343,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z618,Z4304,Z618,Z618⟩,⟨(R Z1331 u10 10),Z5485,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u110 Z2365 110),Z6688,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3160,Z7638,Z3160,Z3160⟩⟩,⟨⟨Z778,Z4664,Z778,Z778⟩,⟨Z1505,Z5870,Z1505,Z1505⟩,⟨Z2577,Z6843,Z2577,Z2577⟩,Z3302⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨(R u116 Z1031 116),(R (R Z4842 u8 8) u72 72),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1652,Z6166,Z1652,Z1652⟩,⟨Z2811,Z7081,Z2811,Z2811⟩⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,⟨(R u85 Z1186 85),Z5175,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2117,Z6449,Z2117,Z2117⟩,⟨(R u57 Z2948 57),Z7400,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z673,Z4416,Z673,Z673⟩,⟨(R u91 Z1383 91),Z5596,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,Z6728,Z2392,Z2392⟩,⟨Z3202,Z7696,Z3202,Z3202⟩⟩,⟨⟨Z810,Z4732,Z810,Z810⟩,⟨Z1526,Z5970,Z1526,Z1526⟩,⟨(R u116 Z2621 116),Z6896,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4869 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1761 u102 102),Z6284,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2855,Z7126,Z2855,Z2855⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4020 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1224 u8 8),Z5338,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2219 u108 108),Z6489,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2980 121),Z7443,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u110 Z712 110),Z4500,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u27 Z1400 27),Z5741,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,Z6768,Z2435,Z2435⟩,Z3264⟩,⟨⟨Z894,(R (R Z4752 u8 8) u72 72),Z894,Z894⟩,⟨Z1543,Z6022,Z1543,Z1543⟩,⟨(R u116 Z2689 116),Z6941,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3810,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1124 85),(R (R Z4902 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1899 101),Z6309,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u104 Z2893 104),Z7302,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u91 Z546 91),Z4168,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1251 u72 72),Z5394,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2291 37),Z6550,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3101 u108 108),Z7511,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z755,(R Z4564 u36 36),Z755,Z755⟩,⟨Z1447,(R Z5773 u36 36),Z1447,Z1447⟩,⟨(R u121 Z2519 121),Z6796,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3280⟩,⟨⟨Z930,(R (R Z4784 u8 8) u72 72),Z930,Z930⟩,⟨(R u27 Z1566 27),Z6082,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2732 101),Z6981,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3589,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1015 u52 52),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1628,Z6128,Z1628,Z1628⟩,⟨Z2781,Z7058,Z2781,Z2781⟩⟩,⟨⟨Z290,Z3859,Z290,Z290⟩,⟨Z1154,Z5039,Z1154,Z1154⟩,⟨(R u104 (R Z2058 u102 102) 104),Z6361,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u121 Z2934 121),Z7352,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z640,Z4328,Z640,Z640⟩,⟨(R u74 Z1350 74),Z5510,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u110 Z2374 110),Z6706,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R u110 Z3187 110),Z7647,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z784,Z4684,Z784,Z784⟩,⟨Z1511,Z5894,Z1511,Z1511⟩,⟨(R u116 Z2581 116),Z6875,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1035 116),(R (R Z4854 u8 8) u72 72),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1656,Z6236,Z1656,Z1656⟩,⟨Z2829,Z7092,Z2829,Z2829⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3891,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1190 85),Z5191,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u110 (R u74 Z2150 74) 110),Z6454,(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨(R u57 Z2952 57),Z7409,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4436,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u91 Z1388 91),(R Z5609 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,Z6733,Z2406,Z2406⟩,⟨Z3211,Z7730,Z3211,Z3211⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4736 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1530,Z5982,Z1530,Z1530⟩,⟨(R u116 Z2677 116),Z6917,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3755,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1106,(R (R Z4880 u8 8) u72 72),Z1106,Z1106⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u36 36),Z6292,(R (R u35 (R Z1789 u33 33) 35) u36 36),(R (R u35 (R Z1789 u33 33) 35) u36 36)⟩,⟨Z2859,Z7135,Z2859,Z2859⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4036 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1229,Z5352,Z1229,Z1229⟩,⟨(R u44 Z2226 44),Z6496,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7452,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),(R Z4516 u36 36),(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R u27 Z1404 27),Z5749,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2454 44),Z6777,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3268⟩,⟨⟨Z901,(R (R Z4760 u8 8) u72 72),Z901,Z901⟩,⟨Z1547,Z6030,Z1547,Z1547⟩,⟨(R u116 Z2693 116),Z6947,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3390⟩⟩,⟨⟨⟨Z177,Z3816,Z177,Z177⟩,⟨(R u85 Z1128 85),Z4963,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z6332,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u116 Z2898 116),Z7309,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u91 Z555 91),Z4212,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5432,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6560,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u57 Z3117 57),Z7520,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z761,(R Z4580 u36 36),Z761,Z761⟩,⟨Z1477,Z5793,Z1477,Z1477⟩,⟨Z2547,Z6805,Z2547,Z2547⟩,Z3284⟩,⟨⟨Z934,(R (R (R Z4789 u8 8) u36 36) u72 72),Z934,Z934⟩,⟨(R u91 Z1584 91),Z6093,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2740 101),Z6990,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1021,(R (R Z4821 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1640,Z6150,Z1640,Z1640⟩,⟨Z2794,Z7067,Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3864,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1176 85),Z5051,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6381,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2939 121),Z7361,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z647,Z4356,Z647,Z647⟩,⟨Z1355,Z5529,Z1355,Z1355⟩,⟨(R u110 (R Z2380 u102 102) 110),Z6713,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨(R u110 Z3194 110),Z7679,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R Z799 u8 8),Z4700,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1516,Z5954,Z1516,Z1516⟩,⟨Z2585,Z6882,Z2585,Z2585⟩,Z3313⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3647,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1073 85),(R (R Z4858 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6245,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2837,Z7108,Z2837,Z2837⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z3988 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1205,Z5215,Z1205,Z1205⟩,⟨(R u110 (R u74 Z2162 74) 110),Z6474,(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨(R u57 Z2956 57),Z7429,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4460,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1392 91),Z5662,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,Z6738,Z2418,Z2418⟩,⟨Z3233,Z7761,Z3233,Z3233⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4740 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1535,Z5986,Z1535,Z1535⟩,⟨(R u116 Z2681 116),Z6927,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3775,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1110,(R (R Z4886 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6296,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2874,Z7166,Z2874,Z2874⟩⟩,⟨⟨(R u74 Z511 74),Z4080,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1236,Z5371,Z1236,Z1236⟩,⟨(R u44 Z2233 44),Z6522,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7486,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z728,Z4532,Z728,Z728⟩,⟨(R u91 Z1424 91),(R Z5757 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u104 Z2469 104),Z6782,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3272⟩,⟨⟨Z910,(R (R Z4769 u8 8) u72 72),Z910,Z910⟩,⟨Z1551,Z6042,Z1551,Z1551⟩,⟨(R u116 Z2698 116),Z6956,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3456⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3823,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1132,Z5009,Z1132,Z1132⟩,⟨(R u37 Z1973 37),Z6340,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u116 (R u104 Z2902 104) 116),Z7318,(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩⟩,⟨⟨Z565,Z4244,Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5460,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2317 101),Z6566,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),Z7529,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z770,Z4608,Z770,Z770⟩,⟨(R u85 Z1487 85),Z5819,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2563 u52 52),Z6826,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3292⟩,⟨⟨(R u27 Z954 27),(R (R Z4800 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1591 91),Z6100,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2753,Z6999,Z2753,Z2753⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R (R Z4827 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1647,Z6159,Z1647,Z1647⟩,⟨(R Z2803 u102 102),Z7072,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z322 u8 8),Z3875,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1181,Z5060,Z1181,Z1181⟩,⟨(R u121 Z2100 121),Z6393,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2944 121),Z7395,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4380,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1379 91),Z5578,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2385,Z6719,Z2385,Z2385⟩,⟨(R u110 Z3198 110),Z7686,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z804,Z4716,Z804,Z804⟩,⟨Z1522,Z5960,Z1522,Z1522⟩,⟨Z2594,Z6887,Z2594,Z2594⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1083 85),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6250,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2847,Z7117,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4004 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,Z5288,Z1212,Z1212⟩,⟨(R u44 (R u35 Z2175 35) 44),Z6484,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u121 Z2976 121),Z7434,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4476 u36 36),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u27 Z1396 27),(R Z5713 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2431,Z6747,Z2431,Z2431⟩,⟨Z3259,Z7768,Z3259,Z3259⟩⟩,⟨⟨Z883,(R (R Z4748 u8 8) u72 72),Z883,Z883⟩,⟨Z1539,Z6010,Z1539,Z1539⟩,⟨(R u116 Z2685 116),Z6932,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3376⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3784,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1114,(R (R Z4898 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u101 Z1894 101),Z6305,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u104 Z2888 104),Z7293,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u27 Z528 27),Z4108,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1245,Z5382,Z1245,Z1245⟩,⟨(R u44 Z2242 44),Z6528,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3052,Z7502,Z3052,Z3052⟩⟩,⟨⟨Z749,Z4548,Z749,Z749⟩,⟨(R u91 Z1428 91),(R Z5766 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2477 110),Z6791,(R u110 Z2477 110),(R u110 Z2477 110)⟩,Z3276⟩,⟨⟨Z920,(R (R Z4777 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 Z1559 27),Z6058,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2708 37),Z6972,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3470⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3829,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1136,Z5022,Z1136,Z1136⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6345,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2915 57),Z7338,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4276 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1307,(R Z5469 u36 36),Z1307,Z1307⟩,⟨(R u110 Z2358 110),Z6680,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u121 Z3144 121),Z7560,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z774,Z4640,Z774,Z774⟩,⟨Z1501,Z5829,Z1501,Z1501⟩,⟨(R u116 Z2570 116),Z6834,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3297⟩,⟨⟨(R u91 Z980 91),(R (R Z4805 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1598 91),Z6112,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2766,Z7030,Z2766,Z2766⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1011 u52 52),(R (R Z4813 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1623,Z6124,Z1623,Z1623⟩,⟨(R Z2777 u38 38),Z7054,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3841,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1141,Z5032,Z1141,Z1141⟩,⟨(R u104 Z2043 104),Z6357,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u121 Z2931 121),Z7348,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z619,Z4308,Z619,Z619⟩,⟨Z1344,Z5504,Z1344,Z1344⟩,⟨(R u110 Z2367 110),Z6701,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3173,Z7640,Z3173,Z3173⟩⟩,⟨⟨Z780,Z4668,Z780,Z780⟩,⟨Z1507,Z5871,Z1507,Z1507⟩,⟨(R u116 Z2578 116),Z6845,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R (R Z4847 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1653,Z6168,Z1653,Z1653⟩,⟨Z2813,Z7084,Z2813,Z2813⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3883,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1187 85),Z5176,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2119 44),Z6450,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2949 57),Z7401,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z674,Z4420,Z674,Z674⟩,⟨(R u91 Z1384 91),Z5605,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z6729,Z2401,Z2401⟩,⟨(R u110 Z3203 110),Z7724,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z813,(R (R Z4733 u8 8) u72 72),Z813,Z813⟩,⟨Z1527,Z5974,Z1527,Z1527⟩,⟨(R Z2646 u99 99),Z6898,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3339⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4873 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1763 u102 102),Z6285,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2856,Z7127,Z2856,Z2856⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4024 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1225 u8 8),Z5340,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6490,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2981 121),Z7448,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u110 Z713 110),Z4504,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u27 Z1401 27),Z5746,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2441 44),Z6769,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3265⟩,⟨⟨Z896,(R (R Z4753 u8 8) u72 72),Z896,Z896⟩,⟨Z1544,Z6024,Z1544,Z1544⟩,⟨(R u116 Z2690 116),Z6943,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3385⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3811,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1125 85),(R (R Z4903 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1901 101),Z6310,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u104 Z2895 104),Z7304,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u91 Z548 91),Z4176,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1252 u72 72),Z5400,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2296 37),Z6551,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3105,Z7512,Z3105,Z3105⟩⟩,⟨⟨Z757,(R Z4568 u36 36),Z757,Z757⟩,⟨(R Z1469 u21 21),(R Z5783 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2523 121),Z6801,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3281⟩,⟨⟨Z931,(R (R Z4785 u8 8) u72 72),Z931,Z931⟩,⟨(R u27 Z1570 27),Z6083,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2734 101),Z6982,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,(R (R Z4818 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1629,Z6130,Z1629,Z1629⟩,⟨Z2784,Z7063,Z2784,Z2784⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3860,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1158,Z5041,Z1158,Z1158⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6362,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u121 Z2936 121),Z7357,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z642,(R Z4332 u36 36),Z642,Z642⟩,⟨Z1351,Z5518,Z1351,Z1351⟩,⟨(R u110 (R Z2376 u102 102) 110),Z6708,(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨Z3188,Z7649,Z3188,Z3188⟩⟩,⟨⟨Z789,Z4688,Z789,Z789⟩,⟨Z1512,Z5907,Z1512,Z1512⟩,⟨(R u116 Z2582 116),Z6876,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1036,(R (R Z4855 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1657,Z6237,Z1657,Z1657⟩,⟨Z2830,Z7093,Z2830,Z2830⟩⟩,⟨⟨(R Z352 u69 69),(R (R Z3976 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1199,Z5192,Z1199,Z1199⟩,⟨(R u74 Z2152 74),Z6455,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2953 57),Z7410,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4444,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1389 91),Z5641,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2407,Z6734,Z2407,Z2407⟩,⟨Z3213,Z7731,Z3213,Z3213⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4737 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1531,Z5983,Z1531,Z1531⟩,⟨(R u116 Z2678 116),Z6918,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1107,(R (R Z4882 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6293,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z2861,Z7136,Z2861,Z2861⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4040 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1231,Z5361,Z1231,Z1231⟩,⟨(R u44 Z2227 44),Z6513,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7480,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u110 Z717 110),Z4520,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u91 Z1421 91),Z5750,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 (R u104 Z2463 104) 110),Z6778,(R u110 (R u104 Z2463 104) 110),(R u110 (R u104 Z2463 104) 110)⟩,Z3269⟩,⟨⟨Z904,(R (R Z4761 u8 8) u72 72),Z904,Z904⟩,⟨Z1548,Z6032,Z1548,Z1548⟩,⟨(R u116 Z2695 116),Z6948,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3441⟩⟩,⟨⟨⟨Z187,Z3817,Z187,Z187⟩,⟨(R u85 Z1129 85),Z4975,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z6337,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u104 Z2899 104),Z7310,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4216 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5441,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6561,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u57 Z3118 57),Z7521,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z764,(R Z4584 u36 36),Z764,Z764⟩,⟨(R u85 Z1481 85),Z5799,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2558,Z6818,Z2558,Z2558⟩,Z3288⟩,⟨⟨Z935,(R (R Z4792 u8 8) u72 72),Z935,Z935⟩,⟨(R u91 Z1585 91),Z6094,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6991,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1022 116),(R (R Z4823 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1641,Z6152,Z1641,Z1641⟩,⟨Z2797,Z7068,Z2797,Z2797⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3866,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1177 85),Z5053,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u57 Z2067 57),Z6389,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2940 121),Z7389,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z660,Z4360,Z660,Z660⟩,⟨(R u27 Z1364 27),Z5530,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u110 (R Z2381 u102 102) 110),Z6715,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨Z3195,Z7680,Z3195,Z3195⟩⟩,⟨⟨(R Z801 u8 8),Z4704,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1518,Z5956,Z1518,Z1518⟩,⟨Z2586,Z6883,Z2586,Z2586⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1075 85),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6246,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2839,Z7113,Z2839,Z2839⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z3992 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1206,(R Z5269 u36 36),Z1206,Z1206⟩,⟨(R u74 Z2163 74),Z6475,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2973 121),Z7431,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4464,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1393 91),Z5696,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2421,Z6743,Z2421,Z2421⟩,⟨Z3245,Z7762,Z3245,Z3245⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1536,Z5988,Z1536,Z1536⟩,⟨(R u116 Z2682 116),Z6929,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3776,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R (R Z4888 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1879 37),Z6301,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2884 u40 40) u52 52),Z7170,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨Z512,(R Z4084 u36 36),Z512,Z512⟩,⟨Z1238,Z5372,Z1238,Z1238⟩,⟨(R u44 Z2235 44),Z6524,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7487,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z733,Z4536,Z733,Z733⟩,⟨(R u91 Z1425 91),(R Z5761 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 Z2470 104),Z6783,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3273⟩,⟨⟨Z911,(R (R Z4773 u8 8) u72 72),Z911,Z911⟩,⟨Z1552,Z6044,Z1552,Z1552⟩,⟨(R u116 Z2699 116),Z6957,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3460⟩⟩,⟨⟨⟨Z191,Z3824,Z191,Z191⟩,⟨Z1133,Z5011,Z1133,Z1133⟩,⟨(R u37 Z1974 37),Z6341,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u116 Z2903 116),Z7319,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u44 Z583 44),Z4248,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5462,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),Z6568,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),Z7530,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z771,Z4616,Z771,Z771⟩,⟨(R u85 Z1493 85),Z5820,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2564 u52 52),Z6827,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3293⟩,⟨⟨(R u91 Z967 91),(R (R Z4802 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),Z6105,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2755,Z7000,Z2755,Z2755⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1028 116),(R (R Z4836 u8 8) u72 72),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1648,Z6160,Z1648,Z1648⟩,⟨(R Z2804 u102 102),Z7077,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z323 u8 8),Z3876,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1182,(R Z5138 u36 36),Z1182,Z1182⟩,⟨(R u121 Z2102 121),Z6394,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2945 121),Z7396,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4384 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1380 91),Z5579,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2386,Z6720,Z2386,Z2386⟩,⟨Z3199,Z7692,Z3199,Z3199⟩⟩,⟨⟨Z806,Z4720,Z806,Z806⟩,⟨Z1523,Z5966,Z1523,Z1523⟩,⟨(R u35 Z2606 35),Z6889,(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1086 85),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6256,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2850,Z7118,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4008 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1214,Z5327,Z1214,Z1214⟩,⟨(R u44 (R u35 Z2179 35) 44),Z6485,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R u121 Z2977 121),Z7439,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4480,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1397 27),(R Z5715 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2432,Z6764,Z2432,Z2432⟩,⟨Z3260,Z7846,Z3260,Z3260⟩⟩,⟨⟨Z884,(R (R Z4749 u8 8) u72 72),Z884,Z884⟩,⟨Z1540,Z6012,Z1540,Z1540⟩,⟨(R u116 Z2686 116),Z6934,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3378⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,⟨Z1115,(R (R Z4899 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1895 101),Z6306,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2889,Z7295,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z531 27),Z4112,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1248 u72 72),Z5383,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6530,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R Z3074 u52 52),Z7507,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z751,Z4552,Z751,Z751⟩,⟨(R u91 Z1429 91),(R Z5767 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 Z2481 104),Z6792,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3277⟩,⟨⟨Z921,(R (R Z4780 u8 8) u72 72),Z921,Z921⟩,⟨(R u27 Z1560 27),Z6062,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2712 37),Z6977,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3471⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3830,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1137,Z5025,Z1137,Z1137⟩,⟨(R u101 Z1998 101),Z6346,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2916 57),Z7340,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4288,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1328 u10 10),(R Z5470 u36 36),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u110 Z2359 110),Z6681,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨(R u121 Z3150 121),Z7564,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z775,Z4648,Z775,Z775⟩,⟨Z1502,Z5834,Z1502,Z1502⟩,⟨(R u116 Z2571 116),Z6836,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3299⟩,⟨⟨Z985,(R (R Z4806 u8 8) u72 72),Z985,Z985⟩,⟨Z1606,Z6113,Z1606,Z1606⟩,⟨Z2768,Z7034,Z2768,Z2768⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1012 u52 52),(R (R Z4814 u8 8) u72 72),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1626,Z6125,Z1626,Z1626⟩,⟨(R Z2778 u38 38),Z7056,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3854,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1147,Z5033,Z1147,Z1147⟩,⟨(R u104 Z2045 104),Z6358,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u121 Z2932 121),Z7350,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z621,Z4312,Z621,Z621⟩,⟨(R u74 Z1345 74),Z5505,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u110 Z2368 110),Z6702,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R Z3181 u46 46),Z7641,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z781,Z4672,Z781,Z781⟩,⟨Z1509,Z5882,Z1509,Z1509⟩,⟨(R u116 Z2579 116),Z6846,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1033 116),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1654,Z6233,Z1654,Z1654⟩,⟨Z2824,Z7085,Z2824,Z2824⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3884,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),Z5177,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2131 44),Z6452,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2950 57),Z7406,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z679,Z4428,Z679,Z679⟩,⟨(R u91 Z1385 91),Z5606,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2403,Z6730,Z2403,Z2403⟩,⟨(R u110 Z3204 110),Z7725,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z819,(R (R Z4734 u8 8) u72 72),Z819,Z819⟩,⟨Z1528,Z5976,Z1528,Z1528⟩,⟨(R u116 Z2675 116),Z6899,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3753,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4876 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z6289,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨Z2857,Z7132,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4028 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1226 u8 8),Z5341,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6492,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2982 121),Z7450,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4508,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1402 27),Z5747,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2442 44),Z6774,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3266⟩,⟨⟨Z897,(R (R Z4757 u8 8) u72 72),Z897,Z897⟩,⟨Z1545,Z6026,Z1545,Z1545⟩,⟨(R u116 Z2691 116),Z6944,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3813,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1126 85),Z4957,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6311,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u116 Z2896 116),Z7305,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u91 Z550 91),Z4180,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1253 u72 72),Z5416,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6552,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u57 Z3106 57),Z7517,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z758,(R Z4572 u36 36),Z758,Z758⟩,⟨Z1470,(R Z5785 u36 36),Z1470,Z1470⟩,⟨Z2537,Z6803,Z2537,Z2537⟩,Z3282⟩,⟨⟨Z932,(R (R Z4786 u8 8) u72 72),Z932,Z932⟩,⟨(R u27 Z1572 27),Z6084,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6987,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R (R Z4819 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1634,Z6132,Z1634,Z1634⟩,⟨Z2790,Z7065,Z2790,Z2790⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3861,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1167,Z5043,Z1167,Z1167⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z6363,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,⟨(R u121 Z2937 121),Z7359,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z643,Z4344,Z643,Z643⟩,⟨(R u74 Z1352 74),Z5519,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u110 (R Z2377 u102 102) 110),Z6710,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨(R u110 Z3192 110),Z7650,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z793,Z4692,Z793,Z793⟩,⟨Z1513,Z5910,Z1513,Z1513⟩,⟨(R u116 Z2583 116),Z6877,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1070 85),(R (R Z4856 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1658,Z6238,Z1658,Z1658⟩,⟨Z2831,Z7094,Z2831,Z2831⟩⟩,⟨⟨Z406,(R (R Z3980 u8 8) u72 72),Z406,Z406⟩,⟨Z1201,Z5211,Z1201,Z1201⟩,⟨(R u110 Z2160 110),Z6456,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u57 Z2954 57),Z7423,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z700,Z4448,Z700,Z700⟩,⟨(R u91 Z1390 91),Z5660,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2414,Z6736,Z2414,Z2414⟩,⟨Z3219,Z7732,Z3219,Z3219⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4738 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1533,Z5984,Z1533,Z1533⟩,⟨(R u116 Z2679 116),Z6920,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3355⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3757,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1108,(R (R Z4884 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u104 Z1857 104),Z6294,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2863,Z7164,Z2863,Z2863⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4044 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1232,Z5368,Z1232,Z1232⟩,⟨(R u44 Z2229 44),Z6514,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7481,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z724,Z4524,Z724,Z724⟩,⟨(R u91 Z1422 91),Z5751,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u110 Z2464 110),Z6779,(R u110 Z2464 110),(R u110 Z2464 110)⟩,Z3270⟩,⟨⟨Z908,(R (R Z4764 u8 8) u72 72),Z908,Z908⟩,⟨Z1549,Z6038,Z1549,Z1549⟩,⟨(R u116 Z2696 116),Z6949,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3443⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3820,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1130 85),Z4987,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6338,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨Z2900,Z7315,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z558 91),Z4232,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5443,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2313 101),Z6562,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),Z7526,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z765,(R Z4588 u36 36),Z765,Z765⟩,⟨(R u85 Z1482 85),Z5817,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2560,Z6819,Z2560,Z2560⟩,Z3290⟩,⟨⟨(R u27 Z941 27),(R (R Z4793 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1586 91),Z6096,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6996,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1025 116),(R (R Z4825 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1643,Z6157,Z1643,Z1643⟩,⟨(R Z2800 u102 102),Z7070,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R u85 Z1178 85),Z5055,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2093 121),Z6390,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),Z7390,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4364,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1377 27),Z5537,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2382,Z6716,Z2382,Z2382⟩,⟨(R u110 Z3196 110),Z7681,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R Z802 u8 8),Z4708,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1519,Z5957,Z1519,Z1519⟩,⟨Z2587,Z6885,Z2587,Z2587⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1077 85),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1712,Z6248,Z1712,Z1712⟩,⟨Z2840,Z7115,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3996 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1208,(R Z5276 u36 36),Z1208,Z1208⟩,⟨Z2170,Z6476,Z2170,Z2170⟩,⟨(R u121 Z2974 121),Z7432,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),Z4468,(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨Z1394,(R Z5709 u36 36),Z1394,Z1394⟩,⟨Z2429,Z6745,Z2429,Z2429⟩,⟨Z3247,Z7766,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4744 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1537,Z5990,Z1537,Z1537⟩,⟨(R u116 Z2683 116),Z6930,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3780,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1112,(R (R Z4889 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u37 Z1880 37),Z6302,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2885 u40 40) u52 52),Z7171,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨(R u27 Z518 27),Z4092,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1240,(R Z5374 u36 36),Z1240,Z1240⟩,⟨(R u44 Z2236 44),Z6525,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7488,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z739,Z4540,Z739,Z739⟩,⟨(R u91 Z1426 91),(R Z5764 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u110 (R u104 Z2475 104) 110),Z6788,(R u110 (R u104 Z2475 104) 110),(R u110 (R u104 Z2475 104) 110)⟩,Z3274⟩,⟨⟨Z914,(R (R (R Z4774 u8 8) u36 36) u72 72),Z914,Z914⟩,⟨(R u27 Z1554 27),Z6046,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2700,Z6958,Z2700,Z2700⟩,Z3465⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3825,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1134,(R Z5017 u36 36),Z1134,Z1134⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6342,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u116 (R u104 Z2904 104) 116),Z7332,(R u116 (R u104 Z2904 104) 116),(R u116 (R u104 Z2904 104) 116)⟩⟩,⟨⟨(R u74 Z592 74),Z4252,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5464 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),Z6677,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),Z7558,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z772,Z4624,Z772,Z772⟩,⟨Z1496,Z5821,Z1496,Z1496⟩,⟨(R Z2567 u52 52),Z6828,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3294⟩,⟨⟨(R u91 Z973 91),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1596 91),Z6109,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2760,Z7028,Z2760,Z2760⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1029,(R (R Z4838 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1649,Z6162,Z1649,Z1649⟩,⟨(R Z2805 u102 102),Z7079,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z324 u8 8),Z3879,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1183,(R Z5156 u36 36),Z1183,Z1183⟩,⟨(R u121 Z2106 121),Z6398,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2946,Z7397,Z2946,Z2946⟩⟩,⟨⟨(R Z670 u69 69),Z4408,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1381 91),Z5584,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,Z6721,Z2388,Z2388⟩,⟨(R u110 Z3200 110),Z7694,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z807,Z4724,Z807,Z807⟩,⟨Z1524,Z5968,Z1524,Z1524⟩,⟨(R u35 Z2613 35),Z6890,(R u35 Z2613 35),(R u35 Z2613 35)⟩,Z3321⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3670,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1759 u102 102),Z6273,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2853,Z7123,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z489 74),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1216,Z5329,Z1216,Z1216⟩,⟨Z2209,Z6486,Z2209,Z2209⟩,⟨(R u121 Z2978 121),Z7441,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4488,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1398 27),(R Z5716 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2433,Z6765,Z2433,Z2433⟩,⟨Z3262,Z7847,Z3262,Z3262⟩⟩,⟨⟨Z885,(R (R Z4750 u8 8) u72 72),Z885,Z885⟩,⟨Z1541,Z6018,Z1541,Z1541⟩,⟨(R u116 Z2687 116),Z6935,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3380⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3787,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1122 85),(R (R Z4900 u8 8) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1896 101),Z6307,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 (R u104 Z2891 104) 116),Z7296,(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R u91 Z541 91),Z4144,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1249,Z5387,Z1249,Z1249⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6532,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u116 Z3089 116),Z7509,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z752,(R Z4556 u36 36),Z752,Z752⟩,⟨(R u91 Z1430 91),(R Z5770 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2490 57),Z6794,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3278⟩,⟨⟨Z927,(R (R Z4782 u8 8) u72 72),Z927,Z927⟩,⟨(R u27 Z1564 27),Z6064,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2714 37),Z6979,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3472⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3833,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1138,Z5026,Z1138,Z1138⟩,⟨(R u101 Z1999 101),Z6353,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2923 57),Z7341,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4292,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1329,Z5473,Z1329,Z1329⟩,⟨(R u110 Z2361 110),Z6682,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3155,Z7565,Z3155,Z3155⟩⟩,⟨⟨Z776,Z4652,Z776,Z776⟩,⟨Z1503,Z5849,Z1503,Z1503⟩,⟨Z2573,Z6837,Z2573,Z2573⟩,Z3300⟩,⟨⟨Z989,(R (R Z4809 u8 8) u72 72),Z989,Z989⟩,⟨Z1620,Z6114,Z1620,Z1620⟩,⟨Z2771,Z7035,Z2771,Z2771⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3575,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1013 u52 52),(R (R Z4815 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1627,Z6126,Z1627,Z1627⟩,⟨(R Z2779 u38 38),Z7057,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3858,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1148,Z5035,Z1148,Z1148⟩,⟨(R u104 Z2054 104),Z6360,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2933 121),Z7351,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z639,Z4320,Z639,Z639⟩,⟨(R u74 Z1347 74),Z5509,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u110 Z2371 110),Z6704,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3186,Z7642,Z3186,Z3186⟩⟩,⟨⟨Z783,Z4680,Z783,Z783⟩,⟨Z1510,Z5890,Z1510,Z1510⟩,⟨(R u116 Z2580 116),Z6847,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1034 116),(R (R Z4852 u8 8) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1655,Z6234,Z1655,Z1655⟩,⟨Z2827,Z7090,Z2827,Z2827⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3890,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),Z5190,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u110 Z2148 110),Z6453,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 Z2951 57),Z7408,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z685,(R Z4432 u36 36),Z685,Z685⟩,⟨(R u91 Z1387 91),Z5607,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,Z6732,Z2404,Z2404⟩,⟨Z3206,Z7726,Z3206,Z3206⟩⟩,⟨⟨Z822,(R (R Z4735 u8 8) u72 72),Z822,Z822⟩,⟨Z1529,Z5981,Z1529,Z1529⟩,⟨(R u116 Z2676 116),Z6900,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3351⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3754,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1095,(R (R Z4879 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z6290,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨Z2858,Z7134,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4032 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1227 u8 8),Z5350,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2224 44),Z6494,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2998,Z7451,Z2998,Z2998⟩⟩,⟨⟨(R u110 (R u74 Z715 74) 110),Z4512,(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨(R u27 Z1403 27),Z5748,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2445,Z6776,Z2445,Z2445⟩,Z3267⟩,⟨⟨Z898,(R (R (R Z4758 u8 8) u36 36) u72 72),Z898,Z898⟩,⟨Z1546,Z6028,Z1546,Z1546⟩,⟨(R u116 Z2692 116),Z6945,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3388⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3814,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1127 85),Z4958,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1958,Z6312,Z1958,Z1958⟩,⟨(R u116 (R u104 Z2897 104) 116),Z7308,(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨(R u91 Z554 91),Z4184,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1254,Z5431,Z1254,Z1254⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6558,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u57 Z3112 57),Z7519,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z759,(R Z4576 u36 36),Z759,Z759⟩,⟨(R u85 Z1475 85),Z5789,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2541,Z6804,Z2541,Z2541⟩,Z3283⟩,⟨⟨Z933,(R (R Z4788 u8 8) u72 72),Z933,Z933⟩,⟨(R u91 Z1580 91),Z6090,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2738 101),Z6989,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1019 116),(R (R Z4820 u8 8) u72 72),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1635,Z6149,Z1635,Z1635⟩,⟨Z2792,Z7066,Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3862,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1175 85),Z5047,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z6364,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,⟨(R u121 Z2938 121),Z7360,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z644,Z4348,Z644,Z644⟩,⟨(R u74 Z1353 74),Z5521,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z6712,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨Z3193,Z7651,Z3193,Z3193⟩⟩,⟨⟨(R Z798 u8 8),Z4696,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1515,Z5946,Z1515,Z1515⟩,⟨Z2584,Z6881,Z2584,Z2584⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1072 85),(R (R Z4857 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6239,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2834,Z7107,Z2834,Z2834⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z3984 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1202,(R Z5212 u36 36),Z1202,Z1202⟩,⟨(R u110 (R u74 Z2161 74) 110),Z6473,(R u110 (R u74 Z2161 74) 110),(R u110 (R u74 Z2161 74) 110)⟩,⟨(R u57 Z2955 57),Z7424,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u110 Z701 110),Z4456,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u91 Z1391 91),Z5661,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2415,Z6737,Z2415,Z2415⟩,⟨Z3220,Z7760,Z3220,Z3220⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4739 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1534,Z5985,Z1534,Z1534⟩,⟨(R u116 Z2680 116),Z6922,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1109,(R (R Z4885 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u116 Z1860 116),Z6295,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2868,Z7165,Z2868,Z2868⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4048 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1234,Z5370,Z1234,Z1234⟩,⟨(R u44 Z2230 44),Z6516,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7482,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z726,Z4528,Z726,Z726⟩,⟨(R u91 Z1423 91),Z5752,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 Z2465 110),Z6781,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3271⟩,⟨⟨Z909,(R (R Z4765 u8 8) u72 72),Z909,Z909⟩,⟨Z1550,Z6040,Z1550,Z1550⟩,⟨(R u116 Z2697 116),Z6954,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3445⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3821,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1131 85),Z5008,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1972 37),Z6339,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u104 Z2901 104),Z7317,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z560,Z4240,Z560,Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5452,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2316 101),Z6564,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),Z7528,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z768,Z4596,Z768,Z768⟩,⟨Z1483,Z5818,Z1483,Z1483⟩,⟨(R Z2562 u52 52),Z6824,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3291⟩,⟨⟨(R u27 Z945 27),(R (R Z4798 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1590 91),Z6098,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6998,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,(R (R Z4826 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1646,Z6158,Z1646,Z1646⟩,⟨(R Z2802 u102 102),Z7071,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z321 u8 8),Z3873,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1180,Z5056,Z1180,Z1180⟩,⟨(R u121 Z2096 121),Z6391,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2943 121),Z7391,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4368,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1378 91),Z5540,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2383,Z6717,Z2383,Z2383⟩,⟨Z3197,Z7685,Z3197,Z3197⟩⟩,⟨⟨(R Z803 u8 8),Z4712,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1521,Z5958,Z1521,Z1521⟩,⟨Z2592,Z6886,Z2592,Z2592⟩,Z3316⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3661,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1079 85),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6249,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2841,Z7116,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4000 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1210,Z5286,Z1210,Z1210⟩,⟨(R u44 (R u35 Z2172 35) 44),Z6482,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R u121 Z2975 121),Z7433,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u110 Z706 110),Z4472,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u27 Z1395 27),(R Z5710 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2430,Z6746,Z2430,Z2430⟩,⟨Z3258,Z7767,Z3258,Z3258⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4747 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1538,Z5992,Z1538,Z1538⟩,⟨(R u116 Z2684 116),Z6931,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1113,(R (R Z4893 u8 8) u72 72),Z1113,Z1113⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6304,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u116 Z2886 116),Z7172,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u27 Z522 27),Z4096,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1242,(R Z5375 u36 36),Z1242,Z1242⟩,⟨(R u44 Z2239 44),Z6526,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7501,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z747,Z4544,Z747,Z747⟩,⟨(R u91 Z1427 91),(R Z5765 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 (R u104 Z2476 104) 110),Z6790,(R u110 (R u104 Z2476 104) 110),(R u110 (R u104 Z2476 104) 110)⟩,Z3275⟩,⟨⟨Z918,(R (R Z4776 u8 8) u72 72),Z918,Z918⟩,⟨(R u27 Z1558 27),Z6054,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2703 37),Z6971,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3469⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3828,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1135,Z5021,Z1135,Z1135⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6344,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u104 Z2905 104),Z7333,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u74 Z593 74),Z4272,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5465 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 Z2356 110),Z6678,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R u121 Z3143 121),Z7559,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z773,Z4636,Z773,Z773⟩,⟨Z1500,Z5822,Z1500,Z1500⟩,⟨(R u116 Z2568 116),Z6829,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3296⟩,⟨⟨(R u91 Z979 91),(R (R Z4804 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1597 91),Z6110,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2764,Z7029,Z2764,Z2764⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 Z1030 116),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1650,Z6165,Z1650,Z1650⟩,⟨Z2806,Z7080,Z2806,Z2806⟩⟩,⟨⟨Z326,Z3880,Z326,Z326⟩,⟨Z1184,Z5165,Z1184,Z1184⟩,⟨Z2112,Z6400,Z2112,Z2112⟩,⟨(R u57 Z2947 57),Z7399,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4412,Z671,Z671⟩,⟨(R u91 Z1382 91),Z5587,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,Z6726,Z2389,Z2389⟩,⟨(R u110 Z3201 110),Z7695,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z809,Z4728,Z809,Z809⟩,⟨Z1525,Z5969,Z1525,Z1525⟩,⟨(R Z2616 u52 52),Z6891,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3322⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3729,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4868 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1760 u102 102),Z6282,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2854,Z7125,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4016 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1219,Z5337,Z1219,Z1219⟩,⟨(R (R Z2217 u99 99) u108 108),Z6488,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2979 121),Z7442,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),Z4492,(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨(R u27 Z1399 27),Z5735,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2434,Z6767,Z2434,Z2434⟩,⟨Z3263,Z7852,Z3263,Z3263⟩⟩,⟨⟨Z890,(R (R Z4751 u8 8) u72 72),Z890,Z890⟩,⟨Z1542,Z6021,Z1542,Z1542⟩,⟨(R u116 Z2688 116),Z6936,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3792,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1123 85),(R (R Z4901 u8 8) u72 72),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1898 101),Z6308,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u116 Z2892 116),Z7297,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z544 91),Z4156,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1250 u72 72),Z5390,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2276,Z6549,Z2276,Z2276⟩,⟨(R u116 Z3096 116),Z7510,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z754,(R Z4560 u36 36),Z754,Z754⟩,⟨Z1446,(R Z5771 u36 36),Z1446,Z1446⟩,⟨(R u121 Z2516 121),Z6795,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3279⟩,⟨⟨Z929,(R (R Z4783 u8 8) u72 72),Z929,Z929⟩,⟨(R u27 Z1565 27),Z6081,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2729 101),Z6980,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3488⟩⟩,⟨⟨⟨Z247,Z3835,Z247,Z247⟩,⟨Z1139,Z5028,Z1139,Z1139⟩,⟨(R u101 Z2000 101),Z6354,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2929 57),Z7342,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4300,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1330 u10 10),Z5478,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u110 Z2362 110),Z6686,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨Z3158,Z7633,Z3158,Z3158⟩⟩,⟨⟨Z777,Z4660,Z777,Z777⟩,⟨Z1504,Z5869,Z1504,Z1504⟩,⟨Z2574,Z6838,Z2574,Z2574⟩,Z3301⟩,⟨⟨Z995,(R (R Z4810 u8 8) u72 72),Z995,Z995⟩,⟨Z1621,Z6121,Z1621,Z1621⟩,⟨(R Z2774 u38 38),Z7036,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32794 ok32794)
