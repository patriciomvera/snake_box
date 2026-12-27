import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s37937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506746634698944) (lf 7305703363693911605260) (lf 57349)) (node (lf 303139) (lf 963864884029186092) (lf 303139) (lf 303139)) (node (lf 95507501207548606221221916) (lf 9371909843336049639448) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13134604253569890156580) (lf 999897532694511624) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1188972293469052932) (lf 3424567) (lf 8781532962685419290638) (lf 1188972293469052932)) (node (lf 828759099802173576) (lf 125357748936804) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 141300197744801) (lf 9372026939125384740892) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826572574767) (lf 1112511164086730778) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838725143) (lf 3424627) (lf 9445471644047699640352) (lf 5838725143)) (node (lf 1071961176731410574) (lf 94568469331996) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16175079625) (lf 9297996777246626889772) (lf 16175079625) (lf 16175079625)) (node (lf 7852564565) (lf 13154312260) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684861581) (lf 954870333587488792) (lf 8781532981377116962864) (lf 12684861581)) (node (lf 1564839) (lf 139650460008506) (lf 1564839) (lf 1564839)) (node (lf 15101239453) (lf 963880283903017018) (lf 15101239453) (lf 15101239453)) (node (lf 16980549821) (lf 7305649318299359805448) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1204359) (lf 3178765) (lf 9445615748240659480588) (lf 1204359)) (node (lf 95119098552483) (lf 878307492130979886) (lf 95119098552483) (lf 95119098552483)) (node (lf 103915996946589) (lf 6641602571436743295004) (lf 103915996946589) (lf 103915996946589)) (node (lf 13208400238163494748198) (lf 1112479277309526028) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 147336437276676) (lf 3522881) (lf 6936696432321592819738) (lf 147336437276676)) (node (lf 7315234853) (lf 1117010364661170262) (lf 7315234853) (lf 7315234853)) (node (lf 581699) (lf 900825489194090526) (lf 581699) (lf 581699)) (node (lf 1144046262788374702) (lf 12013797408) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10268893321) (lf 3383707) (lf 8191237162221244547104) (lf 10268893321)) (node (lf 11216124835161333678124) (lf 123155906297886) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5704933445) (lf 9371900847131911159852) (lf 5704933445) (lf 5704933445)) (node (lf 974951) (lf 16577708126) (lf 974951) (lf 974951))) (node (node (lf 122606352326811) (lf 954848892238331932) (lf 8707746011679214305340) (lf 122606352326811)) (node (lf 8120639529) (lf 117661971955796) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 1080981571735781462) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106334) (lf 8191237149027105013768) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9463472261) (lf 3293467) (lf 7231817309306648477710) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 1135014320561684532) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4228341791) (lf 7084360458003596869660) (lf 4228341791) (lf 4228341791)) (node (lf 16846266603) (lf 693632411363393550) (lf 16846266603) (lf 16846266603))) (node (node (lf 783713206178758790) (lf 3293515) (lf 9445525683944693301274) (lf 783713206178758790)) (node (lf 130304007577765) (lf 1144039662764933220) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027664488512300269574) (lf 9297942731852075089960) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 17248952557) (lf 1062947929356861476) (lf 17248952557) (lf 17248952557))) (node (node (lf 102815008792731) (lf 12080734260) (lf 8781713116566119088160) (lf 102815008792731)) (node (lf 1080969475564863656) (lf 138549740404776) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1108007568553951382) (lf 9150666019036560490540) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523833435) (lf 1153057310131617900) (lf 8523833435) (lf 8523833435))) (node (node (lf 8191210140077751713934) (lf 1008893187278503966) (lf 129755526299716) (lf 8191210140077751713934)) (node (lf 4228341787) (lf 139654620758136) (lf 4228341787) (lf 4228341787)) (node (lf 1144036915530088606) (lf 9150666047623862812768) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889590897) (lf 9445795890026731372552) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 8781388847497343172622) (lf 4764852231)) (node (lf 26940786647049) (lf 963875882702389312) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356260897) (lf 9150539909450900865052) (lf 35738356260897) (lf 35738356260897)) (node (lf 132507057873069) (lf 12013649934) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12147990681) (lf 3457383) (lf 9445624763136495632410) (lf 12147990681)) (node (lf 26941189316623) (lf 86871619387416) (lf 26941189316623) (lf 26941189316623)) (node (lf 745551) (lf 8855220876281263800364) (lf 745551) (lf 745551)) (node (lf 2023603) (lf 1153018270221000752) (lf 2023603) (lf 2023603))) (node (node (lf 103914654638235) (lf 15436636262) (lf 122056797306916) (lf 103914654638235)) (node (lf 12685090997) (lf 102266258800686) (lf 12685090997) (lf 12685090997)) (node (lf 6376087579) (lf 9298023799943902789678) (lf 6376087579) (lf 6376087579)) (node (lf 14020102025499227619436) (lf 8190993954647226564616) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 88521357631641) (lf 1035935127954047016) (lf 130856782774366) (lf 88521357631641)) (node (lf 33539064504365) (lf 7895981166252251250712) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859683) (lf 806221308240166920) (lf 1859683) (lf 1859683)) (node (lf 141304358904033) (lf 8191075021639542636556) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 8781442889593360089100) (lf 155655)) (node (lf 15235080355) (lf 1035935128222482476) (lf 15235080355) (lf 15235080355)) (node (lf 95509714816837451367415836) (lf 6862900449926877265948) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 134706081079493) (lf 9127780360) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 110512261111941) (lf 3359035) (lf 8781541969884674048014) (lf 110512261111941)) (node (lf 1342104577880981538) (lf 138551888470140) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 141300197728417) (lf 6420241643651337650206) (lf 141300197728417) (lf 141300197728417)) (node (lf 110621361578709332299202606) (lf 1112518860668239898) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14429659287) (lf 3408249) (lf 8191147090228696973344) (lf 14429659287)) (node (lf 26941189365801) (lf 13423050780) (lf 26941189365801) (lf 26941189365801)) (node (lf 1966304) (lf 8412580083304722071596) (lf 1966304) (lf 1966304)) (node (lf 16712114405) (lf 1071964475467087940) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165851) (lf 1008913529116033048) (lf 8781541988576371720240) (lf 52229017165851)) (node (lf 2023591) (lf 123158187999296) (lf 2023591) (lf 2023591)) (node (lf 123159933780124) (lf 8265096213702441074752) (lf 123159933780124) (lf 123159933780124)) (node (lf 70927023726687) (lf 8781388844198808289288) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1335435) (lf 3293453) (lf 8781541968785162420236) (lf 1335435)) (node (lf 125906229436579) (lf 1080959577409585198) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 7822194192156302082076) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1108016365720846502) (lf 882803942651101196) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 774704907278172292) (lf 3227973) (lf 8707583863400931000346) (lf 774704907278172292)) (node (lf 33538393350181) (lf 1026943873429831776) (lf 33538393350181) (lf 33538393350181)) (node (lf 1859779) (lf 6420241649148895789096) (lf 1859779) (lf 1859779)) (node (lf 70926084202605) (lf 1112518861070893088) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12416393353) (lf 3539327) (lf 9445615759235775758368) (lf 12416393353)) (node (lf 132503030849709) (lf 138549069316126) (lf 132503030849709) (lf 132503030849709)) (node (lf 1745107) (lf 9150548925446248644652) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 15838576691) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326799) (lf 1008913529384468508) (lf 122058407919676) (lf 122606352326799)) (node (lf 12416622745) (lf 126458199326806) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424395685918) (lf 1117024662405972080) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9408965512754617893054) (lf 9445615746041636225032) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1155205) (lf 3359007) (lf 8707556835206096961550) (lf 1155205)) (node (lf 6912598055) (lf 109963646165050) (lf 6912598055) (lf 6912598055)) (node (lf 8523341855) (lf 8264979100320919928860) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 1112477078420455438) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 3162463) (lf 8707709964190497603610) (lf 783713206178758790)) (node (lf 130304812884133) (lf 1117024658312331376) (lf 130304812884133) (lf 130304812884133)) (node (lf 127007083520135) (lf 7896161319033439420456) (lf 127007083520135) (lf 127007083520135)) (node (lf 1153054011731837104) (lf 1112496871911751728) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 6862900449933387776138) (lf 12886040640) (lf 96768029491236) (lf 6862900449933387776138)) (node (lf 417827) (lf 102266124582956) (lf 417827) (lf 417827)) (node (lf 6510272597) (lf 9372080991117006307372) (lf 6510272597) (lf 6510272597)) (node (lf 16980599003) (lf 5682227753418909384712) (lf 16980599003) (lf 16980599003))) (node (node (lf 53328528793629) (lf 1134993976845107230) (lf 9445804930211334963268) (lf 53328528793629)) (node (lf 138001528627387) (lf 7084252369413516525592) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329633) (lf 9372063005305799114848) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889525313) (lf 6051225687487578062860) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 8191147080333092323342) (lf 11208302727)) (node (lf 10920724719606218129416) (lf 1026927930309902400) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 70922862567457) (lf 9150548916650155622428) (lf 70922862567457) (lf 70922862567457)) (node (lf 139104396091621) (lf 1062927585371848718) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295670937) (lf 3244397) (lf 9445732849527552720922) (lf 14295670937)) (node (lf 7449468943) (lf 105563317338136) (lf 7449468943) (lf 7449468943)) (node (lf 1794243) (lf 6862999537914772619308) (lf 1794243) (lf 1794243)) (node (lf 1859795) (lf 12616958003) (lf 1859795) (lf 1859795))) (node (node (lf 1286299) (lf 16644595832) (lf 140748495257636) (lf 1286299)) (node (lf 16443220149) (lf 102266661453876) (lf 16443220149) (lf 16443220149)) (node (lf 1794203) (lf 9371954891426951331886) (lf 1794203) (lf 1794203)) (node (lf 141304224768237) (lf 6493947543058389352456) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123705863954585) (lf 1144021519011135528) (lf 9445804944504986124382) (lf 123705863954585)) (node (lf 68723570860077) (lf 7084387477402337886232) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772459235) (lf 693629112828510216) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751841) (lf 9445453618654073847820) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 548899) (lf 3326211) (lf 103363488743436) (lf 548899)) (node (lf 29140078370853) (lf 1135001673426501676) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021045) (lf 9371657643955939688476) (lf 139100906021045) (lf 139100906021045)) (node (lf 1099008066820260036) (lf 1112519958971924488) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 900812293645844612) (lf 3522875) (lf 8781650056275731136526) (lf 900812293645844612)) (node (lf 1342130966965370914) (lf 1008922877850550356) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 141300197630113) (lf 7895981169550786134046) (lf 141300197630113) (lf 141300197630113)) (node (lf 140203907735783) (lf 1153019921233346586) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429708439) (lf 3187075) (lf 9445525687243228184608) (lf 14429708439)) (node (lf 62125695688745) (lf 125354795368476) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 9371810775139363586092) (lf 6107619411) (lf 6107619411)) (node (lf 16980549845) (lf 13289021510) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165839) (lf 1134990678310223896) (lf 9445732861622180626480) (lf 52229017165839)) (node (lf 4362543157) (lf 139650862661696) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 9298167925027583557696) (lf 1826911) (lf 1826911)) (node (lf 115457138711701987074490430) (lf 8191147077034557440008) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1597603) (lf 3244303) (lf 8781650055176219508748) (lf 1597603)) (node (lf 125905424130181) (lf 1135014320159031342) (lf 125905424130181) (lf 125905424130181)) (node (lf 9298010295745849426076) (lf 9150359765465805717532) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1925227) (lf 999897532962947084) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3211591) (lf 90170288537626) (lf 1171471)) (node (lf 59927477755949) (lf 1117015865977405536) (lf 59927477755949) (lf 59927477755949)) (node (lf 11953940565910645915652) (lf 8264916056523206393896) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1657395039200723052) (lf 1153057305031344160) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 17044376608787) (lf 13087506460) (lf 8781541979780278698016) (lf 17044376608787)) (node (lf 106114751766697) (lf 102265856147496) (lf 106114751766697) (lf 106114751766697)) (node (lf 2007253) (lf 8855446056262632734764) (lf 2007253) (lf 2007253)) (node (lf 1153058410315284664) (lf 15972810803) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076303) (lf 1116999920441557020) (lf 8191246189211708604484) (lf 122606218076303)) (node (lf 16711688377) (lf 131956428636256) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 1144050658216755320) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023841377) (lf 8781541966586139164680) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1613957) (lf 3277089) (lf 6936696425724523053070) (lf 1613957)) (node (lf 15503532199) (lf 1080966174479351866) (lf 15503532199) (lf 15503532199)) (node (lf 17114341567) (lf 9297996768450533867548) (lf 17114341567) (lf 17114341567)) (node (lf 68726792429613) (lf 1112485874513608718) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1728659) (lf 3293535) (lf 107762474844186) (lf 1728659)) (node (lf 1062952877965025444) (lf 1144046259834699888) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1035937878814244998) (lf 8265105207707556298792) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023669) (lf 11811577904) (lf 2023669) (lf 2023669))) (node (node (lf 1286173) (lf 14228217940) (lf 8707709969688055742500) (lf 1286173)) (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (node (lf 6510272537) (lf 9297969756748374245422) (lf 6510272537) (lf 6510272537)) (node (lf 17114816699) (lf 7305541231908302716936) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342732825) (lf 783718703467708456) (lf 9445732873716808532038) (lf 35736342732825)) (node (lf 9224227824150620029082) (lf 7895963151853741735960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321377) (lf 9372081028500401651824) (lf 15101321377) (lf 15101321377)) (node (lf 70926620958785) (lf 8191048000041778364428) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355835527) (lf 3375413) (lf 9445525677347623534606) (lf 13355835527)) (node (lf 101716705222821) (lf 1116998270033264704) (lf 101716705222821) (lf 101716705222821)) (node (lf 96718788228421268288241712) (lf 9298167905236374257692) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135039063399416036) (lf 720660606197432346) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 954848893111255172) (lf 3260783) (lf 8781713113267584204826) (lf 954848893111255172)) (node (lf 105015240155279) (lf 123155503644696) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925259) (lf 9297969755648862617644) (lf 1925259) (lf 1925259)) (node (lf 2007157) (lf 1112518862949941308) (lf 2007157) (lf 2007157))) (node (node (lf 12684894365) (lf 17047249022) (lf 8191201142220318539824) (lf 12684894365)) (node (lf 1515699) (lf 138550545711156) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 9298194936729743179822) (lf 14698569883) (lf 14698569883)) (node (lf 16980598973) (lf 8707556831907562078216) (lf 16980598973) (lf 16980598973))) (node (node (lf 123708011454621) (lf 878300894926897196) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 1008916277895102488) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772442787) (lf 1112485874110955528) (lf 15772442787) (lf 15772442787)) (node (lf 141304224555201) (lf 7305649320498383061004) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 8191237151226128269324) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 810743599766863918) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472885) (lf 7895963154052764991516) (lf 139101174472885) (lf 139101174472885)) (node (lf 9003074083391570215076) (lf 806229005090111500) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155211) (lf 3350935) (lf 140747018862606) (lf 1155211)) (node (lf 3288702989) (lf 1008923973604081750) (lf 3288702989) (lf 3288702989)) (node (lf 9445602264933595480224) (lf 9150359766565317345310) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140203773485231) (lf 882803943993278496) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677910025) (lf 3416479) (lf 103364830920736) (lf 1677910025)) (node (lf 62126769446957) (lf 94568603549726) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 8265096202707324796972) (lf 14698602707) (lf 14698602707)) (node (lf 16443416757) (lf 1153030368271532102) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572614550765582) (lf 878296495806578716) (lf 8781713125362212110384) (lf 86441664369572614550765582)) (node (lf 4362543145) (lf 15436677222) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 9372026958916594040896) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358756543) (lf 7231970428395444469768) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4630585349) (lf 3358995) (lf 140746884644876) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 1008913530995081268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 7084333436405832597532) (lf 4362592303) (lf 4362592303)) (node (lf 8255299691) (lf 1062947927746248716) (lf 8255299691) (lf 8255299691))) (node (node (lf 1216014783430647814) (lf 3162443) (lf 7231916395095520575514) (lf 1216014783430647814)) (node (lf 59926403915789) (lf 1144037463741677664) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026930679425286276) (lf 9371720700947792756776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507192107185) (lf 11006271524) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10404368998033204142098) (lf 11543273516) (lf 8781650066171335786528) (lf 10404368998033204142098)) (node (lf 864788446912544936) (lf 117659019165736) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 52232641470535) (lf 9150611975841031946284) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056315) (lf 17181335680) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 864777999202385950) (lf 9445624786226239815748) (lf 8191075032088930599054)) (node (lf 9150449853405299277976) (lf 136355548954736) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1144037465621479638) (lf 9150593983432754987092) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023808577) (lf 129751499767816) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1543577607) (lf 3424553) (lf 87970459942926) (lf 1543577607)) (node (lf 15503581351) (lf 1144021520219095098) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 1026930676673052700) (lf 12819226783) (lf 12819226783)) (node (lf 13429788191944845590572) (lf 882803942785318926) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12147957907) (lf 3457381) (lf 8191246166121964421146) (lf 12147957907)) (node (lf 8707709976289488437388) (lf 1144050657881211000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512009) (lf 9150666016837537234984) (lf 13490512009) (lf 13490512009)) (node (lf 2007219) (lf 1112518862144634928) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477261) (lf 15033524320) (lf 8707745998485074772004) (lf 33537319477261)) (node (lf 93091568025198314593337380) (lf 136350985551916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120868889) (lf 900825490267832366) (lf 8120868889) (lf 8120868889)) (node (lf 2072701) (lf 8781280757807751200776) (lf 2072701) (lf 2072701))) (node (node (lf 10625756950164884652056) (lf 878307491728326696) (lf 8781713137456840015942) (lf 10625756950164884652056)) (node (lf 35738222026805) (lf 6641602569237720039448) (lf 35738222026805) (lf 35738222026805)) (node (lf 2105569) (lf 135802974158899) (lf 2105569) (lf 2105569)) (node (lf 141304359002337) (lf 9445426597056309575692) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1122313) (lf 3506485) (lf 8781496933888400261134) (lf 1122313)) (node (lf 6789194545579406164104) (lf 1144019867797536832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691421857) (lf 9371972895929856196636) (lf 106115691421857) (lf 106115691421857)) (node (lf 1135039063399366828) (lf 1112496870435356698) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 954862087519273092) (lf 3457393) (lf 7231862355198526914592) (lf 954862087519273092)) (node (lf 131404458745999) (lf 138548666662936) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302181903) (lf 7896044227642150830124) (lf 5302181903) (lf 5302181903)) (node (lf 8121131061) (lf 999906877402497092) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684894365) (lf 864774700667502616) (lf 7305793455477668479024) (lf 12684894365)) (node (lf 2023609) (lf 126456320278586) (lf 2023609) (lf 2023609)) (node (lf 15101288605) (lf 9298023803242437673012) (lf 15101288605) (lf 15101288605)) (node (lf 141304224653501) (lf 9445453616455050592264) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1008911880453079196) (lf 878307491996762156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 33538661785629) (lf 8265096191712208519192) (lf 33538661785629) (lf 33538661785629)) (node (lf 64328745918533) (lf 1112496869227397128) (lf 64328745918533) (lf 64328745918533)) (node (lf 141303419248833) (lf 8781388846397831544844) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 155653) (lf 9482770504547611443392) (lf 8191147079233580695564) (lf 155653)) (node (lf 319523) (lf 1008900883859898412) (lf 319523) (lf 319523)) (node (lf 95509714830349899919687724) (lf 8855446045267516456984) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 130307497681093) (lf 1112511162878771208) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 92919001325703) (lf 3473719) (lf 9445615749340171108366) (lf 92919001325703)) (node (lf 828759099802157192) (lf 126457260564582) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 106115557171377) (lf 9298275991627431346204) (lf 106115557171377) (lf 106115557171377)) (node (lf 69826438291503) (lf 10335182874) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 3473779) (lf 6936768493214165762080) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 95667980976156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16107962568) (lf 9371783753541599313964) (lf 16107962568) (lf 16107962568)) (node (lf 7852564533) (lf 16577495108) (lf 7852564533) (lf 7852564533))) (node (node (lf 1302559) (lf 963853892469833752) (lf 9445615768031868780592) (lf 1302559)) (node (lf 1564823) (lf 13423345728) (lf 1564823) (lf 1564823)) (node (lf 16980385949) (lf 9371954898024021098554) (lf 16980385949) (lf 16980385949)) (node (lf 16980484285) (lf 8191093033839028895752) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1335431) (lf 3195149) (lf 8191246158425383026700) (lf 1335431)) (node (lf 99517145063587) (lf 109962840858670) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971885) (lf 6862963500321660567580) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143526599) (lf 1112485874379390988) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 147337511018500) (lf 3547567) (lf 7231844337501482516506) (lf 147337511018500)) (node (lf 4094009357) (lf 1117010368419266646) (lf 4094009357) (lf 4094009357)) (node (lf 1614019) (lf 9298194927933650157598) (lf 1614019) (lf 1614019)) (node (lf 1144046262788341934) (lf 10738393120) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 88520954929289) (lf 3408255) (lf 107762877497376) (lf 88520954929289)) (node (lf 11216124835161333661736) (lf 125354929586206) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7852433477) (lf 8265105209906579554348) (lf 7852433477) (lf 7852433477)) (node (lf 974935) (lf 1062971565098647603) (lf 974935) (lf 974935))) (node (node (lf 88521357582479) (lf 954870333855924252) (lf 8781532987974186729532) (lf 88521357582479)) (node (lf 8120639513) (lf 123159530176596) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664186958) (lf 1117010368754810966) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099734106302) (lf 107761266884616) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1122437) (lf 3326235) (lf 7305604285601620901902) (lf 1122437)) (node (lf 1368103) (lf 1144021519816441908) (lf 1368103) (lf 1368103)) (node (lf 8523341883) (lf 7084387479601361141788) (lf 8523341883) (lf 8523341883)) (node (lf 16040943843) (lf 806229005224329230) (lf 16040943843) (lf 16040943843))) (node (node (lf 86871016292486) (lf 3342667) (lf 7231970438291049119770) (lf 86871016292486)) (node (lf 130304812916909) (lf 1080990367493259366) (lf 130304812916909) (lf 130304812916909)) (node (lf 12027736546106338197510) (lf 9371729708147047514152) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 141303419347121) (lf 1112518861339328548) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 120407194837147) (lf 13087703092) (lf 9445795903220870905888) (lf 120407194837147)) (node (lf 1466419) (lf 139649252048936) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 9372026947921477763116) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523833403) (lf 1153052358504087662) (lf 8523833403) (lf 8523833403))) (node (node (lf 1318945) (lf 1080971123556745246) (lf 130855037943876) (lf 1318945)) (node (lf 8254873627) (lf 139654889193596) (lf 8254873627) (lf 8254873627)) (node (lf 1843297) (lf 9298240000213807661152) (lf 1843297) (lf 1843297)) (node (lf 70926889590881) (lf 9445804897225986129928) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4765048839) (lf 3260715) (lf 6936768483318561112078) (lf 4765048839)) (node (lf 10920724719606218145828) (lf 963877535526600768) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 35738222010401) (lf 9298113862040845713436) (lf 35738222010401) (lf 35738222010401)) (node (lf 139104127639781) (lf 9530433550) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14295474329) (lf 3539303) (lf 122056126218266) (lf 14295474329)) (node (lf 61026184060943) (lf 92369177608216) (lf 61026184060943) (lf 61026184060943)) (node (lf 876623) (lf 9150368781461153497132) (lf 876623) (lf 876623)) (node (lf 2056419) (lf 1153057306105086000) (lf 2056419) (lf 2056419))) (node (node (lf 10805813403) (lf 16107266160) (lf 8707863092075386617892) (lf 10805813403)) (node (lf 12416622757) (lf 13423198254) (lf 12416622757) (lf 12416622757)) (node (lf 1827035) (lf 1080973873409556526) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 78074452492296) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 106113677910173) (lf 1080971124227833896) (lf 140752387571806) (lf 106113677910173)) (node (lf 33539064504349) (lf 8264916047727113371672) (lf 33539064504349) (lf 33539064504349)) (node (lf 6913040483) (lf 1112466082901360648) (lf 6913040483) (lf 6913040483)) (node (lf 141304358904001) (lf 87970325725196) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 286727) (lf 3227907) (lf 9445525676248111906828) (lf 286727)) (node (lf 1017911383462019235) (lf 1080971124496269356) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557187765) (lf 7895918118056491204636) (lf 106115557187765) (lf 106115557187765)) (node (lf 134706081079461) (lf 16577003528) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 110512261243017) (lf 3391803) (lf 9445624756539425865742) (lf 110512261243017)) (node (lf 1342130966160048162) (lf 139651400097918) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 106115288670369) (lf 7084324430306089467934) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192090855) (lf 1071941381091909658) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10671546515) (lf 3424633) (lf 96767761055776) (lf 10671546515)) (node (lf 35737416622125) (lf 116558702215196) (lf 35737416622125) (lf 35737416622125)) (node (lf 16107962568) (lf 8855301941074556616748) (lf 16107962568) (lf 16107962568)) (node (lf 16712114389) (lf 1112519962998456388) (lf 16712114389) (lf 16712114389))) (node (node (lf 18144022421519) (lf 1080971123154092056) (lf 122057602613296) (lf 18144022421519)) (node (lf 2023575) (lf 131954281152576) (lf 2023575) (lf 2023575)) (node (lf 138553499271324) (lf 8265105220901695832128) (lf 138553499271324) (lf 138553499271324)) (node (lf 115457138711704186634747998) (lf 9445471630853560107016) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1597579) (lf 3326221) (lf 9445624755439914237964) (lf 1597579)) (node (lf 99517413531813) (lf 1080971124630487086) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 8264916049926136627228) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1108012517094375590) (lf 1112496869495832588) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 85771370446980) (lf 3293509) (lf 8781370839695903424538) (lf 85771370446980)) (node (lf 26941055082509) (lf 1080987065200279648) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613893) (lf 6862963506918730334248) (lf 1613893) (lf 1613893)) (node (lf 62129856946225) (lf 1071944679626792992) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715631349897) (lf 10201686040) (lf 8191246169420499304480) (lf 101715631349897)) (node (lf 106114751783081) (lf 139648580960286) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 9298122878036193493036) (lf 14295916741) (lf 14295916741)) (node (lf 2023639) (lf 15839158380) (lf 2023639) (lf 2023639))) (node (node (lf 122608365609119) (lf 1080949681804935196) (lf 129754989428796) (lf 122608365609119)) (node (lf 16711622837) (lf 131955757547606) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 1135039060915486832) (lf 123710025195735) (lf 123710025195735)) (node (lf 2105473) (lf 8191246156226359771144) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074117765) (lf 3178785) (lf 8781343811501069385742) (lf 11074117765)) (node (lf 11342766243) (lf 109964250529850) (lf 11342766243) (lf 11342766243)) (node (lf 12953575611) (lf 8412553052910864777244) (lf 12953575611) (lf 12953575611)) (node (lf 68726792478821) (lf 738668407637180430) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10109185075051814371347) (lf 3211615) (lf 8781496940485470027802) (lf 10109185075051814371347)) (node (lf 130303739076749) (lf 1117024662070427760) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023044231) (lf 8265096200508301541416) (lf 127008023044231) (lf 127008023044231)) (node (lf 1007733) (lf 891809487940640816) (lf 1007733) (lf 1007733))) (node (node (lf 8043492070650799079562) (lf 13087801408) (lf 8707655926492527198244) (lf 8043492070650799079562)) (node (lf 417811) (lf 105564659515436) (lf 417811) (lf 417811)) (node (lf 8120885333) (lf 6862999539014284247086) (lf 8120885333) (lf 8120885333)) (node (lf 16980598971) (lf 6051162634893771505672) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749209) (lf 1144001176099864606) (lf 122059079008326) (lf 35736342749209)) (node (lf 138001394393243) (lf 8264843990133075312664) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838113) (lf 9372081019704308629600) (lf 8657838113) (lf 8657838113)) (node (lf 70926889394241) (lf 6493947545257412608012) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 96766553096206) (lf 13355786375)) (node (lf 97318121824421) (lf 1035935129564659776) (lf 97318121824421) (lf 97318121824421)) (node (lf 35737953509409) (lf 9298122869240100470812) (lf 35737953509409) (lf 35737953509409)) (node (lf 132507057823917) (lf 1071955127135223822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295474309) (lf 3309933) (lf 129752707727386) (lf 14295474309)) (node (lf 61026049777679) (lf 13423018008) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925315) (lf 7084360466799689891884) (lf 1925315) (lf 1925315)) (node (lf 1859763) (lf 12617932860) (lf 1859763) (lf 1859763))) (node (node (lf 10537361549) (lf 16912572540) (lf 8781713118765142343716) (lf 10537361549)) (node (lf 16443154597) (lf 105565196386356) (lf 16443154597) (lf 16443154597)) (node (lf 14967070931) (lf 9150611976940543574062) (lf 14967070931) (lf 14967070931)) (node (lf 17249050875) (lf 7231817306008113594376) (lf 17249050875) (lf 17249050875))) (node (node (lf 123708011454623) (lf 783720902490964012) (lf 130857722298476) (lf 123708011454623)) (node (lf 68723570860061) (lf 8264979098121896673304) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369789603) (lf 806229004821676040) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751809) (lf 6493992581253686394892) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 8707709956493916209164) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 1135014320024813612) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021037) (lf 6346436651858344083484) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099008066820260004) (lf 1153019920025387016) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7379454317793297612932) (lf 3195197) (lf 9445732842930482954254) (lf 7379454317793297612932)) (node (lf 1417261) (lf 1080980471888609364) (lf 1417261) (lf 1417261)) (node (lf 7121298999747529801888) (lf 8264916051025648255006) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507192058031) (lf 1153057304628690970) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642887) (lf 3219847) (lf 7231970441589584003104) (lf 14429642887)) (node (lf 62126769446959) (lf 131951865233436) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 963880282963492908) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 16577511494) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915351) (lf 756690508633669660) (lf 129754184122416) (lf 52228882915351)) (node (lf 3825639465) (lf 14228717652) (lf 3825639465) (lf 3825639465)) (node (lf 53332690034775) (lf 9371954901322555981888) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358985951) (lf 96766150443016) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 7158066364012550996100) (lf 3260687) (lf 9445732841830971326476) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 1144021519413788718) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298023808193998979228) (lf 9297933718055750565916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7449976939) (lf 1112511163147206668) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750407) (lf 3227975) (lf 8707601877799440515098) (lf 25840603750407)) (node (lf 59926672416781) (lf 1135030260728823904) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377215173) (lf 8855211866882985787432) (lf 125908377215173) (lf 125908377215173)) (node (lf 13577380161132323242032) (lf 846766893926080548) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 32437673631771) (lf 10604339230) (lf 9445624766435030515744) (lf 32437673631771)) (node (lf 132503030833321) (lf 105564391079976) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416773) (lf 9150593961442522431532) (lf 16443416773) (lf 16443416773)) (node (lf 1153058410315284664) (lf 15973376110) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218043535) (lf 1134992877333479452) (lf 108864805060676) (lf 122606218043535)) (node (lf 12416524441) (lf 136354475212896) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 1144052857240010876) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841345) (lf 122054918258696) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 7231844330904412749838) (lf 13221798021)) (node (lf 11745419427) (lf 1080971125435793466) (lf 11745419427) (lf 11745419427)) (node (lf 12819325103) (lf 9371783744745506291740) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314408036) (lf 846754799298174990) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403111059) (lf 3318163) (lf 8707745992987516633114) (lf 10403111059)) (node (lf 1062946280693858444) (lf 1135043454868357240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1035945575395639430) (lf 8855401018067335692328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056437) (lf 12013928496) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236557) (lf 14228676692) (lf 8781496945983028166692) (lf 18143888236557)) (node (lf 1466515) (lf 123156845821996) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 7084387489496965791790) (lf 8120885273) (lf 8120885273)) (node (lf 16846250171) (lf 8190984947447971807240) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293661) (lf 878297596123529256) (lf 129755660517446) (lf 53330676293661)) (node (lf 1126003273486450842) (lf 8264898033328603856920) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17248821471) (lf 135799215906830) (lf 17248821471) (lf 17248821471)) (node (lf 70926084087873) (lf 84671790792716) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 7231970431693979353102) (lf 13355901063)) (node (lf 97318121808009) (lf 1116999922857476160) (lf 97318121808009) (lf 97318121808009)) (node (lf 96718788228421268288241696) (lf 9371954881531346681884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1080994218402152620) (lf 738675004706947098) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 954862087519273106) (lf 3285391) (lf 9445795899922336022554) (lf 954862087519273106)) (node (lf 131404458762415) (lf 126454038577176) (lf 131404458762415) (lf 131404458762415)) (node (lf 128657491771530) (lf 9371756731943835041836) (lf 128657491771530) (lf 128657491771530)) (node (lf 8389599349) (lf 1071960072789655603) (lf 8389599349) (lf 8389599349))) (node (node (lf 1319069) (lf 711652313336627224) (lf 103365904662576) (lf 1319069)) (node (lf 1564857) (lf 139650057355316) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 9298276001523035996206) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719085) (lf 8781343808202534502408) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123708011454617) (lf 837764098019508268) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221912093) (lf 1080973871933161496) (lf 35738221912093) (lf 35738221912093)) (node (lf 8634112179769926238370) (lf 846775145363636232) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141303956250849) (lf 8191093036038052151308) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 107761535320076) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 837765197531136046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557073053) (lf 8412471988117571960860) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099008066820014244) (lf 1112473779751305228) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1171595) (lf 3375425) (lf 8781713106670514438158) (lf 1171595)) (node (lf 7315267629) (lf 1008923977362178134) (lf 7315267629) (lf 7315267629)) (node (lf 9445602264933327044768) (lf 9371720695450234617886) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203773452463) (lf 1112496870838009888) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214797321) (lf 3441021) (lf 8707709967489032486944) (lf 2214797321)) (node (lf 62126769446953) (lf 105563719991326) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134419) (lf 8412670155297269645356) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 1153057307581481030) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88521357615255) (lf 783712106397941788) (lf 9445795912016963928112) (lf 88521357615255)) (node (lf 4362543129) (lf 16644636792) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701903) (lf 9298276011418640646208) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204578824415) (lf 103363220307976) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 2483134469) (lf 3162395) (lf 8781713105571002810380) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 1026927929504596020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 8412499009715336232988) (lf 4362592287) (lf 4362592287)) (node (lf 909419) (lf 1112518859728715788) (lf 909419) (lf 909419))) (node (node (lf 1216014783430770703) (lf 3195211) (lf 8191147086930162090010) (lf 1216014783430770703)) (node (lf 59927477723149) (lf 1080989267981631588) (lf 59927477723149) (lf 59927477723149)) (node (lf 1026937276495052932) (lf 6641611585233067819048) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17248952559) (lf 12013830180) (lf 17248952559) (lf 17248952559))) (node (node (lf 10404369013426501156891) (lf 13087637548) (lf 129753110380576) (lf 10404369013426501156891)) (node (lf 1080961229026328744) (lf 123156577386536) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609976631495) (lf 9298185928430976794668) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523849851) (lf 17180917879) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104918) (lf 878307491057238046) (lf 122058944790596) (lf 8191210140627843104918)) (node (lf 1531963) (lf 138554572243056) (lf 1531963) (lf 1531963)) (node (lf 1008928926708973726) (lf 9150593984532266614870) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023743073) (lf 130851011411976) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2617319431) (lf 3457321) (lf 8707583856803861233678) (lf 2617319431)) (node (lf 15503515783) (lf 109964048818240) (lf 15503515783) (lf 15503515783)) (node (lf 17114325167) (lf 1135017067730141212) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314358828) (lf 999897533097164814) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14295441555) (lf 3539301) (lf 108861986488346) (lf 14295441555)) (node (lf 1433647) (lf 1144052853146370172) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 7084333445201925619756) (lf 13490495625) (lf 13490495625)) (node (lf 2056439) (lf 1071955129416925232) (lf 2056439) (lf 2056439))) (node (node (lf 1279055281669775386) (lf 15033983072) (lf 8191246171619522560036) (lf 1279055281669775386)) (node (lf 11363716799950966136882) (lf 138550008840236) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967193) (lf 8412580084404233699374) (lf 8120967193) (lf 8120967193)) (node (lf 70926889607277) (lf 9445363544462503018504) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10625756967207516225564) (lf 109964250382376) (lf 9445795924111591833670) (lf 10625756967207516225564)) (node (lf 35738222026797) (lf 6862963498122637312024) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843361) (lf 2023475) (lf 1843361) (lf 1843361)) (node (lf 141304359002305) (lf 6493974566855176880140) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1188963496369373188) (lf 3522869) (lf 7305793436785970806798) (lf 1188963496369373188)) (node (lf 828759099802173604) (lf 1144021520621748288) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197744829) (lf 8855473069064303984668) (lf 141300197744829) (lf 141300197744829)) (node (lf 1957999) (lf 891811142845382682) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 3482023) (lf 7305649331493499338784) (lf 2080579607)) (node (lf 855780697969049742) (lf 139648178307096) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449862223) (lf 8264979109117012951084) (lf 7449862223) (lf 7449862223)) (node (lf 8389566565) (lf 1112511166905303108) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684861581) (lf 878307490654584856) (lf 8191237171017337569328) (lf 12684861581)) (node (lf 1564851) (lf 131953878499386) (lf 1564851) (lf 1564851)) (node (lf 16980336853) (lf 8265006138411358617658) (lf 16980336853) (lf 16980336853)) (node (lf 17249050813) (lf 6493992579054663139336) (lf 17249050813) (lf 17249050813))) (node (node (lf 1008911880453079192) (lf 954857688331354156) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 68723570810925) (lf 9150539907251877609496) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930162274341) (lf 891787497708085256) (lf 59930162274341) (lf 59930162274341)) (node (lf 9482770506747171700960) (lf 9445471633052583362572) (lf 9482770506747171700960) (lf 9482770506747171700960)))))) (node (node (node (node (node (lf 286725) (lf 9482761497348356702400) (lf 96766418878476) (lf 286725)) (node (lf 11208532131) (lf 1008913530458210348) (lf 11208532131) (lf 11208532131)) (node (lf 95509714830349899919687708) (lf 9150593950447406153752) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 130307497681061) (lf 9127223304) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 110511187370119) (lf 3506487) (lf 8191246159524894654478) (lf 110511187370119)) (node (lf 3959808045) (lf 131954818703472) (lf 3959808045) (lf 3959808045)) (node (lf 106115557171361) (lf 9372080982320913285148) (lf 106115557171361) (lf 106115557171361)) (node (lf 110620845065368920025317422) (lf 12013748250) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671562903) (lf 3252619) (lf 7231916398394055458848) (lf 10671562903)) (node (lf 1071961176664227982) (lf 102265050841116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1835208) (lf 900825490133614636) (lf 1835208) (lf 1835208)) (node (lf 7852433461) (lf 1062957276212330564) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022454295) (lf 963877532842246168) (lf 108863462883376) (lf 18144022454295)) (node (lf 2023615) (lf 116561118134336) (lf 2023615) (lf 2023615)) (node (lf 16980287645) (lf 1008916280579457088) (lf 16980287645) (lf 16980287645)) (node (lf 9445872513900345131196) (lf 90169080578056) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597575) (lf 3244301) (lf 108861046964236) (lf 1597575)) (node (lf 125905424130211) (lf 963865987097739310) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100905971869) (lf 7084324429206577840156) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143297191) (lf 846775145632071692) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 147337511141389) (lf 3178821) (lf 8191075029336124031002) (lf 147337511141389)) (node (lf 7315365933) (lf 1135024766928781398) (lf 7315365933) (lf 7315365933)) (node (lf 1630403) (lf 9298239963929923944478) (lf 1630403) (lf 1630403)) (node (lf 1144045712696983726) (lf 16577200160) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10805780617) (lf 3441023) (lf 8707745996286051516448) (lf 10805780617)) (node (lf 97318524526761) (lf 131951999451166) (lf 97318524526761) (lf 97318524526761)) (node (lf 1531287650685304900) (lf 8412679162496524402732) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2040055) (lf 1112518865231642718) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326807) (lf 963877533110681628) (lf 108864268189756) (lf 122606352326807)) (node (lf 12953526453) (lf 136353669906516) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 1144031966519083094) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099733975230) (lf 8707745983091911983112) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 8191048001141289992206) (lf 11074084997)) (node (lf 3154452519) (lf 864793392365174842) (lf 3154452519) (lf 3154452519)) (node (lf 4228243487) (lf 900822190524940316) (lf 4228243487) (lf 4228243487)) (node (lf 16846282987) (lf 720654009127665678) (lf 16846282987) (lf 16846282987))) (node (node (lf 95667109314694) (lf 3424597) (lf 7305757414586021543962) (lf 95667109314694)) (node (lf 130304007577741) (lf 1117019164512288870) (lf 130304007577741) (lf 130304007577741)) (node (lf 127008023060679) (lf 900825489865179176) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177905) (lf 1071946878650048548) (lf 16175177905) (lf 16175177905))) (node (node (lf 102815008776339) (lf 12483387450) (lf 7305703376888051138596) (lf 102815008776339)) (node (lf 434227) (lf 95669054717996) (lf 434227) (lf 434227)) (node (lf 1108007568553853078) (lf 9298276000423524368428) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114833147) (lf 1153057310265835630) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022470681) (lf 1116979578335592478) (lf 140750642741316) (lf 18144022470681)) (node (lf 94905178124558541550665754) (lf 6346382606463792283672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838175) (lf 9372026976508780085344) (lf 8657838175) (lf 8657838175)) (node (lf 70926889590849) (lf 5682236762817187397644) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 7231916388498450808846) (lf 9597689991)) (node (lf 10920724715757726105608) (lf 1008911878976176192) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 35738221944865) (lf 8265105201110486532124) (lf 35738221944865) (lf 35738221944865)) (node (lf 130307900350637) (lf 16577052686) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 12147957893) (lf 3178861) (lf 8707863086577828479002) (lf 12147957893)) (node (lf 3154436111) (lf 94568200896536) (lf 3154436111) (lf 3154436111)) (node (lf 876635) (lf 9297942734051098345516) (lf 876635) (lf 876635)) (node (lf 2056403) (lf 891816092325429308) (lf 2056403) (lf 2056403))) (node (node (lf 10537361549) (lf 16107724912) (lf 129753378816036) (lf 10537361549)) (node (lf 12685058213) (lf 123156980039726) (lf 12685058213) (lf 12685058213)) (node (lf 1794259) (lf 9150593962542034059310) (lf 1794259) (lf 1794259)) (node (lf 14020102025499227619388) (lf 8781289765007005958152) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 123705863954589) (lf 1116999921246863400) (lf 8781713150650979549278) (lf 123705863954589)) (node (lf 68723570860085) (lf 9150359763266782461976) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181475939) (lf 806222407751811080) (lf 7181475939) (lf 7181475939)) (node (lf 141304358772929) (lf 8707583855704349605900) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 7231970430594467725324) (lf 286739)) (node (lf 1351717) (lf 1116987274916986924) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 8264852999531353325596) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307497435301) (lf 1062947927477813256) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 756688309476966532) (lf 3440955) (lf 122055320911886) (lf 756688309476966532)) (node (lf 1342130966965370924) (lf 963886881576763476) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 141300197695665) (lf 900814494077648926) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203907735787) (lf 1071955127940530202) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429642899) (lf 3449251) (lf 8707655924293503942688) (lf 14429642899)) (node (lf 62125695688749) (lf 117658213859356) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839167571) (lf 9150449846254446313516) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 1153057307447263300) (lf 16712114357) (lf 16712114357))) (node (node (lf 52229017165847) (lf 1116976279800709144) (lf 8707863098672456384560) (lf 52229017165847)) (node (lf 9076653869361316282518) (lf 136352327729216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 138553096568988) (lf 8855446067257749012544) (lf 138553096568988) (lf 138553096568988)) (node (lf 115457138711704186634747966) (lf 7231916385199915925512) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335443) (lf 3162383) (lf 122055186694156) (lf 1335443)) (node (lf 125905692598437) (lf 1116999921649516590) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697948) (lf 8412490002516081475612) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1108016365720617126) (lf 891811141905858572) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 94567463469188) (lf 3342661) (lf 6493992588950267789338) (lf 94567463469188)) (node (lf 59926672416805) (lf 1080987068958376032) (lf 59926672416805) (lf 59926672416805)) (node (lf 1459212463387459588) (lf 900814494748737576) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 70926084202545) (lf 1153009474127421472) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 828750302635278472) (lf 13087473688) (lf 108862389141536) (lf 828750302635278472)) (node (lf 132503030849705) (lf 94569274638376) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416773) (lf 9371909854331165917228) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515448) (lf 15838666860) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87421577519247) (lf 1080971123422527516) (lf 130854501072956) (lf 87421577519247)) (node (lf 12953526441) (lf 136353804124246) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195679) (lf 1144046260170244208) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023841401) (lf 108860778528776) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13221601413) (lf 3211553) (lf 9445426598155821203470) (lf 13221601413)) (node (lf 11745435815) (lf 1008908580441292858) (lf 11745435815) (lf 11745435815)) (node (lf 12953575599) (lf 8855274910680699322396) (lf 12953575599) (lf 12953575599)) (node (lf 68727060930661) (lf 792711603165724686) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1237139) (lf 3244383) (lf 7305793443383040573466) (lf 1237139)) (node (lf 130304812884109) (lf 1135039056821846128) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035945575462789314) (lf 8855392010868080934952) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1007715) (lf 1112497971423395888) (lf 1007715) (lf 1007715))) (node (node (lf 8043618171440365453450) (lf 1638539) (lf 7231970443788607258660) (lf 8043618171440365453450)) (node (lf 1482931) (lf 13423181868) (lf 1482931) (lf 1482931)) (node (lf 5839167513) (lf 7084360467899201519662) (lf 5839167513) (lf 5839167513)) (node (lf 17114816747) (lf 6493884492663606050824) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528793625) (lf 1144021518340046878) (lf 8707863110767084290118) (lf 53328528793625)) (node (lf 855787295844221082) (lf 6862900447727854010392) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843423) (lf 9298276037806919712880) (lf 1843423) (lf 1843423)) (node (lf 70926621089889) (lf 7231817308207136849932) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 8707655914397899292686) (lf 10134610055)) (node (lf 92919941079177) (lf 1080969473014235200) (lf 92919941079177) (lf 92919941079177)) (node (lf 70922862469153) (lf 9371909845535072895004) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104396091565) (lf 1152999578522771470) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295670941) (lf 3342701) (lf 130852219371546) (lf 14295670941)) (node (lf 97318524477583) (lf 116558433779736) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925339) (lf 8264952087519248678956) (lf 1925339) (lf 1925339)) (node (lf 1728691) (lf 12617441340) (lf 1728691) (lf 1728691))) (node (node (lf 12684861595) (lf 16913031292) (lf 9445804912619148918820) (lf 12684861595)) (node (lf 9002857885867424759972) (lf 126455917625396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846151899) (lf 9371972905825460846638) (lf 16846151899) (lf 16846151899)) (node (lf 16980599021) (lf 8191047997842755108872) (lf 16980599021) (lf 16980599021))) (node (node (lf 106113677893785) (lf 878297596391964716) (lf 140753327095916) (lf 106113677893785)) (node (lf 35738221977645) (lf 8265006119719660945432) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772475619) (lf 806234502379896840) (lf 15772475619) (lf 15772475619)) (node (lf 141304224686305) (lf 6936714439023520940044) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 8781496932788888633356) (lf 1106053)) (node (lf 55528894308389) (lf 1144008872681259052) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138605) (lf 6862945485923151052828) (lf 106115557138605) (lf 106115557138605)) (node (lf 1062975421309026468) (lf 1153057303420731400) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 900812294652502150) (lf 3277117) (lf 129751902421006) (lf 900812294652502150)) (node (lf 3288703013) (lf 1117009265149542484) (lf 3288703013) (lf 3288703013)) (node (lf 9445602264933595545776) (lf 8412490003615593103390) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140203907735727) (lf 792721498770374688) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 7305757417884556427296) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 136349911810076) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 1144024268058640428) (lf 14698586323) (lf 14698586323)) (node (lf 16443547861) (lf 1112518863621029958) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636696870927) (lf 878294296783290396) (lf 130853695766576) (lf 34636696870927)) (node (lf 3825639449) (lf 14362935382) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701915) (lf 9150666030031676768320) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304358887647) (lf 8707655911099364409352) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 872488965) (lf 3293455) (lf 129751768203276) (lf 872488965)) (node (lf 125906229502117) (lf 878307492533633076) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 9371720694350722990108) (lf 1564735) (lf 1564735)) (node (lf 893035) (lf 12013633548) (lf 893035) (lf 893035))) (node (node (lf 1215997190170861574) (lf 3260743) (lf 9445471640749164757018) (lf 1215997190170861574)) (node (lf 33538124849165) (lf 1135030264486920288) (lf 33538124849165) (lf 33538124849165)) (node (lf 125907571875973) (lf 9150359772062875484200) (lf 125907571875973) (lf 125907571875973)) (node (lf 141303419363565) (lf 882803944261713956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 50031738724379) (lf 13087604776) (lf 122056528871456) (lf 50031738724379)) (node (lf 132504104607917) (lf 13423149096) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 9371954890327439704108) (lf 1761367) (lf 1761367)) (node (lf 136905708437688) (lf 16577839214) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 122608365592719) (lf 1135014318951071772) (lf 8707755023276515573828) (lf 122608365592719)) (node (lf 16711622825) (lf 139653010145376) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 8265105231896812109908) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023808625) (lf 8707863076682223829000) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1105927) (lf 3309861) (lf 7305631307199385174030) (lf 1105927)) (node (lf 15503515811) (lf 1116999922454822970) (lf 15503515811) (lf 15503515811)) (node (lf 12819325087) (lf 900825489059872796) (lf 12819325087) (lf 12819325087)) (node (lf 13429734148749317144620) (lf 846775145766289422) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14161240211) (lf 3342687) (lf 8781532969282489057306) (lf 14161240211)) (node (lf 1062952877965025420) (lf 1135043458626453624) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13490512069) (lf 9150548923247225389096) (lf 13490512069) (lf 13490512069)) (node (lf 2007267) (lf 11812134960) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477275) (lf 14362435670) (lf 7305793448880598712356) (lf 33537319477275)) (node (lf 1482805) (lf 125355869110316) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 9150422825756193669166) (lf 8120967253) (lf 8120967253)) (node (lf 16846119099) (lf 76974940848136) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293657) (lf 878300894658461736) (lf 130855172161606) (lf 53330676293657)) (node (lf 1126004372998078618) (lf 8855193843688383250456) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321377) (lf 135800021213210) (lf 15101321377) (lf 15101321377)) (node (lf 141304359002361) (lf 8707556834106585333772) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 7305757407988951777294) (lf 13356032135)) (node (lf 101716168319113) (lf 1135012668542779456) (lf 101716168319113) (lf 101716168319113)) (node (lf 96718788228421268019740704) (lf 9150611967044938924060) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135039063399415980) (lf 792718200235491354) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 954862087250788484) (lf 3309935) (lf 9445804907121590779930) (lf 954862087250788484)) (node (lf 131403519221903) (lf 131951596797976) (lf 131403519221903) (lf 131403519221903)) (node (lf 6375989319) (lf 7084387488397454164012) (lf 6375989319) (lf 6375989319)) (node (lf 8121131109) (lf 1112497972765573188) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914654638221) (lf 774702708119928856) (lf 8707709976285125509168) (lf 103914654638221)) (node (lf 1515687) (lf 105565599039546) (lf 1515687) (lf 1515687)) (node (lf 15101288661) (lf 7084387492795500675124) (lf 15101288661) (lf 15101288661)) (node (lf 17249050869) (lf 6051252706886319079432) (lf 17249050869) (lf 17249050869))) (node (node (lf 864779649745649816) (lf 837764093187670060) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 68723839311917) (lf 1117002668952191000) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 1112492471180820488) (lf 1876069) (lf 1876069)) (node (lf 141303956250817) (lf 90169349013516) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 8707745985290935238668) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 878304193596047406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139101174472877) (lf 9297915703657241051164) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 806232303625043980) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3408193) (lf 9445804900524521013262) (lf 1269899)) (node (lf 4094009381) (lf 1080981567642140758) (lf 4094009381) (lf 4094009381)) (node (lf 9445602263833815416992) (lf 6862972508620426952734) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1144046262788374758) (lf 891800691847618592) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3825410057) (lf 3539325) (lf 8781496943784004911136) (lf 3825410057)) (node (lf 91882494649641645491191848) (lf 13423067166) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8043744303020015894674) (lf 9150539918246993887276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991351) (lf 14898937907) (lf 991351) (lf 991351))) (node (node (lf 88521357615247) (lf 837755301926486044) (lf 7305793462074738245692) (lf 88521357615247)) (node (lf 8120705081) (lf 16913072252) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 9372062987713613070400) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204578824383) (lf 8781496930589865377800) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630618117) (lf 3195163) (lf 9445804899425009385484) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 1080971125033140276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 9297942725255005323292) (lf 8523358271) (lf 8523358271)) (node (lf 16040960235) (lf 1153019920293822476) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105864873598982) (lf 3244363) (lf 96767358402586) (lf 9961593105864873598982)) (node (lf 103915728511141) (lf 1117018065000661092) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 900815594260381736) (lf 1630279) (lf 1630279)) (node (lf 141303419363505) (lf 11006828580) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10404369013426366930962) (lf 11678081070) (lf 130852622024736) (lf 10404369013426366930962)) (node (lf 1080969475564880044) (lf 126455112319016) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122609976533143) (lf 9371972904725949218860) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389615675) (lf 17181892736) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843104910) (lf 109961767116830) (lf 8707863109667572662340) (lf 8191210140627843104910)) (node (lf 4094124059) (lf 139654083887216) (lf 4094124059) (lf 4094124059)) (node (lf 1144037465621479582) (lf 9371954913417183887446) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023743041) (lf 140746616209416) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4764803079) (lf 3162411) (lf 9445453619753585475598) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 109964250579008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 8412670146501176623132) (lf 17114325151) (lf 17114325151)) (node (lf 132507057873125) (lf 1112511163281424398) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 12147990675) (lf 3359079) (lf 8707755000186771390490) (lf 12147990675)) (node (lf 3288719375) (lf 1144052856904466556) (lf 3288719375) (lf 3288719375)) (node (lf 110514207752328) (lf 8264925065921484406828) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023651) (lf 1112519961656279088) (lf 2023651) (lf 2023651))) (node (node (lf 1279055281669775372) (lf 15301959780) (lf 108862657576996) (lf 1279055281669775372)) (node (lf 11363716797751741530148) (lf 139649520484396) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549291054145634328) (lf 8855301942174068244526) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727732019261) (lf 6051171642093026263048) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10625756967207516225560) (lf 1008913530189774888) (lf 9445804931310846591046) (lf 10625756967207516225560)) (node (lf 35738222026781) (lf 7084324427007554584600) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248821409) (lf 1466487) (lf 17248821409) (lf 17248821409)) (node (lf 141304358969585) (lf 6936696424625011425292) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1188972292462395396) (lf 3359031) (lf 8191237152325639897102) (lf 1188972292462395396)) (node (lf 792726454291169416) (lf 116561655914580) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115691323553) (lf 9298194926834138529820) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826572574823) (lf 999883785980239898) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5838675991) (lf 3359091) (lf 90170691190816) (lf 5838675991)) (node (lf 1071961176731410598) (lf 86871887822876) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6375989263) (lf 8855274919476792344620) (lf 6375989263) (lf 6375989263)) (node (lf 8389566549) (lf 13153894451) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286285) (lf 109964250251288) (lf 107763951239216) (lf 1286285)) (node (lf 1466535) (lf 136351925076026) (lf 1466535) (lf 1466535)) (node (lf 14698586269) (lf 9298023806540972556346) (lf 14698586269) (lf 14698586269)) (node (lf 16980549869) (lf 6936714436824497684488) (lf 16980549869) (lf 16980549869))) (node (node (lf 1008911880453062808) (lf 954870334929666092) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 68723570810909) (lf 8265105198911463276568) (lf 68723570810909) (lf 68723570810909)) (node (lf 13134604257418382426180) (lf 891811141637423112) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 9482770506747171700928) (lf 6936768482219049484300) (lf 9482770506747171700928) (lf 9482770506747171700928)))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 8707655913298387664908) (lf 548869)) (node (lf 15235063971) (lf 1026927928967725100) (lf 15235063971) (lf 15235063971)) (node (lf 95509714830349899919622172) (lf 9298167903037351002136) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 125909316706469) (lf 12013600776) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 110511187370117) (lf 3522871) (lf 108861181181966) (lf 110511187370117)) (node (lf 7181033517) (lf 136352865214584) (lf 7181033517) (lf 7181033517)) (node (lf 106115557105825) (lf 6346436652957855711262) (lf 106115557105825) (lf 106115557105825)) (node (lf 110621361578709332567638062) (lf 16577151002) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268893319) (lf 3375481) (lf 7305703374689027883040) (lf 10268893319)) (node (lf 1450033) (lf 105563585773596) (lf 1450033) (lf 1450033)) (node (lf 1966280) (lf 7896071249239915102252) (lf 1966280) (lf 1966280)) (node (lf 16980582645) (lf 1112518863486812228) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022454287) (lf 1008889888743620632) (lf 8707755012281399296048) (lf 18144022454287)) (node (lf 1368215) (lf 117660629778496) (lf 1368215) (lf 1368215)) (node (lf 138553499271380) (lf 1080973874617516096) (lf 138553499271380) (lf 138553499271380)) (node (lf 2089087) (lf 8707601867903835865096) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3260685) (lf 8707754992490189996044) (lf 1204363)) (node (lf 99517413499043) (lf 1008901983371526190) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905906333) (lf 900814493943431196) (lf 139100905906333) (lf 139100905906333)) (node (lf 1108016365720846534) (lf 1112492471449255948) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1206988891270258692) (lf 3195205) (lf 87971265249306) (lf 1206988891270258692)) (node (lf 7315234829) (lf 1144031962425442390) (lf 7315234829) (lf 7315234829)) (node (lf 1728707) (lf 9372080983420424912926) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 1062947929088426016) (lf 1974385) (lf 1974385))) (node (node (lf 12416458905) (lf 3473791) (lf 8781532972581023940640) (lf 12416458905)) (node (lf 106114751783085) (lf 136350046027806) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 8855401020266358947884) (lf 14295916741) (lf 14295916741)) (node (lf 2089207) (lf 1112519964743286878) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282383) (lf 1008892087766876188) (lf 8781541995173441486908) (lf 105014166282383)) (node (lf 12416622761) (lf 123159664394326) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 1117015866312949856) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881518900173848766) (lf 8781532959386884407304) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 84671925010446) (lf 13221568645)) (node (lf 6912548903) (lf 878307492936286266) (lf 6912548903) (lf 6912548903)) (node (lf 8523341871) (lf 7822257242551085383708) (lf 8523341871) (lf 8523341871)) (node (lf 1126030764565946594) (lf 806232303759261710) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 95668115988618) (lf 3211609) (lf 103364428267546) (lf 95668115988618)) (node (lf 103915460010125) (lf 1135033563021803622) (lf 103915460010125) (lf 103915460010125)) (node (lf 118210990497927) (lf 1080973873006903336) (lf 118210990497927) (lf 118210990497927)) (node (lf 17248952497) (lf 846773490995847216) (lf 17248952497) (lf 17248952497))) (node (node (lf 120409073901723) (lf 13087752250) (lf 8191147092427720228900) (lf 120409073901723)) (node (lf 483379) (lf 98967589650476) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 9372062976718496792620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 5239505895649074839560) (lf 16980599019) (lf 16980599019))) (node (node (lf 35736342749213) (lf 1116999920575774750) (lf 8781713136357328388164) (lf 35736342749213)) (node (lf 105016045559963) (lf 6862891440528599253016) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338081) (lf 9298276029010826690656) (lf 6510338081) (lf 6510338081)) (node (lf 70926889525345) (lf 78074720927756) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 7305703364793423233038) (lf 10134560903)) (node (lf 10920724719606218145800) (lf 1008913531800387648) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 70922862567473) (lf 8855401011470265925660) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104127639725) (lf 1062927584633184270) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295441541) (lf 3195245) (lf 8781650062872800903194) (lf 14295441541)) (node (lf 4228243471) (lf 98966247473176) (lf 4228243471) (lf 4228243471)) (node (lf 1486246157188972610) (lf 9371729710346070769708) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2056371) (lf 999902477677985843) (lf 2056371) (lf 2056371))) (node (node (lf 12684861595) (lf 16644137080) (lf 130852890460196) (lf 12684861595)) (node (lf 134702859460773) (lf 136351119769646) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056411) (lf 9298167915131978907694) (lf 2056411) (lf 2056411)) (node (lf 14020088513050675347516) (lf 9445372551661757775880) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 106113677910169) (lf 1135014319756378152) (lf 9445795937305731367006) (lf 106113677910169)) (node (lf 33539064438813) (lf 9297933715856727310360) (lf 33539064438813) (lf 33539064438813)) (node (lf 15504023779) (lf 1112467182413004808) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751857) (lf 8781370831999322030092) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 7305757406889440149516) (lf 548883)) (node (lf 55528357404707) (lf 1116999921515298860) (lf 55528357404707) (lf 55528357404707)) (node (lf 103916399665325) (lf 8412426952121298173980) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705543946405) (lf 1112518859460280328) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 900803497552822404) (lf 3506491) (lf 8707863079980758712334) (lf 900803497552822404)) (node (lf 1342130966965354530) (lf 1008922874092453972) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 141300197695649) (lf 7822194193255813709854) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507192090799) (lf 1153006175592538138) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546503) (lf 3473785) (lf 8781442900588476366880) (lf 10671546503)) (node (lf 35737416622121) (lf 123155772080156) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 9298023798844391161900) (lf 5704933395) (lf 5704933395)) (node (lf 16980549861) (lf 13288128563) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636831121423) (lf 1116999920173121560) (lf 8781650074967428808752) (lf 34636831121423)) (node (lf 1515577) (lf 138551351017536) (lf 1515577) (lf 1515577)) (node (lf 138553499222172) (lf 9150593972437638709312) (lf 138553499222172) (lf 138553499222172)) (node (lf 115457138711704186634616894) (lf 7305703361494888349704) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3211535) (lf 8707863078881247084556) (lf 1597587)) (node (lf 125906229469349) (lf 1135002772938129454) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808194401632412) (lf 8855211860285916020764) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870067985174806694) (lf 1112497969007476748) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 94568470126730) (lf 3162439) (lf 7305649328194964455450) (lf 94568470126730)) (node (lf 33538393350157) (lf 1117015862219309152) (lf 33538393350157) (lf 33538393350157)) (node (lf 1459221259480481796) (lf 7822194198753371848744) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 70926084186161) (lf 1153019921635999776) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1269787) (lf 10470121500) (lf 8707755003485306273824) (lf 1269787)) (node (lf 132504104607919) (lf 98967321215016) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745093) (lf 8412724198492798189612) (lf 1745093) (lf 1745093)) (node (lf 140754200477940) (lf 16577822828) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 105014032031887) (lf 1116978478823964700) (lf 140750105870396) (lf 105014032031887)) (node (lf 12953526425) (lf 139652339056726) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 1135043458961997944) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841393) (lf 8707754990291166740488) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1351813) (lf 3244321) (lf 6493974567954688507918) (lf 1351813)) (node (lf 11342766215) (lf 1008913531397734458) (lf 11342766215) (lf 11342766215)) (node (lf 12953575583) (lf 9150422815860589019164) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930605) (lf 806241099852414990) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1269907) (lf 3277151) (lf 8191237158922709663770) (lf 1269907)) (node (lf 846773498580074636) (lf 1135039060579942512) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 963880284776317062) (lf 9150539916047970631720) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 111830139851395718072385586) (lf 1112511165563125808) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539877081226) (lf 1638595) (lf 103365099356196) (lf 8043618172539877081226)) (node (lf 1532083) (lf 116559775957036) (lf 1532083) (lf 1532083)) (node (lf 8120967255) (lf 9150395804158429397038) (lf 8120967255) (lf 8120967255)) (node (lf 17114816731) (lf 6936606350433440595976) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293663) (lf 774711504212951080) (lf 8781650087062056714310) (lf 53330676293663)) (node (lf 1126004373065261234) (lf 7822176175558769311768) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17248821471) (lf 9372063014101892137072) (lf 17248821471) (lf 17248821471)) (node (lf 70926621089857) (lf 7305604284502109274124) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 8781442890692871716878) (lf 11208351879)) (node (lf 97318121824393) (lf 1080971125838446656) (lf 97318121824393) (lf 97318121824393)) (node (lf 96716463925156082222497824) (lf 9150593952646429409308) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139104127590573) (lf 1153019920428040206) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 810733705035399300) (lf 3211631) (lf 140747824168986) (lf 810733705035399300)) (node (lf 131403519221927) (lf 117657945423896) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794187) (lf 9150395803058917769260) (lf 1794187) (lf 1794187)) (node (lf 9224480056518695862450) (lf 16577429564) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805813389) (lf 17046790270) (lf 7231970450385677025328) (lf 10805813389)) (node (lf 93696104730989123072213014) (lf 131953475846196) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 9150620984139798331438) (lf 14967070875) (lf 14967070875)) (node (lf 139105067180221) (lf 84671522357256) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123705863938201) (lf 810742500255236140) (lf 140753461313646) (lf 123705863938201)) (node (lf 35738221977629) (lf 963880281621315608) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504007331) (lf 1112479277041090568) (lf 15504007331) (lf 15504007331)) (node (lf 141304224686273) (lf 7231862344203410636812) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 7305793435686459179020) (lf 1138821)) (node (lf 55528894341157) (lf 1144021519279570988) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138589) (lf 7822176177757792567324) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099004218327990436) (lf 806222408020246540) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 900812294652502148) (lf 3309885) (lf 130851414065166) (lf 900812294652502148)) (node (lf 4094042157) (lf 1135023667417153620) (lf 4094042157) (lf 4094042157)) (node (lf 9445602264933595545760) (lf 8855211861385427648542) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407411994799) (lf 846764694902824992) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1253401) (lf 3391869) (lf 8191201133424225517600) (lf 1253401)) (node (lf 62125695672361) (lf 139648446742556) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 7896161321232462676012) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 1112519963132674118) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915343) (lf 774704907143184412) (lf 140749300564016) (lf 52228882915343)) (node (lf 8120639541) (lf 15034024032) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 9298239982621621616704) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358887615) (lf 8781442887394336833544) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 130851279847436) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 109964250480692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592315) (lf 6862972507520915324956) (lf 4362592315) (lf 4362592315)) (node (lf 7449960547) (lf 16577036300) (lf 7449960547) (lf 7449960547))) (node (node (lf 1216014782356905990) (lf 3342663) (lf 6936768489915630878746) (lf 1216014782356905990)) (node (lf 59927477723173) (lf 1144037459983581280) (lf 59927477723173) (lf 59927477723173)) (node (lf 954873085387358340) (lf 9297933724652820332584) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175194349) (lf 891802890870874148) (lf 16175194349) (lf 16175194349))) (node (node (lf 10404224882845128286226) (lf 11543863340) (lf 8707863089876363362336) (lf 10404224882845128286226)) (node (lf 132504104607913) (lf 116559507521576) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376054855) (lf 8486529189186280128556) (lf 6376054855) (lf 6376054855)) (node (lf 140754200477880) (lf 17180917811) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7010483411371519295630) (lf 783713205909569566) (lf 8781541999571487998020) (lf 7010483411371519295630)) (node (lf 16711622809) (lf 136354877866086) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 9150548947436481200212) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 8781650052977196253192) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1006706695) (lf 3375401) (lf 8191075022739054264334) (lf 1006706695)) (node (lf 11745419399) (lf 1135009370007896122) (lf 11745419399) (lf 11745419399)) (node (lf 17114325179) (lf 8265006121918684200988) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314407980) (lf 1112492471583473678) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10537345171) (lf 3514795) (lf 9445615755937240875034) (lf 10537345171)) (node (lf 1062952877763625100) (lf 1144050654123114616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 110514274869385) (lf 9150593959243499175976) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007251) (lf 16577331248) (lf 2007251) (lf 2007251))) (node (node (lf 33537051025421) (lf 14362894422) (lf 107763145932836) (lf 33537051025421)) (node (lf 11363464596172608782372) (lf 131952938975276) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6510256153) (lf 9297996778346138517550) (lf 6510256153) (lf 6510256153)) (node (lf 9372081034554964132026) (lf 8707493781512778776584) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625612834976808796184) (lf 864783496760524840) (lf 140750776959046) (lf 10625612834976808796184)) (node (lf 1548349) (lf 6420241640352802766872) (lf 1548349) (lf 1548349)) (node (lf 141302345490593) (lf 135802302988339) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002353) (lf 8781343810401557757964) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 7305658333200028598407) (lf 3473717) (lf 103363622961166) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 1135014321366990912) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115691421873) (lf 9298185919634883772444) (lf 106115691421873) (lf 106115691421873)) (node (lf 1135037413930598572) (lf 846761396367941658) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 954862087519223940) (lf 3342703) (lf 6493992592248802672672) (lf 954862087519223940)) (node (lf 131403384938639) (lf 136349643374616) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731143) (lf 7822257251347178405932) (lf 7449731143) (lf 7449731143)) (node (lf 8121131093) (lf 999906875724562483) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805813389) (lf 783709907374686232) (lf 9445579739234849751088) (lf 10805813389)) (node (lf 1515671) (lf 13423296570) (lf 1515671) (lf 1515671)) (node (lf 16980386011) (lf 9297996781644673400884) (lf 16980386011) (lf 16980386011)) (node (lf 17249050861) (lf 87970057289736) (lf 17249050861) (lf 17249050861))) (node (node (lf 1008894837821505688) (lf 864785695783780396) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723839311901) (lf 7896161310237346398232) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930162520133) (lf 882803942382665736) (lf 59930162520133) (lf 59930162520133)) (node (lf 141303956119745) (lf 8707601870102859120652) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 8781532961585907662860) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 864786795295408174) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472861) (lf 6420241642551826022428) (lf 139101174472861) (lf 139101174472861)) (node (lf 13208400242012121219110) (lf 806234502648332300) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155085) (lf 3440961) (lf 6493974574551758274586) (lf 1155085)) (node (lf 3020201997) (lf 1080981571400237142) (lf 3020201997) (lf 3020201997)) (node (lf 565315) (lf 9297942726354516951070) (lf 565315) (lf 565315)) (node (lf 1080995317913796782) (lf 10737836064) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10805780631) (lf 3359103) (lf 7305793446681575456800) (lf 10805780631)) (node (lf 11216124826914795126824) (lf 117658348077086) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1744981) (lf 9298113870836938735660) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 14899634270) (lf 1040503) (lf 1040503))) (node (node (lf 105014166282395) (lf 878307490923020316) (lf 107764756545596) (lf 105014166282395)) (node (lf 3825541145) (lf 17047289982) (lf 3825541145) (lf 3825541145)) (node (lf 69825364451415) (lf 1008923977697722454) (lf 69825364451415) (lf 69825364451415)) (node (lf 140203773386943) (lf 7305793433487435923464) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630814725) (lf 3277083) (lf 6493947546356924235790) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1116999922052169780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341807) (lf 6862999529118679597084) (lf 4228341807) (lf 4228341807)) (node (lf 15906726115) (lf 1153057303689166860) (lf 15906726115) (lf 15906726115))) (node (node (lf 96217938911367) (lf 3260747) (lf 8707655920994969059354) (lf 96217938911367)) (node (lf 97318390243469) (lf 1135032463510175844) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736550504854511682) (lf 9150368779262130241576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194289) (lf 16577232932) (lf 16175194289) (lf 16175194289))) (node (node (lf 10404369013426501148690) (lf 13087653934) (lf 140748226822176) (lf 10404369013426501148690)) (node (lf 1080969475564880040) (lf 136350717116456) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1108007568553951430) (lf 9150620983040286703660) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523833451) (lf 1112519965682810988) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140627843072142) (lf 963857191004717086) (lf 8781650085962545086532) (lf 8191210140627843072142)) (node (lf 8254890043) (lf 138555109113976) (lf 8254890043) (lf 8254890043)) (node (lf 1144037465621446814) (lf 9372026971011221946454) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023611969) (lf 8781713103371979554824) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543626759) (lf 3195179) (lf 90169483231246) (lf 1543626759)) (node (lf 1384489) (lf 954870336271843392) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 8855392004271011168284) (lf 1581121) (lf 1581121)) (node (lf 139104396091627) (lf 9529876494) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537345157) (lf 3408231) (lf 8781541976481743814682) (lf 10537345157)) (node (lf 7449485359) (lf 85772107743256) (lf 7449485359) (lf 7449485359)) (node (lf 647235) (lf 8412499018511429255212) (lf 647235) (lf 647235)) (node (lf 2023635) (lf 1153018270220443696) (lf 2023635) (lf 2023635))) (node (node (lf 10805813403) (lf 15302418532) (lf 8707755005684329529380) (lf 10805813403)) (node (lf 103916265447589) (lf 98967723868206) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 9150449847353957941294) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 6936615357632695353352) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10625756967207516209176) (lf 1026927928699289640) (lf 129757271130206) (lf 10625756967207516209176)) (node (lf 68723839311931) (lf 7822194189957278826520) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821409) (lf 135805658841139) (lf 17248821409) (lf 17248821409)) (node (lf 141304358969537) (lf 7231844329804901122060) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1188972293469052934) (lf 3408183) (lf 107761669537806) (lf 1188972293469052934)) (node (lf 828755251310133384) (lf 117661167542358) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 141300197744817) (lf 9298239962830412316700) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856897071) (lf 999897533902471194) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2080563219) (lf 3391859) (lf 8707601881097975398432) (lf 2080563219)) (node (lf 1071953480082833550) (lf 92369446043676) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449731087) (lf 9150422824656682041388) (lf 7449731087) (lf 7449731087)) (node (lf 8389566517) (lf 13154803780) (lf 8389566517) (lf 8389566517))) (node (node (lf 1548445) (lf 954846693215076376) (lf 8707746005082144538672) (lf 1548445)) (node (lf 1466519) (lf 138550948364346) (lf 1466519) (lf 1466519)) (node (lf 16980386005) (lf 954873084648259642) (lf 16980386005) (lf 16980386005)) (node (lf 139104664527037) (lf 7231862342004387381256) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1335331) (lf 963864887586111532) (lf 1335331) (lf 1335331)) (node (lf 68723570745373) (lf 9150548914451132366872) (lf 68723570745373) (lf 68723570745373)) (node (lf 13134604257418382426148) (lf 1112497968739041288) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 9482770506747171569856) (lf 7231916387398939181068) (lf 9482770506747171569856) (lf 9482770506747171569856)))))))
set_option maxRecDepth 524288 in
private def p37937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229a8c8d17712661e2c04e809b08b20bec1c381b70ba207028bbc09d2182026c83881972322061c88885d1013a430404d9071032e46440c39111030613bc97e85bd10f625141de817122ed3b8e3c1858a8f17026c04e8ee30f1625248c1c44f09360ddc0db478ba306026c8388ee3222224bc04e81b90b223b8486084ef25f225bc2dc843d022206dc22a8459128a24f41e183bd05d20a143c59177126e247c21089211282226c8f94ee3a5fa0784771530fa4162082771cee312b224ac2ad855712ce2544385872ea61b127c983c03d260e0282985c55b12554c0e088919aa5fb460c497519b8a26150a8c1c09d2182026480584ef02a2055c0a992fd22ee44443c192770b124c0c8cd91830a3e0a9c984c49f01464c1e2569305905622644564975940628342ad8974a607026480584ef007a49dc8c1530188b20bec1c381b6a5ff22cc4828830a5fb13bc0a8858aa5f713e403080a5241e02da962c09b25894be60e1809d005600a400b801f01364bdc0dc85b708ba06dc5fd895903aa24aa97bc933039e256297ac933039624aa43ac90d10e94bce4908888a5e3073c4b952ef839607544e04991956607544c852ed88b20bea96cc92f25b224ca975c71301ed4ba64a489670f7225ba128c2510c554b9e22692e2a5cb4aec1ad52e3849a0cac17d52e18e4a1cc296fc7250e654b46227849aa58f1c941da8732a53f116c34f4aaba53e2aac56487d114d94a7e94f92c70f9a2992963c7cf0fa22aaa95ec70f25794afe04c92be95af0eb42288337092929e653c8ad6a43b098c1b7921d10ad29e69638a7890f7115c9684813902621ea1adc34506b54b764a487cf12c54b6e39387450f414b660e38948a5af24844834acd959a1f143e08a6c959b2b343e78a7490b723ec42d52d589360dd417d52d3813a026c2d981b8a5a302741a7875107a94b3e04c833505aa02640148017066a19ac11e82ce94f329e43e88ab6a59b227c485c90d12154b2e8a4914f055e3fd2964c1cd13714b1e3db87b914c94b1634a82fea55f02741a792aea5871d143c252c190b623ec48752bf8cda0b5295ec6690f094aee4398908a5734ae455987c514c94ae63e187d114e94ade50187c314214ad6082845d036d06f6082844f036d06e60dc838303794ace0ec92b19046244c426529d88ba4a72852c3bd2149228640988a0a55f112c1e6529d813a026c088929c91c323ec47052ad8e4a1c2495583750e6123f6392870d07561cc240ac81511fa1b3a955c5e70c554aa644e8873923221ca953c7510f4921f640a887d06dd216644f890d10b1237649088dca54b0964349862c91f323ec47c52a38dce0e32950c89b08dd4a7e53887d3155d2b6e56d87c90f5e29e256dca750f7a2b6a94ec5b7038147f61a791fca5370d3c39387510ddd4a661a6836ca52f02640148017047a08ec21182d4a52b0a7c1509006a3fb1d448fe4feba2960a9c7f552938f962b4a948c8dd1242215a947c2a70c6a195a946c7450f450c0604c8f4b054e3e1a17fc2ff07020c02945c17303f94a265f2855517bd4a1e102825ca50b15a40a55283833e066c0a69281869e0f3c36d838ca4ff0d3c3a583d297ff1c943848bfea4fb0d3c1e64ccf8e4a49f230dc725199d185639482550bde18a224ec6150daa186a24cc49d06e6126293ec3b50e161cd293dcd931b8a1f3c6e452799b2a37343d98dcea4ef05cc2978588a4eb1c5430852738fca11443d2527187660a020b7c16f24df026402480aa891b0ebc0f3812c8597123423f838c815b0264165804b015949b647488a9920a22a2935c3ad050249a61c08494a4cf01240be80aaa4cb0ec439b48c7914e244c4635263809a12e2930c4a509a1497e39283b50e6d2b5e56b8aaf0f7e29c292ec2bf0159335e1d9810902590a0e128862c84fb09f41ba828297ff0ed439a4bfb820a040c2dd84ef00652fe65fc8bfb17fe15246024cd5876e1cda667c3b70e692ff65fe8cd519ae15246674bfd97fa33442a58cca97fb153c2aa8cc897f32fdc5fe854b17f12fde2a7855517ed496e04d80c4a4b309642f38628a4af1c24397525580760aac0519253863e4946411891310d5493e04d80c3018a0244047811108b20ecc8ff524d813202b2925c91110b9492624f8821114a12b428f80a702a21632406c0a3104a203445484aea48f127c2fd84aea48b127c2fd803f095d219638786ee901f203c43252438c7a13ca920c12501dd48fe3628508a47b00fc24f84af2477087c91cc8ab10ab234c42a52378d6e18f4339485f9226217a91ac2e3017148ce05c9207a40e217a918c56f09e5480e01d9203014548be01f826100ba01f2916c63b05be0a2a399c7070e6548ae048808f24530ecc13d5227875e126a912c91911fd22be48888aea4471aac32a52218c6a195290fc36f10e24876490887ca43709cc048521990ba2444410521780c202e290ac6b70a0d037e22e874501bd484e05c921189c60a2a907c821241b2444416412382460e32905c9111075482641e9207922620ba902c8eb11a620a2901c21b104a214e4828852a4031bf43b240df8e4e16cc3ec87a481af035c06f8032a3ff1ca4128838ca3fb115c1ea423188ae1d441e84225844a08c401951fb8e4e1a6c317c2590c5d47e61288628a3ef04242a051f580e6134a8f9c39107b211c28f8c5e30c3d) (ReplayFast.packedGroup 6 0xed41404ac98e761c7c3d786810f192ace04e892b869e24aa550c6bb0a1129c65668a7115a61f245644a758402480a39ac7250e6929b605b8a6580f620b64168911102d1e463c892b925262aba530c37706e607024cbc5d10b1525ce02b896f8146208c489881900f5230e46184e692c7176c2c5492b88aa0f3248fc45109290b9648f896b05ca07c40f981eb1256258c499488991122484422815a92c724bc04e8099002e009c4b1894502663f2c0778365082a42b414f893692c7005c0138a6085cb25ac4b982e509de25644cb87b10f8e0ec44b7896310f611449628945092a24f42c5841b050a24da530c40b01dd26761de81571339272602b80a3104a01f44e2c9051035265e4b387c312b1260e39292648e6f1c9439b497992f226741f4899692f30fac1ff89f292e7247c24492af09e202644b589451256260c0f18933138a0f941f48941126e0b3c16a82350ce21fd44b3897912e527164998489125613bc04e809b216e418c4bc819712ce45c43ef85bc92f312244958959255e2514099892f03da4c2a4b9c09d217924ae9578945013a07c40f5892f12660fac09990b6923f13c404d891f12e625e43fc892b05fe11344c8c2fb04b21a72495c1bd0136413c27886a1125525e60de809d213e0b948bb849925aa25e424d844b126624f44a28133050a24bc20d893692f3247c4b983b1262625aa4b9c87b08a24b4c4bc8932923f06f404d904f013a427c4b981972212247c43d845112f306f404e909f01323f6c0148017013625141de8133220624bc20d8417126e0a1414f893d21ee4b8c11b4973837a026c827809d126606e48bb87e1123e1e54495c93d05d2443a268c017003e0ebc1d6808c837b06f44b5892b09a2070c20f8979093124ae49584d1038626444b9897992f213443f78508932325e44c1c4ef0b1525e60de896b125613440e187f112e745dc499492b89a206f40e18017004e41c4495892f039225ac4ac85cf0afe126420c80f6925741c426881bd1256070c48f896b083e1f6c24c492b837a160c4b5491f89de16f497885b889a306f4268896a91cf4b5c48f4799905e1cce48988e689a31ccc0e18799232213444b981c3013a026c27781b90b7204440db8455086a16444ac894912de25140e981d50e3e1d0c497892b0f1e24a445090c092e71eac96f8a7889a306f44b584d10f3202740e1809b037216c48c8873312e60b943f48967262224aa4b9c7ab25be4ba2268c7330f32070c04e809b020a06dc0de896b070a06e426885cf05c913463d584d125d11f8604e809b26011e66399879912920b940de84ef0fc241c42e0896f0f721cac97a896709a225aa3f0c9cb13921ee44e2872509a24bd23ccc73309de17642de907125ee26e2399c1c30e664b4c98c47338f32070c3f092d3037a1ccc3ec85d320e22722399c1bd12d60b9439384d10e664b744b347e18a121cce0de81c3013a026c39987d70fc229d455981cf13224ad44e44799a5ea2522399d00b05ca172c97c8a6489a30edc39941bd94da1e640de8a6525f21e6453681bd14ca070c4b985090eb213bc04e802b003e026c55b89830f6606e48c88105036e0b942dc838507021aec26887fe837b070c53689730a12027404d89790fc606f44c1c79914da13bc4e085bd20e125e64b983af0386126c22893168f33260c4b98a6d0eb2070c277809d0056007c04d89790372464408281b7070a0e043cc844f0b721ffc40086bb09a304b439a86d70daa150c31484d909a125e64998a6d09de41c42de8a6d039e29844a4497394da3b844b9929d259225e4530c7e30a1125e64bc89838b960b924bcca6d12b125ce7708a6d038625cc4bc89871532260c53291770fbe154c557498394da4be477049799dc225cc0e18a6d14c2260c97c897922ee1f7c2a7898c94c33b840ea85cb0ab615441728aa10fbe29824b9ca6d09de16ec4b94ee194da070c277809d01363b842dc81b912e741c44df89c10aa225ca770d2ef14da070c27792f10b7a3b82978c09d0136113c08881b6a5df29b43ac81c309de027400b802701364b240dc91910b721cac97787ff0e6a1c2c38680f4a5df1cac172873714f14b269648a6525de261a964d2c925e225e2964c1d525914c6697c89489dc3070c04e809b03723b8298bca6d038613bc17291770b7a41c44e087b113954c5622887e309352fee0158029002e007c0848bfaa627259c3d6896e94db29b42e69070a623154c4aa4a6d94da24ca96ac09b089a4b528f9c37509353b868388932878b0d1c09983c495b70d1c1e24a6d8386027404d81b90ba6070c9698ee10eb20b948bb8adb14da140452d5191813a026c8c1c37706e606da8bbc09d0136460a888c921123d402e280894c9dc3173477090710bb2402a838c09d013641c485d818720d141c604e809b0312064481f500b85ca1ecc3e289cb138a1c9c66a92f49dc3070c04e809b0b9a06e23c8d2b914e11cc639283b50e611e2e2b0819702710e8e1c1849a85cf07c424c42e5813641c47708edf013a45dc499878b232224f417382e505d2402c49781e525a606e44b785910b621e444aa891f124a2484486889b1102430449580fd06de0e8c1ca896711fa2502860c09d0136041407081b712821154227894523e62522805d17712661e2c04e90c10132402c0a985db22214bf641788a79226)) (q (ReplayFast.packedGroup 6 0x219e44c8866908722644214837913220da442c9131109004e4898012908f235c42348c991f62362460c91911fd22fe48c89169117246444540cb9242032a424c9211091225e46988969017241440548b3920a22ca440c9111101201e4888806917b244446446cf92021b3a45dc9030d9d139e45f84e6917322f427348859176139a441c8c109cd220645c84e686df22141b7487f91060dba41cc88106dd202643f836e819720e406540139012004a408c8110025202e4058012900f201c00953e1813a026c0dc521789f2485a962c04709714aae3fa89829593111c56442518e520942831c51b20c54a36393928ca54b1ca49524ad78e524aaa3f1c7e315ad49ce3939272a50b02749424cd58e4a335292bc72524ad4966394925885071ca41414149813a05220a6c09d0299053e04e814e89a7129426944cd894a1332064c09b019147d625291f48f431c9c3d043d5869e0f521e9c34f07a51ea639387a88f471c9c3d1414b813a052a28ec4a70a3902be04c80ae81530264054472f8e4a1cba3d3c7270f4d18ae394862a8c5f1ca431746278e52189a8fcc72923f118a639486288c5b1ca431644cf894a133a2f9c4a90be512e625184b884170d4410540c78136031a061c09b018502ae04c80aaa3ef1cac8fb453f8e5614fa2a3c72b0a8d150639585408a8b1cac2a244bb894612ea370c6e125894f7e3f392c6a4c7128c93153dd8a3e1622479c6870b4e23c647888cf91e6233a9edc38d024e0d8c07744bb80a614b430784baa763159c9d840c1824a4e4413b826f220603040fa52f181364bc29ecc2ed071923d646988f4a7af1e2434340c1a206026c23e832b071a01b406053d582e604940fe48239226208a9dec12527794f4e24593c6a7a3013c11d53cf80c2128440c882f116201ec03e80b70172130407e8445048a4f0a406c03d057217ec406482390464f2a9e6c819105e01ec05b8117030607da9e3c067278d4f2e15380a2a79311f4179833ea78f01a41c653bda77a03c2971c09925c54f160b98b0ea7874ad403d839f24394f0615380a6a77f157c2c353bd80420232948d29104c54eee9368654a77302640bb8041015545c62a6807a903f128c8b840979132207a04ac095002a025a9dbc70f0f094ed62ec8508a44b017495a42f780ba4e22120c36f0d9e489443f42398482006c11c40c5813601bc17b80c4a76706b41c653b18aca1bba9d7c00d02794eb601e880ca757203c420488786de228c443536f827620f6489883c90a34dbc42853a9805a03d29d3c2d5048112de25184b6a6b7026c2b781b126b54e9640c93a39226208a9d0c22d04f94e7e25384f2a73b4dac5c4539b8946014c25c4231869e08c29ccca6714f61edc53953978ac616229adc14b0042030a978c19d25e149463a787a486474944191485da6b621729cac467006a028c9288320a7270ebc9b1812ca72301949c7c04301194e3699c858aa67f026c99f43d1869e11541e8538b9046244c40c9389823601ea9c3c5d315414e165c88b890f6e2e3299fc0c3018e009499f53838dde4d4c25484f28a871cac2538542a7030014145537f82d2162a9bec363046d4dee28986eea6f309d4094808c91ff23fc3675375a6ea04f29bbc02304754dd6006828ea6e70014147537182aa4c829b7c8f310394db625184baa6d72e2c2808b82a6d3046c03f53678312171c08d81d8a6cb0094279481b8a3e1632040c905103601fe040800100fd4d8e1c18492a4cf0264933486d8646206c482886ca6bf128c9af8586a6c3128c9b0448d820a12329b0c05109754d7e296852726a94c0e3959302a6bb16e439581110a854d6e48888a4a6b3093417e531781364b542dd80c30a264c5a98ec0a5263a208a1e7c34f079d4d5e032925a932f158c4cb5355a6a613ca8cdc72b23354d4e32286430ddd4d4623281daa69f1d649a6c5630ba205cc2c5534b847a0d8c1c653498536195a9a3c56325f24b0c2de534582e616229a1c5db0a094a9e08b80f08baf175c95353418f3e16f299fc68f09e54cf63ca86a0a677174493b53398e960f3a99bc4a90ddd4cd62e3811b03bd0f3629883cc9127244c4495333875e124a998c52f01e14c462719310a65f492c472532d8bbe2a82995c125011d4ca62e381daa64f128c26d9170a63b244c426931ca64b174c284489591e62252991c2b1055e409a990c3bd080d20ae44c882aa63f055c052531d8236075a98dc8f310a14c664358320a62f01b42a153138e56150a974c09b25d200540615311877a0a32985c5630b794be62b1879525f14c062b192f98b9e16f297bc7110f094bd604e92f1819e4a12977c09b00ca030a96bc03525ad4ba604d92e382ee02aa96ec03501454b5e271929ca5ab1cac39385c0a5a71cac39385b8a58b0df43758628a57305e40fe52b5806a01f241fc8f3107d20ee0ab82bb014a2084488883b077a04ea953c7950b794a760ea80a2a5270af419c448f8902123c1c6526586a60d4401941d5a40a195a049c11703aa024c12f8322a4070ef45a4486f91a621ba8bbc1a90b7545c6028852f096d440e0d181a7071943de12391f0a183481432a48eb91a623aa85bc3b3025941c627685ba8d1b1a342795063821a1502805c72708ae4a9a3d2c7270f493b8620983cd8e961e121b6c34f081e0db41e6804f044e2b4e0678032959b) (q (ReplayFast.packedGroup 6 0x147c9535565903217ec45384aeaac7171c0c884fd00c214dc2d288d52ac320dca75555f846a4a62aaec6351109556e17180baaab30b7414455578c6a0a6c145555585ba554e31a828aaaa30534a6f814a920701ac9308903099d553e006828aa46b13fc91a554d872e1cb2aa5c2e9242d55261c382fcaa8f21742575511aa224a12aa2c58b0b121c443a386ee9023204445684aeaa871d4422b87a2aa83117c19f553f88aa0532a9ec2c52499214642881d8a85f0ba4a17553b8ae615c4a9cc6030c121bbaa9bc549098154d62fd88c6aa5f01949ec924f2a5d54ce0d681af249e54c61c6952f82524e42911c1110a89231e31992228abb12b4463855caa5b1c3c309552b8c1652faa94c56109f62202a8dc0652a365482a93c1530ac206242d288cb119a20f44598139001213029ecc0c327b2496aa92d4c1014d548e29494beaa430194a04551f8a9a0762a8ec1b3036a0e32a8dc0c324b604a409093d988b24f62a8cc04500ca486aa8bc51b262554560b49513819e0532a13c2f700ba13d429b9426aa2306bca87c4f3029a1d4c1e7550d8ac6161aa02c81927465012a85c18301915426068853b0a39541e1b981baaa0b06242b08138aa0718ec145550180da01bc1c653b3835e4ecaa70c0cf280e05340d794e0a523091c94888fea9ff015c9c554fd82524f1aa7dc023047953e69d282f6a9ef481c05d54f5894a490aa79c183016d53c60c885c729d6076498d8832a9df205c90694eaa9db01d41c654eb89fa064405b54e980c213e40c3815329cf02dc90780a0a9cb0ba405d54e38efa14c42c652318c7a027491854e191461632a6fc455114553761d4812ca9b7046ca0554d9a9820282909c2dd0402484a1e1c04101550f061e083c30481535e15580a2a96300f4a5854d58ad24a140a694d38b16067c45154d18086023aa67c3ad04f5533627e81970175088e1118032a99703bc38c80f0a99306a497754c7818a440c97754c58bba162aa61c0a329834c1425754bf8c8252f631f86eea97722b44159494a92f00f416e9497242d52e607780f1296f1c6494c54b5824a5022a59c4c305b6187434f54b19232028aa57c537098152b614f94198c760804a0c54ab853218ec96e94a99056230aa53d3b10dde190427954a587064a32a51c4a309e5528631d8884a93f1ba42a0549d89fa4fb2a4dc25f00f951de27e9476a8fb034428e5479a8f2489210cc82b28f903e601a82ab04c24b74414882510aa271445492b500fe12b400581170a3e08641aa80f381f2006407954998556098496e93a52569525e41793a3292b0a640515493853e028aa48c6030c1212cc9d8858d291f198c279548d8ae21bbaa45c07d103252269d1947ca90f4e9405154858ce2520e3be939f8eda4ec49cf86eea9030674a0d547f88a6228aa3ec29925b9513631e82c1289951ee155922f28f34e9496e5477832e02daa3ac29f25ba208490693f09233246441054738c1a500aa38d3a3014d51be03281e1034e068ca36d24f011951ae3bb8670924320a4410880f241a2482a34c03b0402029c90c922ca8cf245ca32c82f27460292400c7a91001518e41080a6a8c3014c306936ca8bf2014401945d8e8a1ea2a2dc4570ea21ea2a2cc5e70c5122ee2ff88c911754fc627f93f090ff238443f5457a4320a2aa2ad1030186031c03682f10719514e061806d071951462898540a89f18f4a26c6b90ce5507e27f941ea7ef011435c827306764f241a082ef27ee048e0958122a89722bc45254498b4a511e46788b4a88b002c05a42bf80960afc0545443915212b2a20c80f051550fe3ca85b8a87b1d541e8543b8216043c0195439a41a02daa1bc8a7286b157c2c494338a3e12b2a18c7590cb150be05e9207051550b6100828aa8571c5430953fb85ba4fec41780b8a7f7217c31a82dd27f62212a14c3a92531509e40b88af098148ce16e923327855086a10828aa84b4f1c046542391022294256542190ce230aa0fc0572469507646088dea837057ca03541985d20a2aa0bc07105b60322a0ac2050065504e29586ee9253224449453e782be4f9aa08c6070c1e1bbaa07c56f0bad4f6e02793daa81b23d43425409808a5022a05c05700f55026139808ca80f033c0a553d388fa4f4aa02c03501414e3e092938ea8070144297936ca8030bd492d53ff807a12b29fec53723e14fee008828aa7f3015c05b53f7a7a602329fac2b325b94fce08f812707194fc602b93ef85d202e29f6c05701714fae16f8ce0a7d301c406453e7819e03c29f2c5650ace181c37753e385ba02ea9e1c63505ba0a329c6c75108ae0f3a99cc2e3242d4bc60cb878b25af002405b5283805a03ba92ec63305c61a1a927c26f04ee0e328f8c061098143de03880c297ef015c410920d0171248605c800b05152466906891785ba485a489c2dd0171244601a93c2921b0d3c9c64905813a4a0a481c065249d240615992d6901b127c40648ff8e4243da47dc2952529236604c925c91af156c5fb48d38e4247c2310c7210c41187e390861e895b127c25644b1893e12c2257c49f095d1cb638e872c8f1f1c7c3c7478d8e3e1e3225fc4a1097d130e25084c286af0d141ab4359868a0d621aec34506b9130625084c0918b057c97848a3869e4ce2448c8a311211b3e48686ce9073243441c4899921a2312408c8991021) (ReplayFast.packedGroup 6 0x23ce061925b03060b6c479435d872e0d72310c2470c415a8610293da8c43178c310569f83224dca8f8c4f923e15a763c185db02f219dc2c5860b0c0a4ec231cc6330c7222eab4dc63d2b72494427954b380c2483445794b301715a6611d8239040e0d9c37748838c6a0a941de84e7110620fc407813d001a57c2923c03f248e22ac40788eb0bf608041508635247a57c432c835507761d642185697859a02baab0d3fd00c2558445b569580ba14dca2484c0ac1f056405351f1915e483403091f1016e14d4b075291a522234ab49c4ed0cbe1632261c05d09855a46130807cad1f1734282568d8566028ab45c46d2cc55a269d88586ad0f05449ee4653915623ac32956858a265a0e0888540ad03135425b567f81aa1472b3ec1a921ed59ee08d8ae4acf34c3c050567785b60a423bcc7790cf159d6241967384e20d02ac9c5630b9e564aa76c07329d959c62b185b8acdf055c978566d80ba01eab35c4f7098159a6016801b01e94ea602793a9047d346669985591a31599e01c94daaccb172c2e29136acc7172c0ef5661894a13ca120c5e30481597e0a995eaacbb01c4267565b875e125ab2cc1092625595e1c183730259595658a8b0b0a962c324b7c057006a25bab29c04f01ea5946016823ca9f753ec046556580865594046564f808e4db2b26c5352c9713e48f84081810220929fcc19727f1592612f807eac8f0ad4053564582ee02bab21c17f01e559062d9963f88ba1e9ab1ed05f20fe17ec84a563b830202a2674c0e701b600ca612c54117f10fe6029936c87e70fcc1fc83e71ae930866748ceb18420f646124ceb99d20f741f18ceaac730b04ade537380ae4dcc03e562b854e0a8c8d554718a82134a674cc2319d20fbc67a514b869e0d34b154ffd9ffa404ea3890129ffb452c15382a51ff9452e8a59006ac2f585c800563782f210ba678d6371a1e33c41ec8d00ac6f58dc67a83e519d558de1ef83f119d1040e0838103006558d60b9852f00a203dab19c03d0145299602b8a65017158c63499260ac5f05e4b16c77b0b1d58ae0bc84890ef610b2a38c2b322954bc6905920d09fa4bc23c5d4cd0f1620bc0019470ac53015c0308f50a9b300f4a6c5627821a00cab11c62309a5452eb119175056a452ab11c2af05564542809d62320260aa47fb4da396a62d442a78b5897eb042c0194bf19fea17ec81a49238e7657243b288bf12452fbe5f78da317e2153c5fa4da38aa615446d34bef9b3e2fbc2ad8da2817b018427c80bcac4b0abc984562385660ab41588fecaa9b1be4aa65621a5e62452984c03d2611587e276961d8e521c9c34e561b80ae01f2b0cc07324c1482602780ee9b7303340774db789d213bc1bf807724c91e2ea6692090f152fe65fc88d71b6b36d42a8854d1b7136d66db85571b75235e2ac88d70aa636d2abfc04f01e603c41a6957eac2f14dc80156159042028ab09c6bb0a05584615986ab0cad583e0c185baa5af4b5c09c560d80c2130aafbd5f725b9582e22c82fca88b0a6c16e832110d621a442f920d288a555ab04c32110d621a49d1920d0146000405a5607821e04140475229811e02441269228ac0b0104a9e56038f12169a420c8412c03203c14641d583aa029aaffc2db24b557f627a85372a4d049e093848b03f951b6092804308fa121c24594b9278e0334a3655fb833a030aafcc19d25dd57de01a805727da02dc95a807b088a03ec1848245122157d609495f386c203baaf8c635051d57be31a9164abdb017426055eb807a0282af4c08f0122041492755e784be4ad2af2c8fd046d578e3d387a106e61b4c97055e18d26577e12c8628a4e71d142d79272abbb16bc93986e523ed2166019926504a60e3223ac85908e91d1e3a3874909e5111e223878cabb70054011823eabb30be4aebc1a7018d575616f828caba705dc2c453ad893e4eb2ae8c5db0a11573e3a18adaab9b07c420b8496ab9701c492d55c98e761e32ae3c7d708b61a5494655c58f6610f423955c38da61b5c2d7854107061e92ae0c6910f4d56fe34687a2ab7b18f433a55bb8e8a1e92ac0c1970ac2560405b439f904a4e8c4549247073e12baadcc56309e556de01d82b9014556d635c869eab6711743d455b18a3a52faad7c5890b1e157c3ac888111ca195a46cc04b11b156b683885b908ba1e8a948c20304920a2a1cfc05d103222c403d807d09860e7c94855ab8c7a19c2ad4c85b10ed54fea9f9406ab4f158c2dd55a582c615a42c455a389da1622ad0c5cf287d50e6024924ca6e750e440b413590be4e8c31a82a7110a0294051813526e5567e0af81a1280d52f633c86730e8e52f2acec80b1049566e0d480c2ab331ba432355978c8218fca09c52d282556560c380b694eb0a7c53a55938eee161aac8c2010435563e01a8655240a028aac6d20d10d1562e2f39260ab13173c2c55587894a4d5291cd239095d56162b781beab0718f43505581906e230aaafc7172abd55fe066838caafb54bc192810527215036a068882aaf7002c03e557980124e22917c039245d542e16d950aaa9f0b7caa75577806e509aaa7c6351186210c433954eaaeb48e410d557384be0ceaa50c4f7294155c69ec956f8366030aab2c02101e948beab2922eaadb20f442f954faa9e04e2ab5c80f052155a603084f9016d22e645988b8aacf00e4256807b254f)))) (q (q (ReplayFast.packedGroup 6 0x1e0c1618ecb8d8a19d2741c365047139ce1a383491bf718ec1474de9807a127c1a58349100e56744528151103612c26eac3431ce63754b514855807a21525e1cbc117221f145e14dd9890e0d02059d5591bb25edc6f48ee9016600f473a809d0ad20a8ca7a97b29bd355647654dd99bb25edc77480b3007a127c1a583490546028c4148821101e201c27380570c6237a475b8dfa9bb300f46ec82932f6e5cd477480b3101e3a0c7988f0f8c76139a741c63d1d063c3c75bc09d0ad259826eccee906860d1cbdb8eb71bb25ed4798863d0d7258e4a27961d0efa1db430293b129ea02741e982a313e55ed601e834706920a8c31d96b181464fde90c828e9d3b01ac26c921a9bb300f41a1834706920d146ec82a3014620a4407889705120ba479893f72c723a743ac815908113adebdb8ee9016600f41a383492f6a3adc739809d0ad20a8ca7a80a31e6220a431d96b0af6b00f415a97b5043d5ede774803d093e0d2c1a48061100e208415180a2af6b028c2fa8829289e203ca568f30af67028c79888292f5b18ec40784e6843f00f415a821f01455e8e31884e7868e0d24151828e850f04140df40b3807a127c1a583470166055cbd18ee709fa065c2b0813f107e209c41984e701460a1ca6657a38166055cbd685d1247e5e8abd8c5d5247d5ebe26c8506af5b5eac05957a9a61e04da059c49f06960d1c1a4959d2bd620a4410880f241604dc09e80b32f515eae0a981571d2d5ea62728290af4f1ddc2c557a58ad2058c2c557a39d8e556601e955924325252bd0c46d0641535e3c1978890ab535c155821f9052215410f579f83065392bcec4d92eb15e6e3a98646af170abcbc5579985325dbaacec34b069200f4ace95eaa53f4a7c34e5725808a5c92bcbc19f08fa07e2b76c5372dd95e562b197938ba21622b56c04f2d59087e1a483450076087aaacc2992ab15a1e9ff96872bd55e463608674a5eb05a497a52c589ae4b12bc7c80f2e695e3626d92c4af170d1c1a2815908ca1002aacc34706925562a9ac2ad2a695e262b4816d0b1924362e6890caf0f171c29b84f50b495e1635b97838b9a1422995c06b09b2010c99557818baa142290dc04524355dfe1db92e0aefb00f4a4a577ba2e21302a06c4fb28195de602b93ccaeef147cbbac2a726115dce06c8032aee315dc279576f8a3e4c22bb6c05729d55dae22a950eaacf05a4ab3576991460f3c3208674aecf13cc99bc4a7266d5446456809705ed53be02b94ef271105ae0b58569013202ac00c801d2a215d96385872ea6ab128c293857526a955ce16d9572aec71afc28357618d3e1a8c22e86452ebf16cc3d2559f8ade567abaec05d295d5d6e26a8506aeb31b14283543d808e135c25b4147828e50f2abad575095d484e130829500ae00dc9095757819e053abaac03529b55d4e27e80b6aea3147c9ff521380fa205c906881910be484a908c2dd2422244aba7c4fd12255d362e68502ae97144c29f574983d2023aba3c6bf2e8b136c283574380ca5002ba0c5f52805581e03292ef2c0e4d5ab96c1e72cb551fe209947ea5775cb495d954cae7f033c0a4419b82be066c97a5415894a01d4a0a54af89ea52bab9ec5df0a115cee3d3900b08a210ba88bc69909e542868508197222d5ce639e8764ae6f0e84396499189e2026c4c882feae6b20a4051573386ca08fa43ac76510ea246ab98c6f30e595cbe37f835aae5b1be41ac572b874a5ca63899298ae4f1fac1d892dea3234644082812c95b74bcc56d572584e608eab91c7070e5d21d643a835aae431cf456d571f88b61e9a3c7c73b0f1d4aa622983d488e74aa4239571d88a61a82b8dc8fd24be08f293fc09d082649fab8cc7090c354ebe925920b051a0a2427293aeae2f22fc48454f789fe53dca0c56bd89fe5af2b8ac77b0b154cc600b802726615c4e1c38304ae231d0c3c75405806a015ca02807cac731ae4b1c570f8bea5362b86c70d2e195c0eb81813888eb0e6423a8262ae1b0eac39a570b87561c3494c570989f252cab83c157077a029c2048895912a209ab82c6bf2ba15c0e27080b6ae031ddc16a56ff8dc61842b7ec4ef0bb61622b7dc7830ce95be627785d11dc705e477154678532519a4dfc5970b3a26fab7bc4a5094e5962b7ac95b12b200cab79c113098e466a48fc7d525bd1f7e1d887df123d581e22c808f0122581c094824d07195596397925f11fa1c2cab256f18e16186ab77c83711a95bb62e28ba6add7497c66a808cadd3106c24c56e7863e0e6419056e5840248b2b71c03b29ad5b863c086eeadb7158cb6d56df80e24982b6ec07100655b6e2e685bca7f313f49fc558d9226563418f56d98dde4d4c25495b8adaf05ec93756d582ca49bab69c4eb0d495b460d780cf2a1d5b3e02580aaabab18ecaea56cd8306031ab65c5d50a095b263f781fca5d306a497456bdad7a02e2b63c06b01215b16906954aad870bd4ae5418b80be062c05b56c1824a0252b5fc57f01ed468680e82a323414dde00a9376ad7b20d447a868691ef008c30a9260898713dc261486790ce23dab5dc4d900d64982b5cc50117655ade2f38626ad6b010492653ef902e48349f756b38532407295cc48725715ac6407828ead5f034c0cd814aad5b0d9411b56ab82ce4d6ab54c26d040a08dab53c0cd024203d2b52c27306815a8e30586050ddd) (q (ReplayFast.packedGroup 6 0x100e1a383450eb21ddc20184671cd9139e09e80bf016604fc7268dd306860d241a2803d0f0605e42ed858b0b1e13b428f969d0cee392c2fa82ab247612c209ec0b3027e391405f8e4d09ce04f472944e7807a225209ec0bf016604fc726834b068e00f43c184e71c82054c0508821241604f42728ee889cf5e64bc4440584ea023209fc4052ba21adc36080bf027e139c1a58347007a202cacd80c3030606740d387a716e62de415781572f52028a5bcc0bf1dce2de47798e73235d2dce73b8e8f1d1639f41578e72901704fc1a58349007a127c02a880b104a3b1209fc405017e0d2c1a38349007a127c2ed878302f2163c2c5851f0a2a13b42af85690ace12b49848677114a482c40380550186060c09f8e7505563752202c0bf1d5610142fa93f6880b1014755809b068e0d1401e8de90d822dcc0508829112e375c157978b0802119c7564dd7807a0284410920b06960d0c1a38dd72d6219dc3b6877d266e13cc2af8569027a39da5b9c0bf1d5637a43608499080a5eac74a8e711d2e3ab42b482af08ce27e45b94e959d565eac0a880bf1bd21b0424c86b7080a026c0ac8e772d6246bc779856926b619dc23684f31dce4b6c3c48a7a880b3aac05f803d1d8e3a540ac80a11052203c44b97a32e1e0d1c1a286730cee1b043ac84051dbd3aae05f94bb0bea3b44a6c94531dd218c431d96fb0d6e3a2c0a98eaaa8a717d43c19452a97752ec3c196d0ae77033c0b3804f06ca03dab68c6772d6318c477454bb817e3b42a46c57329195206276858aa7ef00f425788ad10564fdaa29c03d2f12147ca5d84b09d8b02fc01e93f689cf0d2c1a3803d1d8e3b1473a8157014220a4410880f241604f427284e69d8b04bc2b48ec4a7ef2de40514f3183624bd2774c347069200f414c93f729293b16a408e749bd302fc1a38349007a19cc31896b116f30a641518ec696e7026c97a81692da12256157978b112a028a5b6c03d0c620a8cbc784e69037067ca0a93da817f02cc05f8e5e902306a4063421f803a00c411b40bf8d8a02fa10ec35f047102fe1a18811043a02fc40d833b067a0eb41a58343069200f424f80c724b6113c087805500de0e344058ec5043d206e05f821d0686204401e82db05da0bc477485f524b23cc440d834109165da45b687271bb52dbe38b929896db0d1c5bc8de89037206c1a1881105b63ba492c82f105da02fc1a38345095637a4a29822f16d22dbc5b683cf0cfa1d445b95453868e0d1413f8ddf074e0f3c5b44ee9817e3ba433c4f31868e0d247988eaa9bbf1b4c37186169bb7440ca29421f86863aac6ef9102843b02fc1a1881101360d1c1a2821f2e7617d4bde82db06760cf4135822f04e2376c5b4844b043a0e3403680c8ae7702fc1a18811043e070c33c923f1dd20cec19e80c704e2113c3f884969dd30d1c17888a316920a8c774481185ea18f4bdb94010d420cec19e80c7021e11741d691fe817f00f4be185f5017e0d2c1a4849f0186015440840bfaf86026c40d80bf06760cf41d684771bb6087413f822580de496a10ec343068a09ac117838d1286043cbe240bfaf8617d41a197bf0136206c01e84ab05b60bb41789259017e5d64a6c8151043a08941a084832f8108961a38345045e0cac4a18b69086608943b7814507a908762fa84af1156203c1a38349043a5cec33a86310521087612f821d1d715f160858224af871e0c33c57c1af5a134c26e57bf85ea18f4bdb940106760cf4063810f075a11dc8ff57bd807a0d1c1a48de91e6318ec79857ad8e5604441c64f0f885605042194ec590c23c3c6eb4eb385b60a2210fc03d043d10162348404843f3acc15181590146087c41497ad1d893ace1a38349007a3bcc759863b053e5ac2b3bc33b067a0eb413f421d86920d1410e5547900e205a91cc78302f2265a10ed23904394f5e27d93d697eb019404d924f01122fd290cc70f0c2d3cc6aa382909e3b120c1a04b8182424e4240dc0b31cbe206c032974324b61b1497793b50a120b6c2e696411e3a37a25bccb7b170219f45bc4f1d9dd23cdc78e82a31ce71e245ae4de9868e0d2401e8ef30546028c90c828890371b143c180b3068e0d2433a95bd0cf218c427685f5103637a402a96771e6239cc148829f05b6392c139833aacef1e0c33a8631068e0d24b3b925a881302cc72f421f807a02844148897068e0d1415a821f081217d43ac8678ae770d1c1a28341081a10645b45575807e55d2b83c2a32e0d560627e9580aa4f13d4a935233853648ca98bd0f7262d5a7e96d973aa9ef0ba4a7b569589ea5a52ab0c4f92ac133ae27e969e87e70fcc6755469853251a2bddc03927114976355925ca5770e5c95d57318f825cc29fec4f927f9583e01a960ea63f0aec98f48d7822e235aafac0432be936de1be8db6af731b1c9da55cd874a5732bdbc2f52b69032e1a580caa7870a6c9e1579b8be25e6ab96c44f2e595a9e02196a6ad530114b54560d89f25832b88c4432e210d7637c835caf6b1c2c39a562f8bba58baae7c4432b9d503e0d0940ea7774eec257572b88325caabd9c1092335418e3959062ae6b1c2439855598d6e56f2059c0b32ab23b4240dc03d10c2203c45488290962206caf540b3ae6a18f479884ed0c6202cc3c1803d068e0d24174829110c2203c45488292bd60544a19858c9037054440d57358166) (ReplayFast.packedGroup 6 0x621cc44d70522cd621e31984ff0bb616249ea855f1f0a2214bbc58698c9212acc34587b86ca61eac42c02d003603dac41d859105d62061a6834f085161fe01e849f0d5218cc32b81d511d2054445494332b5d4f6e06793dab0fb07cc284587bafe25ab28f8c56323e14ef60b993bcaa83055c0538829112e616c1de82db2a82101a482c569120a4bd2c3cc6a92fa1540e3549502b0ef07f4b93858e903715a4b57881aa8370bac96e481b82e6013c04e85692836033c40d58758ebe055c0ea54c38bea530a90dc06b243561ce3928727100561c635398169d070af4741586f854e4b72175c4ff00ae2084412920d138a02dc05c82eb00f561b6363985eb0d71b1cb9e5869ac7a0a9c9d6586791624ff2c32c8af27f9618e27f986185d2248649080a2b0bf177c285581d814620a4410880f241a6072c2ec83111664ff2c0ed81d01711e5e17987970d450bae07d844505d624421cfc4f5073d616e1de8157275e518ac2cd3a3114e5a1ac2bc25710b1584e2ec9612b0ab054c0c493a8b0a700f42c3858b30a3147c0a88dd6b09f15a40b6858ab09b010cb0351ff86ca47fac25c4d923a953860b4856929c15dee02e977ab09305a4997550d8b9a5432c23c0a70bea5302c22d5291041610eb44853f0dae144ca0e96a702e24a62c20c26101025b8ac1fd81d271145c6405805d22e160f627d85a4aa3f1524a8f583b8c6e54a2a63c5d1261510160328405298d60e60bf858ea237055c0a9911aac5b05fcb16583782c65cfabeec0cd2fb960d60b9858eb06713d4273582b90565a32b3cc1532cf260aac18c4a9040e00cabd0c6af2f4160be12c862cb05b15a40a7582b82a65412c14c70f0c31239e473878cb04f1d649475253a4a65a328afc1790b1d18e6155915e8c6f18dc31c5825874a0e32c11c5f52759608614c8b4ca81b1584a06581fab96096476f581d8016554a9a0c5d10ac64d02c0dc17327b560661de95d4b02f18d49dd581586c603cac09c3bd1609604616d95ecb01f1cac39385beb01b0b7c31d82012841602e2b09809910a23bac03c7db2519601683184d2880b01140958404b007093413d5801889a1252bffc44d05f95ff61dd8eb28cb312bc9368658aff7033401957f983064bd2bfbc51323ee03babfac83d2a095fce3579348afe300b4904557b8c6613dc44055758c6613dc44242ad807249142fd82ad04c222b4aba80972af55fbe3fc8498afdb2e2c5de97eb88a21e9ab6cc07b00fa045c12f96528eeb1dac3ba96d8afd313ccbf3c75307a55f960c485610b4d5f8e31284d2afc30554befc3bd06955f7606781baafb705f42c457d9840e17cabebd26d26915f560c181dcafa71d649a4c635269156262b19588afa318cc32b57cf847a00b407b57cd88ca0b7c14b8320aa2703dc016823e82cb0594a8948ff9182237c47f57cb88ca0554a29855703ad5a4e0949692aa930e0caa457c98bf655d2be3c6e90c215f162fd90fcaf870fc495d57c18bf6540a420c841026d5efe42f9552af7b0d341a8823caf6f0d4c1a680f4af570d341a886d90dd6184411e541d8086048406680f0897f0e040dd4063897e13040008063095e12b446987010a425072bd4d2f51fa95e8e13a826d07195e2e2fb941ca97714c4377545582ce05329bcd45526f252eabb4c5370b495b4600594aead6304141c6569386c64822b44c121019a0452b24c18928a5582e0bf8588abdb4914455880f2adf18d4150942caa2b4ecc97a55038c664eeaa5dcb810375526e22982fca4770a5c91d5455808a01940d99454a6f30114032937927654df6022827526f9505e1908183282d52061b29642a8ab4de41c6545382aa4d429fbc2f927d1488614d9220a75311b42e481daa65f15a42c6515385be0a6c8a945a5831215842d2530582aa220a91dc46502aa0ef419093af10d1222e23283bd1aa520264458808a3ff033c0b39208a2a7225499795349de715bcbab4ee98bf60ab432a4ee7aa8a13ca76fd0f72c16572a763c44f09253b160ac81da9d6715a4a8a4ead88d2076a755c09b00ca01149324e9780ca01c426e4e9585e2031c227833c9d1f0d341a8823e9d170154a4d93769cfb04fc0a680d5297d39de036956e9ceb0d940b88e73890e10ca738c4ed0ce939b60278e6d0472576c11f826b04e22fd41a88dda9cdb0d341b19455070e394e03793d89c9b0bc40634e4b80e243dc0d193d89c8b1ca43958e4180e2134a6f4c6792d2619da6ebc0a7260a12b26eac29f22b9374e14f82a322a52fd617881a701912de6092939096e70b0cbe149038f0652045b640898112572c17882ed21ee1294032809b00862e049c89265025254bcbd6872909a50226ae582f121ee5d0c03282771206022493084cf0dc204448ff490384ee572c17882ed21ee1294ba180650136499448197ad09a61ca430a8bf496db0b0cb7d48958402540a42ac67109da161a405c4f72bd9201e14f90fc89cf158444044b186ca4ea411c81172c91102611c95db065a496a10ec2710439100e0329570869715840c4813a86930d341a78430827f0d4c1a7814c827b1024059829306960d1c1a4803d093e028c4148821101e201c02a8eb324b502fe0d880c2816704f409f80b30bb602fc72684e71ca60abc6e98343007a2db40518829104a225c45484030cee17d442a84b11c96147c30586052d11))) (q (ReplayFast.packedGroup 6 0x11d60c388e8887f58044144267830a0c1c01e82a708ea18d456985fb248a0804af68659115622b4be4923d101e20ac12283932be2029c133843f07d61cf40a98adb10ad2b4e0c28f8488eb06147a1446189ba141a200d2df25c21c2c2c6439f809e5ef4011806d2695065697a8eb329be61220c2c1852a8200f415380a31052203caff803d014620944e297bb007a028c41289c52612147c9d685f528be013c410920b1052203c09183071d423a9488c8195225a0174b6c8363080244f41cf82f5018a44d4a8e80c6880300f44579170832b026c252807121ee572c0c182db1cda554c85381ff15a506161539541032a00f40518825138a4c2428f93ad0bea517c413931b1042482c414880f101a0c1c08d938912e6002c72f8e6320ee11840c1955325ea06148234355a12e41dca0d9098832b00f40518825138a4c2428f93ad0bea517c02788a9101a048c183911920b2015c95a96d906aa0654ab390a6832b028c410920b1052225c40781571cda616c1de9707032a0914200875f08e9559e0679566aa8300f415380a3104a2714414880f101a048c87e97253016417aa64c635007a1a9c35f94c9251e3cdc3ac875f229e5e24a869540b0174e24affc00b00aa57fcaa95725901a048c87e88252bf32714b335575869a6092ab7c03d1d060d94b5685f5005a12bc90488ad022e025ca0549118322111608d8a6c830b39b41de8445030a57c400582031221517e15e84b0a847013c1b28e832d5a00b4103927501ed4aeeb169168a5270804af8439f807a0e7a230c15902365eec9b481d700b2016c1cc8461243945b608d85cb02a63dd60ec92b101413d16c118e829e87048c4068f749cdb055c474c3bd2be2003409b485d823625ca0fdc7ad2575067e3c393850f721efc5d94123833e23a49ab95d1033e07ec474806517ea0bb442e9521054e5d0c3638e6d1e863d14091485d833e0bb416d88e900ca2fd4ba182a710ba45b2474c19f095623a4c35929303f647ba8b6c19f03f600f479b84af115622b4407882b014e05448b684910bbe1b1cc3981f903fa06a4a2f83b70c361b646ed516daade45b2949c1fb033e55d492d80c700de602c949827130d657e2949c19f03f6031c92d806f2e4a067440895cb093e4a4c19f86c723ae478c87791af09ee508ac05c1fb007a0a9c31994c92ba15c96248848b2bf33ce479e9102898722bc2615575854e5744736c2db033e217401e863303f61a9c19486c727763cf4736485d807a18cc0fd94c92e7a21748b454c98d4e1b1c79d93ba90bb491442e8894a8871244363833c83f7067c0fd8065296a067c0fd935705b657e4ba194c9007a0a9caa08f37095e22ac407956f22cd4f6e354972483f7067c25581fb11d30bd4ae5888389ba5d8a0fdd443054e23a40cf803d093e3ccc79a81fb23c24f6c92d95cb018e01bc8ea819d220613d487682710ac24a4c44191aca7b73cd4799819f007a0b6c17682f11bb60ddcaba82bd235a616c876815f27b555d60cf8f351e660bb41788ddb04e2122c31a803d06821a9c9dd8e6d8bea39b20fdc81103f65e042fa987091d30a9ca21819f007a18cc354957524b6572c063802100de01b40ce81a730160af4c0d875f30ea436c27b88e8b0373bbc775981ab0171eac0cf9443054e55d440880c7034e1e9c92d806f002a572c01e95030bea12ac9bb8e8f04e2376c790878909ba3452abac03d2a0617d40cf87ab093e0bc4c0581fb0f4e61e4354987f2aea030ac3fc7ab26ee576c196832b11fa342c6a187b91a8155d616d819d1cda1aa43198f131e423a1c9eb85612aea23ba0fdc2f105da566c0d485d5002a603c0fd8271064a3a3c6ed580b807a540c2fa819f301661e619495d0b0173914736572589f6602c9eb5443b1120a9c01e9725288600f424f86332a0617ec8ae80a309ee20a4410888111d6157cc3c85db308b1d64c295725854e067c01e967d21ee0674a219541807a127c31995030bf6458485898450145510e79b9816a8471584441c1571105506e3af9878a54f1584a10421d857a08720fdd59b035217544088e77002a008c037937705e25ef411e838d064e0ea40fd5293890e4a4a860d3f329013cee2fd91689e6f17ec8b34e73a5ba18cc2fd90c093930bac050464b9c16381c1c6419fb10e61ac153819f2e0a4eb4739820d060e00f432591ef1e7a3ce479b8f3b28363ef4a5a93d3311d192e2fa803d093e27243ac864b0ebe46b427f81730bb6258cc1a855f0a3e508a4e4c173009e4a9c4e49443235a3cd479995411f7652d49e9988caa83013c01e92dd12e64c2441481170a3e23ac9f380f3251e43b411586a72a814a9e027803d005a008ca5a94431f7625cc9539308939300f411d972504be510c4e48fbaa88713fc474c5db30fd067e0b99887054e61ac84c944320ee18d43af804f007a6224947987511d2411c45480cf1d664a14256819f0a3e228c07881e93069622635395d0a8870a9cc438e73807a121c15e817106ca39cc21487590776013c31a86590bea08fc01681ff01ee0a3c28f944310c150269e9940894db015c5365887b0d661a4153988731124eb2c47d88f1f79624639386a2b11f176c9ea5889807a17ec8b4914f01461d7c41488eb30f26222c43c2a7310e4eb2c46cfbb024a622e2ed81fcb10f05c424382a7007a127c2fd93090a3e) (q (ReplayFast.packedGroup 6 0x5d6426c8dd5053e3a7a260c2930d8a010c0a884c104e60d94a6f96ad2cea0cec1a096a9005a11dc9048475860a048431e961d1e850efe0c5829300c612ac14f916504e6508c741833d82a25c3a0c5c01303161b1419e83bf100e53621dfc293007a12ac0a8815309820d9447188ad012e0efc23a8f6e91c712bc403c5f516e5130614984b18f062dcc5b68e710c7e538c30b433d8316004c149803d093e3d8c19e930729b2028428f85f5104a271414f84b120bd0cf614984c10261062e0098063007a3ee484a818b04be33acb0d940523be20640a88153114e43ac25685690b9a4f720c5c06303165014a6c82130bea3a0c8b2418b8526018c0a8956f031509be2e6939683eb033c0cdc15f01dd004e009819b002644620cdc0632356063e36295d08027018c009819b04e609bc0fa8171031d07d60cd8273100d063e1498125090e07d40fe818f0d8a0cf422c83050a0e18f4a2795bd09b22b5c06f869c83370a4c47181710335238e02182931d423a9489d86c506760d0423b8483284a0484403838d041f094cb56419b824a121c6ec80950a0207f2009c01302a205c47bb9059280a536412f85f504263a0c87e40138026083c149803d11c6097c0cd8f772c36206440b88a7241a12bc2fa944f15a74fc489e419b8d8a121c19e9881049a2b4c1b28e7504e210a43b78453060a0f5431e961d03360bba569c6c5090e0cf4126827f0766622a471c6c5052637647bb956f100d083e362829320b2398473284871bb20cf4126813106ca39d4214876f08a60f549f991fe80270a4c03184ab1f724254009940529b2097c109942322c9004e031913b007a238c12f961b1032229c25784ad0bea147c569970522ca47ac10784ff0025238e03188e2929b0a7c76148e3852612aca11818a910f228c33c4845882203da3aec54d2c95144614f90b28a1f0a7c87f44c186ca054c8238475a3fe4bd43c1848d1e1d118e14f9150877f00f4ab7835584be586a0c7c06303170a7c8b24131853e417a07fc7830ced032e294858c8027127c02b80cb00fa206445380130a1e12b2065c05700fa20640099373026203fc0ad80cb1089061627f8561032e580a098c05726e601f40989546817b1e0c6f44063817a018c0c2935705e20bb416d92ef054e1304091803d013e010c0c58159014e20a4412880f115212bc92285f5031e09ccbde93790db60f3cc2d8eb31d0d063e02180650136192416b8ebf1d76554c49d952f03fe5fea0c5ceef1dd6546caf6914e817b061403192ef02465384a90810526ae0bc47508ea52a5d018e0c285111d3a02f415384c1007a127c3ae8159014e20a44108825104e203c90688af11524c6c25784ad00c60d5427c80612ad2485cb06964b031656740c782490e4218d4aa595370a9a4a440ef88e308c6221a1aac03d02b2029c410920b1052203c23a90db013a033c0b48eb30ad24bd4498976a80c70614288803d054e02f42608e9d0eba05640538825115212bc2fb8821115e20a444b88eb1cbe398c8438355212e1afcbdc850921321734234908d077e13d429b806286ab19ecbdc83548ebb00f483b91a529d2028c8638821241a4d2a288c0bd054e1304324803d095614440ac80a7104a22a4257963d007a0a9c05388251152491441081851d3e457426c894d0eb93a7e906803d29d255a4bfc90b08ebb010c252806b09b25aec04797631612185406b4511901a453a05ec2a7030a130409190592ace048c0c28e9d225a13e41398e9f1d46130488c82a7007a127c31a95f1014e20a44108825101e225c90688af110222a4b06964b0abe12b428880bd05b60ba489e86bf067e117c1df84af0e025e2c94843bf8eba0efc20340bd807a0a34c2d80bd0776429c0c19756abe3446401e815102ae429c2b48eb325ea1154451890d2492619489a5567a23200f4be284af115a20ac053815102ae429c2b492f51d66033c0218455121a06fc1bb8121297153f6021809129fa0252a64d4df06760d0422682cb2cb53d0e1c682ef067e3cde22886a09cdb11540df42ef85de39b2260c649030a130415382732965130615393ad030a3d0c977818326ae0bc416d803d02460a9ca7097430bf63cdc75d8ebf01464c244148821104e147c475880f115e4c6ca6495530a0e002c26c915d09ee1304a8f8151283a54baa70d357302243f2201c40306ee0dcca9754b3857a00f425594231d060544c234f43a96606141398f42a9670614153803d29c261a440680a3275a4c2441488210a3e18d4475920d2992544c79b850709b24574a7484f92ad252cc858818309da55060b39406aa2700f4c3154e1854e048cbe293ac95b7011413994df1d065ab4a8d85eb15b5537e1a68351046d517e0909424a6974bd40c19568a47b1364b634e6d85e60e3256dc6d10c2106167368185007a2b6c153923d1f3605640538829104a225c45484ad0a3e3e6cbdc94e11f7a3dbc3af846926413a5602783411d2a596c24b8363046e59a4016858101dd48f6324818504ce2b6c1538e6d1c0e382c15e803d095605fca11827104d654547b78153014e20944548f45895e12b42fa851f15a53d0e1538f449cdb06140918f7695b706141538f63007a048c0c28f77014620849058829101e4c2428f93ad0bea099c5698f9b02b211d40ca8f6e95a7013c15e836502fe544a42bc5cd1f55) (ReplayFast.packedGroup 6 0x232c429883f1052169c10d97df27821e242fa919d236a11d48dc4277a6ae4bbc17695328183100c021808900ca2fd45bc80c1249e09dca379842a54f486495353798076591a953c32520360c949ab92ef05b60bb4178952f2a6639dc27b84a122ae43448dd863b04020a7c95348d591ca1952421c84311a92bce2a98af2a5fb18ecbc7942ca433011c26d9606a2a30a841538fee9e3b27c410a8a069bf71b943c24ced99da32c410a8d2e95b704242a24887840237ea2d2c2bb057245321a5c2c31e390c961929521025204841a588d915b50c9619288871d763afc2d288cda6ae4bbcb5a82f12af9221ec089356864b16949ab92ef2d6a0bc41928f2b1e5e55f22d2c5a526ae0b6c1a595ed1fe91696192834b206904e629b81890b4a15840aa88cb119a20f44598887027123a615288e89e8b4eac09b4325831e0c92778ce1b1c320e3274ac4a909d619d490c867297030114a6f432589562e041398324970358141a59391170204a456dc0651c6a38dc9ec494d919e218a288d01102aa3f8a1a5c34b26ae2de419695d08a1f19d433c863f0c2d10be2e395fc869712ac9ab82f105da4bbc03191510526010c74a834b04e62b6ca6f8ef126f10d2e74a915105264d5c17892ef00c600f42318ea90a1e25340bf952f170239dc0d6941d06560cb4288851f0a12054c256857f114a10bc90583bb06960a7c8b14e95a2a20a4cbdc84ab26ae0bc416d92ef007a1b1491f890d064a548413981051d2a06ec7a28b6d2d5a3acc455863103fe0eecab55151af724d5c17882ed25de4bf48a8952104e6041409494b325460f3c75981bb0ac6173496998532a361b643c2515181125ee49ab82f105da4bbcba1915102fe4e5c082812925461e8ca2085630b9a16e48cd8588a8834e5c977810522a205fc97e935705e2018c0dd8569027e3cbca975397a2a205fc9ab804305e24bbc9c8832d0a121734bee976f01e14546ba1935725fa5ee417882ed25de026c8a8810502524a8c1e787a31d6606ec2b185cd0b72614cb7b9396a2a3010c97e935705e20b6c9778063007a5d0c9c88277065a14242e697dd297205a42c185792492492c8a852fdaf7212ac9ab82db007a1b1491f832504e60b0474a8b6d1e8a5ab431888ab03fe5102192d2ef26ae0bc448697dd247e1b142588325020a04a40dd816925f90c96021939104ee0c94a5c94eb0b0203d2a7fc76d0efa199cbb35151a9fe4544c2d90b29de30a8c77854718dda1b84a385531892217740fe5513970254c2a7fc89523d53aa614f8ec09d4f3a9c754838c9bb300f49d188a7014212bc25681511bb1240e0bf890289630b0c0bf84b0a9d72dbcb948678a9c35bdc2dc54098ac6173ca04546d8222134aa27c105037550a63c1984ea8131ddcc2954058b6215029eec77b309d4ef63b896e0a5471b6c95152fd80ca15a497e53978e8e13cc3c293758daa191a97ec14d027e0f3c36d93d888c70a9c231529182e20d9421451f18a520344078413b826e04ec00684e5051d446e23485cb03b5432688d90c902b242a27a1c4ad1e1f147c675481b82e6206a776d5850299108621080f488c70a8c2314ec39cbe173441088a52d0d09c627f8a6c84d709c4135838c9d470cbc0cf4e9f8b9a6162731c06b09b2133a6ecc5f50a3e37a24e4c0d50299221e00494ae90bb216412b838c880f0dd46ec433d8cf239c419e858a82632d3419a8b82802700f40098131080e2174a61818f0d8a010c4868b73139200f405188871042482c4578e632c9614dc01e913529d2438a731d0db234a472c89681532fbd2176009803d29862172569c3bd1ba9217620381310026243425586c52ba22dcc01e80a32612208428f8461247e4ed490684a510ba398c1608ad30efa199c2c1857709e63a0e013801701ee50a40784e638cf22d5ca27877d25b61cbc5ae87b516b12b4e338863d1cc625cc08d8ad29ceb598426e485d807a44fc42e8fbc9cc713047dd4e5f8b9a47c26ecc3730609032e161817f0f062dcc5b684b11ce2190406596a29bab13842719374880f004c98481310a3e00f40518829112e20849058825115212bc2fa818f20b21b145b989c920ee411c0ac83bd2fbe4234a8687590eee101c234909899d7158c0b9979293933acc97a845516e60f3c45186410ce124362e6923e91c714dc3bcc5c50f1236f223ac2c30ef10efe276858c8263004c09884750086018c01e83bf2276028c410920d110e474ca7495692ff243aa443c4d9247a2d341998506877f018c7958f2f007a04941df84ad115a20ac05381513116201e092940928d90efe092851f2ba205cc2ed83bf066e07f2260c63b2a2511d60319094877f010c9de41318026018c01e90951f7225cc984851f022e046c2ab8559227605cc2ed9877176502cea7f80a080270a8c149803d002604c41df907701663e6c23a94d9014217d4410944f241a46b4bac84d92a96469223ac0431dd63bbc0a98475218e01540308eb325ea469422a84d92bd102ce7768293016600f4183805708ea5364a0285f50426513c4e491ac88eb1b1401e815102a6431c75992f50ad21154443890d0bea46a425792fd29d50efe09880632355062e27e8a6c82630a4c0c58043077e1b14098827306ca537cb56967506760d04b54802308ee11d4046413180260efc0c584ab098200f409880a11042))))) (q (q (q (ReplayFast.packedGroup 6 0x137cb3e90f72b9602fc87e81832162240426c84d50a02455c2b1926709e63fd4347826702a6616498386c92292213428f97cb2c5a453a480d0f70a0a16c4b2e42c5a2ba13dc8b382c50d7e452435d91690d4e13d48b081db22ca138c2b185cd267e06c485885431f0a499c7fa8901056600d4c3a87592866453a2a1c5cd0ac639dc04d93570d2a1a3c2dc85432b710b168ae84f52f0645820edc1db22ba13d427b978483b7486487e809b00e2076c8b084fb22ce53d4a009149058a15a485841dba43243f403880bf2162076cabcc5cd0ac61e0ca19c17f0b154ea62d68508a43348648ae967d22c213ec8b3930f8d6e574290cc4f509ee45848b3883f8baa2dd20c0c1db03023fd4c32809b001220fc41289c5261e45241629161013661940c08ff503b620fc41288a91d7e3aec9d48f852432455c256851f0f0654329d4c09b30ca06047fa81db107e20944e29578a61f02249c48f84858b076c0c08ff530ca026c0c482c52a0a000c41f8825104e22a498d93a922d2026c75f8ebb2a2217648ab94332c5920fe75f8ebb2bd654448ab42c583023fd4c328ebf1d7620fc9058827109657ac8ab921926ce3e120edc1811fea61948a782c522c2076c9659813261e5fa20edc2c522c206248a798652f7248fc8b485c308d2076c426883d2fbd0b162e6923f058a453c0c08ff530ca4b2cc0988272636453c8a48465038661a424c8b4a858b453c0c08ff530ca0a4cc09882124165fa41629160b0273afc75d95eb2c1e455c90c8f84afd36194bef42c583020b12a9ed4ff0b150b161498ff501363afc75d85cd0ac653fc2c3851f0a5e4c248ab4181b0ca604c0c0914f058a213441e885f00924934a9e829322920ef4bef95d52f0b4584bc2916696eb1adc28442c5a872453c097809b03860b148a48465077a61a424c894b16ea0f4c3aa97e8b0d31b0428485c30ba659248b05813825e02acb4b8015229e604493e9812b0cb05440aa8153229e5a5c7fa5863806a029a12ac2550bde18aac23c1872ad121160bf80cf108a3acac06c29530195f0e0448012a89313f429b94492c9556a63fa92e098870ec43848c418fee4b8261fc7c52f8509961ac95a904c923fe39085e311fd3086306978c87e730841f98c43187e0f6c6204c4387da0f846214d9db08e36746c787bd1b9136763dd87d31b39611e3e787cd0f6a364ab99c04f2e65041e08281070185610e3d68b8eb05b067c5da58258c7e17cabdfd7bf105d608e15384c0a607158ca1f930325f1606e25195b8b023496c22c80c2aea7015cba9580b8e164b8290dc4d7243504d69d193cb000e04d2bfdc2fd24b5066e021834d06a604940cd522d800a48b2920c04324815f263c1915eaf270d441a6804f04795c3e164970eaf1f05d4b4b578b85321302bb5c2991da55b7604d835106a61294b6e575782c655baba1c63d2b715c9629b8956ac070df41b896032e4a0b04140572586a20d34306823c8cff19fc799570f869e0d343c18179086123864708876919b026c466560d9c2e061cb064e6b85be39aab83c15328cd5b863d487fa9cd70b7473556d985320a5c71256c788ca252aabec37106fe0d341a9957cad0f11944fc4c5782362b8a5e4cbc9039a071462b4bc997da07245e45647869e0d345b5cb6b16ea0f945c7404d8132128c02692649d530ae4754563d869e0d4cc1655ff82fe57fab06c183069e0d4c70b8e190322053c2b78e30ab0b0dec1bf834f06a60524ac2813eac0f0a8c260560585822e02b01c351069a183411f4b8184e62e02b00c35106a6014401955ff8f060d22adac2f50c7a56d2afec1890ac25a52466c065119957c60b6956eabd305fc216528f8e664a3aacec2d5169155f609680eeaadf15a409f556d81e20ea407b556ba97a1df433c5567ae1a3092007c153001d50c62fa94310b0d2146428807eaa97212c0ec400fa41654a40079504a8ab033c1e59454aa8f054ca54c5612cf213ec050800f2951506e15d941aaa6f1504a99c6e52b3154bea28858caa4317b4314521d83be07641cc843b2439546e0bf858caa335474726838c85070a0cb5b861504755446251817f103e5244a0154eb806a52cea7c93caa5074a0cb565487875e04b2a37c5f52a2212baa20c0312f3613ca9cbc2a3014d1b0e3619396a7831e0c6ec53978eee19e233fc67f11294e46a7c80a6a5fb13dc29b975d0f1222d446785a2910f0a7444352a78ade06c40a54ef383623bca784c0cf28a9221e1de8886917322e4bae40c1806e03025fac00d052109de26e850481830bdc15c948681130224a8c84db018209da23ac2a5201d100ea5f80fe84ef019404d8277011209cc022951b064b537c16097aa84ef233490c408984ee022436e86d109b65e34bac861284ef0224060c3251e05022619280652e86026c23a8089119a3c22044c0c108ea0c94ba19219011246da060d21908ea0c94ba180c104ee499c80f4277ae860c948938403237e09dc21790d488eb11d4192809b00ca23349ab8bf524ce38a25fac2db1d6a00ec14f92fc919b128c023926490c713dc3c485c50a6e16a223ac8cd254e100c044832508ea48648d84475a54e022419284752432405a23ad2a7243209dc27d80c101120c9488f9155219a00ec2e38153031215849ab82db05da0bc4a89863b053e0804a16956d04be0cb44308863101e) (ReplayFast.packedGroup 6 0x127c0ed85db00b2417c162916102323ae475e882f106220cc41b93a3114e2714467985900264ffca05855f229214842a685571186168cb46873f0bc906060ed932b03024572133c28d103d076e162916100b2417c87e81910232076c2228f8483b743f414682672f86076a133d149058a458402c905f03220a34168826703b50b4608c882f27c5099e8a4828d013e4e8c13380a322ca0a4c9e092ca851b016482f82c522c204640c0915d09b213547c29157051a244487e428d80b2004c8a4905f00ae027c08c85db02e64f349d188a730b24b74b4684af09da0a4c96591650bea03fa0c0c05920be0b148b093fd116e20dcab48183032e032e97a90b080b30b148b0848f1f0a00d402c9157019643f40c084d522ba0174bae88b7012e01ec08b852f02e6176cc1a80f32e5607f20c0c0cb268643f2065c05922ae123c7c28035058a4584a13915d09aa016eb2e807124c2141c87b925b0222527caf0405980b643f42478f85006a0b148b0805900e2509c8ae405980b2016c87e8159229e054c8588eb3077615a4a2a8151091e3e1401a809b013e3afc75d925b05b6032ca009149053252544148821101e0a34272863105a213cca7193368197060402c805b21fa05648a7815321623acc25582c522c23afc75d91672936516cbdc91690b921e245da8063173e459428080ca8303016402d90fd02a642c497a81ad1d660eec2478f85006a3afc75d8375018a01bc9ec9167229218ec16f8299087e525202dc05902a212ac24f848f1f0a0b148b081191d7e3aec46285db268642c42b08157229e137474b95cb21ee604402d80c505da459ca55914880b74fcc881848503f90166af588212416127c2478f85006a0b148b0811925d201642e192c52162139c02d90fd02e62c2c2c485570a92159456f91f71619016e2e192c521620b148b09505030257ba02cd5eb104e4c6c41289c5091e3e1416291611d723af495d85db0bb243f48b497bb266a046c9b4805b00b211b490e52bb891e3e1497495eb104e4c6c410920b006a0b148b092c521624f1487e92bb2a0a45240c0806322c94ba628f930ca5770b148b092c521625924c2a92bb229d4b162b481690b1148a634b82592a41123e9778ebf1d764d5c16291612452170c2e385c521fa45a40d18b7927aa09342475229858a458475f8ebb25de02249ab8065008648a426c915d0a6e488c4ab91493022026c5d385db0bb243f4bee91692a4e00cc23690b104a62e1ca8a83ad2a25137e2b9945489af4b1426b806b2b16137a2f2c4ad095e148c2f288baa43352bca239786908b2114bc452038eee53128bbc2b305ba60727fac56f013a5982779d3271f093a7e2b1933a90170264a1c817d2a790b1608c82c522ce499c7fa863b24063e1401a92191de6486474f91572d1e13548ae84a124ce3fd49018f85006a0b148b392e922ca028c4108825115e55ec4e2880b0abe0bdc29a90fd0baa45da974d21924ce3fd49018f85006a028c9018f851d3e455cb4784d522ba01749338ff5006a0b148b38821104a22bc4e2880b05ee45c403d85510aa643f42ea850917462ecc3609764a433499c7fa82a7053245944869148a4073a7c3f091569de7618482f4e9fa4ce3fd42e68e9f2292018c91f91649d3f158c9338ff50b9a61644178e9f216200f4162916705be0a64c2d9309229e147c49e4e9f858a459c08c8f3125ea5e7c82f493d8b9a582a49cc4db2d95245e00a807528b212e23f0c4db2d1d0bae410920d283e0baa2fcc0bf03623bcc037949b018d0b16162914907831afcbc142d182324594169863512722202162c2c521fa0f042b1830702323afc75d85f902ee4ba49dc9645132e417c7c2875929fe0b7402b916505a202e43bd882f22d21cccbf945f9858a43f41e08563060e3fd414c85f9229e0b3c49d84f32e8618c432291650fc245a42eb940f07a2480c85847e1a29e1eac3af86af16b64a745ab803d257a500c8ab45f9858a43f41e085d10ac60c1c75f8ebb02f2265c2c487830ef61dc43c0916505a645a499b86af16ae13cc34686432a8a144c2dc43c1860e02647fa8299126e0b4cb7c82ce858b158c16291570b9a5e0c35386b722ca0f042fbd2671fe90f0601e968d056620a4c2988eb2fa50b161e0905f058a0b6c92d80651f0a031c9c385cd22d211b42e5811b1712123457842c589460b14adc93870b9a5e0c8b4868f09c7172c5b243c189460b14adc86432e86459408c83c11226245c02b915d09be3e121e0c2dd053620d443797a1270e45a2162c1c3060e026c04e905f21620b740c3893d0fc224ca133c2b3014600f40edc81f22ad04660ed811920be13f4b479160840711b4a2241db8232417c27c915d09fa458426c84d51f0a455c02b803903b63fd40b790fd2712206445384ad0a3e158c2e697da83b7076c87e811920be13e48ae84d522ae004c8a484fd22c25e6467541db8232417c27c915d09b23e1426a91570072015c27e91612712047640c85631d3d0466162807124b6099c8b084fb22ce0b14038921903b645949338ff504ce458427d916705ea452415982db058a138c75c8ebd09b213547c29157006a4b749d69309105220942fc85f70a42203c4e29553051a002c10183bb00f63acc08c811d078242c290cd6310a0d137e962942b2879099ebc182c500e212940ed91650136)) (q (ReplayFast.packedGroup 6 0x2c22604d0d1233e448c83f85eb18115f7e97097270fee163a288d7df0a223f4abefd7df218e056485357df82ae054c88c57dba1a2467c0ab901aaf3f1c9439387faadff31fc64187b5190956c6044812caa4f0ef4604c187181153868cf901b0bd60a8c611528198b631141f48c269ddb19d473895b08293113c0a44c738b1e4af42b38588942316fc60591a892f325e45088a5707ce26ca636c81f0b1e1fbc95e86692dfd319623e96569823021454b451d8a3a1d5c3774c0d8e4e1144aba4aa5889a1ca412c9574829305240db4a9783e604b24fecfd502aa3f921ffc2a520190bb69d8858884bb312462787b718a505267768148828f31dc62583e9185905161d4844b028a5e7c94c414588960ea41a680e1181a0f3c36d8145278e12320a2c147255e0ea422583cf2546304424980e1181a49f40a280e5282a0d3436d826b0ea61b8c9c6965b2502097417683350d7a5adc9e842ed8d42189a0a3c3a908960f3c9518c1109261d4c9c688a301c230340a3965b25024abc074832704ae0cbc1769773037e19d4a7087f70b6231941ff8a97154a152c56a43ff92d231b44fe8a9307fe193c8d54c6d8a96255a632c9a51346152c4d84c1183ce07b4606c44b181a501c93e4c0d89d2549a605cc0b181a31942d08c72981b16742cc8c6c98173034605859718215f2e03780c2af8b036407280e92ee65bd44a996f72f4315244ab579f8da60f3abc3d787055e0aec8c65787a0060ac48175281840a4a02bc2c3a9069a0e34127824b2ee70394bb956e5849e5b92bb4c8bf0de61cf4aa5c2a10ec5111e3a1911105be111a838c18725e2552a34cc4ed0b8241c434c845b0ba61e8abb3c64509e5062e0c8818aae9314bcbed57319cbe205a98bc5cd0ac606a4bc188112db64c5cae3950c9d87158c76155b580264042a60c03929824b7206fc63d018a0bd4ada8ad7018e1a8406f8670adf31cbc92b87070ce13fb61158fecadcb092c01946f58dea1cb2b4ed22320c614fc28c814ead331d343d0569182fe02f2966c5630eee564c2c5851f25995a2635b8502a487026c9215675a1ee030c0368544acc7402c22e81b9037e4944085814cac630ec4200544ba7fa512c922542f8c7650ba09cc4f5027158462e38561031213d4bb4921911960024bfa560b894a128c26e45eb877a4342105c5eb0415580e2d89222a15346ac1de90a8abdf5f1489d55cdab9a03d2653d5cb05da3a5c87b82f50b6216b426995212cc1327e6528c9f0d02329aaf0c1050b6606ea9b2d36524b542860c8818721c5414685090508997418c01984cb02261512ac5c7f10a11556e47c8926aa8b01e4096553f842a0162a9ec6c70e6d549e93e83cf019e15cc9f154bd87020dcc13c452b8a5614cca5e55178eda197c3be9766a59b054498652958baa06a473b80c70a124a5496693129cdb158ca01852f094624f4a8694a30e1e1d1c331878480e74bd4759816900e639b2a87c1532a1d544eb2b944eaa1f4bc4410965eaa1306240a992b32cbd53fe01a9426a9e3113c24a54d380c253c2a2ec5c72bf94b969a9981a8a2f616440c45158a2e14540a652cd8dca15ac1c985bca52b16ec2df856d07253fb61d397289e7747b479d91c49fd7113c0f581be9aeb116ca2e4ab78f7a372a553c3fb07d235d254cc6f925ca55324e5c471259a55324dfc9bf156e2a642d089c0937f26fc55385991395326e94a8fea992332446918c930b4234d2648cfed1922165c64d4fed8b3216746964d7787b60fd41f68d7688c746ac23182a11fd953162518603294d214608d8850a95b3e6ca55c26100b152862fd8058a2d30a8c8b441818f720602a4fc0532c053a562518e94a9231284c194e4b857a59d26dace451c95235e46b8db4a8ab1284a50525d89fe4972a23c2952dc950f61d895a8a81f033ca9f540b8ad654229a0c1ab26814fee0339688a7cf0e84b98491182222442086c10d2a2d4f3e27c93ce91e713ec47953e3813a543a9e6c4a329214f16164969ca7835ef4b4c53b989da551299fc29b27f54cee3a684f2a60f5904b8f80c699130bec64452ffa56257aa974c4dd2d1d4b2e2b480510a5e4bd493b81e927cd4aee00497baa4f300f4a74521d8b8a158497e5211818a57646ed5175894255ea8b4c2a7053245d28b3c001000a48428b2c0372d2145863748612a2bb1a7494f9250a2af22c445b93a3012e20dcb7195f6a29f0a4c9844dd1802a374425b514988da46ba87ec6332c2142c6414880f2959417e92b976526c13e1626a93429de714bc75fc0512d013af627f955a888b00d42224ebb88da046cb314973806a0a9c4b94eb9854e6182069c6692a5901ce03980d3099e04449424dd1899a5864a284b0d82c615a42ed92f529a63aca488c5b128a118e615986388e7f0e0c17d45f7a5de0194ba445e58e960f522d1d1c122fa1abc8e244e591fa03ba247d2ff2c9510fe0cb944887271a5422d87a285a30e4c13242c58046006c0484267b0220bf20edcbc3058a49e40ed8266858b1ed43de87af1b350a3637491f683b71f3c3dc81da84cf1ed43d68d9683b71f146e841818f5a1edc6c8417b86fe1bb42a0411986560eb4c0040cb865a600a02cc0590bed02de0bd969680b3016401e80351de6455a02cc05920be04640c08f8500ae076c05b8183058a45849fc80ca83b706047c2826722ae) (q (ReplayFast.packedGroup 6 0x3a421a955f028e2c5c32686811592249c47c86b0828f31446428c3d18c631dc63f8c830e861c04340878d124a242cb9b8c1d025a022c62d408596ee038417689af181a04c40a280850bea051c60583e90b3a07cc4fe84990cf21eac22386b30ca245a480346b3986a30bc3408ac90c9a556c359459d81d2163a223cc51050a30ca1f4c145135e0bb45bb80e1026230340428147052e0bb40708b00828f03a48b9814707d230cc6148c351846307c618873d0f5a111c48a920087d30fa48b94481a2e60a6c8d54147a2e617d41d4870d16020a6c8d595a90cf102165bb80e105da26bc6068131028a02148b981470e1a5c2c240822f287a0fa460f8c13062230ba0a3d17301d20ea40a38481989630ec1428c2c828f2dbc117814707d30a648084147986630a461a8c23183e30c460986fd0f5a111c4839736810b038417682c5028a03a40a39803010a07cc24089a911fa15541f4408587522dbc11480e9028a0bb40708979058a0e1460683a9025a1674042928087d3313c64183e91861302e61b8c3d07d2307a604c6f70dfa320a5c9c55516292dde070926e9623320c635854b18c526a662489a918e128468d58297200d1666070859893fb07ccbf74599828a0b14227973e85db0b14227814502a25cfc1d480e9026230344d782ed03e612643fc87f10b32054416283c32cad16660a883bf0d4227f4a35955f0ce90bb60a882c5089e26bc6068131028a03a417684992e7e16642c795a30eee1fbc35089fd85aa1d2450882a516222ddc4fe8fcb02b2427a5bbcfd702b242aa588c2a502aa055c7ed89fd1fcd28468b9829b13fa432c88e8153202927f635593ea936713bc2c4474993fa46aa2cec36b01b203941a69773306213a427596f70a3916660a882ed07520f0c096459780165082176c9af058a0e14227848105d91326bf985991656165c58f42ed82a203a41d4834d0b1e1c4cb9484c9040e0bb2264c0e9018e049426493448b3316642ce8bae89930ea40a880e90b1e5ca43898b772b4623f41a684ef0e9215949d897730f0a5a8c2f9807709922e5c5c9855517350b161d48131092655d40a281e703da5cfc0f987250e56125460680e9058a26cc933858f0eee389c16a91691b4526ce743980f02ae26cc39592670b1e1ddc71d8e2305aa0ac464849b3a4ce38ca162d80f0e4a1cac16249af981a04c407483a9089a2a94c00849303e607b417e858f2b461fbc34e49ab806a2696151985a88c7079c165c44f03750b162318c0b14220ef47404269811213720a4c1e7029104c609882cb0a020ea413480e916de4d8406c80e124de53f41628145134a5cb4165832f066a0ea413480e916de4d84070926f29fa0b140a2923f018e538458880132fd126a61f48c2a85970ea413480e916de4d8406c80e124de53f4162814505962696248812d011205240448c092f8631b4ada49a380ea5f8a165c3a904d203a45b793612e565c2c070926f058a0b2c4d289a1134611f4b2b89a7a38a5f0c81c49a588a2268ec3e965a93435bfc3e087ad19010b2e134970b01c20b1458a4269858a038413488fd13420b2c58a49a181c20b140748b0a88ff03640728327089a58aa165c55505960b140708b0e88c7311c627855518910b2e13488fd075203a416280e106d6268c09881f3152e3044045892f2ee614042314269875203a416280e106d6268c10680d901ca04c41838491025a01e404580852e1a269416587f90fe2118c0198993135626cc1d093e7258209a2231c0e501d2089c10294c90e565952165c9a5075203a416280e106d6268c0988491025a02140a280d90112052423f926f069a2684bb98227040a0b2c3958462934326842aa89a6934b04c41d48491025a0214b8680e9058a03841b589a3134a0ea41b589a3069a31844d78c6f2ee615241028c690e560b2a4d2c13107521244096808508fe036407280e1058a05143fb87f90fe226bc6278c832ee6089c618962b07d23bba4d1c9a32dee26942a58549136231044d44463981a118c5084c6d98da3f8aa7ec14507520364070973f03ce56c40a44b098d8e1422162c2c5028a3aca162cb0902a253f458482c50262144423e80e501b20494b0595272c563bbc74381571c6d58ae1d495752f0a615c19d55278a2207cc248815101d231cc19b832f0a2207cc07281e708fa2c240a880e926c2031cbed80131c6e55d4997972b0b1d428e0ac8157214553f607280a8a65f081411d4b7789d216224fed0c913f92c2619a987d16122ddc0a880e90752163c54b83c30a212dde0a880e9265d2c260a28eb302a20ea4b9482bf0a210b1607484ef013a0264bfa81510b1104c60a294fd01c20b1422f8b0902620f9c5bb4c6d9f8e549c7e94463981a55d4395980f1e4238dc1518c90858b118c07094fd01d20b14b1581f318d958ae1d48463028a53f494c80e1057e0cd436286c720225cb4b15973f1d7314445804c6589fe18cc75c42c58752118ca7e833525320cdc9e88205058a3bbc63295749bd356d48cf44638e2e03a438994fd066a0514070836b1d66499c6f4858f03e6144423158039852311c1f48c628ec35c5c3b057f583e61442bf4cbf1203553f6bf4850a984f53f40964463a502118c61357e9a4ce07cc07080d9028a0ea4096808902925cfcbf454fda49e53f2bf9cbb5174e168459057e98a22) (ReplayFast.packedGroup 6 0x105cb868b148327021420b83a903e60f9c0c98149089a126c0748223132a264c60b854b18321cac23f4223810a106420b970d03e603a411183a907ce064c0a480bd0816090c6288c7f05da268464297370e02241a176d5dd1621090e0428419082e5c340f980e904460ea41f3844d09360c1c0a48aa5082a102c1eb834d05da1c9c60695dd05de090c3d1873907421f0462f854b18cd0e861d0830707ae5cdc487890910b622fcaa5826285db0e8411189a12e6e1ac4487890910b622fc3598c7b048e5da41314193810a105c58180bd010a105c2058192858b021420a85010675088e60486f318c5064e1428b04817b021420a8417017a2c020a4c44d065e126a05ec085082a10645ad970d010a10545ac8085082a102c5a480bd058a021420a8b2d0e7a0d1c38e86fd010a10541eb83a102921104115888d112224740c987ad04463034aee82431072040469385011a25088e04284151a86140468a41498dfa021420a83d704460bb40a48b5c85db224448e81930f5a2d72111c3e7010a10541f48b1882931cf43d69201122a444423d8c970a02323205ec0e92e1a021420a840b195e347467b83a10e7a052469087ad0179052607480850816105467b83472e1a347438e83e707ae3034aee83e90486345c64784410456040440440bd83e603a4042840b082a33dc39e970d1a3a1bcc1f3841707ae0ea40c9891525e608ac0968c8f01b2088c05e96ab02910b16074970d010a1054205864d058a32bc68e8cf727ce1bcc3e0971703250b1604283d7081610541f3864d0dfa0b14aee83e908861f0417693e7121222fc0c9854b19f10bb665582ed190d110e37e970d0106021420a840b07ae33fc69483470e7a1c8c2868c990456223444888990d9e24742f087670c921c5c1b28525095618621f4c4510b661e9426f8462858b1bf4b868085082a102c1eb83e919fe351c3d7844312461a0433e82c487d31f041f4891b122a242c979911127ce32e4655873b08f608ac643464d8d4e03a4b868085082a102c20c8cb71a8a347c68083a10dee1d8c6a487b50c9a241c3964763810a106407484151a3e5c346a295dd0a9634aa386c4430cfa573c49495c88c9b4bcc888864c8e031d0c2219111050a1e3461e867d154a31f2359c73d0c9e1d8c60486f318c11ac66118c4d18a2314c6238c4f0c9e1cec60487631236242c9f38c150bde3112326c08508320f5c22187430456573cb88878d025e16442318c9f194a2a9433e8ca28bdf022c54b447bab9e5c44097859108c50fa637e83e887cf02141b287f908f607cc07480830e2e105420b841907520efc09696fb07ce1b7430943e7810a106420b832306ca036407280830e2e0ea41f386128b7f12dc30b451dadee14722cecfcb053e42b22ccc4510f49147625184a91dda1862264c477184d051eb9f8f0902924ecc2748146886b0a6c64d43e98326480439d8d0285db1cf4115962103250b166718aa51a7d02f622780bd036d020e06c80828447113c7f580bd8112126a041c223010a105c20c80830b9a47dc28c952e8107021420a82ed017a106411180e90752020c1c287292c9e07cc2ec96bb09365e240448ea51e0638dc7438f1324f23992041c22301d2021420b8419010611443f285cd24a21632041c08506d2020a05ec0412c75020e0428419082e088c0f980e906460bb4b2783bf0b8602f420a840b0752045c1a682c50952020c0728eb328725f7c1f3844f089a13cc2b1843525de01ac1f444478532326a1f4c05907d213242238058886b12a401980c90bde134c02c843507d1111e40684468993448c8dd91b32ac241fa21ac435224646ec8d990d120fe054ca69443580b210d4223d0eb23be542489d4435854e17ec68d8d390a9634921f4d035248e406a1f3c4a9069a55d49e382090065020e37184a90dd201149e08083064713bc2c642ed844607cca6e42c5a762147212bc2eb2795088e042841708321672041c0450106088a05ec085082a105c07480bc849f0e24729414780de0e041c48146831b13ac33b41478136216492d4145807a04c6a4a82990645021609883a9010a0e0424981f3028a03a4125824f01ca0364b86814700665bd44b3855512a1051e01597c4828b0ea409880850702124c0f681e703e612540a280e9069a051c17697290fb6081407280d92e7e06348b98ceb04ae132422396f700ea10d212bd0bb02ae499c801418d8702124c0f381ed040a12543f787eb0fb607cc1c4825707d210d4a768447058a06342df42c5858a2b6c8d483e702de5c046d144478b222b6c2644435936600ca1f4c965127e0c4449a425787020e2412b89912dea21644a983c58aaa25a2176c3a9026202141c0849303da07cc2ce42c596622dec1888b60845711041e2419387d65ce20a3d70d026202141d48381092607b40f980e9028e2c3a0c6d3130ad616f2042c3a9010a1c4c0c687eb25c1063609880850326063407082ed01d22c3c2aa8b0a832707cc3f88498831b0bb40708c6f05da0384074814797262c2a042c08501c21672042c0850b32038417682c5089e26bc6068131028a07cc4fe84990f561fdc58183a901d210d4aaf81470326312c6078c7918ba31d4604818d183608aca5e808b18b1064e1f48b12831b0d1c38e824507425cdc483911110fa1e3cae4818d03260b7c84f43e98752)))) (q (q (ReplayFast.packedGroup 6 0x4c71c43bf8286013477f830380c638d2163c1430d8a01340a386a7058e0df41bd837106fe3cac77f864b1c6a39cc02c42c782861b14363837b0dce04c43d1805109461b64375861306fa0dec1bf84b926da140426a919b00ee36dc2dc9265013a07044df8f1e809b050c37586d906fa0dfc163804d00ee236426a92630d8a184a163ceff02861b1416381470d4e00fcbe08f2a858f050c46c8058858b014c1f483331d1d051e0988f32828704c4799837b02620b141be830306f604c4162837d09923b4c0a1837106fa0a0416383bf02861b0479c837b0dce04c40a186c10f463b4c0a38058858f0b1cbde431d8f1214dc5d741439e560b141bd813106fa0bf476f93570dce1bac32381431da6026c1b8837f26ca157c2b484f71d1a37ac7788e7b063a4fd227bc143058a0dec098837d05fa031c37386eb0c8e026c9b284f70ad20dfc2b181bb24b6005476f93571da60d341a9851d03ce03ba28ec6350a3a452c364451d869e0d3416a83f31be638948d48ee527ea524441044f786f615a41bf856302e606ea0a1c2c5013604c437586e706fa0dec17e864726ca3cac162837b02620df417e80c724b6005405581430abe0b141bd813106fa0bf492d80150156031c0a881831dbe3b4c7998f111d0a128427b954e89930bf49ab446389aa5b7a181c0152ff50b161628ed2858f19aca6f42c5858e0b12176d2dd240a231a163c1310dc10b1617681310d4e0df41bd837106fe118c18186c11e6639843258f2b05c613fca0f80572b1a20bc41a83bf27461ccc437832125ba38d4162804b0bea537c32d9233058e0f7c775430388c604c428e850106fa0dec18186a70db20dc41bf8f331cc2192c9708f390992015c31d8b6516ce1edcb5e451d82620dec1be830309922d8a231d6bb08c604c47998e611e22016423bd447101e20d499c446385da0df41bd813106060dc4022846329be19ac23b8f331cc25eac77582e309b612dc28e850f2d82124a28ec34f069a2d7c1ec8b608a1f0d3c1a68d4d1aa60f941f18d610b0a30e2132c34f069a14741cc82651aa2355c6b98d7107b21be4287426587320d3c1a685251ade35546a7824707be1bfc1324525869e0d343e28c3f235e0f7c6a5451d997632fc61f8cc08a1f091c132447785da118c02294df0cd617d435382c71cc23cac23b8e3485db04c4353837d06e2097c37082812d760bb2264ce6b1db60ba472742ed9da63ccc73082ed1e2111fe17184ff2b1911ee3d687b11ac9118e02297bc87cf0d341a99240863b45d441042ed80c213e4171958c84070e5c54c414782621a9c1be837b05be511c17e8ca91986492c336886919821ecc18e41318d6e1afc09841458bf63bfa098c6bb02623b4cb6b86d90dce1e14183837106f6125479c81471dd504c635f8ed305da1aec35b81450d4e3cac1f3847b04be080c09882dd063e21ac43493a310be483423141319cde391c2368131007a4c9c72c447b8d6e0bb423d80452f56136c29784b6840738f470b8e1d2c1a080a23dc0590d4e051435b82ed1e561b6437586132f1a38d47308eff0bf611da1f3c34d06a6010c092817301dd0bb635d86b7028a1a9c1f382ed1e5511de91088e511da4834925882b08c7459cb4642ed9cc20bb471a93f5105220844758635241a195c3ac8f390ebe3bacaf88e8527f23c7c221c5cd0ac650ca1f4c0532f7905160a283e78d7e3b4a0a2c6b7060e0df41b883e70886051414097ab07d1051622183e70db20dc435d92e1060e026c353806526ae499434a893b12e225a416997ab1e7238d477f825f0f720512221c6d90dd60f9c308830706fa0dc41a68443008a09ec1698b2d16aa54fc5a344438db21bac1f386111e560dc41be830705021a9c7038e351dfe4b7431a882911d63ba4bc9805887cf0dc4183837d119a0a041f3805307d10f9e4668f2b088618d41f3444386e20df4183828106a20d3411e83e9877e0b4c59643e7919a1a9c2fa8e072b1e38d21dfd4ab05db0df41bd837106fe192a162c04b2f79088e16e888a83272dc41ec8b7e828f119cb2340e58b6e117408887a50dca151a06cc69f0f4502f614d82a71ffd02de4fd8a030aaa2832042c0e9010a105c20c858f03e60ea404183e7016e08bc05e85ef0a0d02f619b849b070209ea05bc085082e102c1d4834d077e039406c82c50a02051c1d480850832105c07483e701ca0fa405b83650816020c1118193017a1c5c25b84430c2e07cc24d844f07021ba42c6856323ee01641768b1d026635fc2a58d8085db0bb4155859c888707cc16283a9010a0d3426442c5875202140f980e907ce0efc0a480e506ca020c38b83850dba126c16285be87d30efc0748083010a03941b28501096e12721dfc0830e2e021420a841907520d941df8a9707d2110626d849c87d319d426d85e90c2d0efe07280e9096e02141b280830e2e105420c83a18a1e1272177c7ad16850bb67e48ef1052a11dc7e54243877e5bea111c223017a5c34042840b16ce0a145be4223ae1a021420c8bbf05da0f9c0f98aa5032602f4b868085082e102c12182230c9e0f5c3938eb11e825a5c71f815317822edc3868b7c85db0ea41f381f302925c345dc4243ae1a1ebc11187271781088e1d483e703e6113424d814901d25c340418717010a105420c834d01ca03641b2851d12ce58aa0c9c193010a) (q (ReplayFast.packedGroup 6 0x4c0c2c349238ede19d248ac63505421952487c76f059206323b9c2c92e651da63b48773266d1dfe16f8a208edf1dbc3bf93369213098401b86b291f31d1c97b48d987020dcc14048d5807a1e0cb7d86710526530a2dac5b52d05098e122830f04c523361ea842c918718f435b96f8917f4b8cae8964511330054448c32924b522362b7814a90d3135402d48398566231c47288ed241a20ac91a80012d1920260b4856925ea503c0df47f7ab2e51aa39ec73d04551f963d8829723551ec614982991fca0a5487f804b2c751e3e068804f02fe0d9429480f68ecf15ac279476382da5e24386c4ed29c6548a385c5cf25991c0635d93b48d9f00f436746edb02206ea375c6b708c11b7629394c480eb01d431292608d9f5c24b0a46b380ae586c41692348d6318f435c8b6c8d030ae496e467f8a5a4d52326c1bb08ba1a8c35085ed0c5514ae306852b28c1037e362923f05ea572c06f464b91ea4f5a309c299245a525202dc90100b517be57f8b1306362c1a2f0c3450876487c1ac45bf88b61d14add928d2e861e122cec365009e5f3a2a3c4592d610d6637f83f106b11496385977e8a3b1f6c287c4190929044e089962689ef10643f5849488c75a6496d867488130a5caea430389b2140a132c5c525f905160d48145060607ac769837d06f60dc41bf834f025a09949338e391c3a046c2318eb31de210241de8e25058657fa231c04d2f0510261b8837b06fe0df47788e1d069e06ec7188189179909960a281eb24ce37820a3c6710582185a0a2c30303d63b4c1be837b06e20dfc0a38e0d0026026c0d4812d1d4e046c57582650289051e0a3840908c6005c27b826583d6030476984dd194e099227bc0131da5118e91f8ed2881307ac026837106fe1024149846309ee5edc09681ef0a1113de01e985088c707ac026837106fe0d341a98462881307ac026837106fe0d341a9840908c703bcae8812c88133b4c0f5837106fe1024bdb812d03de48fa204c04d0b02161419e4303a4ce0c0c76943e98c6613fc4614343853e13020f5c0c11dfe3b4cbe181ea81830134ba280c103d6128c1be837b06e20dfc028864b00b200d4a4f8f2b0686026cb6e92651e2201540d482a71d424e249d283e88687030402c949f1e5607ac1b8837d06fe0dec32580351bba0d0c730814709aa3c4441193ce8183030476942c7858e06440c4963d1c850b1e72d81872c7a39fa060c04d2eb607ac060837106fa0dfc1bd864b0076128c02686ed00ee3c4416393132f023c7c29b89552c010b1e7308ea1058e0efeb9894da858f3a84a7f8f1e818308340f5804d0dd61b641be837b06e21bb41bf834d2eb614249898f110c56192c13f8735077e06a40968ea10182046c1638f2b15ce2bd457180df042219fa1f4d86302a653fc0a88e8526b63c7a1dfc05d009a218445994af2f063c7a1a8d20f2ea50cb690693f8864b054c0c38afc858f2edc5798ba884cb0dfc038940128e107ae9338e3483530134ae84147809a141a0a2c04d0a11050e0f580c2809b050c769804d052a01640a280ad02860134bb58e34828b05140a1804d05260df41b8828104c905160a1804d05265dacb5a8e34828701343629267028605141508e38828b01343628143041a3aa20a1d2670d8a0134149834f069a050c7608e3904ca0cdc15181a92355050e0a292670d8a0134149814704ca0cdc0a1804d05260d3c1a681a982fe10a20a2d2670d8a0134149834f069a06a4132833708560a9c0a242658dd61b641a8834d046e08e402986108353499c0268147854e387a0a2c2a51c49013602684f682871b9c36c86c50d8e1e12098c5d103524c2a026c649009a026c0a3814302621bac37382650652572c36392671e723c4471a84a1028a0af43238eeb26ca506c2af957b11c905161b8837d06fe0dec0a1804d0112499c3258e35006a1b1c79c8147058e0514a818efe858f1924132926700b21b6437586131c6a01340a183292b963c443638f3906e20df41bf837b0112192c92d80150dce04c43d1814726da12e48cd850101823a8440888e31e3d099602681310dc2051c319864901361a9c37586e70db209942fa86110946118c32384f30abe3c44250957b11a909961b886d902861b1c970804d01120df41a6840904fe0b1c1328f38858f34e465a953f19dd09960a1804d01120df41b8834d081209fc1bd86e702621b1c3d182651a7a33cca9f8cb884cb050c026808906fa0dc41a6840904fe051c3c487b7069a016478f85cd19d901360a3814302621bac37386d906f60dc402686c50d8e1b843d192e104ca2e04b5a86132f1a0fa479c81451a6e34f469c86830f72337c1978d0884cb050c3628f2b028e09941748e6084cb050c19983350652013409886e106f61b9c36387a30d8a01e4163820d008a0af419284db096e1b64373878506e24b8477582650a1d0b1e37586d90c265e341638145828a0162163c3710db24b846ad8d6b1ada1ee479c42c597ee4b72026c04d028e050c09886e70db20dec1b8834f069a1b1436387a325c20b1c1df805309ee38d41628de51c260cb41948335057a37cc3c2875f05d235846a883d91aad0cb60a3814329be0cb419b82e919b6339c3dc8ce2858b050c16383bf058a17d40a384f70c661a9cac744f782861b1479544c98f722e7a1dfc1430d8a01341df83e9a382) (ReplayFast.packedGroup 6 0x44fc7de8f3d0cee47b2491cc15134e103c09f84eb227e3ce479e91ed12462e4a623c29928f1305625289a7081e13ac254802523da004c362867524b6604406f8965251a18bc62349a798a63054210813f0946269c89494eb1f51269e6298063182a1084933813f094631848108fe91eb600e4a37926718c230548cb84211eb6128c810922f1ff60a6c207803124ce04fc7f49733134d31868cb82b3081e24ea60ac4a523ad19de5c9876f0cee17d460a4c5f89f20a2a474c83d10be23a2613c3bd02752e4e61389a7a32e103c09f8b93235d10864d3842097271264b4349a7a4ce128c5c989a7232d2e4e207813f129e24ec280896506320c3418b894b127e24d41d68b92884310846248c5d894e12944b4855b0a9e24b4b2c895691231584a24442180620074012802f2de9103e448817f24ce103c44884a9094e38fc71e93bd09d2162c25285cd0a7e1294933902b0b9a5c94819440f9122108462e851f09d200740178f0902ce103c07b4c5da29e317258bc4a9094e4ef4bc44421a1de0a4c62e9633104a22a4ba8829318ba58cc41288a927fe317401e82932c6620944e28c63003a00bc4488421022e59b462f815309d212a42538b171c2a384c6304b17803a00bc4488421162e317c1498c5d2c66209c98d84a7094a596497781832a3e255a631c4a51e363c641498c5d112213a425484a72612147c630d3bd2a352c5e1498c5d2612147c2528c6121163c6c78c8c5f112212a425393bd2f12543458b4c6198ba004c8cb9099052652c462e4c5f827e44fa62ec4a32389311e62c91ee9123311c93384a3134e582c44886a70a0d316e046960a94cb00d45324c53a4ce40e2623d1af24ce04fc8cb849918ba224409f8499232e314c8d782932d8e04fc25191292c6620944e28821241a1a9c25285070a12252c18d8313244a4c2449a92171ef2497c82e92ef011625a4b018c469123316c8cb889109464714933801320713176b638fe898b746bc09f83070932252c232913e98a746bc09f84a52266314c62d84a524ce40ac25191b900262246448896498a704fc2529133235e314c62dc4992d8e465a629c6a7095200942528c5324b6030ca0085090c5e59048ee8c5992c219f44b84c53894a128c8dc9267002640aa448c0251121314600e924d083602aa09fc5db027d313e3198c4da9424eea0bac175015504fe252813f094609da625c03d095a22b44159396827f05bc09f4c49803a0094b75413f827e40e20f7c70f0c2104fe25191c5027e05c409f8c4903de1754252801d004a023492f84a70a7e24b44b4855312ad312601e813f02a200742538025024a023492f8c490186566c04481a3184e029c41288a927fe147c6124c49807a00c400e8025005e004c61380a7104a22a49ff83c5878a5bd209fc4e9003a00bc09f91af12c6176c09280ef08324f52623c54b0ab226122fbc5010bed04fe09f893098671374bac413f805e13a40ab8c4707ae31240a6813f0946258c2ed874b0b12147c38893370f0a3c3491f8c32989313ac27484a9094600ac86b8e931d2200f44b185db0b12147c29893ff273e004c45690f33056465a623c15709d2128c01580252bf6435c7498e9112c657442ed95170b1243cc28f8123186758948cb43eb933e291c1f58a76801b0034005920b241a30ca119c09b0ada5d9a113c227046600ca033c06b00ce4c4a1d1c3770745311604e856929e9310636b8dfa987f17449ea41398b8e04e261ec2c11d9530ee2c380ed0b1530e6360973c986b013c1b282c902e24a0a619c1872e0530c62a08ff52625306e5988ad70d39306660c8c1b1a6a1ed46994c2fa30230ae16e9080985315dc2c19550984f46bc1579196983b41ac009907e98371eec3e68d46983335046a187b71a61305e1c0862b253d305614c94c08bdb18ac31685ed0f3e1a82609c6170582184223fc6ab056611fc171800124a51f563a287070faa1e12608c44f03c6124a607c3ad066e4c52606c1a9028a030474c4c0b8e121842604d2890aae156c68e4bf785363f6a3d8c7b122192f3651887c514592ede9be802d2d252ebe153938127952ea6227844d018d03ee07d843b10f92e4e226832b09352e06088940496ff1a3cae54b7d88463fb25bdc3ad066212525bbc3a5082a124a5b8c70928792d9e2b1858a91132224b904b63a67656fa5b0d50101912d7e013801701dd2d6e1d2841509292d568c18ec696631a7412c86a084ab095431584a900652c5e8e8950f21c12c562948531270520b6416961a85170acc16e91770c6a0014000828b240e244a4aad4a116a923ee16e917c888f0a4cb5a8435886a111c47d8ff6896f0a942404047808e12da4a8c95512a12c4e31e961d266e4ec49214b1184ca46ba585c2c90cf12c1ea01927709764f92582c03d2d19090e3c1824288070b242014affa8061e3ca084af38ace1d1c2c6470d86465442121d6fb0e1a090a564cdc11b861f146c64aa58bba5c5254cc80f25252a5e92b976526d9096e31692a504b6496a4fec2dd24a927ee9d88ee6937f1e0c3bd86c8935f54e433849a9852637624d0cdc91b961f146c949958c465f624c9d3b10a4e4d4ca51497986ee0dcc0df414186e60ddc0f28141037525564aa8d0f0f5a34324aac7b90f6635124a8cd491a221f146a34421884203c2494c0510a5e2112493c5630b9e))) (q (ReplayFast.packedGroup 6 0x464198925b0d3e49341ff8ac713d91ae609f81470946259428486f9003a009425291c12366467c35491c3182e5004441907f0d72596c27c82db064e02349268fa30c6a0a9480d80351241220e251801d004a12940f9808d11051be60a384a30b46259235cc4eb0952129460b869f13aa125a1ffd1a1054e0ffa1b3c4a9094600c400e849d0c220d9c11b4213a03605d4153899882eb128c8918eff1e06054c86884df162e14c499b41478426128c77f8f030df205d412f8147027e1adc4cf84990ede1ae463049d586ea18aa4e9c5b30b31267e00e802516ea48540f98c5a8427084c25191c3133e274c83f82e3127d274e012925b133f128c77f8f030df2084c0ba825f028e11344cf82fd06ea31fc24d978f20360a644e98fa329560b2449d49d3803a4bbc0f39424933f051c17f4143804a050a317c4a9094a1a4c31746f98df2252a487c1332185084e0a384a322f9084678e8211042628ea37cc14709461be48be48fb91f62b743df8ab491f71f2c3d98ab890271f2c3e88ad48df304fc2368175061e204c22f84a322461be447d8a211246116c34a87a70baa17de2fb8ad50fa22ad235cc4eb0952128c33a867105921ae247dccd511fa5d9400e802f01e91be609f817506360c54409801d005e1be437d88fd11b75d9466a80f49027051c09f84a31e063bfc8be876f08ce467a37cc7b90df2285a3bfc57f15251bee56c87b315a91be63e287b915ba19b456845fd88ba4a322f5c13f0bee1f143d9964115b10fee09f8a7714e61eb43e18a7b2c82299a166cc2f05d20b7c832418d831a45bc2369112831b119c234910482eb04fc0ba818d0efe0fec22f83b1075a0b3464289e687f704fc4918c7713c627643e489e6859b278c1d68a6e831b051c251917d1dfe3c0c09f89d3031a1dbc336919f121e119c4fc418d93a60b340c683fb0b5f5cd463743fb827e128c0ba896d031a12a42538c69074e0e3c5398a3513f21eb43e183fb14f6299c8cf842b20164a6c2d787150bd50e3e3e28968859b274c0ba838f11f6051c251917d0c9204fc33586fb076a0e9c53582cd15aa29dc55f8a410df2119c2f185fc859b05d44e9866b0df60ed409f82cd0bee29cc38dc7c314cd17de3e287cb15610b3609f89d302ea19ac37d83b5074e051c251917d059a12a4253846714e628d43d683fd07ca29ec4cf8a470b021c6c94d42cd827e274c47d81750cd61bec1da8a6b074e1a9c0a384a322fa19248cf82c9059a016413e901b13fa41fc2fb8a690bc628d41c786ff0bf917de0a384a322fa04fc00e846d0bee448a37dc175071e23ec0a384a322fa192409f89e118d227644f389df11fa119c2f186fb13aa17f62fe88db10260d6a4e9c175075a24d20bac77f02e9243e2518eff1e061dbc8cf8147052e45f23bfc4a31dfe3c0c5b645eb94be152c531417591f6051c251917d027e13ac0ba8c6b0cea19c460a89230bd60e0463c89d28bd7051c00e802f09362d6c0f88c7a82eb24d435b8147094645f477f8f03027e00743bf8c2b143a17ac6078467233e05d4164890f203631b414c8950943b051c25191c30efe45f409f80cb04fa4d5c92f907f05c628c451987ad145917ae2518c2b028e13a40178c830232467c24a926b089e112c977814f158e17ac50e4c8389463bfc78184eb278930ae0a384a322fa3bfc781813f09d613a4253912308da303c24c849b0702112c13d87572d46243a607c13f14f629dc3d6873714e51dfe25191c3028e45f409f8c831856448c607846d0efd30ae0a38c830946470c8be8c2b0fc648e4bf54c8388b64d62615c4a3004a30ac1718c82985704fc39b8a2093a727842518025089a114422789d313d25b4c0648683185532163e089e491f712a425282510c5609644e984a3028e009447d8c83a4b641fa640c6910c4d31fe1ba926898fb16bc29f4c1789d612a42528c1698f707cc0774c79845a09ea63bc3b518d531d63938745266d0d661c88358829313ac60783ad02921a92510cbcd1441051e362814698d331a44f34c6f8952128c018801d2bca1ae63848616828f1ae425484eb005631c40a394848d73128c77f4147827e051c35c8e9518e2129c63796a298e3128c7814c6f827e051c35c84eb0eda19d2636c031003a23f4631d735046d1ae625484a3182619bc384892318de318c35c8ac7a3860ba483f46b9945628b43e08a30828f2b1c09f84eb0946129435c961d18da3bfc6388c7518362db40a38c1512461c5c38a8451092e07c40f980f298eb128c77f84eb0d725874254802b290931c62518c6d1dfe13ac35c961d027e12a401584a506ea18ac34f948318df13ac33a83271245051e27584a909464cdc3a281470ce931b627586b92df131ae27592df25c21c243384b6d89d612a40159482958f1b145b64a6b94d62b1a634c9d90f8a2792535cac50f8a29aa633ca5d150e1f145444b6d89d62db2491c923159e2b2c3e28a6e98c70094193925a98c3103c4b24c15982a2ac455a87c1155926b64da89ad0f8226c260acc15159e1f3456a4c158f8e1f0c5654a4394721efc52149a7934e1ef43e78ad897272e4c3de87c915b92e4e56887b3159d269e53d87b514e5248e4918a770f8229ca491c7cf0f922b5233bc7cf1561108609f840f92d21f044b6413f8946471493390391246013409f8421182a465c4d3840f09d6) (q (ReplayFast.packedGroup 6 0x20c115817702a200740178210822b05dc0a88083028e04fc00e802f022a08ac213841f042d109e09f8083022a08ac0bb8151028e00740178a7314f61eb453b841f84c65afa115c99927310456041813f0952129c94d822b022a17dc539871b14ed04560bb8151028e00740178263022908ae0bb8151057e47f20e2ca4702a213a425181330456430c447842d0b1a211c0ad81c501d225ea20bc4a9094e08c41b4929a857f13a4017814d02ea052a10bc6fb0f8a1ee456e418d857e02a60a3826302ee020c09f894b069a1c4c63a802f02a213a40a684a3003a1ee44cc8a590afe0f7407883a90152430c10b9299031a2732054c34d0e2631d4251801d08460d9405486f9142d0afe0bb8151010604fc00e802f094a03dc07787112f6615fc15f87d10f9e266455684118e4e1d140269336857f298c2a78a66842f0f7448742118afe03dc09f8177010629cc10b857f028e098c0a8801d005e084407842638e261d2c208878484230ea4389821702a213a4251802f029a29541ee82112532430c09989c7031b07a40c69113057e054c80642118946007421183650152084210bc151003a00bc4cc8ab10e4e1d1420b804d266e1c449754177842e107c0bb820d135a24c40418147027e12a425184270c221b4c38789230c0228fc56a86fb07220d641c98877179a216c1318c69045a283c1428a55271a115c0b683d48c03051c251813f083e109c25486110e1e26b43e28812884f085c20f8177135a24c4041813f094600c400e823d047e180421389230bee0ccc8be85db08da448a213c7cf0fa2128c2c18427155a0ccc4d8919e8c03085c0bb8031003a08fc11e841f135a24c40a3813f09d2128c30085830b0a109c558841706660634ae982d48c0312a42528177003a085c018823d04a2107c5628abd0bc628fc381820d135a2b541ac88771192180210bc9ad083e085a212c4a90946302a20fc41f02ed103e018801d18c608fa0bbc93102ee103c0bf970a881f05dc4d682179262051c09f89690f8a25b409f8583084a1c4c961899884231be45074177935a24c40418147027e128c2078211042e248c8e0867715aa28fc328875f141e05fc8a6821502ee31a233bc217027e26b43e2896c842f08444d68931027e160c10b84170cee2ab220bc7d30fa22b2a10bc13f135a0844498858313321c9c2c2840f028e12a425184a7009a4ef44e987d1147e275410a8217082e283c0bbc33305b205dc0c649d59332128c8a6846907b243e452a95a50461274e5488ab10ab2152c4c496f7153526c6233917c9333266455c87b9156126663e887bf15b1105e4ee87d113c908464d68931028e04fc20b85830e0e08444cc87d50e6227743df89e893331c9425484a7277a0dc496f4211882e1c1c4988583081e17d44d68147027e128c4cc86e71d6a1e14213821093331c1c39284a90946129c9de93370faa1d2c5218215229a0f6452787bf14b1105e2078417148254fc92f89e6882f103c4d68931028e04fc25187cb082e26c48e0875f136a266451c49b58a02253a4ccc4a3133126c63e484a3147a0fc44ccc21502fe453220bc9ad027e1f244cc89ad027e1f2c92f89dd0a02276a207c9ad1262051c09f89b10952128c2c1840f30522aa43e88abc881f12a42538725082e2aa43e987bf1576103c56049b1935a04fc4d88abf0f921f2c55d8aa90a022a024d8c4a3028e12724d6c0831295267e4918a730f86299c2808a5c871f0e3c09f4999a4be278a441c4a7094a31f2409c13f10262ad409f808312461d5e2808c668c331c5c30c44178952128c20b441f828e12a42518c0b00620074b8d44178e121862207c04d277a1f52205c13f09d2007401789b50b1a1f144d8852509c90d9e2a68a9e869302f4b59917e866313ac109c44d1e6d046619a8498822b1c4407b40d98e8a4af2041c147027e128c08c8c511306470404180d9022a10742748962822b051c08c8083090e128c8e08c510425036624384a30836107c0f880bd141e284c3e18a048107051c25180832382046462880d90836084c20d8417094647046288337043e454449d40d9828e020c08c8c51022a0cd406c4115828e128c04191c113060464628813f022a084e05e893a822b105420e801d005e25a44b687ad12e203bc1d793148107259408c8083083e220c62881470946168c24380d98946084c8e04083930604fc20784eb110604640418417130631440a3813f0952128c01284a5159e2b2c08a83310f5a18441b380c315a21b4c12892e708a20362198c1190106105c09f8983182a220c62881470952128c5678acb022a1eb43088ad10da6274a0bac5b32015020e09f8983135a305408c8c51094600740178083081605d208ac3311415020e4418119069231c427584e908620da499b875712ca1144251814702320d9424e8c71003a00bc2d184870a0e045407880830242582a08ac507003a129c012802f094a03a4b05978301120234b31853f022a493a441c9830232314409f84a3003a00bc20a841b083a30544d6817581de07cc0ba901a8df345448e04331959e2aec018801d047e128c328901d053e456208cc4a302320cc400e8335249a051c1ff893a8d7312a42528c808663051c25191c10662467c8be82b105aa24ea198c499003a4b8a08cc14709d612a4251801d004a129437c86b904a2) (ReplayFast.packedGroup 6 0x12a425382510dde1c1c2a5896884a3020c0488371028a0c1c18b8495083a24ea0a4c143027e02444b8825112ca1ed40a44251828609244da895a849304fc04887b702935c9c4b44143812200c400e8025005e1fc43f583c481cb0244018801d004a00bc49a80e502ee25c40a1896502921fc43f583588293024409f87b5258e25a20a1c09102ee25c43f793df027e25a44a787b70a02256a072c935012212a42528249009a09443f793df029204fc4b4814301ca31d20a1c9712da61edc973814312b5092649a8255066209241d6809109d612a401284a50fb656ec24d959b25ce0e3a124c4eb0952129419b832b071d08fe6e9829d1ff10856151917281cb0244389870f0da20cdc25484a504a20134018801d02ee1f8cae3867b07ae314420e876f047e10d450489f113da281c1cb8249050a238446940a986f6124a048c96d01ca0d1c00e8025073e023403c80a92dee0fec04887f30fea0eacb86861b0de2102cbd089dd155228e45338247042a0b42205c347003a00941cf808d01225bc44a942d187e20b42048c09112d10fee05480e512c212a425286bb0c4d02460488347073e00c4017801d004a5bd404696f70a9e255a048c347003a00941cf80910a0202a21fac5fb23250e7eb05894e846b08d41cf41f383e6489a1f5c03d2a490eae384801d004a0eaa12ac4eb003a00ac012802f094a2cc412a869c87bb24d44b2831b12950eae30d808c873f12a42518618868f0d1c054c96d276a02a21cdc8e72a990e3e128869e86df242c396434792da129425380a9068e14042e9853f01521fcc1b7897d12d202a43fc87ab14ba29fc2a58a7d01d228dc1f8820286df2a1c2a98a7e86cf0ddc1c38280868f02a41a3836f06ce0e621b7c38f199e0e6c4c2836f13010e6e1cd836f0aa22a421cdca9b0aae2a321c7c39b071e2a6c2ad8aa2873726244c7854f13090e6627484a7094a14fc98981110b790d1e1a38504872701e426e438f8aa61544558436f8a9a15244c443678fba0d6e018801d004a00bc1accc5d2de90d1e045960a868b0f9410142eb89da56b2170c3e7100d00360a9800c858f0a5cc0c42bf82f22a92142c70506b5091625387668483114428e422b875613da10bc183058d08461fa8aa6838b158c49e4199807a12ba023c4db008d063628c85b482ef1144c0340a98eb202a20bac03505d5057601e9248828f01bc1cf41338b9e4c0a08ad757103504062768e7c81cb25b4054c13f01520394018801d004a00bc4b487c32de903964a7850101ca04fc3e0896481cb02a42108aca8153260c08080e501522972080c13f01ca267a07ec197214d03ee124893e81cb04fc07287b312d9039609f845f01ca319c072813f0bee117c280892281cb03940548a8881cb04fc3e5838f01f603f447d80e507261b4c398815c81fb03ec099838f020204540a385010c5e2a2c44183930da61ce43a8977f0e62276c53e8a8112fa29fc5258a830732091c37e80fd0e4614341a384370481051e08a813f0f9212a42528b9315262aec44191fb0dfa2a7c561925f0e4614342f189e311fa28f41a2821506b221c443b881511921d6c2ff4115827e1f24384977f028e2e4c549898b11060d9a07dc133071e04fc07d81770202497c08a8b930a022a2a08ac13f0f9213ac252888302ea590408a87390152063495681470d3d063633d8a8513b629f45408a7f14961a4437e850d068e23fc5414177827e1f2c0bb40fb871e04fc3e580fb02ef039492f815d82ba2aa40a3c1470b5d05762fa89dd0062007447e823d2a7e28e2080c581081503ee4da838f027e1f2425484a7172628ac4e1888308722a7c391810102ba2aecb9a870913c65dfc94d8399048a0c3c4c58a5303960d1c1ef80fb2541057609f87c924be278c47e8399048a28f410a85e0828f19ac2124133827e1f1422f801d005e05441fb818d124617dc10b82bf028e03bc4c780f1082e074452a84370266271c22e85b32b8205720a3c151027e06342fb8217057e117c49183f70f8a12940a389c7038e071421d80e92f6628fc0bb8aa3068a0e44b978a550e46040443888730ea2402c43e8849113a0e4c2c8819908de0b8451041c5838e0fdc0a8801d005e03dc20b8a55086e04ce0998888831b054400e802f031a149447e80f6831b054400e802f09c90576535872102a204fc2fb8217057e117c491851f07ee1f1404184a9094e14c494d8a55068e10dc0bb80e9131e0e6c0e888890266271c2f589110d2a2a8c51080fd04920dbc423815d050a4c220bbc3f702a200740178a3f01de0e44b97887125e61cf44e3814788ba07a4af0411588ba5d7a054cc492c15020e054808302ee054400e802f01ee149407740e581ca2b3c3e98ab481cb1f243e58aac815323f4041c969031a02a409f808312461d5c2fb40a9815200bc0bb815109d204540a68083028e04fc25484a3094a29cc523871d068e08444918a7707d6470435c86f30eb61f0c5358a67038a26ec1fd845d01ca16cc33d869514c61e9451086d30492184453485e311a646cc8dd88df0a722302108c083031a29ca054c083042202a4539813f14f61eb453b822b02ee054400e802f2d7d02a609f8083042229cc53d87ad015229da108c13f0106269c0bb81150946085c10887b914b22b441ee804d233e12a425184a71e064ef2108c13f042e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33cb57940f2d260e3a3adcddf0e061e9460d4427884e09ea3abc56908491d46021945e8b93172475647478a3e535a012c37b004903f60c880fc8e63018439846b5884a159c26686b50c0a182c589474382b2519a089c1130a891cf60ce98368e73033c0af94b88e636174a3b472d813a033c01947238fb256ea38ec09d2a760f1238dd4ad22e51c66a5590048e0b0dc41be828129bd1c0e1c08ad7253d1ae604e80cf060e030402982bd06ca1ae4c1886072bb51bfe3068676842b0a6410a46fd85323e5237dc03510451bde9de86ef071a0f2421846f58a5e06522fbc52f0bed1bc615e94228d9b0a4cbb746cb86ca05c490445f7857a17da35cc4df28265cea133c26724b51a7e0b8877306ca0494bf84691824a47fa346c1512bd519de3c18b0a8ca304345fc462fab26189e29895228c3f558481646198f1e5cec26f94ba8c27060c0c392f51fa118060c181872f5117fe2978929032917deb56817f06ca62122f9c52f09022bfa225c78302fe0b241b284310866112c1ea45eb859203fa266c6b5099916760b8859c8bc3154c5cd401980325942275c64109d516fe28c853e891f4be419581830a6a123cab445b59f12022483045b38bea06622d7c43d037d14e697c91c28a3b15a415f450d92325b8a099c5cf026513de232829726e113cec0a957e89d715b41e244e98ada19141e244e587160e140db92d4899f55847f9413b907a217c09d44cd8c7a51aa265c5f3276111a6117919708d245ca254c55f2ab9129e067940f07b51296b0f92d2894716f4bd685b8845f11948a44227845e03d200ec01d044d08ce00e8232892b0074a474481803a2bca238c01d13f511be00e8b6288af007447c443f803a5dc221ec01d287510ee00e885c822700740894439803a16fa213c01d2dc9040e00e8102884b00749214421803a132a20fc01d2461106600e9742882f00747554411803a529a207c01d222d102e00e8ce888130074b4d43fb803a49921f6c01d0e8d0f8e00e95b887bb007442c43db803a4f8a1e9c01d0d190f1600e84f281af007406b4033803a00ca1d5c3bb077a3acc853439fa746217c3094285850a50921cdc2c708125ff48534399853a50621cbc0c700da11740dd438faf465092099c1330b110db62b0843e86b71d541e943598ef6249a1a3c72931210cdea8e8b6086631594293967e8657158cad042d18c1a19e2142c121010908ee11d8239040e1c6437742558c760b7cc0493d6839f108cb9441c79792073c0e581c71795092638a937a829705f4a1c80990ad20074067804902ca052ca0781bf12f2041408794cb06da03ba11acdbb0f7236f2115c7b30f722efa10fc5810afe10ca0a4d4d70329050e00e95432e86402a09fc6ff10e903ee00e925126761e92072d4a1275902a62e294488123054ca329846810713542678917099900be04d82fe80570ddc9b1402586e205141838492803b253c00e850100490076015813f003a02444a58965005e1f3c4b4870718ea0dc448f402f805604fc00e894b12ca1ef44b8402b804a024427584a9094e1eac3f687d9005e039430e869d02920e74015834d0e26020c4b2897118b210f407d84711e6a1da437787390e961e344a3892507b6242c49d86f5015103ee44d9111113e242c017843d02920e740728091004a1fb43d5872d0d961bdc3c6867d0efd020e015802f012200943f6801d028500ae01280910fb225c40a480e50c3a00bc01280910fb21fb43d5843d01f6020c015874312ca250c62c839a81f705243d5821f128603ec492890b2a9903ee017843d02920e74072861d004a02443ec87ed0f56259462c89470f1a55344e586cd120e0fb446e893b0c3e51fc07d421f805e10f40a487ab12860e741ec89ca8293009404887e912d1050e1ee8b7d0105039601280910fb21fb40a18960815308d44af4025804a1422015c091128e2594a3f8313127d0096012813f01221f9c1ad4025803a00ac4a5802512b500ae04887070056256a041c93b06322592018c2b10fc900be00e894a805700744a580910fa61efc4b2841112e100963e88968803b020c072809112a6087c00e80e9074a09044968025045612544b487f10aa60e644ab402581220074072895301d202a40a4844f0afe07da00ec21f012203944a981491262020c00e80ab09d612a4018802b004a00bc4a1857f2dea092412a838506f6112ca41894705aa0f8c240893a84ab087c04880e512a61c44041813f092a0dc41d88c7512d21edc4b8421f81520244041801d029202ac0188025005e1064244841d08f224ec10f96f50f0610d42078c5c843f007401781f301dd02a604880e512a61c440a48083003a02ac25484a70152107449d82550492087c24d83852779087e20e841906f20eb43b7821f08690926124809084ab0244041837106f60134ac5849a815312a425384990ed609443778371015109461bc83850925020e048808304931fbcac54083860e0244041814504a21c4463a89710492256c048857f04a104663f7811884a303944a94149812203942c28952828712a425282550c4d03960728091095200c400e84a7004a00bc0a1813f02921c9c3a28451050a5bd4168896504a21f34377870712d10b4604887450e4e12a4253804d0dde1c1c62e4285850a26d44b2428581220524939895708a2050c3a2872701ca) (ReplayFast.packedGroup 6 0x5a4253413b877a061c09d882f2b2a002c0048f45051d04de417883d10be2fd409b4a1782ae3dba509d5490dd9283e17895d690230a7c10094572c6504c604d85631022103c0984a0b82f25e52504c5612431281e0c394f6940b05fc7a749fd934a3db24fdc2bb1ef927e6bdf80b891d305540c3959511d220ba49ecda9127a2fca4f8c4070e691be637c92dc897f0e1c25f49ed834260da4f4c55f24ed279e297983893cb03f4ba949e38a5e4b124e9d81f09a510eeaa480711c8a026c17e837504b2134c831843a8ea71d4c4e949e188520ea40fe49df8c12277a3f5c3cf0ea61faa4efd4bf0e39275e25089d693bb0e141ea49db84be61ea4ecc48b2ce5275e31a88b893ab00ec858949293a71d541e24799aa6a1e6475e49d1893a2c8a4e7c1790ac6265c2e892d3277926660b889989317262c05249cd8eee17744e5c52f3069272608a90b8938f0b7c84b4999824a26624e1c5130b0d23360748567119926ee159805f014526d699191ab0566403a4d8c29b22d228423f6c7ed2d91268e4d190632829219e3c4886691bf237ca66405f9052017c41049adac0e45ca4d4c467121d269e66a95649343335447e925f24ae53ea4cfd76f290126661b2887c88f3121423c838c931f50c49b64161834205840fc498b85c61aac157882f106a1ccc43790fd07ee0c8228dc4a10a35252e452920d1d7924863bb858d24050e7e17184ff0c760a641cf8921105e252a4c4c9472dc1261e0b48952930b00e4a77405f90de23d4906805e9303391477a497d82a6428c861497ba0f646744b590cc92e306e44398b2492db033cc1886188b5f16bc97a496bacde208498f4969a7f242ca4b2c5c70efd256e2b4816d12b64bd24b0c03d03220abc23281590146209c98d932892bf0a641a8495ba81e0a1c8ff45af8ad202740278169281e16ba4abc5c72c911dfe27e856102aa1dfca29475187161d424a9d407281e50740df48b989ea22e203bc37f06fa01dc1fd494f86ca24d24a5c00124690fa624f83e9283d251e40284510ff5146e1f49338829b146428d814c928701c476f981f300a50523b3c2990ecd24fe9119674927b154c6d0493ba9563d52103d14b09121774c398206926b418cbfb80f692631b5c8b0492d823625ba43fc3c50c4348a4269447189fa0a2a224c18728a5091e298852908e1017e15986ab0c660b8c27f883908fe48d492e93391d7a5b9c34282470c42017c224887e840f1dec25d805309120afcb1785dd0ace15949d888052822081cb868ccf04790fa641b83e8924f049436542d185820b42492c30701820b0429549198f122462491d47500b124662e28918923f18345b749198f563714bf592db2bc6212a11fc23f1ba6405220bc417156e364248bc6ad08da243e16f8299073e4c62485c2a3184d241ec2a92b12cbd23febfc8ec4910f5f849d5888691f7391478b48f9ad321e843a783c491cf0b0c12148e18ac20952433c2df10cd095635684fb04a9219e31d8867288d0d461a892dc90cf219c34348dfadde061246ed25703b521d660488748f7f4b6c35043e19b3a0f8446e87d10f7e373a46ec3e11b3a36643db8d9491a705844e4458d89da159c2b296a30ce107c62c381f10b1923266d48dad0f5a36aa3f5c7eb24fa02741e2485b82e20494c3d47bb90b61eec5dc87b71779216e5da8bb30f6a2ec242cd7e710b11866af88618909352ac7dd423f87ae08fa3e4c15320e1090eaff82428f2f495c42d44178f922122124c72b0491093e1be824e880b105c20246bd8d7a1e5a0a1c87b0285046620e811884830e9412044b78c9212da460c04d2a2d150e2a19782848705fc12145ed870217b244fc635175d093e1c3824e913b57bc891489b89fe50ba447d67d25290fc62cc83f091130e241c282fb068d220e21e81c08993369c2648d8490fb0064904426d90fa45cc14c900e810b01141c3837504da5aa4042942490fb0a5c151900090ef409400991b28617414407e90a486130c2443b89cf0616274243bc315061e27aa184c9f713ae0c2450f43f184260fc243acd1917c521ce439907d2242061c867487381fa414c0c490408f8b1f1443987c90f9e2efa439cb8d0f822e3a42dc8fd24be08e23e3c7c710b5067e9c2819f305a1f445e0485d97722ef43d68bba8f9b37146e187b31b191eee3e687bb17811ef64a2894107ca25aa350c6a110ba1f3c3de8bc090e315645a7485d97721ee45de4193832646ba3e2cbbb17721f145c5485b8f9a1f4c6cd445988b24fda42cd38d2e3a49f2425cac91096371c3e78d9090971f243e387c11b1d21263d787c71b25208e5e1822b30862e3240dc1f729e207f2177cb4105de2cfa40aca8f155e15644c3447b9ace11ec6b4481388ba03ea403d197052e46ba3fcc03d1bad1fd65ce8b9b0f5a2e7a3f9c02d2d4106064d081811b8e1ecc6c747f1833e2f0a350cb8b171a1ed45c843f196620bec350419396d6064c1ef83f116d1116622e84590d410f866ce927b1b821ee46c642118fe233c41088d7907c235f23f8c45f1aee33c23f5c755079d1f969c6971d079d1f8e4d492dc8fbb4fcc07947d9801645923c6c0572e9d17260c881590b911bb637680c28eff2134425883d241a4b5a3b9c0430e591dbe24c8c8a8ed30b3c33c4767a2ce028a08fc04f06ca05c408f8db8871f05cc09280450ad2)) (q (ReplayFast.packedGroup 6 0x133e3c48afa88ef4e8c34043bf93f63e1a1cccefd1376470205cc01322450216933803e80c33744930403f858e00fc7e38061010a02e423b8f55052251cc80d4291930a40b2100c6c1276902e605c808500c20b0436284ff0cf608040418f5500ae0efc715829084033d541cc803928e604de10090168173021436280610ac61734ba692d3124a1374183856325a6249426782c109fe04dc02b811b052200e4bdd8a6d102e060c0c3920d0b7602e429e853b0e4255aca958c308523015c27f82e9017218ec417883110be2714a6d80050522090c14785afa01a0ef47e641378ac64b4c27f863b05d2090c1478f4f1e92061c1de8155026d02160428fc689c702742b485af28823aca041c4d52736014c04196810c0e144c2a08227870e18a4b0c4085810a3bcc27f82270236406c01c8a6d0306061c97a8fd2899f0514714422780c23d52042c22708ea0c1c0424227844e5a3c23a4227a00a089c23ac61f2049040e081812c8843076c10891ae844f018426e8053038619ec21097b908ea043466b852f044e500a210c06109ba19ec21084750a5e500c2fb950d18824edc3a28a35262511d62e68563117614bca86442180c213742e682e92c5213fc05c882f1062217c4e288b3084214d4b258f51204e4e2400295530bee11d2210c563038619ec2dc85bb08ba1e4c21094a3013a46440db876b144a289c2a88976884319ec32385e928050a766b18cbd06363562138c5d927b901867e38061008a070c33d82711cc65aec30a82ff053a108404e81bd27c20b8c4db829583220a5214ec4d92d1d09c60308271053a018423bc67b0b9a0bfcbc186c1200a0b8c2719038853b018433d898700c20214138c271204902162b185cd010909c68028a2d2059021680290350f0e4092030c67b00c20b0413986c506760d04226830703d638dc04240619f8e3a74812861f1d3a01142e697832f721a9c81a902520722684319806105d2172cb5e8ea316c900fe163803f04e23f1c7aa805912124012138c2711f8d0a560c38fd084e30a7408d8271052a13fc3628477099e00dc0c5861314d9133e7f989851de63fba23bc11b00ae13fcba684d508ee00dca6d8a6d102e060c0c3920d105a02e223bc05709fe3fbc1dfd3ef2f750a761388f4b077e3d4c0c88de30d8a53dc149829d04863d3a1dfc4ff0d8a173431d8903051e3d3c7a4829d0277055409d4295852a3d521ccc11b0316536c81196c5102d0a5608d829508ee0efa14ac11b09fe173402c803729b629b440c8817030e217c72f8fcf28520e62138cfc704e20a541df8f55023611de01b818b20590efe2678ff0852b0a54138cef31eaa016401b811b29b609c440c8183030e229c300924525ea3f3214ac059204a3d5401b83be807f0b1c01f8fc70cf611dc3cc89c700b2409403584d911ee1dcc14a8fd2938f010c7698e23037a400473196bb09b223dc210856307c65d3431388c12a191e6699384770cf6271c03584d911ee1dcc02c901b200a40d47e981870f31271e8008ff1202e454c8134987af5e136428285d90d9111de02c8477200900fe01f8fc6913715a44c3403f858e00fc33d82a1204912c62e68b668543010c73196bb00d6136491e94d12d1e0a3614691f8807f4c9c01f86c5096224340308059202228e48164201aac2406201fc03f2f06080481a82a100b100fe81a86a7264e406c02c803f138d0a86a25902c8403018402c901b206a1f8410082a1113640b251cc29d0402226e0c8889a826f04dc05d4a378b9a09bc22b8b66946b0444b6d4a33a20e1cc48844a318d565f5c25648bb917616ea516d85d26711e1e355863305c6018499c96bd10621e1c459964d0b7117f62ed89630bfa05dc0fc4a2b8ac2128431988b8943b14dc6d242c7858e0fa2490c7350ffd0fa69338fe2858f05bc16342e19f72242484a42c785c23f1c8028e371c6a05cc2ed89211eaa015ca0f8909105e20c402c885f114e27144598b07203600e4359807b04be045c50e81151fa60fa481a8c35058e40421f4c039283e20bc453943507d128767aa901b007240948b884ac924305cc2ed867b26564f548129339106222ccb2593fd0a6a40b42b1899702ee16e2442c6c112410b867e384ff05c205cc2ed8f55143a3bcc91f901b206a127c01c86332ef250dc4424a1d8bb64094ae886c72072287426e968f172e28862e2902c943b3a7c965902d0e623f4a170c30705c1237e2e288de940f17145cb49c78542313a0c2c5c5030925b6aa183d1298d135e90d84d689a330e42ed85632f0648e44cb881b09a2230245dc5fd0b7122360b9888c85c305cc2ed926727aa401471b82e0810b021418241a58b9a158cb6d85b9034a466c9898a0b18825432446c2e127a9216e0b9812501124f540fb847d038120b697a87208fb30e7c88547758eea2c542c346bd813a25b22f6c1732d250bce17985ed0d791bc60bf86f08ed70e0cb8945f382fe17ca2eec5dd02c615a4bd295a52a6255443b5852701d2504400c4399a01e0e647f84741857a216a390c2e91f89086e3ec821a8e3f15bc1e246a385ba271a344c795267a1a8c27684c5287d1a1e010805529e6223214ac295140d1a16bc58f608c6f054c7b74317a82e075a186c30d062e20b49f645e38d1218dc44286870d0a1d042f188ba8d131c7c3908688894f06c487b428f8ad2) (q (ReplayFast.packedGroup 6 0x2c40098ed91f2a176c0b9828d217e15a408a985930ce461a146c057007a065c1a894e70d024dcc1498157022e097cc3d91aa850702c47da8f23058a004c8c6419b808a066a0c2c18502be070c05880a300be03a416382832f1602c40d48ed90bb64cac8c393fd1162229c0928173071e4f549ff81f7089e147ca0e81c0850703a48ef4185838602c402f8013058d057e02f80b10386608c163405f82de070c05882572382070c058825700be03a433d82c7051a06142ed815f05061b242d182bb1f520e648cb42bb8cf62462141c1790bb6070c05880a301d219ec244877b2c5e0afcc27856706ca14c421683d528b60dcc490415f838602c412b82c7030a176c1468283095e057c75997a5079a5692141c05f038602c412b82c7030a0a9c14680a305060e64764917312d62722141cdf91f323e3408a82e31ed6285c3c5415f830a0a3405881c3058e095c25780cf02be177ca6a41858162070c163825700be061424384ff0bb605e495c81f9022e060c3408fa2830b0a0c14680b103860b1c02f97b9038602c412b85db030a0aec8cf418582e6070c05880a304ae13fc465847f1bf204547d481851ed50a0e14680b103860b1c051825700be03a433d84dd30da0fe415e8797009e05c41b282832d3e24d42488fa287f3017c26e986d0162070c16384ff07f246747cf82bb0bb605cc23fc0352ef10fe605881c3058e4ff445882bb235e176c50342bb8e664e8c15d941b25ba3ea2146c0b103860b1c12b805f01d218047d0405f82de017a0cdc4d900d6398cb5d923d051a023a02fc1c30162095c8e081c30162095c05182c707f2017c8be883908fe17d412f899880bf070c0588257058e4cac074805f038602c40518257095e066c781838e895f12bc2b090d0895f02c48be851b12f5017e1538ef922f63bdc8d4932b05c6017c8d8898b242d0fe605881c304ae0fe478385db11190fe60e180b1014609cc3a080b10386095c8cf80b10386028c1fc94b502be033c03485ed12090fe60e180b1058e0fe44b581c30162095c86843f9838602c4186c257237603a60b780e8858b00f424f82e309fe507c162830d105e20d445388f5095e178c9ff40e9816200fc1cf80e8873300d4780839881d302c40e1803f04ae0fe40d480e90145200e01e85d50ac605cc67598590a3e2064984807b256a0a4c8b4811713b51fcec118f9487f3070c058816f07f11f8e24289e08f33128445c479382ae242a3a8c37f0ea1187e66a861e80c313540304683860e404a2d2c307136115c6276915c898f15c4469424f86ea093a11dd3a30fc508de296899282eb5ef411d40e981d2083427f85d500263e4c76a8ed10ac661640ba8819105e57da074c4ff0cf603a47c68ec90ac6567c0b990b912c60bfc16693ed105e04d48bf888524721db48b9896d077a055c61b40e98cf6169402785d52ba2158cb4797b902e633ac9698963024e17f445d96db0a7a131426381ab071a09ac3f99287065e0ca40fe80e9046d169626e934287f300fc1cf803f04ae028c33d83f9002613460928173187e13442d243f9a2fa52d400f85d5024a4ae4bd881732f7228da12bc0a3007e0fe474f94730cf6020c02982570d06176c93b85651b6e14fc3c94257841a4c9c7c9803523263b5476882568f271a0c17184ff0bb6500c2978b070bea1c9441c88d714ca383a341c4db2f1a049404a822d30410fe60518307181a0fe2248c4ff0d050fe633d8e9f0f2614bc1fc860f0bb605cc965983509222c1cb7e83ed090e277494847938cf60af429783f90c1e12462ed81732ba21244639472197f2043407a468397322e6c5ca8b9f0aa61a0c532449189221b1c3909443045a0cfa3c3c2e914c91dae4ea80588ca3187c32880f08e8b1b04c2f47398d8e5e02390c9f10e4114ce304853326c11c864018d75100912e626a9681097250ac2f380608c0300d463245e38a42148c2f140a3858e028c390860100b20d0c8914601a64e3ddc01a860122151c861638923058e02e4054d3271eed028e16380a3124602a2359d18b230a11dc9fe85f78ad2616445840a9815217dc02c86b31f265e2c7d146b38bb605cc33d8043024a4cac9ea91f103ee30e422f81830c3e134429f97eb17f2147c30982e30556582498486ad2389184e8cb861327fe229445e918b10c64612268c5db0ac64b4c26845f78152016401d85f71f26382470289bb1f7117de2ed81730cf6049499593d503ee117c0c185a50bee0b8c1558ebd2c1220bc35593a32c6647022fbd18b232645f4a2591848b4b5e0c4cb87ed0d9102a677992cb1d3e02a401a860108ef462c170d1850e6242f2054d32700a23bcc2ed92771b6e05cc29795a32dfa272c74f9403103e19ec02c80a9139a19a433793cd2df223e414f8c191c2902a69938ef300b2500c2fa8e9f259617dc41c82e08147176c0b982c709fe02a40c786b3014600d4009977908ee4702051c03500265de48ac93a30146169424392b903f2045c0c186808d671acc05480131f451ace2ed8173024e010c092932b111a54c495c873907161c9c0d2885a8153176c0b9812709fe14bca0193271de63a7c93b95d10abe1594bdc953d18e614fc24388d703f2060c3408fb31f7a02a47d64681806a29b230fc8fd2eca03ca30ac5db0a15184e8bd88e322f11806a5586b28bef3e3c7c887311ed1) (ReplayFast.packedGroup 6 0x1cca8790be830b001405980d122fe00048cc8ed9037a3b4c7ca8985050a463485f85cd01d313a405c40d1a64e02cc0028f95023600d40c594db231a205cb478e5f09aa461a059c0b10026001400080b301a2061435f97472f0603a20c2c001238e47643f0956123c9034626c84d72ec6471a059c00501a2054c0c382c7016606141428faf308e55844198fb52636123c7e0911b23560c0629781c481673e9405991b4858f03440028ef3050a3e92068c00501a2061435f82c71f4a137408d803503165d348de42c7800a061435f82c71f5e5584bc18fb4858f00d4a6d8817058e173472f89e321b90b1e01a94db102e483408d818b239a4d2c872418580023efc8ec811b006a062ca6d973123c9034600280011de63c1478391c721a63e9404e8569023600d4b30818b0c8a46f42e680b98ad2027458a92c4816713e422240058002001401e80b9016606f4068950f29d2462c8ca918502bf17341f1813b89b25aec345850281a3001405c80b3000202c48ca80d1230a5584761918a81a306f426c96bb217a15a41e2868b01a102e6002815f030902ce0af800480bf5d3434583e2800b017c09d82c7000a02cc8be818702a602c435f97830a125ebc0dc897115fa160c594864f012246ca059c05f02764342002c13b00be00141428fa2800b00147b5405fa64e0304163813b28060cec05c84bb0c0e054c0598ef30a5e014402f8dff27620a9c31a80a51052208447592f110ae263a05cc15301663bcc2978051068253a4048956100760c0405c8f8306b239b21a0c1531f020ae4adb8829104223ac9788fab0ac6173431a898e867700147b742c78276000416390d500020a147d382a100be46da163d3271de60a9c16343058002171cab090df1f62046c3e442e9a1ce473c7db803529d10b1e000892d1ee602447d8428582a602ce01a80b285070004baa8f72842b4acc052413b842a04ec0f5932722fa010c067809d01621afc14781671d664bd42b49783078e0a1c0df83c5299647c41c59352842b04ec0009327238504ee09d8185800a3e4a09dc09d027608540c280051bf215a414786190c860f1210ac001030a00147d34185830a1bd209dc5ff02763dfc75982b92b6e0eec54c88288277015c01a938b013e1be2068d74d00e5028ebdd93a52cbd02162e1898e80bf0a9c0484005823625ca000c00101620b1c1cf805f000a0004885403f8d824c92000d267027602c414180010276001402f80b1010a010c01f8215050a1e0c0bf84b10372028c164836508962edcb54893508620f249fd92a28147028ca8780d0850b02c406781672bea059c2b492f528521e0ca0785d90b9a465cb31849b0802208a10ac0b1007e04ec00289ac81470d0c8564085800a3b4c000813b014619ec0588f4d1be227547bd82ff05d21304149821501fe05fc3028b030c3218da000c0b10002027c0424001827600040588283af1600fa000d267016200fc09d83050b9a158cc418005037a0c142b183c500020a0c02184ff050a42fc0c394e4860b0004058803f050604ec002805f231a543c85f856925ea05a4a0781bf0222398cab09186800302c4000803e850b13fc33d8eb302d2033cbcd868700650a0e09d80a3000a1fcc7a6413ba4ce02c401f839f0275095e0be83c2827700148be9327000a028c7c940d193aa451a051c0d1050a001402f87d8800b0a0c182800504ae034405180b1002613fc6fc863b00023e9416086c504863e6414782a302763daa162c95b051d001612b83050506382c00282c51f710c360a28df6860b034414280a2858b1b144924285823613fc3c3428384ae4c9c00280d1016219ec0548013238102a618381eb05821b14054400581a2000627f82e918ca0a9c002800113f1095e3b580d083373eaca748f6c81ff03fc313969081d346d4ab091bc81730a7c1df40a381a2017c05880a3017102a6027827301d1028e05880a3060e303402f80a905821b14752852a81530344054803500be066a11dc2d10c1a5184160892516e61b0c2bf8379070a1c943938eb1092e0f820cdcc65227502a602f80a8830b1ae48ff838b06f204b209ecaf515d6140457840e986820cec2268407060a0e2414296a881a3499c058803e80bf017c0cd80b103860b1c068813d0146083432480e9058a4fc4b03882f22e61e0c11d40e98162070c16380d12f1602c407481c3058e03440c2819b0cf6017c05185db02e6095c17f81a91be2221417496070982465c30f9173052617143c1969f08f5095e3428f908337070c05882c7002603420c2c18500be070c05882c7013e028c33d80e90336011406882570bb604940b993d523e207dc61c97eb0a7e060c328851f27fe252c309418580be070c05880a30cf60b0436282732d4a0cec23e94b500d20c12068c05f038602c416380d1030a063c33d80b100be070c04f825701460b340b98283293a20c4459975d1dfe3c0c8d98885022a471446f90d0850702c40e1809f04ae3e8a068c1c301620b1c04f80a304ae017c0748283024a0c341648691124e0d9408f869f186a05c41a980d12d52181430582750dee1b6c225430d824a02c458685db02e607dc61c82e394c2206a141c2c10d8a5814b5294b51e064f4a0c2c1c301620b1c04f830c82bf02c4009405f80be070c05880a3041a057c0c282c709fe03a4141978b0577)))) (q (q (ReplayFast.packedGroup 6 0x10d41698111080206140c581d105ba307a0c5cd070aa634320c2c30701620bfc16e8bd68297061c0c890e68267172c357939c801b499c006406780865eac9e3836311b60ee2006c067001a00141838133270e1262099c067001a00149c3822f060e0f2a068c49916aa4be2033d26700cd01dea5091ba80cf0014006807723521194183978700ce0a3c00280b1037202444968294812301e41838b1b2726062a03bc067000a046c00685c703225db4419931b03ba1c041174067a4ce01dc0068005060e1a0c16c806701a23eca033d3270122095c7d9809104ae003400280b10b8e064403391ab0efe052c7b840678122095c0338004812301dc0068005060e1a0c16c809101a23d4c7da8fa1101a3e0a068c0b103222c6414781b881230014183800d05b21a0c04891ab01a204cc8178743239904ce006800501620a3c0dc8132812303440028307001a0b6434180b1051e06e409981850122438a0c2cff320320a542fd8c8d08823252099c3070b8e064464985d9045e1dba074d561201d03460028307001a0b6434184d901a101de0748077264e3ed477995611f5d03a600680772356001409982571f6a3e94b6a85c703221dfc0744133801a01dc8d5800502663ed47d289611ead04ce0c2800d000a0c1c2d282d501620b1405881b9026606da0c2c00d000a0c1c26c85a505aa034203bc00500ee095c033d6d50536019a09bc18712c9019e7d982dd032213f405d882f10be555400882dd0c6a019c7b74077800a003409b81cb009e066c0e5830701620b5449b807704c606e40c28b1918be06447d541cb854e0ac47a7419b800a04dc027800d060e02c416e82d5168a24dc4d192ed05f62c64b2b844d15ca072c5a540d1801a03440024137801a001418382d505ba0a6c0588137051e0dec1be82170372322209bc0b104c602c40dc800d000a0c1c16a829b01a213641fc8133830e2c62068c3072c260342033c4fd0ac2165cac0400dadae003400280b100ce24a40bf852f1de609bc0dc8475064a06dc1a18f6e80cf4c9c006c067000a02c40bf8073001a4ba409b82f3033604ca09bc0b1037221cc57e813702a63dac86694ff219d066e17982b3007a24b40cd950f1edd00360588073000a003481a91c1026702c4039817f000a04cc0e3d799038904ce05881b9064a03a687289851ee10036058817f01d20acc0068133030e0a140a98df71bf224bc57e81b90ac607142748b14826724b47b5400d960a2094afc8b051052203c41082b3001a3dba074c0e90522406a074c17f0162158c2e681c52f06139429885290d4e0134ac38959125e074c0e4944480cf019c0028307016201cc0749035026646d4b8390d2826702c4039817f000a0c1c0e385630b9a04ca0e3c03d036e543ca7491cc836f4394ab090dc801b0034aaa4067800a0c1c058817f00e603a403385c3038e158c099c1c5096204cc27285290ee20f1c3cf81b70b765ecc8cd837f07464b2458a41b78ee205fc021830723064b440db837f070e03340908b1505f603bc1b281cf04f60c220e3c5c7000a438c0e38091856602448e541c78b86172c2e38aa12065019e002830701d202c4039817f058e158c2e681c5096204cc27285290ee20f1c3cf84450b76019cbd9919b0746071a222c07302fe010c0db8445019a0484223836501dd019e2948563008616ec4e0806707f62c52222c77102fe010c8c181b706fe03340908b1501de280c1b281ce858f001418380e9058e0acc23a43cd963a1114590433ba1c2558487442c7808605fc002830701d210c40588073079a02c40dc80050676061c0a98b210bb20b1c58e86af088b1404592433b800a0c1c0588407067606e45908b1f0bb2187c593854b26122c742d1850112e103a602196bb1cc601ac26c87290c4a188c074922a886314fc56d91f0879b05fc1e685cd161d0f36058807302fe0f32203cfd12ac23f3a1fcd0e32ac2436a1e6c0b10372428457e433b8322438a074c17f06ca24d4ba6804d067501ce2b495f104c601cc07443cb85aa16945a541338ac604ca1e4c56309e219143ba439f873e472a030d75b0d1601821e3c5cd0ac60efe9ae96da873f317c81643999c5a38bca08435994460f8a1a1c2b31259034611784991a0901ce2e692d2800b499c039926701a2001402f40d1a4ce03420c2d6291e923d3c0c28f50867705fc3c793bd096103461e0833b01a2001414842f3852a0bcc08d8039130a29b427c902285230a447aa4263813a15a40b480cf25ea3acca0783db037e0f2c143838b162a02e407998490bb2098a19dc6bf01a20514255800501625e0cbd7833b03720a541a1902d1fa637a409c8876858f40cc81582c71fb10d0e255834317e227421a1c2730de10cee04e856902d2033c97a8eb312a6503c1ed81bf07960e2c58a40d1a4ce001419d80d0868314bc0bf964323e24cc41b492e486771afc99397af2f0604da068c00501a23bcc80d40e98b9a027407440d181a2001423a42f39ea63d447a482c78ac2558a0c5c11b15c1061627c88e881a31afc058974d09ba02ce2b185cd0d7e14bca0189e3038a5434387934701660cac2dc879b276d02ce08881b726260bcc6204073800a401202fc001206d001600280b301a245fc02f91872ac23b0c8c6405f800a02cc068917f030a00048cc81bd09b25aec02f80b1231a) (q (ReplayFast.packedGroup 6 0x253c731417d800a442a0aac099000a429c05886bf2f5e5e0c28485c3016e004c0a5d12110e6224488f40b7800a3f8a04cc0b1012702742b483c50c7a01ca024c049220901ce039828e812344ec8968c5f221501268928c5f223d00169338049000a51cc29794030132000404885632a1a0714ac985cd0cde1254b91823f016d024602480910132052c779809300020c1417440938092052c04c809282974c9c024c19b0296024400280b10ac60554024817d2afa1734272880a82ab02440a5809903360014abc800102aa435480f82851f4d05562e680010ac606fc0c3815530b20a143858153109a3e7488d8fc282ab061c0008f59202a046c01c966714da0ef40aa881909c24dba0dfc0011fae145c141419ba4ce000404c80050122052c48680b10b9a55e40cd90d5203e46044be91a3059a519c91d91b70d4e0c0a0cdc0990162001417f80910ac655e42e68001033616f411881bf05421c2c7618499039506fe05882ff1fae402480a818705ba0ef464e419b813202c400282ff2af200040488b551256066c0df8ec30397437c8c482dd1116469a0dfc0990541066e05882ff1fae402411190148297499c0028091013200040a580b10372066c0e586c1037d072e284819b81220264000814b016206e40cd85011639066e0008099012202c40dc814b0bb2066c4998b25039623e459541cb8f6a1ebc5939723165106fe0cd85cb1641066e0cd903c8133001404c8b7483271a74262967081331734002809916e903a6b4484d50a6618f435b961d280614bc30193b10b0e1ddc0e84099800a0264058809103723bcc35b863d280617640e7409981d20264375800481d300145ba80e9016202440dc8099000a17640c9849908d2428458d41938d6e18f40c98671289a1df42c1857f1d0610fa0c9c8c3016206e435b81930af2160ca7a95bd2c72216400f8ddf039a29c48d787bd0e2e557c60983770dd21504b1141938d6e18f40c992d90426125cb2d83a516bd064e46186b70c7a0f1421f85670aea15c4ade87e5039a188c609871701e6595c3d2819281d300145ba80b1012206e404c80050c7a1adcb0e85d90d621e0c121817f0ce20b2490a8ddf07e24b6473a85750ae2188c30b83692c8610b4b2b83d48133001404c80e883232644ac140e9800a1adcbc18005264e02c404881b9039603a40bf819102a218f412b818704e206fc24c846913720f12138c0050d6e4ed212bc6b70c7a101c12b94d92bd617d44108827099a5c2498d833b21b2172486241918d6e1364181961305ce15e42348a5b29e903a60488005264e02c40dc81cb04e20644143818715fa05540a980e923510a1e0488005264e02c40dc81cb04e2064431e840704ae0a1c0df849925b20f12143c63d0eee1764bc886cd0b1d064605881b909b2584c24c846918aa32840c8829502b246a2138d327039618f435b961d0162090c0a482c916ea1e0c35b863d0ce217643ad4257a19e558486641cb8d6e18f4bdc979d03962dd43b68583087e074496c81cd246d08be3628b72842f13343bb85d92c2612cc2c741dd8e1e179c30b40998c7a02641e283c30af22dd20e8cc1b0e0656ea0e7cc1b0e0642844998408839b1adc2cc83272b05072e35b863d187a1d6c338419383b6064a0dfc5670d6e18f40c286710aee2dd20c2cc1b0f4a15c41c08ad6829318f435b96fb05921e0c3388e6309b25aec03a83032c26188c30b86d72b86150439f9582826f0dfc1bd81bf2c79024e0008f5920625db441888b32eba3bcc8144091800a02442e69429051d024605881692b0a0014404838b00d715a404e83c50c4e0522006c09d0ad20f12002d267000a06140498299039601ac0068001026e11940ac809121e23efc0c3931c8123024c002800d030a01ac09b815905320294413931b0122158cbc1968f0d4e18d40e64091800a119404981cb016201ac0c2800d000206e40a58ec50122171c7db41cb813a00140358185001a00042b48093053204dc0ac81cb0e3e5e0cb4786310d4e07344968fbe839b173400080a5125a20a441088eb1cbe195c7d8875909aa614c7d341cb81260014006818500d604dc0ac8465053200040528827263623fc2e3892d1f6d04de14c8001125a3e72049c00d00bd01ae0e78185001a001409b8043264e017c14c81d102b2119400080a5105221bc0ee8217039a155c97d81cb261a46dcba6806b0d4e024a10bc159014a209c98d8001089243b20eec0a5104e4c6c00081d7030e43b20e8c001235904de0e78185001a0014000814b264e04dc14c81d108ca0564052882726364d440eb85c70aae4c348df41d1a19646a4a8791a2826f00047eb9015026e40c20e7c185051d072e00092fb3095062e26d8aea830b5b5c0068005060e02c40c281cb0372073c000814b02fe2bf40c581dd064a439c0e890f483bb40c481e81d18b8e1abc1e641cf81620014183800d030a072c000814b037205fc2ec8b2115fa171c87181532061072e0bf84b10ef61b24bc141b78ac6173445d83c7294a466a0cdd0f523d2543c8e4418ba076054c878418582fe001418380b11d664bd41388185081a4b442588978830b137c759809d02fe00340028307030a173438f84b10c8e5e6c20985e92e6610d45808b5303a62d2a0c2c00d000a0c1c05882ff02fe15a4a07827125ea256c404828712f2) (ReplayFast.packedGroup 6 0x81c16a8705160d02ee26d9342812f18d4153929c8123015cbae88b1116e4e8c04b883725ba4ad4a4e82932ae5012604e95a5001a190c11b401f8092007c8e04067aba2001200fc04900ce007c05d809101a21a9c00280f101fa02f2078cf8d05ba045c41488eb01e1045e15980a5113e0544925899711ca5f4a05ec0bd25b903c69a7934881a30124033801f0176024400280b10c2a13741a480d10b4603c407ec82911d605cc07e40f1a5ba3e8a068c6150baa129497c832b0f2a1a2429d819325da0df41e4401f81760014048938726564d04068801f02e6049461f938f132e2d7c1d6850e8177001405b8090817346ccb7691c481335c14002409180924704002970500ce01248be84712375019e80d804980ce012404880990162004c00285d50072015c2b198591032586c40194aa813302440338099009102ce02b8ec31006451204cc0b10026464c0588013000a02cc02b88028123019c02480910176026405c80f1239a51ec8b140f1807213f4078882f10624e8c45389c511664b749ff977b0c7103c69fc975303064bd4859947b21b9026601c8005101a0accb46930912de208428f854d241a22bcb25809922b64fe42ed95a5215d02ee0588013000a176c359409180ce01240028091017202ec01c80570bb652ac03e8819102e4e8cc2c920d2dc615a44b491628177203402c40b9800a176c05ac005009e05cc10c88ad27fe147c2c48565053225bc08b80f101e60334ab3409980720accb469309298225bc412851f0bea045c4e2961b04be00142ed804f2ca605cc8f8970d013203c2048c0b100ce01240099193012202c400980b3a94210d4a604091800a02c400980790122463427e82ba8123001404886fb105d02468c58ed727f2045485e404980ce01240488039000a409472f80b28123019c0488049000a02ec15680b51c42387c7f88ff30e623f242ed828f09be02e205dd027205e5d7445b88370f1902d6033804900f200142ed80b50d7640e426e902d204a171429b804f02e610c46cf40b5800a019c024807909ba1852059c8a51e85012681a804900ce02441568058809340d403380911c6a38dc1838039000a05cc08a8fd30092158c67589970a3e1c4429487590c6a0a6c25695870cb222b42fa809706aa4a5a024c057009240b204cc0cd1849019e03380991f72019c0598099016902ce0338f55013302ec04c80b3026a525c8e94135800a5c148c94099817602cc24e94a112ba001499680d1000a00f4a508199115a20acb4695d1013252840cc88ab0d4e048c4758915228902ee81a8005265602ec9c38bf1093a2574068d5d10ac60f4c0d240bb800a4cac04880050bb64d0c996844117e20c1c812844705a640b4a258d2f0b8a3fea05bc6bf2f01024600297052009019e0338091016e00f400280b1002602ec7ca8fb5292a20944548f0f27fd02ee27e803d000a02c40098f9505320b74a4a88291042203c9068913299a02ec0058f7103060a241dd9836816f024403380b581a200f405b968d10424834414880f11d60014159856305160b749e195550776002c4f680b51ede060c98885d71f363ef40bc86af01fb609c4cb40d1816e11c47d940b7800a048c7c940b3a6560012048c00501625c140484099800a048c01e88a5115a22bc41593fd2d1a462a033c0671eaa00140588091824a176c0b993d503ee4cb4227809105aa2edc40d409182e60f9c092804f23e20d94365869116be00b444183e30c86273a033c0051eaa06a435f8273296a04949e48e3700424f4c996806680f705c4af940738ac61734ba4404989fa158499f4005a4ce0014000913d000a02dc039804900f65a3c2e684d516ea024203dc073000a034431e86b7001a5d6c07e404980e602dc024800501620c1c606814b00ae00d404c85630d7e1734b4792d309aa44b42478e5f227e205c03d8051280614bc0598e6d20be045c1a0872115560e9448f4099816e01240398005029600d435f80d10c7a08ec358800d226a01642889119214e0ad404c40d1809202dc0a58135000a44d4068913a829700147bb4149ad1e1354059413b8d7e1422068c00501a2429a09ac5ff00e50266b37946280e704d40398099016e0014891910b0b9a0a645ba93090a3e066a09bc1170a3e155c40a413587820262039c099083e02c403940d189fa279409a882e8133001404c80d101fb429c89a873122590346058800d026e18f413140998162001402480b701323ddc8919135002603f44af910a813302c409b8c4504c5012699380490d6e026400280b7027624342e693870606230c89186b70832173431e80b111aa3b0c0688aab226504ee002912302761adc31e8005214e05240a582992efa23543678821225659bc88a414b800a28cc8534149827602c40dc86b70c7a587400284d91cc65aec0a4817b0c4605f414c93ad0bea48dca42867124fe26f41858a488277001485380b12f3a2dd42e197c30295012604c800502aa02dc0c385cd037e441402484d92d760c0c09d82dd0d260d620dfc00522165df441288a92ea2066e002977d1052203c4108299038a09bc0a8819b22320eac9e1419ba14e42a416e93ae830f02dc0aa8005030e441489284712241061e05b8155013200140be82992efa4eb4410889d030e11c489a41878086001485391370e624bc489781512192))) (q (ReplayFast.packedGroup 6 0x472b43c3800241321dfc0011ec90eae000906c873f000482d4399800239421b6c00121110da6000907886b700048254359800240fa1aac00120850d460009046869300048224343800239921a0c0011ebd0cee0008de6865b00047ae432b80024172193c001209d0c960008fc6861700047a3430580024122181c00121210bee000906e85e7000484e42e9800241d2173c00120ed0b8e000907285c3000484142dd80024202166c00120c90b1e0009084858b000483442bb8002415a15cc00121190a860008f60852b000484742918002424a146c00120cd0a2e00090868513000482a42878002426a142c001212d0a0e0008f6284e7000484c4271800241fa131c00120b1095e0008f66847f000472a423b8002379211bc0011cb9088e0008e48843700047304219800239ba109c9a52a161e4a103c4fb0d5a219a0f5c1eb17c234a42ac8d1683d707ac5ef85531a3907ae2a6854b17c907763aa92a883a30e2c1c3838306ee552419b41cf9b12362c2a5854d1b1e5c645f641cd970a2e342a58b8683972e845d6855915dd06fe0df8ba50aa62bb20dfc54d0a962bda0dcd5110be60b4a0d2c15926f103be010801501dd066e54e88f91b7d045615981148327064c353850b00021ab42ec90988327064c0cb41998ef6110a0cbc00120d5064e03292ef26ae5a3c9a185050a0e060c16d85d90d4e465c0c9838b1c8a3b3476786ed10c6003446886310c95064e0f5984c831714046d2417182e20f120c3d7d124da12b20bec2e303ed05d637486d50c0a100a0b8c2eb029616e20aac6e50ada0efc0a5c56d026f1d341e241358dd2191c12241178d5a119c6ae40e58c66039208ac0a5240a43f2068c43f01a103f62ed80e881e319ac28140e58d524f5a05cd7ed177a117c96d95e30f8902d6ad987fe81631aac7c940ad80024252048c5610f31020e157960e80cf13ecc06405f8d56075202bc261006e2714429821a808f596cae6401f92764012002c1dd2b79000602f800500ae00d402380012956522a000c001003e02448ca404780ce51cc041400580be007c00080b1012202b40028fb11f1214347cb40058162019c041800509b6011c49c81250e8a5d2c82f818b016717845ca40b19de6020a056c0670106007c0008c211f75020e04180ad012202c402b814b29320162058c01f0002470c0488083015a00140b985db009e00d403c80670162158c675899730b24b4c28f85290eda2064984961b0526097c38296a302e902c6058801f0002052ca44882f23c21a8ca4e40ad815a020c00f8005000202440b78ff924264022056c067003e000405690368107007c0008fbb0122010c002932b00ce007c00080830bb605cc2688c39086202e48df408380be0244021808280bf00140b7805e812300140c7806681070014092932b00ce007c01e85db02e6134461c86510a3e12b445588a5115a203c90688af10561d9c08b40678122000400f91eb00ce001474f806700be020c00280350bb657444e586a70eb2025a041c0670166017c002801f00023edc02880831f624ff445887331c2206a42ed94032ba2272c58385f50d4e1d647c482b90cb5020e04184b881674c9c033c067012305bc002406780be03c4000801f012202cc7d38035238e1d6407280668167007c00080b1002602d405991d923323efc76180fd23c902ce00281730002007c05880130bb602cc58282b310424c24457851f04de569409a813712de1d748e740b38002007c0588005002620342ed8f970166463c08b85f7026d02d60588001000a007c00980b523323efc02b949922d6200c8f284fd0002007c79f800502e60a3408a90f081cb1a9c04b40b5800a02c4000801f0026176c7dd80b519d6147c98482b3232902d60a582b3016a03920a5c01f00024652078c01f0002470c002805f0122007c058801300ce176c0784117803e00048c493fd231d03c69ea87ef0d910246078805f0122045c00f800500020554995814b23b10556000801f000a5e94878803d1f7e60d40b9851f132e12b48f2832d1149045e02f8091022d052e00f800500025e9476190f10e62479209bc01f00020b8458282b310420d4445781972eba437a09ac01f00023ec47b987311f6d017e00f805e822f0014bbb983481fb086445b93fc81e3007c00091c281a302ec33840bd8f0615eca3082ce81771adc31e8c1b0e0603ea04cc81501322a542ad897e813304dc2aa898c803f007c5ba80918bb6001200fc00502de007a024d7e706b60f1200fc049003e3a7c00240498092477c27e80990092034405e809123a63cb4794919322ae5d72048c6bf0122474a04cc04923be012404c801f206a03c405d80fd1f2a4ff445888b72746217c41b876681fb14dc26d80472e962e5205dc00501763eba078c00526563ee204cc01f2e8e3ee2024c09901a201241cf918a809302f427e828b01a2026400f800503523b5c23b85db00910346779801e817b40b400f800501763d54779801f013200142ed80bd01a217fca01852f02e649dc07889b30902171407e94ab04fa2cea07ec5650162014c25d86071b6e4ec41cc87311c3503c681587311fb1034600281a91c46465c80080490b8a0db47e540bd800a176c00f80990d7602f413e94030a5e01440b989cb2c5e568c2188c1b0faa1c645fe40bd8162222400f800500a6) (q (ReplayFast.packedGroup 6 0xd6c3d183bd08a207c20d0c0ed24724c5c0d0883f06d106862e89317247e48e408b89ed01da06445ba82a305e60bec1ad8467077a29144f9845116f62d6c96795d0832303b491c811713da174491f93172db606ac0d08191047e0da20c8c6b7032108fe17982fb06b6119c4ce83bd03c629120d0c0ed2472045c4f685d1247e158c98b841905e60bec1b4829906b60ef40ab81f105ca58c412e411782861fac22a96da81db48e42e8923f262e19ec17f80ed09d608fc08b814312da0684b6d423f8ac603b41e292390ba248fc969931722e646bc356829905be08fc6708cdd118212c4672840d05ca1f0c3e58d5e847f08fc2b192d30cc2199433381f910aa565c171411793da174491f93170cf60bfc08b83c3232e0ef40ab82df02e630da08bc2a313da158c2e8923f262e19ec17f80ed078a045c1de815703e20b944b1866718450b962b181e32ba25b6c228846e83e3158c2e892d303e233ec67a87d30f9633f44608d0083e3158c1e286672699045e1518563078a19ec2e8923f262e0d6416f846703e2045c3308cda83e3158c1e285d125a64d3446081770cce5c9c60c40eda472174491f8563262e027424782e70546125c17283590d5a0b7c2338491145227ac50f92bf03e212c451780ed07ca2862172c2a3247e0ef424889f3149a129452282e50cda5742252c7d30f96294495f8a56892f2acc43d96da89230b7c2338a1b255e287a247c09d078646bc8cb815705be05cc4cd44898566611494e4487a6260f1c1c187a2890b31044e1447f809a201223ec25705421e241df44758aea244443f425b8136250a113c43f0b19085e04d84ed0d32052c2e0417b9c8a180c92c82270c521b849f483810e3a06ea05ec6b70c7a1094b0e80bd09aa5a2426a965d0a32026c2b3843f02f626ba05ec7570d6e18f4b0e842500363ddc2b38565017a51ac10b953902a237ac6fe96111c0102f6212863d01be1adc04d9267017648dc05e86708037006c1418c39111e3eca00dc2830b2230e404d95d10d6e23e400d82099c2a38440b1c5c502c5006e141809b2ba21adc434825b0d8a01342ed8209080613b42b385652a724db400d9825290660d2201c09b1182161a104c09b0a5a149c201841104126092238c5db1dc5111e29b819a82c71e2435381628793499c7aa43998d6e30e4062975b088d0db6b618460857b0af40cf435f81360f8cbc1868f2b964ba219ec78902c50c2e1c3806d04cd0c0e2e288f2836b06d472642e9867a0a4cb199853104a13b445485b30ce10b765f18be10a9e2f92166d26706150afe2d385a90abe14d43108e74850f5b343c941f98ac61734c2941dd8b8614220d3c7a3036a11c20b1cbb5173e14045de413182c6070c1eb813102de0182098c8c5035204c20b1c8c52ba2176c0d482932c8a10d40d390071c46058c25b41a78526591421a88c52ba2176c0d482a722d23b640b1c179016a4844aec84850fc60d7c1ea8771086504c62ed81611542065c09895d9013603ec8cb95d1034e3b640b18e451d99069eaec8179242212143f182bd0bca25420b1c4bd02c2065c09895d10d4e05e42ed8163034e462a0b1c5db1542026c06293432ba205e474b84dd24b6030c166868f078a07743f1827b16f10586ae880b582f2176c36489bf057e56242448567057a02d40fc4061981a0584030917305a6176c28293172ba20a4c0b182bd1d2e496c0618287059b3a5c04d86c90d261a3c1e2818d09a6137476b8404857b05e495581fd19aa5bc4b1741638bb63e140bc93172ba21a9c0b142878ef60afc99684890ffe159c23a416382c60a1c7678b06850f069c7668b06834f18d425084f50a5e56ba0b1ced9160d018660681610bb6141498b95d101360184bdc970506520cd447c925b018e008400a81a702c62a5c14392b9057a108cb1a42bd82f2176c4b188cd22bd0a1e16b91a9235e12ec2e2818107da1e12134d02d243a40920b1c3292b9609a20b0c293064a065c0b182d7015a048c13886350bb605e424381f903065c147c2828711ca22f44f38e9f0ef60a1415c816104e50a1eba098890ca9058e2ed82bd23560f240918b0705c501862ed88c50ad25e9419282cd00c2058c143917282c715a40b196af118a0c942ed97a52f2e567c16e91ab07920b5c45191a9024609ac17185dd1f0a46bc96d969d11c60ba216ec5db2f4a15a4143c4131e110586431828a80c30b342ed97a5118a0a1c17d8369024610740b0806106050b362ed97a52b4a1c440b188c52e0a00348b9839926a6104c28a40618b22176cbd295a502c6231403084bd059a0bec1b482dd2f2e107495c851d0ee2149c3d196590a4a0bcc2e28537046a362a166c5db2f4a569438888c5013a2a84b82800d08ae3b841cc84c726a50186462836d2e0a0034166806105190db61b68f8505b90826011820904cd11ee22d80fa88bf18f421280c50ae210fc22f44779426496a23ad5b30f5211c622d80c688bf2b5c338444980e2274a223c62b0ae111160a8968a8887136c138915300b11106933832480fb00dc02e846510da01f209bc74f026d10c636b97c6883f1adcad5440daeca5c8ca8644098a5e05cc32844078aa62d620bac2c902e9100e38a86dc82eb05d407f878f0c161042200c09b07c50fe63578096800300042da43f1800230721e6c0011cd10f2e0008e668793) (ReplayFast.packedGroup 6 0x51641eb83070172392c18684611d2e391487b946d27b103567cd803b00b20a0c033923f0d8a499c0c880d51ea90646168857f28c10356151801b1eee056403386c5247e0c1c7d1830d08c20fac0708e450bea3dbcab5867901aa30a20aec03b05820b0c7be40b98d8a249437f8df480cf006c7bb8f9300ce0b8493380b91ea9040e3cb8d0c817b342c670844d23e65ffa05ccf93017a019c143890f1f75019e01d86c10bb21ddcbcf80671f460164a30860d293e1fda033c03b24ce03fc7a592670bb21b0407f8de10eee5e7c05c858d00cd03fe360823e81731ddc2ec86c12f3e16342c592671409019e3bb85d90b0e147c2c581510d825e7c9338c4b064a189c0f6401b80365c1405e401b803600ec196823b0676019c12b81731109019e3d5801b077e0b3403383410bb648fc7c982871351006e61c809b002e0b8c47c92672ba2006c7ac8f5b02c63d4a00dc2e32686006cae88e9724b60b6c4628c390136005c47c8fa300ce00f405c80ff1f3a058c8d740ff85c623149a1801b2ba23a5c7d184dd1c8a030c2ed923f1f26285c15787f90a3e100c0c684488173019c00b89fd2351019e00b803b00ce0a847c18e011c06026c0ba4067802e30e43c185db08e213b42b28567247e02f43d080672e1e0b242f58e7104125a8a033c5db08e248fc05e8f930abe30e400d8fa3093e00ec7c582551f1100ee14182e31f76499c7aa80b90bb21ddc01d8f9300ce3ddc08184ed0b160544a3440b980763e4c0338f77017203fc081865f1f7a081ca348fb302a212c2081c00d0c6e51a207fc0b900763e4c14192671eb603fc330810281ff499c0c88f4f0076378c05c804d1f260a0c0ae865d01fd05769338f5b020710041038f52817300ec7c9828305c60a1c05c81910076040c70582428207083413e92671e9e0a7c38d8cb2807706447cd92671eaa00ec3628283049e0834161967705b61e0c738822f04165ee491f92570bea069428385cd0136019c14f889510c2492c429815d2b223e8c12f84b310d212d41a58113020607aa0d2c2830d8a0b8c0c88e1111ce3e72033c01700363e8c24f81a508e2157c0c78f93017a0ad41508067077d0ad69338f55041a063c13e80bd05ca3e4a0d2c5db0322083493383411e9e0b8c91f8f9304fa0b920c8c28305e6243417981a51f461b14bad82e3060e030400d8f77079224fc17d82ff24b6030c0c18fb31c16064416d82b51f5a3ef444a894d10c50bfe7d98015060e03047bb8e0b05fe0cc44438f6e86630034198959713be4db217fcf77032306447d842fbaf720bce1718fbb079206947d1801b1eee0564a348f9285c7037c05e41a5a4ce3d5415a82e31f26037c0c78f7705f60694ae5882905b6203c44a8fba85c70bcc17142fb89560b8c6198f9285c70c1c05e8f7702b20b8a179c20d060e09f405e82e585ca30e404d801711f20aac10685db05e63edc7e188490b8a32c2179c2ab002e3ecc7de87890b8a34d2172c0bd187202e4330801b05ca068c04d83c5002e15949a184dd0a821122172c01b01863a5c9a1419d833a031cbe5949b0e790b8ea348fba817302e42844287850e3ef2170c46d1f790b5e2008667096102e62e680b8850f1ab47dd40b99f7a02f47dd8f932ba23ddc23680bd0d5a02e404d88f9050e172c9b58d8c850f260c24c841d10b902e623e80b884330fb443240bd817a18f42008282817b4c3c1418219079202f47d1825d8d6e08fe2ec877705d1086614180bd1186109404d8f770c7a1adc7c99267242a2dd426e8e9708b23114376843f0ace15e43d28f6f06ce0e8c2f781db02a63d6a0f6c09b0789064609c816180d63dba076c7eb035e114c06340e1807a029c4d2882910420b6c407920b050d02de91f824f016d036626c8900816f026c038886921ee16c42d684d32a4239d2014c0f900b1005e98b8029016e005c98b8739032d02de74f8299262e33ac28f930904e1005e98b8017005305bc192401781da06440b082190246005c15381ec802f174405b840d0322048cae8816101da027c2b1931706660cd411f934d1176005cb7e85fd2f6629e47c282e0802f00a400b817903c2038416b96db01b208f211fd5d1066a174494541ed8ba210344ba85d1140602dcb47931717f607b4bb28a0d047e1f443db92b713ee05dc50a423f85c2153c26a919b13fd07b62e88563262e16242c38a0b01c207b462088bb092e27bc4fb965913e60f647c282e284330644153816101da027c2e88563038624dc4ac82d505a60f5c0bc8a0b041a258cbb28413084610744b38945128225241ce835d086e1f442394161ad96158c1e281610c8606442e8931703860974172823f02be06ac0b98963022e1d6410c423f85ca158c1e281610c8603b411f8173146d0b962b181610ba20b9210cc21907f2303212ec1610ba2158c12e82e58b720f4cbc0425d8ba2058420684d50ac60f143219705032203b4969809f047e0a9c16a84852626596412e837f26bd097622b8874847f17440bc8a0b022e0dfc8cd41f189aa06820b0c5d101da5b2c2b18171078a07c432386d50be24d343c28a0b2de6102c95c816083e30fb49a641ab807a00d47d141a18ac605c40aa8135090d045e2b192d3022d064698b80ed0159045e1378513277103b691c811713da174491f931701da06440d0841909d60bcc17d83690532))))) (q (q (q (ReplayFast.packedGroup 6 0x2c60078ef305161104007932700024fd441088af103e027cbae80b1057103e615982ec8127054c0c482a70429003e22083f104e20c1c07c800f0bb605cc092806927aa0d0c087811f299e5cac077938e801f03e422081c1001e024c0fb84d9033907de04984412c26098c15c8273120e0d42007c1c101f2003c0fb850683ff4bd444d880912f22444c058121127907de22084d9015a0a140ce84e30885035e06b840b0b11003e2208299007a127c35381f70bb202b413182b9050a2c1431984fb10424a7400788810eb20d442af937e83ef0c1c364402f860e00bc18441c1838217342b18441007a02b4142803b8d5600ea0e0c5cd0ac6110414c8093015a098c1a88b051052225cc2993090eb2147c27b81c505cd03e62208299060e0004a60930925ba17d428f8821104a209c45789c5263603e405682ad0382024c131870102365eec00481f704de111413941f7807a0ae4b3c83508383000404f80170bb605ccb7e85892b460704bae821b06860164145804f134607dc2ce93a706d626549d841f791b249c427941c1802e0ae207cc44100020a6496e882911d6208498485210a46147ca60849f014a0a140e081f70bb605cc07c81ff306a1d6487e83cb079a0a54c1d830483ff176c18395a50a3e07fa0fbc03d093e0aec1cf977d053213ec31986ab10424c2494e84e70a3e1d64c2490a68383029422080010386046cc2082b900b2171ca8484e306a1047e2ed93d502e604940fb844f07ce005c1c781c1023e05f43f68508821f176c9ea8173024a07dc22783e7002e010cc1a97a512c629840e084ef0ea20e2c066810f048e60c4a67420989b20002103d42b1d7d07fe98482a705320eaa0dec23729fe088a068c6b70c7a176406841b98f764b6cbf587c48023499c00883248357076c53880fa80d3176c00b806907020e1c0b98125271e07dc12587730381067615c8263051610bc1a84195837a0c9a0b0c7070e6904c61878cc6822b004400080a501730a2c15c94ff04c500467798010814b02940009267103e02c6192801704c6173401a84d505160bdc40c93a30602278c28880a0814b029418383f10881029600b82850002065c1318271088217342b180390a126164353886b007602b4abc97cd05cd00ee319848880230c1c1f8400180020a0a003d81107ba496a000c03b1f2600447bb80a5000e058410480b9007600041bc83850e4a1c9c70a849b0d5e11b49b5819e800f05841a6837f06e204b4b214001802202c4b2b803b000e0314058810700220584052820902fe0f24103809b022a000493380fb071a187c1d7813105a6013cb9d956d00421bb2098cb5916ba2d2c3dc8fbc8163001c06280111eee02940bf83c9040e058401d800124ce5204b2182d306c22c04a8a86368023029401d80010262574402686a7000e0314aec80a501720f2410381610c6a00447d181ab1c164304626401182c2176cc1a8759079202e4ae886a7269223949258635014a05fc2c4855f0136082408a80072bb203ec462815d009a568c06282070076499c9b08ebf15ae1a9416d942d2aae00440ff8881016206e46ff84f51c0502c6062803b0fc6484414096ad1bdd02960038161000202940588f76814b026c0b08195009200ec933800105aa0f2405c82070c6e3dbc05288291042209c407889724164c6c0ce82550bb23e6c12bc3bd09ee27d46ea8759277e4c1212ac1c30076499c00082d50792081c08a8469093233d41de91af30aa46a20cec11500763e44bf0917281630314380809b0bb65744aec8173306a013424087850da21c4c3ee400780023ee401d8fbb016218d41e4820702c204540008f931f660b7c27d82551eee06742ed95d1016a05cc7b78f9b2b5e001c4d2425580763e4c0b0890f08ca11b47cd82091f79090e422828e84131764b16416182c208241e4423b8f123002104c51f2612081e01d8001054e1bf20d2c6d326e904569338f5501720a9c08a4135826a4c4a08ac283022a1c042e680b90076100431881a516fe140c26a8fa3035607e47c98fbd0eb21abc94e41a5822a1004321809b0e02158c2e68001034a01341e985b9078e045c0bf8484834b045404d87010b9a140c73684dc822b00ec7c980b9034a5434137875902a204547dd41a58a3e4c240b0c52f1f4500ee000803b1f71039635f81a508c100ee9338f550506082417a97b902c2081c197832900765c7c16d86a700c63e8c82f82a71f7a3ecc072895111de1d64947420982c21afc7dd803b1f665ee47de82832b9605847d6878900765ee435f809b11f2496c03685370a8a062c3bc420782c21afc7dd416180763ecc14197b900760584434893f034a3eb47dd8fbd0f121aa422341a58a1221a418380c1049e5ee404d82f528020d1c06380150cfe5d8456b936c82c30a0cbdc836d24ce0a0c2838fa300c63d6c28485c300763d643c486a901aa3d4449f844681ab1e2427d809b00e243dcae5818305b60afc47880e480770a0c1e480d5007505763a983d481ab21a4000809b00cd02e60008fb880cf5ee4bc185cd0d7e068201dc0631f45006e32081ec8003019cbdc806700363ddc01d80b9058205741968def1bda3e2c171923f0b9600042e68f8309f61e240b097e110865f9205cc0670d8a035405c833b11cd02e6362803b017237bc47340b9845e1ac43628507049e) (ReplayFast.packedGroup 6 0x57c81380e92075057e08d94ff099e47620a7d137239a479408d8afb05ee2bd440b867d0985052689291bd236a53fc80e40bf817e3f9a090d1b900c640aa08fc00f00da06b4061410f801e022408790f70186008400a8509023e4a14230858126d9047e00780fd021e030c010800d002613b42f4814f0ea6191a087c00f021e06b404580fd049e022400685ff1d666124086874b2b32150208ad13d0d5244ea087c00f035a0224127808b28a2043428384b328050436007800d08c2548472040fd801e093c04480df0d8a5d6400d828f001a08bca6b95f10c7e548412484b308c23a5c269401b801e15cc00d40e98a6e08ea070c00f05e206bc06340d98c1a09f2054c08b0151034e00780ab113202ba05fd12700c6450205cc50101725ae42a48ba48173152c2a78ba2816315245e840ad95ea2ba418d8ae281030c6418d808130c502a62fc800e813b45a425b8a108133003c04c80a505f215bc0d8809c814b129c007409d83da085c086814f2a821faa04dce772625026600781b1018d024e3d882a717ed022e00781b100d215bc01081b5254e053c0b387ea80ef3cc40074069817e003a02fc0170b22017c01880632275017e2e68069247e003c009803900f210042e68017214e158ca0498530cbe1e0c24a86672c664c24c2c88291042147c40c88b1101e482c137815100ee017c8879171220d01de00985cd0ac605c496980170a7614f4206956b10ea0dc4096405f80be44c488e8ad32ef5017e1cd9171222900f60f792752a1900c60138031001e004c2e6801724ce00f428f805f02fe12c43ac877b0342036400080771fb65dd488640778072005c0e38fe714623f9202fcfdd2eea46aa01ec00f080218c400b950d038a09bc3ac911d1fba46ac8b98151007a0a9c02f40318026005c85383d7077a012401892672b3900c615280312219009e0138069801e01a4255835e80d3003c009815f0a8500a6007809f23520b547458212804f009c0149134808f055c017c00f05460382014c00f007a5c142ed95d1265a2dd435391e30052496c16d802f22d246a40238001272a269485d4047807a269402390ba805f004c00780290186068c99691e32bb203ecae885db018a00ba023c00f007a12ac14c8f2123be101403b9816805f3c840268479057900a6007934309563a5a013d2672059004e04d800e802310fc338400f8052009c00884bd001e499c1929783005e485428585db0bb202e41428013033a00040c981fe805f01a42ed80292f06004425e802709561374017889b24ce0674192402f805e009c28f9267229e0c92017c069001e15fc2c085310bb6009c0148047002212f425584dd005e5e0cade86750cf2118c13986410742076c5db80a925a2126497a844a80d3009c0148047005e5e0c0078b75037209ca023c093001d00be01480270956004425e800f24ce0c9401784dd047e269a017c5070053004425e800f24ce0c9402680290bb61734017872500d60672017c00f0d821adc01485db0b9a09cc280802f11f21fd432f843e805f004425e9267064a02740ce4029801e1b0436286b7009a004425e804700d255e42b1840d09324b4c13980290a5206dc3138791078900a600786c10d6e01a4b47856325a6011c362957909321034014950d0cda230404c808b005e0652034c02900d202b400786c1134e0292056c011097a15142df974b18765a9a052c0a5002212f40239267064a00a40908809033902960138011097a011c0349267064a2fe428f93ff115a20ac05285690339029693383250d1a162a034c047001e1b04362878309325c8c35b92db033e09ca023c0290086003c36086c5002e05cc092806927aa043c3c1817d10360e940fa4029802212f401384ab04ed009e0078027009a1adc1388533264e500c40f852f28e60004052860301a614044e5858701624ec2013c02704e2499c19293270002029428485db0bb204542ff905f016200a405684990f7e011a014c0290a5e003c0bf87830e1902c60089267037a0c92023c0ad09321f12013c2712f06003c31e85332806180cb0e802927620f140138011097a1c0c60d852f00a2003407480fd0bb21c8c461832302fe02b40238a70815b004414883c3065604e48d740298a5e4c9c0288353069a0dfc1b897b72c6a04b2008c28b00223bcc1384011815a003c008863d05163adc1a884ab0d6e499c19283f104ba2354af594d904e60b9c41485f508ce0abc44b8028815b003c008863d05163adc1a886b724ce0c940a9815704c60b9c2ed878305d100a6338875926410046056828b050a09c40079267064a127c00880170bb605cc995923f00020d0c10d8197057200a4035888506a223841394011802202c4933832504c6065c48b82728163080400740ad9de60a2a049d267047e0c92007c00f08823bcc99380010126029405c800f1de6176c93b855f0516003c9938093050a02b431980a500021e6415c4093815a003c2ff9327000202c404984a1023e05240c4975d09ea22c40e085db095249da0e0c0b1001e17fc049811f029206249938001214e18d40484149801e17fc049811f0162005c0a4832683130aecb8282c4823f11040079327000200d429794ff05ee20649d180a102a2054c1378348812702c4220800f0bfe4c9c0008ef3051a0d54b82814905120b1c2e3811b0125)) (q (ReplayFast.packedGroup 6 0xd4b4a80fb02a6046c7ba40fb801e447cb61912681d3003c2b08089000218cc048806d223e062c894406d801e0224000807b006a551a017c02f00da3bcc8e040bf878202fa036c01300da019c8ef40d5802617342b1817080db164403680bfae0a0352036d1eb23a6003c04480012eba22c4036856128a901b604590ea805f003c0458307028a00bc12780bf00da3a2487897b921e603a486e80fb21ca39dca8c40fb801e004cbdc807b0116022400085910b8a1e2429b94ff127e23e46de85db214d03a6007806d01165ee48798307028a00bc05f90f11d12093c044800100e236d4ae590f701d255c4853971f0a8e1e2408d8afa80db5ee40078307028a00bc0368db501d204548a185c701f50456007806d00e200bcc088307028a093c87b97ad09a61874ae582db1b6a3914ab880bf093e599407d9141022a18eca0640fb801e01ec0448197000103a6007802f060e05140388e452ae2477a036c00f049e00bc183814500da39dc0da838d0dbe1c9c1e3406d801e0c1c0a2802f017e0224000806d1e4a3c5479f856104ca5ee47a0406d801e0c1c0a2802f017e093c07d82f1071a01b406180e92f7258fa074c00f032a093c1838145005e03ec178838d00da030c0c181071bb624fc05f8089000201ec01a814f03ba5ee40744195801e093c1838145005e03ec178838d00da030c0c181071bb624fc05f84ab01121b1ca9e87a709ba065207dc00f127e0c1c0a2802f049e12ac045808924b6031c0c191032a2606b407d86c72a7a3a5c0cacbef0b86477c074c00f060e051401780bf00f6027c04480010ac25a5489780e923b503ee00781ad0116031c044951303060c1c0a2802f017e000403d803502c6053c12f85610a12170cb4a912f02a6214205fc00f049e0bd4b8286bf2d86031c1a3951d01a900be009800f033a1eac0ca802f06e60ddc255807b013e022cbc1850903261bb407d967521ee031c010801505ea02fc1db83af0356160c2bf956c833b003c0ca802f00f6022c04480012f725e0c284914321e6479c2e18197823654220cad5d1005f00bc087c5db02e6049a017c08b21d601ec04f808b021e1d2401791aa821f44ec00786c701120004255807b02a6597c08d94d9104a17d44e2821d2f763cec02a85cb0186060c0874181801e01ec0448001006a022c86691b1236e18cca5440d58d7e068a069c00f00f60224000925b02c60154af3407ba4ce003c06a80d305ea031c0c1940100aa037cb8296c30d7e0d1c03d824f01163f5471c90271fca5474504902e81ab003c06982f5018e5c1404583c10325034e933807b206a2434816800f0116093c362923f0bb60044bdc85c3011200040c080d501a63f4a06ac00f247e176c045824f0d8a4094008c00f00e243dc3768011022247d2069d75d116a233c29b8561307a09947f4401180265164a90801080f7003c06a807b30d6314c933970510d2005c0458089000240dc1348fd280f7003c06a88bf032a1b1c81c807b01aa5c1431a82db002e022c80d8fd3093e40dc9ed902c80f7003c06a819b032a06a4127925b00420054036819701a606c4199924d1c6e06746ed826b00b20adc03d901081a7003c06380d5033606a4127848b03c6376c0698e3683630ce41499267033b003c0cb95cb01aa065436381b12572404481c80d5032a5c1400b86a70ebe40dc31997d1033a23920d8c5db01a9065e00780c724b6035400b819b2e0a065436387a70352093c0f481e103ce034c71b8ddb076e3a5c0cb8a210991066e507800e832b574406a4163801e022c0ca40d5a4ce03540b1978320590356007816324ce022c2c8819b00e25d6cb6190f70dda0444b2e97b90a12170c81b800f0112035481c41ad801e022c1cb925a8337058c2c881a30336499cbdc903883033f9c2e381808347003c127808b05ea5004063806d0c99066e00787ab0b22058c9338509127e170c0c086a90f12066c29b90248303003c045808900023f5c7f395fd2051058e00986bf0d8e060447c926702c50676045819c82c740b481b8163207106768168fd3292240920c0c0130b9a1b1cb4786bf0c9207c4933901b0026003c32484010d7e5a3c04484dd034a06d40c486c70b9a158c0b8853508de1034933819d1fc6004c00080390b9a046c2e5855d0302147c1f681c50f0906763638c52832f1b1c81c4195a4b60cfc063806d0595064e1bb95068317003c31980710f121aa41814137802604dc3d44189801e0cbcae5415f9192057c6d987b51b5d057e3d787c11b61052642587c702921f2c3e18d9482931f1c6cb87d11b99048620b87cc821f4bfc0ec40fd95be2bc40e98ae881cb4e94c37408baf72022a070c149226d022e045800f2d860224072408b801e022c08f80fd049e0034a9080e1021e003c038953709a5043e007808b23c6499c46280fd0112000481c85ff021e53fc89f410f8242476a070c10f02be03820bec7890a6e062c4714167a3c240dc89e94ff23a9057e40f850113c50386007810f118a1a9c070808b0f4e03f40af966523d60cf48ef415f801e093c006952124ce1a9c045808902ce17140be90370f12057c49f84dd143a40920afc00f0112057a0bec5c500c60cf48e14167a4ce022c8dd80632059057e06a96de82933f840319120817f003c0448001029200e40a780e9017e0c7489740e98236) (q (ReplayFast.packedGroup 6 0x30e403a8059017600dc01f40758162140405c401f805e007c306903480af029c2ed800f00ae029ca01925709aa005c49f84b300ea142202bc02f264e00040299005001e029c2ef8509265a500c993800100a6015c26a9025002e24fc25985f5206e40b429b975d11621ccc463831500ea2dc45c34057801e00bc053801709aa24fca0184b3264e000402980f100ae01bc56692712c2e072a05ccccd19a615342a58bd50c363362058cbfd0e12186c058810f029e332a04dc00f013624fa053d32700020fa4029c0a700a6003c00b8869127e01e4a0193430bb65744259804d00ea015c39292570e121f9ca5593e50b0d01d605c8ba7174215545d64057801e00bc00b8869127e500c02b8075166a01bc5ff9271016702cc5754075801e00bc00b8869127e500c25980f100de2ffc9388281075a2fe40df81cd0a020c645d54057801e005c434893f2806015c259807501e32ce459b85490a9a152c59d8ae3167e177c66a4075805e01bc9d08bff24e207aa02bc02f166a4e845a6405380a644ec01780a728061834a55807901b2015c14c800f0026500c30684d52cba5b7c0388cad0cca03c40f685ab02f6418c03a820b00a200ca02bc0a7013e500c02b860d295605c202bd13b00a7014c05393f5104a271414c94030bea52ac07c9225031e015c87d418f801e1924a0184d52dbe188c10340539de6003c00980f92806181c3078053014e4fd441088af105223ac14c8ea51d4244b4bae91350466504c377856b048a18c42e6898e81f3500c2fa80a701f244f2053c0a702c600bc9968017232e063c2e2918a831f003c0178869230a003c01788692806005c49f932d0116495c8cb85db0a0a12cc017800f17f2005c7698ed72316484429b83af046a073a0c5c02f232506260098e6c814f00bc88580a7030300bc0c08c3923250606007802f002e21a449f8181231600bc00b808b232e46142ed88e2830300bc8ca40a7805e4654007802f0c9200d4a0185f50c66574405a88c50d4e45cc153865511da20ac0538157217905d6017918a82e300bc885912d188e3f8a0b1c02f2215053e2a68cd0828b003cc1782250c5904ee2ed85cd226900fe81b86ab0d5a40d481c803f187240b4a138fe281d3003c01780e8824f0aac5964123805e52ac8c94115801e466c73b974a816302c45e9410f8aae154466440b181622f3a07dc02f1ff9001e0078013000d03a6997937704cd0386007802f061501be007806f049a496a06fc02f2009034e08d8fe2817f00bc8e982b3230902de01783750702126a045c013001e204c23d80c681132bdc578854f15dd01ee39381db1e7901b600792a524b5019e01782d280c7004c0ba402f80c6003c03d8067016e022c069806d005e093c362808901be0b6c13f81628117003c009802f016e02fc1838067181a5d6404484dd1d4a544203dc013016e019c01786c5247e022c1b9815d00f6034c161834b09060e9c2148583085501ee007808b016e064c06382db00ce429c0448001135601ea06fc00f00f6022400080350116019c05b89a5214d034e00780bf0116429c01780df011200048d4911d222a5ee42b08b10818312ac26e40bf801e093c01786c5247e037c0458010816f063c017406d801e0c1c0338c0d049e00bc362923f01be022c160806d002227646da406d801e00bc3629759247e02240364067801e093c01786c52eb248fc06f808b0112070c0338063002201b60c884dc80cf016400781c3049e00bc3629759247e037c045808900ce137405b801080cf003c0098ef300c60c1c060807b053e022400081c3005e037c01a809f0116059c03380a702a61444743951080cf01ec14f81c3005e1b144148825101e271444a82db01a5018e486802e80c315e40f08bf880b7016c007402f801e018c0d4824f033600bc00b970500f6048c0308067021e376a033c00f011602240008efb1e1639e4515898080c3003c03080630bb65c140cd81a9002e093c0178089000249dc0b981270abe376c79389d711f5018600980670116018c0cd815d0bb65c1400b986b11f23bcc0e1802f00f6027c18390db2396475c15385c50f12360c69a83bd00c1019e031802f001e022400086330bb661ac779819b0352005c12780670f323c8402893f30811019e2ed89e880c7004c0318ef300ce003c01780bf0c66022c03690a700c6022400080e11de644b2070c091226902fe007801300da018c77980bf2262022c853802f0112000431a809100ce44e2036c063017e3bcc03691d501c200ba05fcef3017d01b6031802f00da03860078089000253ac03d406d9de6022c86d800f00260224000811b005e18cc33d807b1de600d40a9806d0142209441389c526364e2402a80c3030607642e185cb161206848e84063af7200bc03d8063001e004c03d808b0112000407090d7214e046c07d90cf29fe4334b6190f721aa23e4a8984ce81c3003c009802f01c2060c87b80c705ea019c08a912101d2449a08ac00f00f60224000803502a60284a7c818081f7003c00980890ac606d4bc1968f0b9a103423784dd0312067a070c00f005e022407d80e12d1e1374ae582db2246003c03d8089000200d40a980a11052209440789c5054e60fa070c00f00f602240008035013e478c8b680e081f703a407d85c30b8e04ec89340fb801e1584044800100f6) (ReplayFast.packedGroup 6 0x6407285090bb6006405181cd0ad201d605180e50a12033402982170372064c3808255044a060403a40e5839606e4029869301af134c0c681cc81a306e49d481cc819b072c15a868f2f05012e2ec85830a0208940c781aa8033028c00c81f1040a06e4162818d00a6085c0e58277010612ac0e681a50182013c074823d06ca05c200cc1f106ea06e4162818d00a6085c0e5827701c207dc04184ab2d9e012c0e681bd034a037400c80c18bd2184205fc14b034d028e051926701bd028e0519343010601e406040a3821e020c02e8163017e028c0418039284e0bdc08e81b2817f058c124807725ea15a415c81af017e08040358245044a022c1bc872501a2068c0be81810d4102fe03b80830072509c17b80e5035902160418059248a062a041c01f02f501f60c682c480eb1cdc0d54073848a099a028c01f23660144c2080011e26019402181c1055658cc406882723a64c6c03580ff21b6475c0a9968a80a36104000820d225a07ac2ed806f052a4f5201fc15d085900de0e1803f03922e2401b8af0807f2c6c570803784ba0ebc0c0402f8bd207ba00fc02f1de600dc00f9327000217fc08781a928ba05d2017c02f006e01cc06f4037a4ce4c9c00080512956030c00f802f010601d4779808500b2404401b9577055201f401f93872059021600081c3201e046c2328ae31666595c117408387ae4c9c00080512956030c00f81c30106041ca43812d16660edc1d4846d167e080c5974083803e4c9c0008051018652ac62b4075838609fc0c78b3280a3500c30686070c1e007c9938001005e499c779852f1c6a38dc81282af276240442328051205a17340c4950d02aa4e1c10c81d1026a51f2028c11b2eba171c09c88b51fa64c6cbea92f4805f007c9938001280600d401780752956183c303860d02363bcc02882f710324e8c9fa80830225014629780511e223c4c8e980bf055e4ec4b4691a5033620a4413846502b218c4475931b010a077a03ac52f1d7e043c75f8249005e007c9938001006a035c03a80cd2966048a06bc01f264e0004a7f80d18dbe1c9c1e3819c819b500c30693270002092400f8035013e0abc1198159013a4e42017c02f003e4c9c00080cd031603949b440cda80617d430680b194ea016203ad4030c1a0b34066402f803e4c9c0008035013e070ca01881f1de614bc06b936910324e8c041968d022600bc30480b100ea17342ec80d102ce0a44b5b8b3d0cfa2d0a089cef3003e4c9c00091d3235653fc18091de819b14bc3018609276251f40f140218042033414140d78a5e3bcc0289403059a035c0898adb045259a206bd4031de603640cd85e901ae17340c48155270e191a166d4031de603640cd85e901ae14bc498952d2a1a14fa06cc5630b7d035e2978ef3280609c4a8682b8805f00bc06c409d805e0272049c02f012500c60178030805300bc01440138026035a068c01301a10b2e0098812801f4c1c00742278026089a163c02f08ee003a162c02f0892003a0aec01302b903b6076800e834f069c00742c385ae003a05ec02f0179099e0178267001d02d601780b4826b004c09a42c1805e4e9a15fc01308e908660098218857b100c00741a18026068215dc00f0026117a0aac01302a9052e009814a83a3003c01781d0857324fc00742138426003a05dc013017501260098048856f004c51b42b580260f8a157c0130be50a9618b800e854700bcbff42a1805e10ec007429f802600bc2134295805e533a148c01311f10a36017981f001d096e007802f04b5044e0098112848f004c123428b805e1da2144c981001d0a1e0178806850b4844007426d805e09b2141c6ed001d0a0635a800e84ff00bc234427d866e003a13dc02f07e900ae017802a83e700bc0f94251805e094200ec013003909e60178c1084ef00bc9ac4273805e0e8a138c013092909ae017843484d300bc4df4265805e2dda131c01308ad09765d4800e84ab004c21f424f802610f2120c02f0481092e0098438849300bc7694245884a003a11fc013118108eeb3a800e846f5f2c0074235805e5e1a119c02f22e508be0179332844b00bc8cb4223805e168a083c107001d0876b6f800e84375b740074217b022003a10ac02f2935082e73b800e828f051c0074207802660c20ffd65d001d07de722800e83eb00bcaa441f1805e3b7c00741ed9bb6003a0f5cb79001d07a674b800e83c7004c20841dda7d2003a0ecc8c5001d073e009840e82d705ac00741cd802659820e5d5cb001d071e01796e8838b00bc3ef41c180260fea0dfc01307d906f600983dc837343dc00741b780265212062c0c5001d06be0d7800e836b00bc36440c98192003a0d9c02f217506c60179186835b00bc8c641a9805e42f20d1c02f1db9067e0178ed8833b00bc767419b80260f120cbc02f05f9065601790be832300bc249418f805e12620c0c02f093505ee017917c82e300bc16a416f805e0b3a0a7c02f05b1043e017918481f300bc13d40f1805e0a02063c02f04f10196032800e818700bc13e4033802600ca05cc0c7001d029e061800e80e3496c00740578366003a029c071001d007e053816f014e4d0c01780a7002e4c9c00080532806015c00f90070302180c00783990849007e017800f0026500c993800100a6015c00f80a7002e135449f84b3206a409430680d90c12)))) (q (q (ReplayFast.packedGroup 6 0x414127808d04420a7a012c19b00e61a3c0da401580fa072a009c077002a005c2b18013003e173415a92d3005600cc08d803d01c65f9c0128627013a05c45ed402584923894012846517d100f6009803302360ad42e680152a1a06fc051805d0cce00f4072805680bb005400980330236173402e40a387a208c4b6d4057802e015a02ec017013a05c4024805797b633ec67b80572a8a15541db8cfe807b158c96982b5002e18bc3338049031e09fc67a8d7b0b960a1a019c5630b9a4b4c15a801f002e16440028fdd1c3a3f7c01880270c4e18bc7f3950d057a3fa435682df052e199c23380bc8057158c00985cd25a60ad400f80170b2209bc015811b1c3a3f7c3138030805709bc15a802b007a5ecc06d80e700a600cc10d85f101e900f615a97e7002a04d413785cd003e158c00b859117d62f1c5f4805d03a65e9c0188fde805709bc2e68b670ac616e407582630fae142200ac5630b9a4b4c015801506ee0dfc1c1838704fa128c0e781f4805700f42b185cd25a60ad400f80130056028ca8680c90b2204242d740c98c4e38941de8e188147158c2e685b901d61f52015c5cd007a007c009802b0192028c075c2b50ac617342dc874d048a1ddc17540c98b9a2fe400f80c90147028c2d740c9856a158c2e685b90e9a4b4c122862708fe0baa051c591013a05c4018811b05b900562b185cd00560eec07d812d002a54342588c3b2336014c07581c1005e05c41089010802b004c00f85af007200f42e6802b0776164400a858500ba1ddc04e81710062046c5f18bdd03a62f1202ec5630b9a4b4c15a82b7024a189c1a683f31c49005629a85630b9a4b4c15a801704de054409c82452b260af43be82710cce21d414380e507c200bc12585b7014609b4064805d002a1c84b948e8b102e2074457931b2cd63aec7f34139813a05c443a412d82c25ed4a8640fb807a007c00985910b5e03ec084c09d02e259ec01840fb86e2158c2e692d3056a007c0098627005e0af41c9850a807b00f4009405780ae0424ad3402f8ac6173496982b5003e189c15e950d281600bc333956a807b005c105954506ea00f402980cd04cd00f6b47801f0725004e2b18065024e1734105821725a6010c01e811f002600b40de403daf06049c15a868f00ca085c0218277011900ae00b812d002e00ac095801f026a009409c80fb007a0eb40c8827908a25b6a07dc017031e173c2b18c3b074a090407d4139802e063c1d881c501f709e49804025804a38a201ec017056a063c128862f002e00ac0958135056a007c07d804f058217a401e40fb802e063c2e787ab0b2203ec0a788750b0a16bc018811b17ca2f641a28be6826b0ad400f8017031e173c2b197a704de2d9c29887db2602113c0c880c1075a0e9443e80fb029e1444bf48c2c825b01940218217045e06441d6808c82570ebcaa2412986ea0dcc0cb412780ca01c2074c27701d1049616182b681ff082402d40f1802e031e2ed8b7501fe029203cc07901e1030e03c80c6811f01e40614001811e0002046c08d0001025604a8000824704ac000411f8252000208ec2750001021e0438000822f0494000404180820002021c04300010116022800080cb0194000411385762dd2088c42b0841043e3d581aa821b17340d040618afa018207ac5cd022d033e0938004807b007c01e4021819e008205fc0bf0521024e049809c81db03b4024402f8cc600ba072d6d90491023e032808e811b019404640d183ee3c4a042c05309a5012e00f828880370eb40c040198c4e161a008c04f0d790016008801b003200140518053042e072c0dc8079010612acbc193b50a12089402584d304b248a4aef810d04aa1b54141872f04e606aa025c111031a1504a9981cc8023006c00c80050146014c10b81cb0372141c284808500224ed415f856901ea535c162804b20c60f6a042c509039606e402985b10c42034200dd5d10033006404186a7021e18c4089801b0eb2197c13d80850ca6062a00dc0a301ca0874280810f09da161c00c81cb05b607dc12486270035044e00c8058821f028c0dc80d701cb001414680a281af014c06b407d8d1e0392002c0a303960b6c00c8053000a06e4269818d048a006e04180592bda062a002c0190146072c0fb82490d26188c34b800524ce019c0db80050032028c933806716ea0314029807302de072c349869b0c4601e40dc80830956185c33785750e2e1c2400d848d083603ca00dc7fd03b60892002c0a303961a4c34b8019000a499c00d4005810612ac00286728037006404184ab093a09ac4aa818a8033028c00c81b900362dd403e80a30032006c2848b7500a6085c0e58073039a09dc10286610cba4f4207fc07d037102962848b7503ee0af416280e128a101d62848b7503ee15a4052811f057a5144162401b8032028c02d8053042e072c0dc850101fe1734ae882bf00ea004400d94d700960f3c162814d1701004628081b9097e004203ac0190146016c28095d10c7a311403a40ff8032028c0298217039606e40fb824901ea174c61c87e92fba013c10382a1048a18f420f80750c16523207ac73711860dd40f84019803203140518053042e072c0dc8079010612ac12480cd01fe13b434b868f0a12134cbd6811120c651442a08431009e0d8cab680f503ca050485b951302ca3c2416040ff8146) (q (ReplayFast.packedGroup 6 0x91420f961d0b1a17d4a5580b0806300c4100829900321e0c00f95d1225207e48f1849f1d6218ec16f80a32c66204441488212202203ca9482c90cee182caea90a70cea52fc1dd94d702da1452018c67b0146007c00c87830062011c2ec85032f3e0664b16817f0c4e14a4123946b0dc6179c4c480852f69011e14c863b05be0064031805f008e55e48f140638146007c00c94d70a3e01ac9848f0c80bf028c00f80191d26435c03188112169011e01880350c76551a018c67b2ba2028c03280a7042e099cbc180e103760e24035401980d2028c0638069016a031402f80192eca4b8438488548033017c00f80b524ce01a402381c3031e052401880a3017a028c00c819a80bf031402380b504fe070c0c780690c921cdc05591e30a0e022c02f820905722e1c29b91d680bf01e45c68b8b17222e3c59986f300be4f9a062c04703860ddc1ba850700e7007c0f482830ad201ca05ec0bd1ce102d693380a300d2176405a87fb128e04dcaac828102dd02d60349267003e02d4064408586ee15040428392816b1764bcf80a3050216340cd80c50c8202d2064c28b02de1c241d040c5af3e1634bda8586808f01a402380c52ba25e0c100808b031e23748f140c78b9a0ad42b1950d25a6189a062c069083e011cae880c52f06007c89080271fc10316ae8801f0a0e05acbc181e9058d011e02395d10a1217640c7859100d201c2019c73724be04a401940ab821e076c22e845b001e1e740ee863d048a061420f4071803e141c04581e903b601c446181290e6d011e28485d92ba2028c00f91af22523ac493380ab00d6011c85340bd8b1a05ba05ac37307622002034c5090b9a15dc0cd82710cce574428492370ce61df42c1801f0a0e03b407081e90506099c1c4810080bf1cec3b040319e1a0ba471f4027813e04ec05a82b50ac6017c96980652f0614140348027041200c40aa8201057a045417540b5808244d2055c5d91fd1025e02e82990179024e3f397228123004493382cb11fa1cbc39b83b507625d94384972306e6064cbc481710fd6084411c91ab235e528469e8d090f6634ea00ac015003e0e4c0f481270d1e0ad40068282809709740c0401b84ba006a020c01f0bb6024c0328041022e010c0b981fd011a01bc14a80a3042e0eb40f6804b1e5d01de00f80968083024c0328217024e176c5ba8277008101b602180768083024c04895d12686024c032820900da176c5ba82670712049c12980c1187204a439b821703b2057400b809d008202ac3f89637235e0844a5b817301690106ae8934301260194104806d0bb62dd41338389024e094c02080a30cd605bcc128179048e5f22060c0a30efa197c33484cb047d02ae03280a703ce010c0464093812602669a1801f01e20e4a049c1c32ba2499c02e80110131010603280a7042e049c0208093015502f6984805c816b010c08b808d01e601bc1d380f88133070c0029633104a2714414886f0d4e02a405a809f0132007ca558171169a0e4c00a8096816b0014b198825138a20a443786a70152097ca6085f52612147c2ce94aa81530c7c95a82db00aa01c2052c18d0475026602f801f2686031c1c9405d80be3f8c02e8099002a574202ec05d0133007c1c9934280bb176c02981b9058a01740c680a480bf017c00b8fe280bf009c054805e804f164404c802680bf001414c805e81470134284804d2ba21b9c36c837d06f60dc41bf834f069a17342ec87a525c206040518065016a070414180450ad255bcaf880730b06053c08840a3809a57442ec837b0b9a0dc41bf81810db24b841a68353017a3abc08785830afe028a05ec04d2ba217641bd837106fe55140c08249023601e405640b580ca01040e040a381e603dcaa2804280f301bc03c404b80964d0c04bc01703d201c410b827700ba0e4c048c04500ef045c046405d80e2099c12c80a701c20b14a9b80d680974cb400181d90386009c06295d1002a127c9a1804d00220e4c0f4812700ee0b6c01282850abe0244068400380065744026801700220174032812705b602d499680c5004a157c03b804b050901de02280768097012c77d84a1012313d4064400383b2574400b9267002205c4024809100ca049c07f80a7042e0b6c15c8183012e027405190cf235218d44d28157077a000c42040a3802e0ae40ec85db014634b469a85930179028e00b82b903b2176c0608a011a4616542cd80a3019318d4aae942111625b42060c59f017b14dc051d0cd1076467204ec695026d025e80c85af202e14dc67c4091812e18d40ec8fcd002e4064ae8804f0122405c00a825a812f076402495d10d4e2d2404192dd104a2714414886f11d600d404b92210bea3a2c03882db06420f7c8cf4077824601da049c27703c2023203bc11d0119017600f934300ba0e4a008c2932872028c1538011013a09ac149807700ca049c133824d041d01de051829900090046051809d04d60a4c03b80c1053200140cf8065017a03fc04981b1085e00440ca4077803e01dcb4780cd0725030614c81ac800f019408f8006817b5744026817903b2176c0328217016a05743f182848147037c14d903480fb06640864077856a007c0328127008a085cbc1868f034a0304074405daba2005405a4057876e551201ec22d011d00ce14e80330262361a019c31106263312015c3770216) (ReplayFast.packedGroup 6 0x1e3c904853126a60ad40104015800e0a4c00f80030002003c00a80190eb206fc00d8ae708461c4c3c285d9276a1c043f3912322762bc4353913d15ee00e42aa81868037006456f80070006006c1eb83ef15d2063c08c93b48037006400a80070036000cb918af722321074574913f0fa21f3c09e401b80061dec88c401995be001c00f800315f212c400c8ae707fa006c2ec85050b16163c0f48569014a029c0c997b50111006e001800101162bec0118ae90036063a011c73b07221ecc09f401989622be400a8adf000e000c011801907ae0fdc0c78ae8804712c400f80030bb21c04282858b03d25c342b38217014e56cc13287fe8033022c47e8afb15ee1eb439d86f3235e1d9420a891d15d222841ce95c4802b001c00080050006005400c83d700462bc42e6808b15f6006c574846d08d600ac57c873b004a23f457b86f30eca0dbc48d4025802a008c57885cd01162bec012802b8006001c00a801900462bc4211857f01e5009657c873b0002001400180070032006c574846b08da0f5c09f8ae680370f5c002801b00960ec420a841d15c62bdc5738af904c207ea011c003002a006456f80070b86074c28480fd006e04640258b67309e064a00ac007003e000c2ec93b50e02141407e81e90232162c5b38569058d001e0008005003e000c00780af000e005457283ff0532017400980190bb22bc42e38235235100660c7827f15d1005600380010006001405780d3053200545a38b01002e00640c78b4b07de446200cc003003e17649da850516a607a4053855b16b2024c2c5858f16ce15a40c997b4802b00040018005015e034c14c80150bb22d4cb868022802b00040018005015e003c0698299002e007c0c782b711fa2d2c0458b5916ba1ee48948559012d001e0008007002a0d8400c8b2d00de0d94061401986ca0004a558004802b000400180af002a034c0028007004a00641068261011e033a012c5d9276a1dec5a984332556008e2ad8b58803300540038b01002e2d1c1eb839506ae21e4423815b025e0064219878100464b845ac855b16a6087c43840238006008c59683b516b2154c2ad8b5116a617340c9823a8047097c39783b88033000c02583b116b2156c2a9855916a62d445a785cd2d0a08ea00bc11b000100565728007801e0042001c00f003e001c02080032381001e020801f001e470493395d10d4e454480d8001000a4fd4414882510de2714a5580a88003010c000801700ca57442ed8127014e085c07f9223013a001c00a808d00de006401181fd0ffe01840124023801e007c0008015011a01bc02091c100060a5200cc0150002005c07f8065014e488c2ed800717f2023403781272ba215ec2c287ed0049005608b8000800f000403280a70bb6574404980072de207842c74007801e0004ae88007265a4d0c093808d076a01dc065400799aa497c046400180ca049c0118107000e000428280ff002a021c00c826700560b1a003c023020e019410b80a70a0e5e0c28493b5010e513c66a81f30e5a00b412180070afe01ea015c2530e59008e011800101fe173415c85d900ca029c00f800f24ce00c4033802f008a00ac1414031801e00445ab8ae516a2088c0488406805f003c933817123fe019a000c5d90b9a019410b80a7024e003c2808001036a1a3c0064023824e019410b80a7001e499c284850501fe006415c802300ce0114015808d002a09da011c01116a62b942a88b5080331424007801124ce0ad43479533025201f404d812d02e2368a007c0310032007c00783930d8200cc35b804d2d1e0ae40708023005e0de40358192805f1cdcaa280b28047007c007803100320e4cb4782b9172a1b0435b80bf173e051411b80b9014e2c740cb82a30252008c2d0838517061cdc060822b23c50066007801900ea014c01986b7009a00bc1634033813200c60188065042e049c00786b704ee01b2018c0ff00ca003c35b804d00661e0c360826700620e243b1800c80670a3c032800f0d8200c600786b7014e0b1c01880d48003513c0c98001012a01140654031801e1cacb0180d90136144c15e4019801e140402d400f8402003c0188c52801f00c4ae8801924ce1e0c3d58fe30b96003c47e8033007a04840a195e8807b00cc00780632ba2499c0188fe302361eac2e6806924be001405680e100ad00ce00787ab2ba20ec4025400faba20064933803100c63f8c2e5811b0f561e0c0078273025600cc6038c030f823012019c7ab0b9a022c57d8af70f5a2be2007c7ab00321e0c0a481db0b9a01a400740318062017c3d580190f0600f4285974d008e01a4148803303b501a63d580190f06230c0554047ae9a1eacae88273008e01a412280bb0aca15040ff40698a16011c62187ab2e9a00643c1829102bd011eae887ab2e9a00643c186710cf2107c2769699038e58c40af403d8062018c02f87ab014600643c197830a12022c023863d048a556420f88c32c3a089c01e94ab05dd011e01880e12f061eacae880190f06011a031c7ab2ba200643c181272f06141c1048071022602dc151405f810600c43d595d100321e0c17488d50b9a18f428380e1008f01cc05b8070806300643c18031010608942ec82e88063574400f8019053200c4100804700ca5e0c28382090226472416387472611011e018820123de028c00c87830c7a))) (q (ReplayFast.packedGroup 5 0x21bc00c82b30012005c15283112aad004e0068001000e0544008926700264044816846502d24cd400d8fd28033499c0079035001e00548d5800900a600040088039000e0544af588291042203c9058169042643aa004c00702fe0024006800124ce004401c800702a2003c00c82f7284e20649d195eb002640ba00cc00d0012003c8d580010022499c01c800702a2409caf5882910422094407920b138a05a4bdd90dd00aa084a004c01524ce003c00c89b5003e0094008800d0002001c0a895eb104a2714413931b1042482c414880f29b217d4156803902d20084011802900110096008800d0002001c0a895eb104e4c6c986851f002e499c2ec8039001e0ad42b1950d0c621d640ea808103be075c2aa81830b7a4be40b887d502ee3432011c001000e054400680150032004400f95eb104e4c6c0b480210bb200e486c856300761c0486f4021a6ce4cd423290c4803f005400c800d0002001c0a8801124ce004c0b490231f9e4d9c00dc84d109e20f44e292bb2a0900660068001000e054400892670bb200e400782f7284e20649d1883d10be224c45395eb095a004c28f91a902d20ac47e881710092095a00bc01700190046008801f24ce406a008c01f001e00448e0401582fe001a008c00702fe020c00093f5104e4c6c41289c5056600d4006800702a2007c00c801508ca046c17b8ebb266a01440ef81d7237246c48aa85c303064be48db807f0d56097c0008035013e0ad42b18631002100660038169010600049fa8827263620a443782b3001a054400f811b1d7647148cf90d108ca255c15281d723761aac0c18538802b0bdc8ce4011809e000496e882911d6003c32a929d0bea1d6461d82c0801b000c006801f2245003600183e90022001c0a8800100720284410920b1052203c0298003001a429c0bf82132231004600180010072001c0a892671fc602840138821225a22bcbae8000801b05a4003400980725eec17b800922b659e485740078006003c9338015000e00441478eb8800f005400380010006041caa283b307520dcc1ba812b08520004002800f002205745a58b2d001a0c6c1878b57168a1a3c10a4015800e000400181072a8a0ea41b983790256499c007801500ce1e3c0278019003609bc01080f68037028c2989353033600342bd803e8033000400181072a8a0ecc1b9837506f2003c0cb81f104ce051c05c807d289e00342f48618802b499c0078170800f0054000811b000e000c007926700ce05c400c867b23fe0d9407782c72f0609a42584019801e499c003817100ce000c7f18293133e003c933800702e2019c051801f0006449c74d83652902) (q (ReplayFast.packedGroup 2 0x5364c208299261a209441385f500b2013c4e2931b26d25eec0ef825f00aa1554160810301ba0072002c005000100260008005000e05fc0068001000e05440088019002657ac1598025104e4c6c0048465235205a49b390c6801300440068001000e054400995eb104a2714bdd800b26d2209c98d8829101e) (ReplayFast.packedGroup 1 0x1a00140048003001e005413f818f24ce000481a8133207100060068001000a002400a811b24ce0044001818f04fe001c0a8800f2bd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37937 : (runProg 6 (evenMask 217) (s37937,get4 s37937 0) p37937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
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
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h52 h72 h74 h85 h102 h103 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3314,Z6973,(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4339,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1521,Z5035,Z1521,Z1521⟩,⟨(R Z2565 u52 52),Z6010,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3575,Z7135,(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1040 u116 116),(R Z4568 u36 36),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1642,Z5189,Z1642,Z1642⟩,⟨Z2815,Z6276,Z2815,Z2815⟩⟩,⟨⟨(R u27 Z531 27),Z3837,Z7410,(R u27 Z531 27)⟩,⟨(R Z1198 u85 85),(R (R Z4753 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u104 Z2054 104),Z5452,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u57 Z2954 57),(R (R Z6555 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u110 Z717 110),Z4088,Z7650,(R u110 Z717 110)⟩,⟨(R u91 Z1387 91),(R (R Z4848 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2368 110),(R Z5664 u36 36),(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R u110 Z3203 110),Z6797,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3372,Z7000,(R u65 Z25 65)⟩,⟨Z910,Z4380,Z910,Z910⟩,⟨Z1543,Z5089,Z1543,Z1543⟩,⟨(R Z2618 u52 52),Z6048,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3619,Z7296,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1102 21),Z4638,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5258 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2856 u103 103),(R (R Z6334 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u74 Z593 74),Z3881,Z7448,(R u74 Z593 74)⟩,⟨(R Z1225 u8 8),(R (R Z4777 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2119 44),Z5480,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6676 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z754,Z4154,Z7694,Z754⟩,⟨(R u27 Z1403 27),(R (R Z4868 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,(R Z5764 u36 36),Z2401,Z2401⟩,⟨Z3258,Z6843,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3447,Z7058,(R u65 Z62 65)⟩,⟨Z935,Z4464,Z935,Z935⟩,⟨(R u27 Z1565 27),Z5116,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2734 101),Z6105,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z347 u72 72),Z3668,Z7342,(R Z347 u72 72)⟩,⟨Z1134,Z4692,Z1134,Z1134⟩,⟨(R Z1787 u36 36),Z5338,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u104 Z2899 104),Z6390,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z647,(R (R Z3998 u8 8) u72 72),Z7486,Z647⟩,⟨(R Z1253 u72 72),(R (R Z4797 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2219 u108 108),Z5503,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3117 57),Z6708,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z776,Z4226,(R (R Z7763 u52 52) u116 116),Z776⟩,⟨(R u21 Z1461 21),(R (R Z4902 u8 8) u72 72),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2434 u103 103),Z5847,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3275,Z6882,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,Z7093,(R u1 Z101 1)⟩,⟨Z1001,Z4522,Z1001,Z1001⟩,⟨Z1609,Z5162,Z1609,Z1609⟩,⟨Z2783,(R (R Z6154 u52 52) u116 116),Z2783,Z2783⟩⟩,⟨⟨(R u74 Z497 74),Z3789,Z7369,(R u74 Z497 74)⟩,⟨Z1154,(R (R Z4734 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u37 Z1879 37),Z5427,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2938 121),Z6491,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z700,(R (R Z4032 u8 8) u72 72),(R (R Z7557 u52 52) u116 116),Z700⟩,⟨(R u74 Z1345 74),(R (R Z4814 u8 8) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2291 37),Z5540,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3179 u46 46),Z6743,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z804,Z4296,(R (R Z7844 u52 52) u116 116),Z804⟩,⟨Z1505,Z4958,Z1505,Z1505⟩,⟨Z2488,Z5954,Z2488,Z2488⟩,⟨Z3298,Z6941,Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z6980,(R u1 Z9 1)⟩,⟨(R u65 Z872 65),Z4352,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1525,Z5061,Z1525,Z1525⟩,⟨Z2584,(R (R Z6015 u52 52) u116 116),Z2584,Z2584⟩⟩,⟨⟨Z183,Z3589,Z7143,Z183⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4584 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1648,Z5208,Z1648,Z1648⟩,⟨Z2831,Z6284,Z2831,Z2831⟩⟩,⟨⟨(R u91 Z548 91),Z3859,Z7429,(R u91 Z548 91)⟩,⟨Z1202,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1202,Z1202⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z5458,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2974 121),Z6562,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z728,Z4096,Z7658,Z728⟩,⟨(R u91 Z1391 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R Z2377 u102 102) 110),Z5718,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨Z3219,Z6804,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,Z7007,(R u65 Z29 65)⟩,⟨Z918,Z4406,Z918,Z918⟩,⟨Z1547,Z5093,Z1547,Z1547⟩,⟨(R Z2642 u116 116),Z6062,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z294 u72 72),Z3635,Z7304,(R Z294 u72 72)⟩,⟨Z1106,Z4652,Z1106,Z1106⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5313,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2861,Z6340,Z2861,Z2861⟩⟩,⟨⟨(R u74 Z605 74),Z3886,Z7452,(R u74 Z605 74)⟩,⟨Z1231,(R (R Z4782 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u110 (R u74 Z2150 74) 110),Z5485,(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6689 u52 52) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z759,Z4164,(R (R Z7723 u52 52) u116 116),Z759⟩,⟨(R u91 Z1423 91),(R (R Z4878 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2407,(R Z5783 u36 36),Z2407,Z2407⟩,⟨Z3263,Z6847,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3460,Z7065,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u27 Z954 27),(R Z4474 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1572 27),Z5131,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2753,Z6112,Z2753,Z2753⟩⟩,⟨⟨(R Z352 u103 103),Z3750,Z7350,(R Z352 u103 103)⟩,⟨Z1139,Z4710,Z1139,Z1139⟩,⟨Z1801,Z5382,Z1801,Z1801⟩,⟨(R Z2907 u116 116),Z6456,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z665,(R (R Z4006 u8 8) u72 72),(R (R Z7508 u52 52) u116 116),Z665⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4801 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2224 44),Z5508,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z3137 121),Z6715,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z781,Z4246,Z7768,Z781⟩,⟨Z1477,Z4910,Z1477,Z1477⟩,⟨Z2445,Z5851,Z2445,Z2445⟩,⟨Z3279,Z6918,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,Z7113,(R u65 Z117 65)⟩,⟨(R Z1015 u52 52),Z4532,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1622,Z5169,Z1622,Z1622⟩,⟨Z2790,Z6159,Z2790,Z2790⟩⟩,⟨⟨(R u74 Z501 74),Z3813,Z7391,(R u74 Z501 74)⟩,⟨(R u21 Z1164 21),(R (R Z4740 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1898 101),Z5431,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2942 121),(R (R Z6517 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R (R Z4040 u8 8) u72 72),(R (R Z7563 u52 52) u116 116),(R u110 (R u74 Z704 74) 110)⟩,⟨(R u74 Z1352 74),(R (R Z4826 u8 8) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z5571,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3186,Z6767,Z3186,Z3186⟩⟩,⟨⟨Z810,Z4312,Z7848,Z810⟩,⟨Z1509,Z4991,Z1509,Z1509⟩,⟨(R u121 Z2519 121),Z5965,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3302,Z6945,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3327,(R (R Z6988 u52 52) u116 116),(R u1 Z17 1)⟩,⟨Z894,Z4362,Z894,Z894⟩,⟨Z1533,Z5072,Z1533,Z1533⟩,⟨(R Z2588 u116 116),Z6024,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z190 u72 72),Z3596,Z7165,(R Z190 u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4596,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1652,Z5214,Z1652,Z1652⟩,⟨Z2837,Z6290,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z557 91),Z3866,Z7433,(R u91 Z557 91)⟩,⟨Z1208,(R (R Z4762 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u57 Z2076 57),Z5463,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2978 121),(R (R Z6586 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z733,Z4114,Z7681,Z733⟩,⟨(R u27 Z1395 27),(R (R Z4858 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,Z5736,Z2382,Z2382⟩,⟨Z3236,Z6824,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,Z7029,(R u65 Z33 65)⟩,⟨Z925,Z4416,Z925,Z925⟩,⟨Z1551,Z5099,Z1551,Z1551⟩,⟨Z2700,Z6082,Z2700,Z2700⟩⟩,⟨⟨Z300,Z3644,(R (R Z7316 u52 52) u116 116),Z300⟩,⟨Z1110,Z4664,Z1110,Z1110⟩,⟨(R Z1737 u38 38),Z5320,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2880 u40 40) u52 52),Z6348,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z619,(R (R Z3980 u8 8) u72 72),Z7459,Z619⟩,⟨Z1238,(R (R Z4787 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u110 (R u74 Z2162 74) 110),Z5490,(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨(R Z3100 u116 116),(R (R Z6693 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z765,Z4180,Z7736,Z765⟩,⟨(R u91 Z1427 91),(R (R Z4885 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,(R Z5787 u36 36),Z2415,Z2415⟩,⟨Z3267,Z6854,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3472,Z7071,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z971 91),Z4498,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1586 91),Z5136,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2771,Z6124,Z2771,Z2771⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3755,(R (R Z7358 u52 52) u116 116),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1143 u85 85),Z4720,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1814 u103 103),Z5390,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2930 121),(R (R Z6477 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z671,(R (R Z4014 u8 8) u72 72),Z7519,Z671⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4805 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2230 44),Z5519,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3144 121),Z6722,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z789,Z4258,Z7790,Z789⟩,⟨Z1496,Z4944,Z1496,Z1496⟩,⟨(R u110 Z2465 110),Z5871,(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3283,Z6927,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,Z7117,(R u65 Z127 65)⟩,⟨Z1026,Z4542,Z1026,Z1026⟩,⟨Z1628,Z5176,Z1628,Z1628⟩,⟨(R Z2800 u102 102),Z6233,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u74 Z507 74),Z3822,Z7395,(R u74 Z507 74)⟩,⟨Z1182,(R (R Z4744 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1903 101),Z5441,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2946,Z6524,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4048 u8 8) u72 72),Z7638,(R u74 Z709 74)⟩,⟨(R u91 Z1378 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),Z5579,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u110 Z3194 110),Z6776,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z819,Z4320,Z819,Z819⟩,⟨Z1513,(R Z5014 u36 36),Z1513,Z1513⟩,⟨(R u121 Z2532 121),Z5984,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3306,Z6950,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,Z6996,(R u65 Z21 65)⟩,⟨Z904,Z4370,Z904,Z904⟩,⟨Z1539,Z5080,Z1539,Z1539⟩,⟨Z2592,Z6038,Z2592,Z2592⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3613,(R (R Z7169 u52 52) u116 116),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1098 21),Z4622,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1656,Z5219,Z1656,Z1656⟩,⟨Z2847,Z6310,Z2847,Z2847⟩⟩,⟨⟨(R u44 Z574 44),Z3875,(R (R Z7440 u52 52) u116 116),(R u44 Z574 44)⟩,⟨Z1216,(R (R Z4769 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u121 Z2102 121),Z5474,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2982 121),Z6598,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z749,Z4132,Z7685,Z749⟩,⟨(R u27 Z1399 27),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,Z5749,Z2389,Z2389⟩,⟨Z3247,Z6829,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3401,(R (R Z7033 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z931,Z4444,Z931,Z931⟩,⟨(R u27 Z1558 27),Z5104,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2714 37),Z6090,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3661,Z7333,(R (R Z323 u5 5) u8 8)⟩,⟨Z1114,Z4672,Z1114,Z1114⟩,⟨(R Z1761 u102 102),Z5326,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2889,(R (R Z6385 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3991 u8 8) u72 72),Z7481,(R Z640 u5 5)⟩,⟨(R Z1248 u72 72),(R (R Z4791 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2181,Z5496,Z2181,Z2181⟩,⟨Z3105,(R (R Z6698 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z772,Z4210,Z7740,Z772⟩,⟨Z1446,(R (R Z4898 u8 8) u72 72),Z1446,Z1446⟩,⟨(R Z2429 u103 103),Z5799,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3271,(R (R Z6878 u52 52) u116 116),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3510,(R (R Z7078 u52 52) u116 116),(R u1 Z90 1)⟩,⟨(R u91 Z980 91),Z4512,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1596 91),(R Z5151 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2778 u38 38),Z6130,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z488 74),Z3780,Z7365,(R u74 Z488 74)⟩,⟨Z1147,Z4728,Z1147,Z1147⟩,⟨(R u104 Z1851 104),Z5412,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2934 121),Z6484,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z685,(R (R Z4022 u8 8) u72 72),Z7528,Z685⟩,⟨Z1329,(R (R Z4810 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u44 Z2239 44),(R Z5532 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3158,Z6729,Z3158,Z3158⟩⟩,⟨⟨(R Z799 u8 8),Z4272,Z7794,(R Z799 u8 8)⟩,⟨Z1501,Z4953,Z1501,Z1501⟩,⟨(R u110 (R u104 Z2475 104) 110),Z5918,(R u110 (R u104 Z2475 104) 110),(R u110 (R u104 Z2475 104) 110)⟩,⟨Z3293,Z6931,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z141,Z3569,Z7126,Z141⟩,⟨Z1036,Z4550,Z1036,Z1036⟩,⟨Z1635,Z5182,Z1635,Z1635⟩,⟨(R Z2805 u102 102),Z6256,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u74 Z511 74),Z3829,Z7401,(R u74 Z511 74)⟩,⟨Z1194,(R (R Z4749 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u37 Z1971 37),Z5446,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2950 57),Z6551,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u110 Z713 110),Z4078,Z7643,(R u110 Z713 110)⟩,⟨(R u91 Z1382 91),(R (R Z4844 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u110 Z2359 110),Z5606,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨Z3199,Z6792,Z3199,Z3199⟩⟩,⟨⟨(R Z827 u72 72),Z4328,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1517,Z5022,Z1517,Z1517⟩,⟨Z2558,Z5992,Z2558,Z2558⟩,⟨Z3310,Z6957,Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3315,Z6977,(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4342,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1522,Z5038,Z1522,Z1522⟩,⟨Z2573,Z6012,Z2573,Z2573⟩⟩,⟨⟨Z175,Z3577,Z7136,Z175⟩,⟨(R Z1041 u116 116),(R Z4572 u36 36),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1643,Z5190,Z1643,Z1643⟩,⟨Z2824,(R (R Z6277 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z541 91),Z3839,Z7423,(R u91 Z541 91)⟩,⟨Z1199,(R (R Z4754 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5453,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u57 Z2955 57),(R (R Z6556 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z724,Z4090,Z7651,Z724⟩,⟨(R u91 Z1388 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2371 110),Z5692,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R u110 Z3204 110),Z6801,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3373,Z7004,(R u65 Z26 65)⟩,⟨Z911,(R Z4382 u36 36),Z911,Z911⟩,⟨Z1544,Z5090,Z1544,Z1544⟩,⟨Z2632,Z6056,Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3620,Z7297,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1103 21),Z4640,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5305,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2857 u103 103),(R (R Z6335 u52 52) u116 116),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z596,Z3882,(R (R Z7449 u52 52) u116 116),Z596⟩,⟨(R Z1227 u8 8),(R (R Z4778 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2131 44),Z5481,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6677,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z755,Z4156,Z7695,Z755⟩,⟨(R u27 Z1404 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2403,(R Z5765 u36 36),Z2403,Z2403⟩,⟨Z3259,(R (R Z6844 u52 52) u116 116),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3449,Z7059,(R u74 (R u65 Z63 65) 74)⟩,⟨Z936,Z4468,Z936,Z936⟩,⟨(R u27 Z1566 27),Z5127,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2738 101),Z6106,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3670,Z7343,(R (R Z348 u72 72) u103 103)⟩,⟨Z1136,Z4696,Z1136,Z1136⟩,⟨(R Z1788 u36 36),Z5339,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2900,Z6392,Z2900,Z2900⟩⟩,⟨⟨Z648,(R (R Z4000 u8 8) u72 72),Z7487,Z648⟩,⟨Z1254,(R (R Z4798 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2220 u108 108),Z5505,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z3118 57),Z6710,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z777,Z4240,(R (R Z7764 u52 52) u116 116),Z777⟩,⟨(R u21 Z1467 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2435,Z5848,Z2435,Z2435⟩,⟨Z3276,Z6883,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3522,Z7107,(R u1 Z104 1)⟩,⟨(R Z1011 u52 52),Z4524,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1618,Z5163,Z1618,Z1618⟩,⟨Z2784,(R (R Z6155 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨(R u74 Z498 74),Z3792,(R (R Z7388 u52 52) u116 116),(R u74 Z498 74)⟩,⟨Z1158,(R (R Z4735 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1880 37),Z5428,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2939 121),Z6492,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u110 Z701 110),(R (R Z4034 u8 8) u72 72),Z7558,(R u110 Z701 110)⟩,⟨(R u74 Z1347 74),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z5547 u36 36),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3180,(R (R Z6744 u52 52) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z806,Z4300,(R (R Z7845 u52 52) u116 116),Z806⟩,⟨Z1506,Z4959,Z1506,Z1506⟩,⟨(R u57 Z2490 57),Z5956,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3299,(R (R Z6942 u52 52) u116 116),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3321,Z6981,(R u1 Z10 1)⟩,⟨(R Z878 u85 85),Z4356,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1527,Z5065,Z1527,Z1527⟩,⟨Z2585,(R (R Z6016 u52 52) u116 116),Z2585,Z2585⟩⟩,⟨⟨Z187,Z3591,Z7144,Z187⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4588 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1649,Z5211,Z1649,Z1649⟩,⟨Z2833,Z6285,Z2833,Z2833⟩⟩,⟨⟨(R u91 Z550 91),Z3860,(R (R Z7430 u52 52) u116 116),(R u91 Z550 91)⟩,⟨Z1203,(R (R Z4759 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5460,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2975 121),Z6564,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z729,Z4108,(R (R Z7678 u52 52) u116 116),Z729⟩,⟨(R u91 Z1392 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z5725,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨Z3232,Z6805,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,Z7008,(R u65 Z30 65)⟩,⟨Z920,Z4408,Z920,Z920⟩,⟨Z1548,Z5095,Z1548,Z1548⟩,⟨(R Z2644 u116 116),Z6064,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3639,Z7305,(R (R Z295 u72 72) u102 102)⟩,⟨Z1107,Z4658,Z1107,Z1107⟩,⟨Z1712,Z5315,Z1712,Z1712⟩,⟨Z2863,Z6341,Z2863,Z2863⟩⟩,⟨⟨Z608,(R (R Z3974 u8 8) u72 72),Z7456,Z608⟩,⟨Z1232,(R (R Z4783 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u74 Z2152 74),Z5486,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6690 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z760,Z4174,(R (R Z7727 u52 52) u116 116),Z760⟩,⟨(R u91 Z1424 91),(R (R Z4879 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2409,(R Z5784 u36 36),Z2409,Z2409⟩,⟨Z3264,Z6851,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3469,Z7066,(R u65 Z67 65)⟩,⟨(R u91 Z964 91),(R Z4476 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1580 91),Z5132,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2758,Z6113,Z2758,Z2758⟩⟩,⟨⟨(R Z429 u10 10),Z3752,Z7351,(R Z429 u10 10)⟩,⟨Z1140,Z4712,Z1140,Z1140⟩,⟨Z1811,Z5383,Z1811,Z1811⟩,⟨(R u57 Z2915 57),Z6457,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z666,(R (R Z4008 u8 8) u72 72),Z7509,Z666⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4802 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2226 44),Z5509,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3138 121),Z6717,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z783,Z4250,(R (R Z7787 u52 52) u116 116),Z783⟩,⟨Z1483,Z4914,Z1483,Z1483⟩,⟨(R u44 Z2454 44),Z5852,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3280,Z6920,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R (R Z7114 u52 52) u116 116),(R u65 Z118 65)⟩,⟨Z1016,Z4536,Z1016,Z1016⟩,⟨Z1623,Z5170,Z1623,Z1623⟩,⟨Z2792,Z6162,Z2792,Z2792⟩⟩,⟨⟨(R u74 Z503 74),Z3816,(R (R Z7392 u52 52) u116 116),(R u74 Z503 74)⟩,⟨Z1167,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1899 101),Z5432,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2943 121),(R (R Z6518 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4042 u8 8) u72 72),Z7564,(R u110 Z706 110)⟩,⟨(R u74 Z1353 74),(R (R Z4827 u8 8) u72 72),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2313 101),Z5574,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u110 Z3187 110),Z6769,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z813,Z4314,(R (R Z7849 u52 52) u116 116),Z813⟩,⟨Z1510,Z4995,Z1510,Z1510⟩,⟨(R u121 Z2523 121),Z5966,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3303,Z6947,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3339,Z6989,(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z4364,Z896,Z896⟩,⟨Z1535,Z5073,Z1535,Z1535⟩,⟨(R Z2589 u116 116),Z6026,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z191,Z3599,Z7166,Z191⟩,⟨Z1095,Z4608,Z1095,Z1095⟩,⟨Z1653,Z5215,Z1653,Z1653⟩,⟨Z2839,Z6292,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z558 91),Z3868,Z7434,(R u91 Z558 91)⟩,⟨Z1210,(R (R Z4764 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u121 Z2093 121),(R Z5465 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2979 121),(R (R Z6588 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z737,Z4126,(R (R Z7682 u52 52) u116 116),Z737⟩,⟨(R u27 Z1396 27),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2383,Z5737,Z2383,Z2383⟩,⟨Z3240,(R (R Z6825 u52 52) u116 116),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3386,Z7030,(R u65 Z34 65)⟩,⟨Z926,Z4420,Z926,Z926⟩,⟨Z1552,Z5100,Z1552,Z1552⟩,⟨(R u37 Z2703 37),Z6084,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z317,Z3645,Z7317,Z317⟩,⟨Z1111,Z4666,Z1111,Z1111⟩,⟨Z1752,Z5323,Z1752,Z1752⟩,⟨(R Z2881 u52 52),Z6357,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z621,(R (R Z3982 u8 8) u72 72),Z7460,Z621⟩,⟨Z1240,(R (R Z4788 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u74 Z2163 74),Z5491,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R Z3101 u108 108),(R (R Z6694 u52 52) u116 116),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z768,Z4182,(R (R Z7737 u52 52) u116 116),Z768⟩,⟨(R u91 Z1428 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R Z5788 u36 36),Z2418,Z2418⟩,⟨Z3268,(R (R Z6874 u52 52) u116 116),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,Z7072,(R u65 Z71 65)⟩,⟨(R u91 Z973 91),Z4500,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1590 91),Z5137,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2774 u38 38),Z6125,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3756,Z7359,(R u65 Z443 65)⟩,⟨(R Z1144 u85 85),Z4722,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z1817 u103 103),Z5393,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2931 121),(R (R Z6478 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z673,(R (R Z4016 u8 8) u72 72),Z7520,Z673⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4806 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2233 44),Z5521,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3149 121),Z6726,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z793,Z4260,(R (R Z7791 u52 52) u116 116),Z793⟩,⟨(R Z1498 u85 85),Z4945,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u104 Z2469 104),Z5882,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3284,(R (R Z6928 u52 52) u116 116),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,Z7118,(R u65 Z129 65)⟩,⟨Z1027,Z4544,Z1027,Z1027⟩,⟨Z1629,Z5177,Z1629,Z1629⟩,⟨(R Z2802 u102 102),Z6237,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u74 Z508 74),Z3823,Z7396,(R u74 Z508 74)⟩,⟨Z1183,(R (R Z4746 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5442,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 Z2947 57),Z6525,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),Z4054,(R (R Z7639 u52 52) u116 116),(R u110 (R u74 Z710 74) 110)⟩,⟨(R u91 Z1379 91),(R (R Z4837 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),Z5584,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3195,Z6777,Z3195,Z3195⟩⟩,⟨⟨Z822,Z4322,Z822,Z822⟩,⟨Z1514,(R Z5017 u36 36),Z1514,Z1514⟩,⟨Z2537,Z5986,Z2537,Z2537⟩,⟨Z3307,Z6954,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R (R Z6997 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z906,Z4374,Z906,Z906⟩,⟨Z1540,Z5082,Z1540,Z1540⟩,⟨(R Z2593 u116 116),Z6040,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3614,Z7170,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1099 21),Z4624,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1657,Z5221,Z1657,Z1657⟩,⟨Z2850,Z6312,Z2850,Z2850⟩⟩,⟨⟨(R u44 Z583 44),Z3876,Z7441,(R u44 Z583 44)⟩,⟨Z1219,(R (R Z4773 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u121 Z2106 121),Z5475,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2998,Z6600,Z2998,Z2998⟩⟩,⟨⟨Z751,Z4134,Z7686,Z751⟩,⟨(R u27 Z1400 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2390,Z5750,Z2390,Z2390⟩,⟨Z3251,(R (R Z6835 u52 52) u116 116),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3441,Z7034,(R u1 Z41 1)⟩,⟨Z932,Z4448,Z932,Z932⟩,⟨(R u27 Z1559 27),Z5109,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6092,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3663,Z7338,(R (R Z324 u5 5) u8 8)⟩,⟨Z1115,Z4680,Z1115,Z1115⟩,⟨(R Z1763 u102 102),Z5327,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u104 Z2893 104),(R (R Z6386 u52 52) u116 116),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z3992 u8 8) u72 72),(R (R Z7483 u52 52) u116 116),(R Z642 u5 5)⟩,⟨(R Z1250 u72 72),(R (R Z4792 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2207,Z5497,Z2207,Z2207⟩,⟨(R u57 Z3106 57),(R (R Z6699 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z773,Z4212,(R (R Z7759 u52 52) u116 116),Z773⟩,⟨Z1447,(R (R Z4899 u8 8) u72 72),Z1447,Z1447⟩,⟨(R Z2430 u103 103),Z5820,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3272,(R (R Z6879 u52 52) u116 116),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3512,Z7079,(R u1 Z91 1)⟩,⟨(R u91 Z982 91),(R Z4514 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1597 91),(R Z5155 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2779 u38 38),Z6150,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u74 Z489 74),Z3783,(R (R Z7366 u52 52) u116 116),(R u74 Z489 74)⟩,⟨Z1148,Z4730,Z1148,Z1148⟩,⟨(R u104 Z1857 104),Z5420,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2935 121),Z6486,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z4024 u8 8) u72 72),Z7534,(R (R Z694 u10 10) u46 46)⟩,⟨(R Z1330 u10 10),(R (R Z4811 u8 8) u72 72),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2242 44),Z5536,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3160,Z6730,Z3160,Z3160⟩⟩,⟨⟨(R Z801 u8 8),(R Z4276 u36 36),Z7795,(R Z801 u8 8)⟩,⟨Z1502,Z4954,Z1502,Z1502⟩,⟨(R u110 (R u104 Z2476 104) 110),(R (R Z5938 u52 52) u116 116),(R u110 (R u104 Z2476 104) 110),(R u110 (R u104 Z2476 104) 110)⟩,⟨Z3294,Z6934,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3570,Z7128,(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1037 u116 116),Z4552,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1636,Z5183,Z1636,Z1636⟩,⟨Z2806,Z6258,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z518 27),Z3830,Z7402,(R u27 Z518 27)⟩,⟨(R Z1195 u85 85),(R (R Z4750 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1972 37),Z5447,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2951 57),Z6552,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4080,Z7647,(R u74 Z714 74)⟩,⟨(R u91 Z1383 91),(R (R Z4845 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2361 110),Z5656,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨(R u110 Z3200 110),Z6794,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R Z828 u72 72),Z4334,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1518,Z5026,Z1518,Z1518⟩,⟨Z2560,Z5993,Z2560,Z2560⟩,⟨Z3311,Z6958,Z3311,Z3311⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3316,(R (R Z6978 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z859 65),Z4344,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1523,Z5039,Z1523,Z1523⟩,⟨Z2574,(R (R Z6013 u52 52) u116 116),Z2574,Z2574⟩⟩,⟨⟨Z176,Z3578,Z7140,Z176⟩,⟨(R u21 Z1044 21),(R Z4576 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1644,Z5192,Z1644,Z1644⟩,⟨Z2829,(R (R Z6278 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u91 Z544 91),Z3854,Z7424,(R u91 Z544 91)⟩,⟨(R Z1200 u85 85),(R (R Z4756 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R Z5454 u36 36),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2956 57),Z6558,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z725,Z4092,(R (R Z7656 u52 52) u116 116),Z725⟩,⟨(R u91 Z1389 91),(R (R Z4850 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2374 110),(R Z5710 u36 36),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3206,(R (R Z6802 u52 52) u116 116),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,(R (R Z7005 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z913,Z4390,Z913,Z913⟩,⟨Z1545,Z5091,Z1545,Z1545⟩,⟨Z2639,Z6058,Z2639,Z2639⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3632,Z7302,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1104 21),Z4644,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5308,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2858 u103 103),(R (R Z6336 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u74 Z602 74),Z3883,Z7450,(R u74 Z602 74)⟩,⟨Z1228,(R (R Z4780 u8 8) u72 72),Z1228,Z1228⟩,⟨(R (R Z2142 u10 10) u46 46),Z5482,(R (R Z2142 u10 10) u46 46),(R (R Z2142 u10 10) u46 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6680,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z757,Z4160,(R (R Z7701 u52 52) u116 116),Z757⟩,⟨(R u91 Z1421 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,(R Z5767 u36 36),Z2404,Z2404⟩,⟨Z3260,Z6845,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,Z7063,(R u65 Z64 65)⟩,⟨(R u27 Z941 27),Z4470,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1570 27),(R Z5128 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2740 101),Z6109,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3710,Z7344,(R (R Z349 u72 72) u103 103)⟩,⟨Z1137,Z4700,Z1137,Z1137⟩,⟨Z1799,(R Z5363 u36 36),Z1799,Z1799⟩,⟨(R u104 Z2901 104),Z6393,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z656,(R (R Z4002 u8 8) u72 72),Z7503,Z656⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4799 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2221 u108 108),Z5506,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3132 121),Z6712,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z778,Z4242,(R (R Z7765 u52 52) u116 116),Z778⟩,⟨Z1470,Z4906,Z1470,Z1470⟩,⟨(R u44 Z2441 44),Z5849,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3277,Z6885,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,Z7108,(R u65 Z115 65)⟩,⟨(R Z1013 u52 52),Z4526,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1620,Z5165,Z1620,Z1620⟩,⟨Z2786,(R (R Z6156 u52 52) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R u74 Z499 74),Z3810,Z7389,(R u74 Z499 74)⟩,⟨(R u21 Z1160 21),(R (R Z4736 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1885 37),Z5429,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2940 121),Z6498,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4036 u8 8) u72 72),(R (R Z7561 u52 52) u116 116),(R u74 Z702 74)⟩,⟨(R u74 Z1350 74),(R (R Z4819 u8 8) u72 72),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z5569,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R Z3181 u46 46),Z6746,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z807,Z4304,Z7846,Z807⟩,⟨Z1507,Z4963,Z1507,Z1507⟩,⟨(R u57 Z2493 57),Z5958,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3300,Z6943,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3322,Z6982,(R u1 Z15 1)⟩,⟨Z883,Z4358,Z883,Z883⟩,⟨Z1530,Z5066,Z1530,Z1530⟩,⟨Z2586,Z6018,Z2586,Z2586⟩⟩,⟨⟨(R Z188 u72 72),Z3593,(R (R Z7163 u52 52) u116 116),(R Z188 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4592,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1650,(R Z5212 u36 36),Z1650,Z1650⟩,⟨Z2834,Z6286,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z554 91),Z3861,Z7431,(R u91 Z554 91)⟩,⟨Z1205,(R (R Z4760 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u57 Z2067 57),Z5461,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2976 121),Z6568,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z731,Z4110,Z7679,Z731⟩,⟨(R u91 Z1393 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 (R Z2380 u102 102) 110),Z5734,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨Z3233,Z6819,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R (R Z7027 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z922,Z4412,Z922,Z922⟩,⟨Z1549,Z5096,Z1549,Z1549⟩,⟨(R Z2645 u116 116),Z6066,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3641,Z7308,(R (R Z296 u72 72) u102 102)⟩,⟨Z1108,Z4660,Z1108,Z1108⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5317 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2868,Z6345,Z2868,Z2868⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3976 u8 8) u72 72),(R (R Z7457 u52 52) u116 116),(R Z616 u108 108)⟩,⟨Z1234,(R (R Z4784 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u110 Z2160 110),Z5487,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R Z3074 u52 52),(R (R Z6691 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z761,Z4176,(R (R Z7728 u52 52) u116 116),Z761⟩,⟨(R u91 Z1425 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2412,(R Z5785 u36 36),Z2412,Z2412⟩,⟨Z3265,(R (R Z6852 u52 52) u116 116),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3470,Z7067,(R u65 Z68 65)⟩,⟨(R u91 Z967 91),Z4486,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1584 91),Z5134,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2764,Z6121,Z2764,Z2764⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3753,Z7353,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1141,Z4714,Z1141,Z1141⟩,⟨(R Z1812 u103 103),Z5386,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u57 Z2923 57),Z6460,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z669,(R (R (R Z4010 u8 8) u36 36) u72 72),Z7512,Z669⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2227 44),Z5510,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z3142 121),Z6719,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z784,Z4252,Z7788,Z784⟩,⟨(R Z1494 u85 85),Z4925,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u110 (R u104 Z2463 104) 110),Z5869,(R u110 (R u104 Z2463 104) 110),(R u110 (R u104 Z2463 104) 110)⟩,⟨Z3281,Z6922,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,Z7115,(R u65 Z125 65)⟩,⟨Z1018,Z4538,Z1018,Z1018⟩,⟨Z1626,Z5171,Z1626,Z1626⟩,⟨Z2794,Z6165,Z2794,Z2794⟩⟩,⟨⟨(R u74 Z504 74),Z3817,(R (R Z7393 u52 52) u116 116),(R u74 Z504 74)⟩,⟨Z1180,(R (R Z4742 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1901 101),Z5436,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2944 121),(R (R Z6519 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4044 u8 8) u72 72),Z7566,(R u110 Z707 110)⟩,⟨Z1355,(R (R Z4833 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u101 Z2316 101),Z5576,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u110 Z3192 110),Z6774,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨Z815,Z4316,(R (R Z7850 u52 52) u116 116),Z815⟩,⟨Z1511,Z5005,Z1511,Z1511⟩,⟨(R u121 Z2525 121),Z5974,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3304,Z6948,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,Z6990,(R u65 Z19 65)⟩,⟨Z898,Z4366,Z898,Z898⟩,⟨Z1537,Z5076,Z1537,Z1537⟩,⟨(R Z2590 u116 116),Z6028,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R Z192 u72 72),Z3602,(R (R Z7167 u52 52) u116 116),(R Z192 u72 72)⟩,⟨(R u21 Z1096 21),Z4610,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1654,Z5216,Z1654,Z1654⟩,⟨Z2841,Z6301,Z2841,Z2841⟩⟩,⟨⟨Z560,Z3873,Z7435,Z560⟩,⟨Z1212,(R (R Z4765 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u121 Z2096 121),(R Z5472 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2980 121),Z6592,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z738,Z4128,(R (R Z7683 u52 52) u116 116),Z738⟩,⟨(R u27 Z1397 27),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2385,Z5747,Z2385,Z2385⟩,⟨Z3245,Z6826,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,(R (R Z7031 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z927,Z4428,Z927,Z927⟩,⟨Z1553,Z5101,Z1553,Z1553⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6086 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3647,Z7319,(R (R Z321 u5 5) u8 8)⟩,⟨Z1112,Z4668,Z1112,Z1112⟩,⟨Z1754,Z5324,Z1754,Z1754⟩,⟨Z2887,Z6362,Z2887,Z2887⟩⟩,⟨⟨Z628,(R (R Z3988 u8 8) u72 72),(R (R Z7479 u52 52) u116 116),Z628⟩,⟨Z1242,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1242,Z1242⟩,⟨Z2170,Z5493,Z2170,Z2170⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z6696 u52 52) u116 116),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z770,Z4184,Z7738,Z770⟩,⟨(R u91 Z1429 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,Z5789,Z2421,Z2421⟩,⟨Z3269,Z6875,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7073,Z88⟩,⟨(R u91 Z977 91),Z4504,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1591 91),(R Z5138 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2776 u38 38),Z6126,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3757,Z7360,(R u65 Z450 65)⟩,⟨(R Z1145 u85 85),Z4724,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u104 Z1845 104),Z5394,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2932 121),(R (R Z6479 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z674,(R (R Z4018 u8 8) u72 72),Z7522,Z674⟩,⟨Z1307,(R (R Z4807 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u44 Z2235 44),Z5529,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3150 121),(R (R Z6727 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z796,Z4264,(R (R Z7792 u52 52) u116 116),Z796⟩,⟨(R Z1499 u85 85),Z4948,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u104 Z2470 104),Z5890,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3291,Z6929,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7119,(R u65 Z130 65)⟩,⟨Z1029,Z4546,Z1029,Z1029⟩,⟨Z1631,Z5180,Z1631,Z1631⟩,⟨(R Z2803 u102 102),Z6245,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u74 Z509 74),Z3824,Z7397,(R u74 Z509 74)⟩,⟨Z1184,(R (R Z4747 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u37 Z1969 37),Z5443,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2948 57),Z6536,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z711,Z4062,Z7640,Z711⟩,⟨(R u91 Z1380 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2356 110),Z5587,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨(R u110 Z3196 110),Z6779,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R Z824 u72 72),Z4323,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1515,(R Z5018 u36 36),Z1515,Z1515⟩,⟨Z2541,Z5988,Z2541,Z2541⟩,⟨Z3308,(R (R Z6955 u52 52) u116 116),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,Z6998,(R u65 Z23 65)⟩,⟨Z907,Z4376,Z907,Z907⟩,⟨Z1541,Z5086,Z1541,Z1541⟩,⟨Z2594,Z6042,Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3615,Z7172,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1100 21),Z4634,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1658,Z5223,Z1658,Z1658⟩,⟨(R Z2853 u103 103),Z6313,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u44 Z585 44),Z3879,Z7442,(R u44 Z585 44)⟩,⟨Z1223,(R (R (R Z4774 u8 8) u36 36) u72 72),Z1223,Z1223⟩,⟨Z2112,Z5478,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6673 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z752,Z4142,Z7688,Z752⟩,⟨(R u27 Z1401 27),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,Z5751,Z2392,Z2392⟩,⟨Z3252,Z6837,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3443,Z7036,(R u1 Z42 1)⟩,⟨Z933,Z4456,Z933,Z933⟩,⟨(R u27 Z1560 27),Z5113,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2729 101),Z6098,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3665,(R (R Z7339 u52 52) u116 116),(R Z326 u5 5)⟩,⟨Z1132,Z4684,Z1132,Z1132⟩,⟨Z1765,(R Z5330 u36 36),Z1765,Z1765⟩,⟨Z2894,(R (R Z6387 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3994 u8 8) u72 72),(R (R Z7484 u52 52) u116 116),(R Z643 u5 5)⟩,⟨(R Z1251 u72 72),(R (R Z4794 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2214,Z5498,Z2214,Z2214⟩,⟨(R u57 Z3112 57),(R (R Z6700 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z774,(R Z4214 u36 36),Z7760,Z774⟩,⟨(R u21 Z1455 21),(R (R Z4900 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2432 u103 103),Z5822,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3273,(R (R Z6880 u52 52) u116 116),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3517,Z7081,(R u1 Z92 1)⟩,⟨Z985,(R Z4516 u36 36),Z985,Z985⟩,⟨(R u91 Z1598 91),Z5159,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2780,Z6152,Z2780,Z2780⟩⟩,⟨⟨(R u74 Z491 74),Z3784,Z7367,(R u74 Z491 74)⟩,⟨(R u21 Z1151 21),Z4732,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5424,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2936 121),Z6488,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u46 46),(R (R Z4026 u8 8) u72 72),(R (R Z7535 u52 52) u116 116),(R (R Z697 u10 10) u46 46)⟩,⟨(R Z1331 u10 10),(R (R Z4812 u8 8) u72 72),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5538,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3167,Z6734,Z3167,Z3167⟩⟩,⟨⟨(R Z802 u8 8),Z4288,Z7796,(R Z802 u8 8)⟩,⟨Z1503,Z4955,Z1503,Z1503⟩,⟨(R u110 Z2477 110),(R (R Z5939 u52 52) u116 116),(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3295,Z6935,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3572,Z7132,(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1038 u116 116),(R Z4556 u36 36),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1640,Z5185,Z1640,Z1640⟩,⟨Z2811,Z6273,Z2811,Z2811⟩⟩,⟨⟨(R u27 Z522 27),Z3833,(R (R Z7407 u52 52) u116 116),(R u27 Z522 27)⟩,⟨(R Z1196 u85 85),(R (R Z4751 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1973 37),Z5450,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2952 57),(R (R Z6553 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u110 (R u74 Z715 74) 110),(R Z4084 u36 36),(R (R Z7648 u52 52) u116 116),(R u110 (R u74 Z715 74) 110)⟩,⟨(R u91 Z1384 91),(R (R Z4846 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2362 110),Z5661,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨(R u110 Z3201 110),Z6795,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R Z829 u72 72),Z4336,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1519,Z5029,Z1519,Z1519⟩,⟨(R Z2562 u52 52),Z5994,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3312,Z6971,Z3312,Z3312⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,Z6979,(R u1 Z7 1)⟩,⟨(R u65 Z866 65),Z4348,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1524,Z5040,Z1524,Z1524⟩,⟨Z2577,(R (R Z6014 u52 52) u116 116),Z2577,Z2577⟩⟩,⟨⟨Z182,Z3579,(R (R Z7141 u52 52) u116 116),Z182⟩,⟨(R u21 Z1046 21),(R Z4580 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1646,Z5193,Z1646,Z1646⟩,⟨Z2830,(R (R Z6280 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u91 Z546 91),Z3858,Z7425,(R u91 Z546 91)⟩,⟨Z1201,(R (R Z4757 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z5456,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u121 Z2973 121),Z6560,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z726,Z4094,Z7657,Z726⟩,⟨(R u91 Z1390 91),(R (R Z4851 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 (R Z2376 u102 102) 110),(R Z5713 u36 36),(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨Z3211,Z6803,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,Z7006,(R u65 Z28 65)⟩,⟨Z914,Z4394,Z914,Z914⟩,⟨Z1546,(R Z5092 u36 36),Z1546,Z1546⟩,⟨(R Z2641 u116 116),Z6060,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3633,(R (R Z7303 u52 52) u116 116),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1105 21),Z4646,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5312,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2859,Z6338,Z2859,Z2859⟩⟩,⟨⟨(R u74 Z603 74),Z3884,Z7451,(R u74 Z603 74)⟩,⟨Z1229,(R (R Z4781 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u110 Z2148 110),Z5484,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6684,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z758,Z4162,Z7703,Z758⟩,⟨(R u91 Z1422 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,(R Z5771 u36 36),Z2406,Z2406⟩,⟨Z3262,Z6846,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,(R (R Z7064 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R u27 Z945 27),Z4472,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1571 27),Z5129,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2748 u85 85),Z6110,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3726,(R (R Z7349 u52 52) u116 116),(R (R Z350 u72 72) u103 103)⟩,⟨Z1138,Z4704,Z1138,Z1138⟩,⟨Z1800,(R Z5378 u36 36),Z1800,Z1800⟩,⟨(R u104 Z2905 104),Z6449,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z660,(R (R Z4004 u8 8) u72 72),Z7507,Z660⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4800 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,Z5507,Z2222,Z2222⟩,⟨(R u121 Z3136 121),Z6713,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z780,Z4244,Z7766,Z780⟩,⟨Z1476,Z4909,Z1476,Z1476⟩,⟨(R u44 Z2442 44),Z5850,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3278,(R (R Z6897 u52 52) u116 116),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,Z7109,(R u65 Z116 65)⟩,⟨(R Z1014 u52 52),Z4528,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1621,Z5168,Z1621,Z1621⟩,⟨Z2788,Z6157,Z2788,Z2788⟩⟩,⟨⟨(R u74 Z500 74),Z3811,Z7390,(R u74 Z500 74)⟩,⟨(R u21 Z1162 21),(R (R Z4738 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5430,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2941 121),Z6513,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4038 u8 8) u72 72),(R (R Z7562 u52 52) u116 116),(R u74 Z703 74)⟩,⟨Z1351,(R (R Z4823 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u110 (R u101 Z2310 101) 110),Z5570,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R Z3183 u46 46),Z6747,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z809,Z4308,Z7847,Z809⟩,⟨Z1508,Z4964,Z1508,Z1508⟩,⟨(R u121 Z2516 121),Z5960,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3301,Z6944,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3326,Z6983,(R u1 Z16 1)⟩,⟨Z890,Z4360,Z890,Z890⟩,⟨Z1531,Z5067,Z1531,Z1531⟩,⟨Z2587,Z6020,Z2587,Z2587⟩⟩,⟨⟨(R Z189 u72 72),Z3595,Z7164,(R Z189 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4594,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1651,Z5213,Z1651,Z1651⟩,⟨Z2836,Z6289,Z2836,Z2836⟩⟩,⟨⟨(R u91 Z555 91),Z3862,Z7432,(R u91 Z555 91)⟩,⟨Z1206,(R (R Z4761 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u57 Z2074 57),Z5462,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2977 121),(R (R Z6585 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z732,Z4112,Z7680,Z732⟩,⟨Z1394,(R (R Z4857 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u110 (R Z2381 u102 102) 110),Z5735,(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨Z3234,Z6820,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3384,Z7028,(R u65 Z32 65)⟩,⟨Z924,Z4414,Z924,Z924⟩,⟨Z1550,Z5098,Z1550,Z1550⟩,⟨Z2646,Z6068,Z2646,Z2646⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3642,Z7311,(R (R Z297 u72 72) u102 102)⟩,⟨Z1109,Z4662,Z1109,Z1109⟩,⟨(R (R Z1735 u36 36) u38 38),Z5318,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2874,Z6346,Z2874,Z2874⟩⟩,⟨⟨Z618,(R (R Z3978 u8 8) u72 72),Z7458,Z618⟩,⟨Z1236,(R (R Z4786 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u110 (R u74 Z2161 74) 110),Z5488,(R u110 (R u74 Z2161 74) 110),(R u110 (R u74 Z2161 74) 110)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z6692 u52 52) u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z764,Z4178,(R (R Z7729 u52 52) u116 116),Z764⟩,⟨(R u91 Z1426 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,(R Z5786 u36 36),Z2414,Z2414⟩,⟨Z3266,Z6853,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3471,Z7070,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z970 91),Z4488,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1585 91),Z5135,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2768,Z6122,Z2768,Z2768⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3754,Z7357,(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1142 u85 85),Z4716,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1813 u103 103),Z5387,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2929 57),Z6476,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z670,(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R Z7518 u52 52) u116 116),Z670⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4804 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2229 44),Z5518,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3143 121),Z6720,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z787,Z4254,Z7789,Z787⟩,⟨(R Z1495 u85 85),Z4943,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 Z2464 110),Z5870,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨Z3282,Z6923,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,Z7116,(R u65 Z126 65)⟩,⟨Z1021,Z4540,Z1021,Z1021⟩,⟨Z1627,Z5175,Z1627,Z1627⟩,⟨Z2797,Z6166,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z506 74),Z3820,(R (R Z7394 u52 52) u116 116),(R u74 Z506 74)⟩,⟨Z1181,(R (R Z4743 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1902 101),Z5440,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2945 121),(R (R Z6520 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4046 u8 8) u72 72),Z7633,(R u74 Z708 74)⟩,⟨(R u27 Z1377 27),(R (R Z4834 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z5578,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3193,(R (R Z6775 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z816,Z4318,(R (R Z7851 u52 52) u116 116),Z816⟩,⟨Z1512,(R Z5013 u36 36),Z1512,Z1512⟩,⟨(R u121 Z2529 121),Z5976,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3305,Z6949,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,Z6992,(R u65 Z20 65)⟩,⟨Z901,Z4368,Z901,Z901⟩,⟨Z1538,Z5079,Z1538,Z1538⟩,⟨(R Z2591 u116 116),Z6030,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R Z193 u72 72),Z3603,(R (R Z7168 u52 52) u116 116),(R Z193 u72 72)⟩,⟨(R u21 Z1097 21),Z4616,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1655,Z5218,Z1655,Z1655⟩,⟨Z2845,Z6305,Z2845,Z2845⟩⟩,⟨⟨Z565,Z3874,Z7439,Z565⟩,⟨Z1214,(R (R Z4767 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u121 Z2100 121),Z5473,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2981 121),Z6596,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z739,Z4130,(R (R Z7684 u52 52) u116 116),Z739⟩,⟨(R u27 Z1398 27),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,Z5748,Z2388,Z2388⟩,⟨Z3246,Z6827,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R (R Z7032 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z930,(R Z4432 u36 36),Z930,Z930⟩,⟨(R u27 Z1554 27),Z5103,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2712 37),(R (R Z6088 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3651,Z7332,(R (R Z322 u5 5) u8 8)⟩,⟨Z1113,Z4670,Z1113,Z1113⟩,⟨(R Z1760 u102 102),Z5325,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u104 Z2888 104),Z6365,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3990 u8 8) u72 72),Z7480,(R Z639 u5 5)⟩,⟨Z1245,(R (R Z4790 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u44 Z2175 44),Z5494,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z6697 u52 52) u116 116),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z771,Z4198,Z7739,Z771⟩,⟨(R u91 Z1430 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,Z5793,Z2427,Z2427⟩,⟨Z3270,Z6876,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3508,Z7077,(R u1 Z89 1)⟩,⟨(R u91 Z979 91),Z4506,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1592 91),Z5141,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2777 u38 38),Z6128,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u74 Z486 74),Z3763,Z7361,(R u74 Z486 74)⟩,⟨(R Z1146 u85 85),Z4726,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1848,Z5400,Z1848,Z1848⟩,⟨(R u121 Z2933 121),(R (R Z6480 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z679,(R (R Z4020 u8 8) u72 72),(R (R Z7527 u52 52) u116 116),Z679⟩,⟨(R Z1328 u10 10),(R (R Z4809 u8 8) u72 72),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u44 Z2236 44),Z5530,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3155,Z6728,Z3155,Z3155⟩⟩,⟨⟨(R Z798 u8 8),Z4270,(R (R Z7793 u52 52) u116 116),(R Z798 u8 8)⟩,⟨Z1500,Z4952,Z1500,Z1500⟩,⟨Z2471,Z5910,Z2471,Z2471⟩,⟨Z3292,Z6930,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z139,Z3568,(R (R Z7124 u52 52) u116 116),Z139⟩,⟨Z1032,Z4548,Z1032,Z1032⟩,⟨Z1634,Z5181,Z1634,Z1634⟩,⟨(R Z2804 u102 102),Z6249,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u74 Z510 74),Z3825,Z7399,(R u74 Z510 74)⟩,⟨Z1193,(R (R Z4748 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u37 Z1970 37),Z5445,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2949 57),Z6549,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u110 Z712 110),Z4066,Z7642,(R u110 Z712 110)⟩,⟨(R u91 Z1381 91),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 Z2358 110),Z5596,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u110 Z3198 110),(R (R Z6789 u52 52) u116 116),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R Z825 u72 72),Z4326,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1516,Z5021,Z1516,Z1516⟩,⟨Z2547,Z5990,Z2547,Z2547⟩,⟨Z3309,Z6956,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z6999,(R u65 Z24 65)⟩,⟨Z908,Z4378,Z908,Z908⟩,⟨Z1542,Z5088,Z1542,Z1542⟩,⟨(R Z2616 u52 52),Z6046,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z247,Z3616,Z7295,Z247⟩,⟨(R u21 Z1101 21),Z4636,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5233,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2855 u103 103),(R (R Z6333 u52 52) u116 116),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u74 Z592 74),Z3880,Z7444,(R u74 Z592 74)⟩,⟨(R Z1224 u8 8),(R (R Z4776 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2117,Z5479,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6674 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z753,Z4148,(R (R Z7693 u52 52) u116 116),Z753⟩,⟨(R u27 Z1402 27),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2394,(R Z5761 u36 36),Z2394,Z2394⟩,⟨Z3257,Z6839,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3446,Z7056,(R u1 Z45 1)⟩,⟨Z934,Z4460,Z934,Z934⟩,⟨(R u27 Z1564 27),Z5115,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2732 101),Z6100,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z343,Z3666,Z7340,Z343⟩,⟨Z1133,Z4688,Z1133,Z1133⟩,⟨(R Z1786 u36 36),Z5337,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u104 Z2895 104),(R (R Z6388 u52 52) u116 116),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z3996 u8 8) u72 72),(R (R Z7485 u52 52) u116 116),(R Z644 u5 5)⟩,⟨(R Z1252 u72 72),(R (R Z4796 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2217 u108 108),Z5500,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z3116 57),Z6704,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z775,Z4222,Z7761,Z775⟩,⟨(R u21 Z1456 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2433 u103 103),Z5834,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3274,Z6881,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3519,(R (R Z7091 u52 52) u116 116),(R u1 Z99 1)⟩,⟨Z989,Z4520,Z989,Z989⟩,⟨Z1606,Z5161,Z1606,Z1606⟩,⟨Z2781,(R (R Z6153 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z496 74),Z3786,Z7368,(R u74 Z496 74)⟩,⟨(R u21 Z1152 21),(R (R Z4733 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1878 37),Z5425,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2937 121),Z6489,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4028 u8 8) u72 72),Z7536,(R u74 Z698 74)⟩,⟨Z1344,(R (R Z4813 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2276,Z5539,Z2276,Z2276⟩,⟨Z3173,Z6737,Z3173,Z3173⟩⟩,⟨⟨(R Z803 u8 8),Z4292,(R (R Z7843 u52 52) u116 116),(R Z803 u8 8)⟩,⟨Z1504,Z4957,Z1504,Z1504⟩,⟨(R u104 Z2481 104),Z5946,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3297,Z6936,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3574,(R (R Z7133 u52 52) u116 116),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1039 u116 116),(R Z4560 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1641,Z5188,Z1641,Z1641⟩,⟨Z2813,Z6274,Z2813,Z2813⟩⟩,⟨⟨(R u27 Z524 27),Z3835,Z7408,(R u27 Z524 27)⟩,⟨(R Z1197 u85 85),(R (R Z4752 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1974 37),Z5451,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2953 57),(R (R Z6554 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),Z4086,Z7649,(R u110 (R u74 Z716 74) 110)⟩,⟨(R u91 Z1385 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2367 110),(R Z5663 u36 36),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3202,Z6796,Z3202,Z3202⟩⟩,⟨⟨Z830,Z4338,Z830,Z830⟩,⟨Z1520,Z5033,Z1520,Z1520⟩,⟨(R Z2563 u52 52),Z5996,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3313,Z6972,Z3313,Z3313⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37937 ok37937)
