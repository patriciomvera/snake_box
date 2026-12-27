import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s35817 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 120957285662756) (lf 90117)) (node (lf 11068532859376786243596) (lf 1135024762163740677) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939107644646129676) (lf 1080966172667183162) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909411) (lf 82472767504396) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 3375481) (lf 120959030493246) (lf 13624254603)) (node (lf 12550824099) (lf 918828887084220460) (lf 12550824099) (lf 12550824099)) (node (lf 8855378520966094717072) (lf 9298194953222417596492) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856689) (lf 91268994875406) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 83572884127876) (lf 126452763508782) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559979) (lf 98961684070446) (lf 105016045559979) (lf 105016045559979)) (node (lf 9150593986187843141784) (lf 1144052852273938516) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16577781975) (lf 891816090245054484) (lf 16577781975) (lf 16577781975))) (node (node (lf 8338730055520019054755) (lf 1026932871938015237) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 7527109350565335220276) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 1022431474689376278) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 120956614574106) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3424597) (lf 882808892869345328) (lf 1335443)) (node (lf 6936768500368374268044) (lf 1035953265466703877) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 8486529196882861523002) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 8117315066942334484492) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401540) (lf 3359103) (lf 118760544075846) (lf 918828891648401540)) (node (lf 134702859493557) (lf 8486340038001930223660) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972254741) (lf 8486466157483194499150) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007667) (lf 8117459183229922230286) (lf 1007667) (lf 1007667))) (node (node (lf 5972893717) (lf 963869285229969460) (lf 5972893717) (lf 5972893717)) (node (lf 103916332548268) (lf 1144016568389681198) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510321741) (lf 9372026971011221946454) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 120956211920916) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10846892702916925472774) (lf 113255335444485) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 8855364995867386429492) (lf 4899528773) (lf 4899528773)) (node (lf 9003056068993060733092) (lf 118757994225752) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408159) (lf 855785095008075832) (lf 3408159) (lf 3408159)))) (node (node (node (lf 319495) (lf 3440993) (lf 12617973816) (lf 319495)) (node (lf 91277957943850287122169870) (lf 1080990363332509798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448463) (lf 7896134317226884448332) (lf 14027448463) (lf 14027448463)) (node (lf 15906676941) (lf 8117459182130410602508) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 918828890909671468) (lf 3288473613) (lf 3288473613)) (node (lf 16577454265) (lf 1026915279752036396) (lf 16577454265) (lf 16577454265)) (node (lf 14564384967) (lf 9371981930616901648462) (lf 14564384967) (lf 14564384967)) (node (lf 2007157) (lf 828750302298963988) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 1144013270325116980) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 117653516222510) (lf 17114325179) (lf 17114325179)) (node (lf 17114603727) (lf 9372063005305799114848) (lf 17114603727) (lf 17114603727)) (node (lf 139104664395965) (lf 990895282181603350) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11879653543) (lf 117656670355540) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 9150593965840568942644) (lf 14564335817) (lf 14564335817)) (node (lf 8781695141208057757862) (lf 11811971120) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506479) (lf 891820489096872004) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1187973) (lf 3391851) (lf 990899682778251332) (lf 1187973)) (node (lf 131953275011240) (lf 1135039055815114759) (lf 131953275011240) (lf 131953275011240)) (node (lf 101553901283135817486237712) (lf 8855401037858544992332) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449731119) (lf 82472901722126) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 1144008872278605868) (lf 3422724115) (lf 3422724115)) (node (lf 8120639541) (lf 8486529189186280128556) (lf 8120639541) (lf 8120639541)) (node (lf 66526426865689) (lf 1135030259721961556) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443547829) (lf 8560027921910960783380) (lf 16443547829) (lf 16443547829))) (node (node (lf 157234323734550) (lf 1116994971095728186) (lf 157234323734550) (lf 157234323734550)) (node (lf 8338874188302428700867) (lf 1080987063388209198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304993) (lf 9372063014101892137072) (lf 15101304993) (lf 15101304993)) (node (lf 140204243271870) (lf 1044923084815794202) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3959775243) (lf 136348502523988) (lf 3959775243) (lf 3959775243)) (node (lf 1663171) (lf 8265060181606887161914) (lf 1663171) (lf 1663171)) (node (lf 132506789388489) (lf 14496325720) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 7674593222366639472676) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539277) (lf 96768163708966) (lf 77978150488493595035746308)) (node (lf 103915460059301) (lf 1144031962157006934) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 8265105217603160948794) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133264657432618) (lf 747685508469276684) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 3473785) (lf 8117459212916736180292) (lf 11476885643)) (node (lf 29140480991253) (lf 1026915279751725100) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 9372026965513663807564) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 8117360104038119899150) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 136347495284741) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1135006070465789998) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810587) (lf 9150593984532266614870) (lf 1810587) (lf 1810587)) (node (lf 66528440295481) (lf 7969849205141493235732) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88255274414891845003001860) (lf 1035940073541779532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 9150422829054728552500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 124805308432410) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 855774099891798052) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3359063) (lf 104465416306736) (lf 1089541)) (node (lf 8707709974640019669132) (lf 1080989263820882020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 9371972912422530613306) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 8117360102938608271372) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863536651) (lf 3473791) (lf 118761215164496) (lf 43433863536651)) (node (lf 134702322458773) (lf 7896125292435443646508) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 9371909873022863589454) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395718072385586) (lf 8117540248023215046670) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393367) (lf 1035926877187244037) (lf 12416393367) (lf 12416393367)) (node (lf 138551150149804) (lf 1008918473160097838) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369941) (lf 8855464099248444571744) (lf 8389369941) (lf 8389369941)) (node (lf 1121531562716496056) (lf 747685509140365334) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1384489) (lf 1026933973664432206) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1026919677798547508) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798918) (lf 1022408385884373028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195173) (lf 104466222415934) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3539297) (lf 7969876246530466807864) (lf 1368199)) (node (lf 3288719405) (lf 1117019160485757030) (lf 3288719405) (lf 3288719405)) (node (lf 13893165199) (lf 9371873843126332932172) (lf 13893165199) (lf 13893165199)) (node (lf 15906480301) (lf 8117540246923703418892) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715087) (lf 1026915279751708677) (lf 10805715087) (lf 10805715087)) (node (lf 12013854871) (lf 1144008871808499756) (lf 12013854871) (lf 12013854871)) (node (lf 14430134423) (lf 9298276019115222040654) (lf 14430134423) (lf 14430134423)) (node (lf 8121131061) (lf 891800697082265620) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241345549) (lf 102263507550266) (lf 6241345549) (lf 6241345549)) (node (lf 175926021652528) (lf 131948912214062) (lf 175926021652528) (lf 175926021652528)) (node (lf 17114521807) (lf 9150666049822886068324) (lf 17114521807) (lf 17114521807)) (node (lf 139104597278908) (lf 114359276273686) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 12416524453) (lf 125351037140997) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 9371972909123995729972) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243941) (lf 1859772) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375413) (lf 13154648132) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253521) (lf 3285391) (lf 972891881338503248) (lf 1253521)) (node (lf 1080961228892078224) (lf 1135043453861691397) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595533) (lf 8412724216084984234060) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718439) (lf 738678309348737038) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 102263641554990) (lf 14161191059) (lf 14161191059)) (node (lf 16711622825) (lf 9371972904725949218860) (lf 16711622825) (lf 16711622825)) (node (lf 103972048106303450790821912) (lf 1117018059967332436) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147495) (lf 846773496901402644) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805772432) (lf 1135009369739460666) (lf 10805772432) (lf 10805772432)) (node (lf 55531042054213) (lf 1117018059967332398) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961617) (lf 1022431474018287628) (lf 123709890961617) (lf 123709890961617)) (node (lf 3449251) (lf 8117360110635189665818) (lf 3449251) (lf 3449251))) (node (node (lf 12550758563) (lf 138547525812308) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921869) (lf 9150503897146556252218) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803273) (lf 15571116136) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473729) (lf 8117360116132747804708) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 107763280150566) (lf 1597573)) (node (lf 97318390243469) (lf 1035951068658057312) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 9298122885732774887482) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 882793497290637324) (lf 1941675) (lf 1941675))) (node (node (lf 5167521805) (lf 3219847) (lf 8560226106682844512324) (lf 5167521805)) (node (lf 11363716796102272647188) (lf 7527082324569524437036) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14430134419) (lf 963883575726997582) (lf 14430134419) (lf 14430134419)) (node (lf 1085497268139327664) (lf 12617629710) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14429659287) (lf 139646903238702) (lf 14429659287) (lf 14429659287)) (node (lf 855787295844221082) (lf 102260219002926) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1663131) (lf 8855464093750886432854) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466033208) (lf 7969876226739257507860) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125906229502117) (lf 1117004865827602437) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 7896125296833490157620) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132901) (lf 124806919094328) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326231) (lf 11141382182) (lf 3326231) (lf 3326231)))) (node (node (node (lf 565253) (lf 3178841) (lf 8117450194722365145136) (lf 565253)) (node (lf 34637904994343) (lf 1117018059967332359) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551566) (lf 9371981919621785370682) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389501005) (lf 972880883000999948) (lf 8389501005) (lf 8389501005))) (node (node (lf 927820697673220230) (lf 126452897726469) (lf 120960775323736) (lf 927820697673220230)) (node (lf 9002839869819446395028) (lf 9150503889449974857772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 9298167932724164952142) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 720658413683654676) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 1080962875676033076) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 963883575726948398) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 8855473106447699329120) (lf 16980353229) (lf 16980353229)) (node (lf 1007675) (lf 882793497961725974) (lf 1007675) (lf 1007675))) (node (node (lf 7046766631) (lf 1117005966212005966) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1144013269855010868) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777095) (lf 1022435873809694758) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391789) (lf 127555966599272) (lf 3391789) (lf 3391789)))) (node (node (node (lf 598033) (lf 3457381) (lf 8117540271112959230008) (lf 598033)) (node (lf 7583703087) (lf 1144040757645852677) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412365) (lf 1035940071327039564) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523751535) (lf 720657313769357326) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456909) (lf 1035922481221517356) (lf 11879456909) (lf 11879456909)) (node (lf 16577257623) (lf 9150548925446248644652) (lf 16577257623) (lf 16577257623)) (node (lf 9076770979996205891734) (lf 1080981565829988436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564565) (lf 1044923084413141012) (lf 7852564565) (lf 7852564565))) (node (node (lf 156136825372692) (lf 1008908580172857402) (lf 156136825372692) (lf 156136825372692)) (node (lf 21475295280) (lf 1008923970718318638) (lf 21475295280) (lf 21475295280)) (node (lf 1585320401323098192) (lf 9372081021903331885156) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1720444884832141422) (lf 792721505682587674) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 15637881001) (lf 126452763508820) (lf 15637881001) (lf 15637881001)) (node (lf 12175202411205714526218) (lf 9298239976024551850036) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66528037642341) (lf 1022438074980466758) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 13288865862) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646745) (lf 3457393) (lf 14765490268) (lf 1646745)) (node (lf 3959840787) (lf 1144050653250650117) (lf 3959840787) (lf 3959840787)) (node (lf 132505178579145) (lf 9298167931624653324364) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 882793497424855054) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 113258757996590) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424494424216) (lf 9298239971626505338924) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043081) (lf 1117019159478976596) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798679) (lf 8560081965106489327636) (lf 7986798679) (lf 7986798679))) (node (node (lf 123156108083344) (lf 927853682484691020) (lf 123156108083344) (lf 123156108083344)) (node (lf 125907840344261) (lf 1135033558256893998) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013430876934635680) (lf 1022413881966198798) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3383707) (lf 12617728026) (lf 3383707) (lf 3383707))) (node (node (lf 26941055131685) (lf 1008923973335646294) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 8486430117691059191866) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 8117206980551277395980) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260741) (lf 101166076067876) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 127554489745446) (lf 1597575)) (node (lf 130304007577741) (lf 1117015861950873696) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 8855446063959214129210) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 1044923083876270092) (lf 1859787) (lf 1859787))) (node (node (lf 112711552868493) (lf 3441021) (lf 120959433146436) (lf 112711552868493)) (node (lf 103915996995749) (lf 9150395803058917769260) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369429) (lf 1117005965339295822) (lf 48933972369429) (lf 48933972369429)) (node (lf 958515) (lf 104463134605326) (lf 958515) (lf 958515))) (node (node (lf 1677910037) (lf 918833289090400308) (lf 1677910037) (lf 1677910037)) (node (lf 103916399665325) (lf 1035930175722176558) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555767885) (lf 9298194958719975735382) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905641238745) (lf 108861583835156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412526040113757855876) (lf 1135019265209892940) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466154191170060422) (lf 9150503893848021368884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705543946405) (lf 124807858618438) (lf 134705543946405) (lf 134705543946405)) (node (lf 3473693) (lf 936845490254381104) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1613957) (lf 3342681) (lf 118759067680816) (lf 1613957)) (node (lf 34637770711055) (lf 1135032459483644004) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448523) (lf 9298276008120105762874) (lf 14027448523) (lf 14027448523)) (node (lf 16980517101) (lf 104463000387596) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187857) (lf 94566925844524) (lf 1187857) (lf 1187857)) (node (lf 12416606375) (lf 8412643133699505373228) (lf 12416606375) (lf 12416606375)) (node (lf 12618104419557713690646) (lf 9371972923417646891086) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1859795) (lf 84672327663636) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 1116991672695062580) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 1080977167783411758) (lf 4228341807) (lf 4228341807)) (node (lf 1843407) (lf 9150666047623862812768) (lf 1843407) (lf 1843407)) (node (lf 1711436586065756252) (lf 990879889018814486) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3825606697) (lf 1144027563976278094) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 9371909858729212428340) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 1022425978875985968) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359023) (lf 972881983854805054) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1187975) (lf 3424615) (lf 882809993186279486) (lf 1187975)) (node (lf 91882494582086001678942224) (lf 1117024657909678192) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 1144026463994544204) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 81373390077966) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 1116987274514333740) (lf 14027202705) (lf 14027202705)) (node (lf 1107986675349635222) (lf 8855446056262632734764) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426882133) (lf 1026943867054456916) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712114405) (lf 846766899831537684) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812127759) (lf 1035930177802911802) (lf 1812127759) (lf 1812127759)) (node (lf 13624713411) (lf 1135024762163740718) (lf 13624713411) (lf 13624713411)) (node (lf 193520556769360) (lf 9298276032309361573990) (lf 193520556769360) (lf 193520556769360)) (node (lf 14093884496544902529086) (lf 891800697484918810) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3154468899) (lf 131950455947348) (lf 3154468899) (lf 3154468899)) (node (lf 13758980235) (lf 9372080995515052818484) (lf 13758980235) (lf 13758980235)) (node (lf 136904835916005) (lf 1022438075651555408) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440955) (lf 990910676015480920) (lf 3440955) (lf 3440955)))) (node (node (node (lf 5033385995) (lf 3391859) (lf 8117459209618201296958) (lf 5033385995)) (node (lf 12148170899) (lf 1144052852743716988) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 9150611993433217990732) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 10738581518) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5704458261) (lf 117656670355502) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751532957843482) (lf 9372080991117006307372) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1117015867454570696) (lf 1135039055815114836) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2040055) (lf 8117396136133673811988) (lf 2040055) (lf 2040055))) (node (node (lf 3422855203) (lf 963882476215304197) (lf 3422855203) (lf 3422855203)) (node (lf 1026932878448541828) (lf 1144046255204073518) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 124805308383252) (lf 1892579) (lf 1892579)) (node (lf 3260681) (lf 8117459189826991996954) (lf 3260681) (lf 3260681))) (node (node (lf 11068532859376786292772) (lf 1080981565829988357) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114947140) (lf 963872580610719802) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 7305577262904345001996) (lf 909421) (lf 909421)) (node (lf 3293511) (lf 104464611000356) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3440973) (lf 127554355527716) (lf 155655)) (node (lf 97318390292645) (lf 1135024762768031830) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 1116994970223018042) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909355) (lf 720660612170072076) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 3408249) (lf 127556100358206) (lf 10403045515)) (node (lf 12550824083) (lf 94563637510188) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966672) (lf 9371981929517390020684) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 846773496498749454) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 810731505810817156) (lf 126452897726510) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 1008905279020367918) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454455960) (lf 8412724221582542372950) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2023655) (lf 972880883537870868) (lf 2023655) (lf 2023655))) (node (node (lf 1351717) (lf 1026932874152804428) (lf 1351717) (lf 1351717)) (node (lf 47834057990211) (lf 8264979113515059462196) (lf 47834057990211) (lf 47834057990211)) (node (lf 59930162274341) (lf 1022438071759241238) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162383) (lf 127553684439066) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3473749) (lf 12617908272) (lf 1597587)) (node (lf 8707709976289488486564) (lf 1035953267547095140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 8855464078357723643962) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 6789194529629104635916) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 3383707) (lf 120959567364166) (lf 1171471)) (node (lf 134702591025317) (lf 8855274919476792344620) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 8855401038958056620110) (lf 51132995510293) (lf 51132995510293)) (node (lf 811091) (lf 108861181181966) (lf 811091) (lf 811091))) (node (node (lf 5973155865) (lf 1008905281637974068) (lf 5973155865) (lf 5973155865)) (node (lf 1135011022429913260) (lf 927853678659469358) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389402717) (lf 9298276023513268551766) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 127553281785876) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10847144904496058220550) (lf 113258758045774) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 9150512901047276126260) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 124809335013468) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490079) (lf 882806692772347960) (lf 3490079) (lf 3490079)))) (node (node (node (lf 581639) (lf 3473761) (lf 7969849224932702535736) (lf 581639)) (node (lf 91277957943850287122137102) (lf 1080990363466727526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893198023) (lf 8265069198701746569292) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 108861046964236) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 94563637493765) (lf 5435957261) (lf 5435957261)) (node (lf 12416508055) (lf 1080958476085788716) (lf 12416508055) (lf 12416508055)) (node (lf 16577667287) (lf 9150666037728258162766) (lf 16577667287) (lf 16577667287)) (node (lf 8389599349) (lf 103364831641620) (lf 8389599349) (lf 8389599349))) (node (node (lf 102264984453258) (lf 918836587491065914) (lf 102264984453258) (lf 102264984453258)) (node (lf 17047216314) (lf 123151745450030) (lf 17047216314) (lf 17047216314)) (node (lf 1761487) (lf 9372081019704308629600) (lf 1761487) (lf 1761487)) (node (lf 139104127525053) (lf 12617695254) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12416524455) (lf 117656804573268) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 9298167918430513791028) (lf 15638077641) (lf 15638077641)) (node (lf 9076843046387410583718) (lf 15235153968) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522863) (lf 936856485370658884) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253509) (lf 3457387) (lf 13154877508) (lf 1253509)) (node (lf 1080961228892078224) (lf 1135039056553410672) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901350691461298454544) (lf 9150548943038434689100) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 720660612304289806) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 98964972404782) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 8855464070661142249516) (lf 8120639529) (lf 8120639529)) (node (lf 66526963769417) (lf 1144037459110920276) (lf 66526963769417) (lf 66526963769417)) (node (lf 1135043461982748852) (lf 90169885884436) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 157234323734542) (lf 1116994971229945914) (lf 157234323734542) (lf 157234323734542)) (node (lf 1613893) (lf 1117015860944044078) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 9372081028500401651824) (lf 15101272273) (lf 15101272273)) (node (lf 3162371) (lf 10738679834) (lf 3162371) (lf 3162371))) (node (node (lf 11611234467) (lf 138546787287045) (lf 11611234467) (lf 11611234467)) (node (lf 1663115) (lf 8412634134196832010298) (lf 1663115) (lf 1663115)) (node (lf 132506789388457) (lf 15235481688) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375425) (lf 6789194542823244169252) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 101166210285606) (lf 1138821)) (node (lf 95119232770189) (lf 1026943869269082208) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 8486466146488078221370) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 792721504743063564) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3506553) (lf 108864805060676) (lf 13624369291)) (node (lf 31339638464533) (lf 1116987273641312300) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 9298276018015710412876) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 8560081961807954444302) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5838675991) (lf 136348368306222) (lf 5838675991) (lf 5838675991)) (node (lf 105015911276699) (lf 1144013269854748718) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832787611) (lf 9298167937122211463254) (lf 14832787611) (lf 14832787611)) (node (lf 66527500640313) (lf 8560145015501272629268) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274414894044227608580) (lf 1080976068271767557) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217785703672605851654) (lf 9371783757939645825076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598382910851810972958756) (lf 1022413882771505178) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162391) (lf 11007164452) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106501) (lf 3424599) (lf 7305793455477668479024) (lf 106501)) (node (lf 8707709976289488437388) (lf 1080989263955099748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 43435743043599) (lf 8855473085556978401338) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501029) (lf 8560081960708442816524) (lf 8389501029) (lf 8389501029))) (node (node (lf 5301985295) (lf 3506559) (lf 120960238452816) (lf 5301985295)) (node (lf 6936804533563976614036) (lf 8265060173910305767468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 8486511193479468286030) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023669) (lf 118756785979406) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 1035926879268028468) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 1135019264605519918) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 9150612004428334268512) (lf 8389369933) (lf 8389369933)) (node (lf 1121530463204868280) (lf 792721505414152214) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2751782949) (lf 1026933973798649934) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 1080962874132299828) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798886) (lf 1044959919126413348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309861) (lf 114361827065936) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3375461) (lf 8117450199120411656248) (lf 1630343)) (node (lf 62125695688749) (lf 1135033558256893957) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714383) (lf 963882476215369804) (lf 16040714383) (lf 16040714383)) (node (lf 9298240007367613317292) (lf 118756651761676) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11879456911) (lf 1026915281966759980) (lf 11879456911) (lf 11879456911)) (node (lf 12819161239) (lf 8265105209906579554348) (lf 12819161239) (lf 12819161239)) (node (lf 118211661586583) (lf 9372062995410194464846) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 936836693356052500) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241296397) (lf 102263641767994) (lf 6241296397) (lf 6241296397)) (node (lf 21475344440) (lf 136347495596078) (lf 21475344440) (lf 21475344440)) (node (lf 139653010866382) (lf 9372026978707803340900) (lf 139653010866382) (lf 139653010866382)) (node (lf 139104060407996) (lf 120956346138646) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 15637749925) (lf 125353251864660) (lf 15637749925) (lf 15637749925)) (node (lf 5167996995) (lf 8855473082258443518004) (lf 5167996995) (lf 5167996995)) (node (lf 66527500755045) (lf 15235317828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391797) (lf 936857584882286662) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1384593) (lf 3375473) (lf 13960183888) (lf 1384593)) (node (lf 1466419) (lf 1135043454465704056) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 8486511192379956658252) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911055) (lf 792721504877281294) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 112159112134702) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 8855473077860397006892) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297584074776) (lf 1135032458745249876) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147479) (lf 7231916391796985692180) (lf 8121147479) (lf 8121147479))) (node (node (lf 123156108083344) (lf 1144016568860000314) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042086981) (lf 1135032458745249838) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961569) (lf 15234859020) (lf 123709890961569) (lf 123709890961569)) (node (lf 3482023) (lf 96767358402586) (lf 3482023) (lf 3482023))) (node (node (lf 12550758539) (lf 139646433132549) (lf 12550758539) (lf 12550758539)) (node (lf 51132458688581) (lf 9371864826031473524794) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803241) (lf 720654015100207116) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522881) (lf 8560081973902582349860) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 8117504232420335550502) (lf 1138823)) (node (lf 130304007577765) (lf 1080987064797626464) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 9371909862027747311674) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 936836692819181580) (lf 1958115) (lf 1958115))) (node (node (lf 5167751181) (lf 3375485) (lf 114362363281476) (lf 5167751181)) (node (lf 11363716797751741415444) (lf 8264952087519248678956) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1728707) (lf 1008919572671791182) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 7231979438893234110478) (lf 974965) (lf 974965))) (node (node (lf 14429642899) (lf 139647037456430) (lf 14429642899) (lf 14429642899)) (node (lf 855787295844155546) (lf 963872580610506798) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14161633435) (lf 9298185951520720978006) (lf 14161633435) (lf 14161633435)) (node (lf 13872496542763149099064) (lf 8117450179329202356244) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6641602578041397330052) (lf 1117004866700378188) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 8265060178308352278580) (lf 127008023109831) (lf 127008023109831)) (node (lf 134705812644037) (lf 15235252384) (lf 134705812644037) (lf 134705812644037)) (node (lf 3375389) (lf 828759099197292592) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1155205) (lf 3211609) (lf 107763951239216) (lf 1155205)) (node (lf 26941189316623) (lf 1117018060974129252) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758518798) (lf 9150666026733141884986) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389500973) (lf 990895281510514700) (lf 8389500973) (lf 8389500973))) (node (node (lf 927820697673220230) (lf 138547525812229) (lf 127557845188696) (lf 927820697673220230)) (node (lf 9002857884217955877012) (lf 9298077842039919706156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 9371954909019137376334) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 82473304375316) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 1116991671687872517) (lf 12416458905) (lf 12416458905)) (node (lf 516143) (lf 1008919572671741998) (lf 516143) (lf 516143)) (node (lf 139103322218701) (lf 9150621011627589025888) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 891800697216483350) (lf 2072701) (lf 2072701))) (node (node (lf 3288670245) (lf 1135020364117164037) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 8265105214304626065460) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777063) (lf 1022438072832983078) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440941) (lf 1540256) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598057) (lf 3506533) (lf 118759604551736) (lf 598057)) (node (lf 7583703085) (lf 1144040758115811430) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434573) (lf 1080976068271833164) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 6051198666989325418510) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940557) (lf 1080958477495304236) (lf 14026940557) (lf 14026940557)) (node (lf 855785096216887446) (lf 9298122878036193493036) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1777753) (lf 1117010363385823316) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 10738630676) (lf 7852564533) (lf 7852564533))) (node (node (lf 156136825372684) (lf 1026922976333217797) (lf 156136825372684) (lf 156136825372684)) (node (lf 1597507) (lf 1035945568885194798) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098192) (lf 9150666050922397696102) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14093884496544902529086) (lf 103364831690778) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1400875) (lf 126452897726548) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 9372026952319524274228) (lf 13893214411) (lf 13893214411)) (node (lf 62129454227497) (lf 1044959921408114758) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 972891879459455056) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646761) (lf 3482023) (lf 15570796648) (lf 1646761)) (node (lf 1482931) (lf 1144050653720461432) (lf 1482931) (lf 1482931)) (node (lf 132506252353741) (lf 9371954907919625748556) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 936836692953399310) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161240211) (lf 5637521413) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 9372026947921477763116) (lf 1531963) (lf 1531963)) (node (lf 136903762043033) (lf 1135033558256894036) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114800375) (lf 96766955749396) (lf 17114800375) (lf 17114800375))) (node (node (lf 123156108083344) (lf 112155823800325) (lf 123156108083344) (lf 123156108083344)) (node (lf 918844288368394372) (lf 1144040757645852718) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 936826794463068174) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 104463939911706) (lf 3178761) (lf 3178761))) (node (node (lf 24741897609229) (lf 1026938371845161046) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140365) (lf 8855364999165921312826) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150634525732254580904) (lf 720657313635139596) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 12617809956) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3260753) (lf 8117396151526836600880) (lf 1204363)) (node (lf 103915460010125) (lf 1135030260326170720) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 9150593969139103825978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 10738565132) (lf 1859755) (lf 1859755))) (node (node (lf 774698310208405636) (lf 3473789) (lf 127556503011396) (lf 774698310208405636)) (node (lf 103915996995733) (lf 837764094328520748) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995624981) (lf 1135020364117213262) (lf 51132995624981) (lf 51132995624981)) (node (lf 974947) (lf 7674728318260832927758) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 927840488210939956) (lf 3825410071) (lf 3825410071)) (node (lf 139100906021045) (lf 1080966172666970158) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057749) (lf 9371981935014948159574) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905641238713) (lf 8117504222524730900500) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368103) (lf 1135019265344110668) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 9298077846437966217268) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229124) (lf 124808529707088) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490077) (lf 972874287273410608) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3318163) (lf 8560280138883256778800) (lf 1105927)) (node (lf 91276186993368266130636814) (lf 1144039658604183652) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027448519) (lf 9372062984415078187066) (lf 14027448519) (lf 14027448519)) (node (lf 16175177933) (lf 7969876222341210996748) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140973581) (lf 810742499852582956) (lf 1140973581) (lf 1140973581)) (node (lf 12416606359) (lf 8855364991469339918380) (lf 12416606359) (lf 12416606359)) (node (lf 12618104419007622332438) (lf 8855473096552094679118) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 738678309751390228) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 1135006070465789957) (lf 221195) (lf 221195)) (node (lf 69823216705583) (lf 1117005965339246638) (lf 69823216705583) (lf 69823216705583)) (node (lf 2089185) (lf 9298240000213807661152) (lf 2089185) (lf 2089185)) (node (lf 1711436586065690716) (lf 10738647062) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 7046832169) (lf 1144027563506122759) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 8412724202890844700724) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 1022431476434206768) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408175) (lf 990896382364319806) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253511) (lf 3457383) (lf 990896384243367998) (lf 1253511)) (node (lf 132503030833321) (lf 1117024658043895920) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192777) (lf 8265105227498765598796) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927727) (lf 720658413281001486) (lf 7449927727) (lf 7449927727))) (node (node (lf 7674638256168252850316) (lf 1135001672419213317) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107989974287171734) (lf 9150593961442522431532) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526963769431) (lf 1035951066443415636) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114357) (lf 7231862348601457147924) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228079639) (lf 1080966174076698682) (lf 4228079639) (lf 4228079639)) (node (lf 14161584323) (lf 1144031961552699438) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401323098192) (lf 9372063008604333998182) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17114783983) (lf 936836693758705690) (lf 17114783983) (lf 17114783983))) (node (node (lf 3959808043) (lf 136347495596037) (lf 3959808043) (lf 3959808043)) (node (lf 13893198019) (lf 7600977394952135344186) (lf 13893198019) (lf 13893198019)) (node (lf 128108608659657) (lf 15235416144) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473723) (lf 14496825432) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597722763) (lf 3424627) (lf 108864402407486) (lf 9597722763)) (node (lf 1532083) (lf 1144052852877934716) (lf 1532083) (lf 1532083)) (node (lf 132506252353681) (lf 9371972922318135263308) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 6493992582353198022670) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5704687637) (lf 123154362794030) (lf 5704687637) (lf 5704687637)) (node (lf 11585104749883086422042) (lf 837768490630152238) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008925627905540248) (lf 1144046255204073556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 101165002326036) (lf 17114783975) (lf 17114783975))) (node (node (lf 11208532131) (lf 963882479503720524) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649892996) (lf 1135043453861691438) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859779) (lf 1022413882368851988) (lf 1859779) (lf 1859779)) (node (lf 3293449) (lf 8117504225823265783834) (lf 3293449) (lf 3293449))) (node (node (lf 90673421184014633310388236) (lf 1080981567373705302) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344237589254090412032012) (lf 1008908577555513402) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893027) (lf 8117234002149041668108) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 7969876235535350530084) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286731) (lf 3457357) (lf 8117360117232259432486) (lf 286731)) (node (lf 103915728511147) (lf 1135024762902249558) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301387) (lf 1135009369000935482) (lf 121510062301387) (lf 121510062301387)) (node (lf 811051) (lf 846761401736445964) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 3424633) (lf 7674737355146901635140) (lf 11476787339)) (node (lf 1482805) (lf 963864884029014060) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906933904) (lf 9150666036628746534988) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506789224625) (lf 7231916388498450808846) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 98966046916740) (lf 131950321729582) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916399648923) (lf 1080962874132037678) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810643) (lf 8486511197877514797142) (lf 1810643) (lf 1810643)) (node (lf 2023639) (lf 990895282047385620) (lf 2023639) (lf 2023639))) (node (node (lf 55528894341157) (lf 1035940071326973957) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 8486340042399976734772) (lf 56630687883331) (lf 56630687883331)) (node (lf 64328208785445) (lf 1044959918186889238) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195157) (lf 792723705108496420) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3490133) (lf 8117423173124600873008) (lf 1597603)) (node (lf 8707655931444491223180) (lf 1035953267681312868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 9150611983537613340730) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 846773496364531724) (lf 8389533805) (lf 8389533805))) (node (node (lf 3154255887) (lf 3408255) (lf 127556637229126) (lf 3154255887)) (node (lf 134702591025301) (lf 7600977387255553949740) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 9150548944137946316878) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 8117504219226196017166) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 1026919680013271092) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198964) (lf 112155823800366) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725718556749) (lf 9372062999808240975958) (lf 68725718556749) (lf 68725718556749)) (node (lf 1121531563521802424) (lf 720660612841160726) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15503515811) (lf 963883575726948357) (lf 15503515811) (lf 15503515811)) (node (lf 5973286983) (lf 9371873829932193398836) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 127558583844968) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 972878685319921720) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1171591) (lf 3490145) (lf 8560145035292481929272) (lf 1171591)) (node (lf 91277957943849737030778894) (lf 1117019159478976517) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893197967) (lf 9150512914241415659596) (lf 13893197967) (lf 13893197967)) (node (lf 16980484301) (lf 8117504218126684389388) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436219409) (lf 94566926155820) (lf 5436219409) (lf 5436219409)) (node (lf 16577405079) (lf 1116987273641623596) (lf 16577405079) (lf 16577405079)) (node (lf 14564384919) (lf 9298239990318203011150) (lf 14564384919) (lf 14564384919)) (node (lf 8121131109) (lf 855771900063236116) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812111373) (lf 918836587625283642) (lf 1812111373) (lf 1812111373)) (node (lf 4228325425) (lf 125351037141038) (lf 4228325425) (lf 4228325425)) (node (lf 2089175) (lf 9298194966416557129828) (lf 2089175) (lf 2089175)) (node (lf 139104597410012) (lf 104463671476246) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 15637749927) (lf 123154228576340) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 9371954894725486215220) (lf 15638143177) (lf 15638143177)) (node (lf 9076870067985174806694) (lf 15235219512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 972885282389688388) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384581) (lf 3506539) (lf 990900782289879110) (lf 1384581)) (node (lf 131953275011216) (lf 1144046255673950320) (lf 131953275011216) (lf 131953275011216)) (node (lf 101553901350691461164236816) (lf 9298122895628379537484) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114734831) (lf 8117261024846317568014) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 98965106622510) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289616048152) (lf 9150611975841031946284) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 1035953265466703956) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023543) (lf 8117315071340380995604) (lf 2023543) (lf 2023543))) (node (node (lf 157234323701774) (lf 1135009369000722437) (lf 157234323701774) (lf 157234323701774)) (node (lf 55531042021443) (lf 1135030259721961518) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101272225) (lf 9372081032898448162936) (lf 15101272225) (lf 15101272225)) (node (lf 3285391) (lf 90170288537626) (lf 3285391) (lf 3285391))) (node (node (lf 12550774955) (lf 138547391594580) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 8486421110491804434490) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 1044959922884509788) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408193) (lf 846773497975144484) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 12617826342) (lf 1204357)) (node (lf 103915460059277) (lf 1026943869403299936) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301381) (lf 8855401027962940342330) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 103364831576076) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7969930296323065118788) (lf 7453250302387237781643)) (node (lf 11363716797751741530148) (lf 1135001672419229740) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1761491) (lf 9372062994310682837068) (lf 1761491) (lf 1761491)) (node (lf 1085498367919390896) (lf 96766553096206) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5838659603) (lf 138546786975749) (lf 5838659603) (lf 5838659603)) (node (lf 105015911211163) (lf 918836583665713198) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 9371954913417183887446) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 104463537258516) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517413499043) (lf 1080976069681348684) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 7600977391653600460852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678058756990325784612) (lf 124805711134758) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211543) (lf 855775199403425830) (lf 3211543) (lf 3211543)))) (node (node (node (lf 172037) (lf 3473751) (lf 7674728336952530599984) (lf 172037)) (node (lf 34637904994347) (lf 1117018059967332357) (lf 34637904994347) (lf 34637904994347)) (node (lf 12322920481182758551622) (lf 9150620990736868098106) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315693645) (lf 96766418878476) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 127557308317776) (lf 81605370723237347941498886)) (node (lf 9002857885867424759972) (lf 8412634126500250615852) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 8855446074954330406990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007267) (lf 120955809267726) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 1035926879402246196) (lf 10805780629) (lf 10805780629)) (node (lf 4228341807) (lf 1144026463994478638) (lf 4228341807) (lf 4228341807)) (node (lf 15101305037) (lf 9298185957018279116896) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 103364831658006) (lf 1024123) (lf 1024123))) (node (node (lf 3288670247) (lf 1035941170838618117) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 1116991671688134708) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 15235055652) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 118759873577048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204817) (lf 3391845) (lf 107764488110136) (lf 204817)) (node (lf 3288719401) (lf 1135033558861054054) (lf 3288719401) (lf 3288719401)) (node (lf 8781587041621250719886) (lf 1008918473160163404) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 120955675049996) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 1026915282100977708) (lf 14026940559) (lf 14026940559)) (node (lf 16577454247) (lf 8412679162496524402732) (lf 16577454247) (lf 16577454247)) (node (lf 14430036119) (lf 9372081009808703979598) (lf 14430036119) (lf 14430036119)) (node (lf 8389566549) (lf 972865490375082004) (lf 8389566549) (lf 8389566549))) (node (node (lf 156132396138508) (lf 963872583899070522) (lf 156132396138508) (lf 156132396138508)) (node (lf 21475344432) (lf 138546787287086) (lf 21475344432) (lf 21475344432)) (node (lf 1843297) (lf 9298276031209849946212) (lf 1843297) (lf 1843297)) (node (lf 1139544861982818492) (lf 127553416003606) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12416589993) (lf 125353386082388) (lf 12416589993) (lf 12416589993)) (node (lf 5167996939) (lf 9150620987438333214772) (lf 5167996939) (lf 5167996939)) (node (lf 57731273498665) (lf 1022431477910601798) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424565) (lf 972886381901316166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646737) (lf 3408241) (lf 990910677894529112) (lf 1646737)) (node (lf 3959857203) (lf 1135043453861691399) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595473) (lf 8855446073854818779212) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718415) (lf 103364831592462) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 112159246352430) (lf 12013723795) (lf 12013723795)) (node (lf 136901614280873) (lf 9298194935630231552044) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048137830297449857048) (lf 1144039658134208596) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800679) (lf 7674638249566820237332) (lf 8523800679) (lf 8523800679))) (node (node (lf 15033704600) (lf 1144016568994218042) (lf 15033704600) (lf 15033704600)) (node (lf 97926090784102505085681668) (lf 1144039658134208558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890896033) (lf 124805308334094) (lf 123709890896033) (lf 123709890896033)) (node (lf 3514795) (lf 101165404979226) (lf 3514795) (lf 3514795))) (node (node (lf 837764100167843978) (lf 139646903238740) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 927843783457488954) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 846754804666581004) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 96768029491236) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 114360350015526) (lf 1204359)) (node (lf 103915728511117) (lf 1080987064931844192) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 8412724206189379584058) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 972865489838211084) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 8560262135479863541828) (lf 81000834017446539126980612)) (node (lf 103916265447603) (lf 8412526040109193527340) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728659) (lf 1026933971449708622) (lf 1728659) (lf 1728659)) (node (lf 958563) (lf 7674701296663068655630) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 837768495663366196) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 846779546229620890) (lf 1008908577555300398) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120960373571738) (lf 9371972927815693402198) (lf 120960373571738) (lf 120960373571738)) (node (lf 136905775456473) (lf 107762072190996) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8412490009117514285188) (lf 1117004866834595916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 8412634130898297126964) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644005) (lf 124807321747518) (lf 134705812644005) (lf 134705812644005)) (node (lf 3391773) (lf 103365905481776) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1220741) (lf 3227993) (lf 108863462883376) (lf 1220741)) (node (lf 34637904994319) (lf 1135032458745249797) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920480632667160590) (lf 9298239979323086733370) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315497005) (lf 12617613324) (lf 7315497005) (lf 7315497005))) (node (node (lf 113259362508934) (lf 138547391594503) (lf 127558113624156) (lf 113259362508934)) (node (lf 9002857885867424645268) (lf 9371864818334892130348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419557713788998) (lf 9150611994532729618510) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023635) (lf 720660612706942996) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 1116991672560844852) (lf 14563942553) (lf 14563942553)) (node (lf 8523341871) (lf 1026933971449659438) (lf 8523341871) (lf 8523341871)) (node (lf 138553499295948) (lf 9298194964217533874272) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347548) (lf 936836693490270230) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825541157) (lf 1135020364721520718) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 8855401024664405458996) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 1044959919260631078) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 882809991307231294) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 120958627840056) (lf 79791760605869320014184452)) (node (lf 7583703081) (lf 1144040757645852679) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 1117004865827668044) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 7231790287708884205582) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879587985) (lf 1080958477629521964) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287270054) (lf 9371909854331165917228) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287348821) (lf 1135024762163740756) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 6125057704176870785044) (lf 7852433461) (lf 7852433461))) (node (node (lf 1279072873453092876) (lf 1026922978548154426) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 4765294659) (lf 1080981565829988398) (lf 4765294659) (lf 4765294659)) (node (lf 193520556802136) (lf 9298240003512342544486) (lf 193520556802136) (lf 193520556802136)) (node (lf 1720444884832141374) (lf 855771900465889306) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3154485291) (lf 131948912214021) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 9298276004821570879540) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738601) (lf 15235334214) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359035) (lf 990906277968969808) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7379454317793767374980) (lf 3506545) (lf 8117450202418946539582) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 1144050653854679160) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556881) (lf 8486529206778466173004) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 972865489972428814) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 8926167086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 9298276000423524368428) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904298930377) (lf 1144040757645852756) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130791) (lf 7231952420594004721684) (lf 16712130791) (lf 16712130791))) (node (node (lf 2617548835) (lf 112159112200268) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 1117024657037197358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 1022431474152505358) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 8117450182627737239578) (lf 3211529) (lf 3211529))) (node (node (lf 26941055082509) (lf 1035945568885194757) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458639373) (lf 9298086856935755857978) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150666052579047833768) (lf 6051198665889813790732) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162439) (lf 8117423166527531106340) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 101166881374256) (lf 1335435)) (node (lf 130304812884133) (lf 1135030260460388448) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 9298167921729048674362) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 846766899294666764) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 3506557) (lf 8117504250012521594950) (lf 918813498284261508)) (node (lf 103916265447589) (lf 8264979109117012951084) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133264076869) (lf 1144027563506171982) (lf 51133264076869) (lf 51133264076869)) (node (lf 974931) (lf 8117450176030667472910) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 98964972666932) (lf 5972893719) (lf 5972893719)) (node (lf 139100906021037) (lf 1116994970222805038) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321749) (lf 9150666042126304673878) (lf 6510321749) (lf 6510321749)) (node (lf 136905641107641) (lf 114359142055956) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 56628003282983) (lf 1144026464464650316) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466157489704943750) (lf 9371864822732938641460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229092) (lf 118757994029144) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522845) (lf 990888685782925360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 122887) (lf 3375457) (lf 120958090969136) (lf 122887)) (node (lf 91277957943850287122169894) (lf 1144039658738401380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 9372080998813587701818) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177901) (lf 8117450174931155845132) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473615) (lf 837764097616855084) (lf 3288473615) (lf 3288473615)) (node (lf 12819308711) (lf 963864884029325356) (lf 12819308711) (lf 12819308711)) (node (lf 14564384979) (lf 9150621001731984375886) (lf 14564384979) (lf 14564384979)) (node (lf 1728691) (lf 747685509006147604) (lf 1728691) (lf 1728691))) (node (node (lf 483355) (lf 1135006071070359604) (lf 483355) (lf 483355)) (node (lf 8523341883) (lf 1135020364117164078) (lf 8523341883) (lf 8523341883)) (node (lf 15101255887) (lf 9372026976508780085344) (lf 15101255887) (lf 15101255887)) (node (lf 14020088513050675347548) (lf 96767089967126) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7046897705) (lf 1144027564110495822) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 8486511179185817124916) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 1022435874480783408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440943) (lf 1044939577892864062) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384583) (lf 3506535) (lf 12752224318) (lf 1384583)) (node (lf 132503030833297) (lf 1135039055815114757) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192721) (lf 8412679180088710447180) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735119) (lf 6124994650483552600078) (lf 8523735119) (lf 8523735119))) (node (node (lf 1543675923) (lf 1135001673023848492) (lf 1543675923) (lf 1543675923)) (node (lf 1107989973884518550) (lf 9298167914032467279916) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526963769429) (lf 1080987063388209236) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549861) (lf 7305649324896429572116) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228079631) (lf 1080966174210916410) (lf 4228079631) (lf 4228079631)) (node (lf 13624729795) (lf 1026943867054456878) (lf 13624729795) (lf 13624729795)) (node (lf 15101305049) (lf 9372081023002843512934) (lf 15101305049) (lf 15101305049)) (node (lf 17114783935) (lf 972865490777735194) (lf 17114783935) (lf 17114783935))) (node (node (lf 3154468875) (lf 136348368306260) (lf 3154468875) (lf 3154468875)) (node (lf 1695947) (lf 918836584202731578) (lf 1695947) (lf 1695947)) (node (lf 136905372803303) (lf 1022438076188426328) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 14765260892) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10403029131) (lf 3539315) (lf 8117504245614475083838) (lf 10403029131)) (node (lf 1466531) (lf 810742494416715820) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906966728) (lf 8855473095452583051340) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074417) (lf 90169483231246) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83418980840614172431630340) (lf 125353251864622) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124557991190806554) (lf 918833285130780718) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570648) (lf 1135043453861691476) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114783959) (lf 855787293226024980) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013838499) (lf 1008918475643289676) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1144050653250650158) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 124805308399638) (lf 1859747) (lf 1859747)) (node (lf 3326217) (lf 114359544709146) (lf 3326217) (lf 3326217))) (node (node (lf 11068532859376786292748) (lf 1117010363385823237) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827885064449117683724) (lf 1026922976333430842) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893003) (lf 81373255860236) (lf 893003) (lf 893003)) (node (lf 3195211) (lf 107763145932836) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286739) (lf 3490125) (lf 8560081975002093977638) (lf 286739)) (node (lf 97318390292621) (lf 1144031961552699399) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082829) (lf 1144016568389894202) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 84671790792716) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3449251) (lf 7969885260326791331908) (lf 13624270987)) (node (lf 31339638579221) (lf 1008900880973807660) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609772716176) (lf 9298239989218691383372) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 7674638246268285353998) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 98966248267908) (lf 131950455947310) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916399583387) (lf 1116991671687872558) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810635) (lf 8855446079352376918102) (lf 1810635) (lf 1810635)) (node (lf 2039929) (lf 12617678868) (lf 2039929) (lf 2039929))) (node (node (lf 88253503491431971867082756) (lf 1035940073407561804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 8855274923874838855732) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 15234940950) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 828752502127525924) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 8560145030894435418160) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 1080989262411497477) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 9298185936127558189114) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 7231916387398939181068) (lf 7584194637) (lf 7584194637))) (node (node (lf 3154239499) (lf 3441023) (lf 8560262142076933308496) (lf 3154239499)) (node (lf 103915996881045) (lf 918828887621337132) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 9298122896727891165262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 679987) (lf 114358739402766) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 1026919677798285319) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198956) (lf 963882476215304238) (lf 138551150198956) (lf 138551150198956)) (node (lf 6241820749) (lf 9372081014206750490710) (lf 6241820749) (lf 6241820749)) (node (lf 9187586568371679461560) (lf 84672461881366) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1035920284480454790) (lf 1008919575289135182) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416069) (lf 1008905279020630068) (lf 5436416069) (lf 5436416069)) (node (lf 57731273252903) (lf 1859744) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178789) (lf 12349341752) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3514795) (lf 104465953177656) (lf 1237127)) (node (lf 1450033) (lf 1117019160351539302) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 9298086866831360507980) (lf 16040714439) (lf 16040714439)) (node (lf 16980484269) (lf 114358605185036) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956877) (lf 1008900883591462956) (lf 9731956877) (lf 9731956877)) (node (lf 12819259543) (lf 1135001672419541036) (lf 12819259543) (lf 12819259543)) (node (lf 119311441649815) (lf 9372026966613175435342) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131093) (lf 882793497827508244) (lf 8121131093) (lf 8121131093))) (node (node (lf 6241345557) (lf 927843786880041018) (lf 6241345557) (lf 6241345557)) (node (lf 175926021652528) (lf 126450682986542) (lf 175926021652528) (lf 175926021652528)) (node (lf 2089167) (lf 9371981942711529554020) (lf 2089167) (lf 2089167)) (node (lf 139104597409980) (lf 8117504223624242528278) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 11879653541) (lf 123154362794068) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 9150611980239078457396) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 124807724630084) (lf 1908841) (lf 1908841)) (node (lf 3309873) (lf 990899680899203140) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646725) (lf 3539307) (lf 13289095238) (lf 1646725)) (node (lf 131953274978448) (lf 1144046255808168048) (lf 131953274978448) (lf 131953274978448)) (node (lf 123709085573325) (lf 9371909871923351961676) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194319) (lf 84671925010446) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 102263507337262) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 9298185928430976794668) (lf 16711622837) (lf 16711622837)) (node (lf 103971162662587912732344344) (lf 1080989262411497556) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523817079) (lf 6789194534027151147028) (lf 8523817079) (lf 8523817079))) (node (node (lf 1288063580033433614) (lf 1135009369605242938) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 46734412161093) (lf 1144037459110920238) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206689) (lf 124805308317708) (lf 15101206689) (lf 15101206689)) (node (lf 3416479) (lf 8117315074638915878938) (lf 3416479) (lf 3416479))) (node (node (lf 11611234443) (lf 138546787287047) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 8855355991966666555450) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899561) (lf 15235514460) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440961) (lf 7010555471708161441828) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 8117423167627042734118) (lf 1335429)) (node (lf 103915728511141) (lf 1035951066443415557) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 9150548933142830039098) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 855771899526365196) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 3187075) (lf 8117504248913009967172) (lf 1155085)) (node (lf 11363716797751741530132) (lf 1144008871808188460) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430134467) (lf 9372081008709192351820) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367650955440) (lf 101164599672846) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10256777027746147745798) (lf 138547391594542) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855787295844221098) (lf 927843783054671918) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1728667) (lf 8486529212276024311894) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164280) (lf 7305793440084505690132) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125906229436579) (lf 1080976069815566412) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 918833285667848244) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076771388835266596) (lf 124806382223408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 936839992696242214) (lf 3293463) (lf 3293463)))) (node (node (node (lf 303109) (lf 3490135) (lf 7969876242132420296752) (lf 303109)) (node (lf 26941189349391) (lf 1117018060839911524) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364581849158054887438) (lf 9298194943326812946490) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315693613) (lf 101164465455116) (lf 7315693613) (lf 7315693613))) (node (node (lf 79174434898054) (lf 98964972404743) (lf 8560280160873489334360) (lf 79174434898054)) (node (lf 9002857885867424759956) (lf 8855355984270085161004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 9150593980134220103758) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007251) (lf 127552879132686) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 1080962875541815348) (lf 12416393365) (lf 12416393365)) (node (lf 516155) (lf 113255335444526) (lf 516155) (lf 516155)) (node (lf 16980386013) (lf 9371972933313251541088) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 855771900197453846) (lf 1040507) (lf 1040507))) (node (node (lf 3825541159) (lf 1080977169192976462) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 1135006070466052148) (lf 7047094345) (lf 7047094345)) (node (lf 135805726957799) (lf 1022413883576811558) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375405) (lf 120958896832604) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335889) (lf 3424613) (lf 108863999754296) (lf 335889)) (node (lf 3288719377) (lf 1135033558995271782) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 1026932871938080844) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 127552744914956) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 1035922479140667397) (lf 10805715085) (lf 10805715085)) (node (lf 16577454231) (lf 8855401020266358947884) (lf 16577454231) (lf 16577454231)) (node (lf 135804116066455) (lf 1008923970718318676) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566517) (lf 990879888884596756) (lf 8389566517) (lf 8389566517))) (node (node (lf 1279072873453092876) (lf 1008908580038639674) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 175926021652528) (lf 139646433132590) (lf 175926021652528) (lf 175926021652528)) (node (lf 53332555800657) (lf 9372063007504822370404) (lf 53332555800657) (lf 53332555800657)) (node (lf 2089087) (lf 747685509408800794) (lf 2089087) (lf 2089087))) (node (node (lf 15637815465) (lf 126450682986501) (lf 15637815465) (lf 15637815465)) (node (lf 5302214667) (lf 9150666023434607001652) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642343) (lf 1022435875957178438) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522869) (lf 990900780410830918) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384601) (lf 3441009) (lf 14497054808) (lf 1384601)) (node (lf 3959840803) (lf 1135043454599921784) (lf 3959840803) (lf 3959840803)) (node (lf 123709085556937) (lf 9150593979034708475980) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788341966) (lf 855771899660582926) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 14161207443) (lf 113258623778862) (lf 14161207443) (lf 14161207443)) (node (lf 136901614280857) (lf 9150666019036560490540) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930391) (lf 1080990361923141716) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 8117360107336654782484) (lf 8523800663) (lf 8523800663))) (node (node (lf 15033704592) (lf 927853682350473292) (lf 15033704592) (lf 15033704592)) (node (lf 125907840311491) (lf 1080990361923141678) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709622460577) (lf 87970460688398) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 990895282450038810) (lf 3547567) (lf 3547567))) (node (node (lf 1417261) (lf 139647037456468) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 8265069188806141919290) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150666052579048063144) (lf 7674485122781442850828) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195205) (lf 8117396144929766834212) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 118758396592166) (lf 1335431)) (node (lf 130304812916909) (lf 1117015861816655968) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886822541) (lf 8486511182484352008250) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 990879888347725836) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 3416479) (lf 118760409858116) (lf 112711552835723)) (node (lf 101716973740197) (lf 8855247897879028072492) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 1080977167783460942) (lf 48933972369477) (lf 48933972369477)) (node (lf 958547) (lf 8117423154432903200782) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 918833288956182580) (lf 1253401) (lf 1253401)) (node (lf 855786745484361882) (lf 1026922976333217838) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810525) (lf 8855473100950141190230) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 8117459186528457113620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8412526037914533249156) (lf 1135019264605519877) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 8855355988668131672116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 107762877947972) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440925) (lf 855780696961564720) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1351813) (lf 3277145) (lf 114361021104176) (lf 1351813)) (node (lf 25841409253391) (lf 1135032459349426276) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 9372026955618059157562) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177957) (lf 8117423153333391573004) (lf 16175177957) (lf 16175177957))) (node (node (lf 113259295359110) (lf 139647037456389) (lf 113259295359110) (lf 113259295359110)) (node (lf 12819308723) (lf 8265069181109560524844) (lf 12819308723) (lf 12819308723)) (node (lf 12618104419557713788950) (lf 9298185947122674466894) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023603) (lf 846761402273316884) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 1116991671687872519) (lf 14564139161) (lf 14564139161)) (node (lf 1040447) (lf 1035941170838618158) (lf 1040447) (lf 1040447)) (node (lf 1843415) (lf 9371981940512506298464) (lf 1843415) (lf 1843415)) (node (lf 1711436586065756268) (lf 972865490509299734) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7046766629) (lf 1135020364855738446) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 9150548929844295155764) (lf 14564270279) (lf 14564270279)) (node (lf 135805726941383) (lf 1022424879364341808) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522861) (lf 936853186835775550) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1106053) (lf 3408231) (lf 127555697705016) (lf 1106053)) (node (lf 7583703057) (lf 1144040758250029158) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434513) (lf 1135019264605585484) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735143) (lf 8117234003248553295886) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 1116987273641295877) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974287270038) (lf 8412724198492798189612) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 48934106603593) (lf 1144031961552699476) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980582645) (lf 6493992585651732906004) (lf 16980582645) (lf 16980582645))) (node (node (lf 156136825323532) (lf 1026922978682372154) (lf 156136825323532) (lf 156136825323532)) (node (lf 13356277955) (lf 1117010363385823278) (lf 13356277955) (lf 13356277955)) (node (lf 193520556802128) (lf 9372026979807314968678) (lf 193520556802128) (lf 193520556802128)) (node (lf 1720444884832075838) (lf 882793498230161434) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 3959791659) (lf 131950321729620) (lf 3959791659) (lf 3959791659)) (node (lf 1679563) (lf 9372062981116543303732) (lf 1679563) (lf 1679563)) (node (lf 132506789404901) (lf 1022435876628267088) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391803) (lf 13959954512) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006739467) (lf 3359091) (lf 107764890763326) (lf 1006739467)) (node (lf 12148170915) (lf 1144052852273938437) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 8855464088253328293964) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 990879888481943566) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 9060384814) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 9372062976718496792620) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136904298930329) (lf 1117024657037197396) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130775) (lf 7969822183543728963604) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885984291) (lf 112159246417996) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 1135039055815114798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 15234875406) (lf 1876195) (lf 1876195)) (node (lf 3227913) (lf 107762474844186) (lf 3227913) (lf 3227913))) (node (node (lf 11068262641749675245580) (lf 1035945571099918422) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59928551661581) (lf 9371873833230728282170) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052578913616040) (lf 846758103201513484) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211591) (lf 8560145024297365651492) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 855787295105073200) (lf 1597579)) (node (lf 130304812884109) (lf 1144037459715145824) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 9371954898024021098554) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986468854513834) (lf 90169349013516) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 918828891447050372) (lf 3539325) (lf 114362497499206) (lf 918828891447050372)) (node (lf 103916265447573) (lf 8412553061706957799468) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076821) (lf 8265105228598277226574) (lf 51133264076821) (lf 51133264076821)) (node (lf 974899) (lf 107761669537806) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 98961684070407) (lf 3825410069) (lf 3825410069)) (node (lf 139100905971885) (lf 1135009369000722478) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725987057741) (lf 9298239994716249522262) (lf 68725987057741) (lf 68725987057741)) (node (lf 136904835801273) (lf 118757188632596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 56628003266595) (lf 1144026464598868044) (lf 56628003266595) (lf 56628003266595)) (node (lf 1646665) (lf 8265069185507607035956) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 124809066578008) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359007) (lf 11812470832) (lf 3359007) (lf 3359007)))) (node (node (node (lf 188423) (lf 3408225) (lf 127555160834096) (lf 188423)) (node (lf 91277957880799342247591950) (lf 1080990361923141637) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040730831) (lf 927853679062138956) (lf 16040730831) (lf 16040730831)) (node (lf 16980484325) (lf 107761535320076) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 918828887084204037) (lf 5435957263) (lf 5435957263)) (node (lf 12819308695) (lf 1008900880974118956) (lf 12819308695) (lf 12819308695)) (node (lf 119311441748119) (lf 9298194954321929224270) (lf 119311441748119) (lf 119311441748119)) (node (lf 1108019663920054450) (lf 792721505279934484) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12550627475) (lf 1135006071204577332) (lf 12550627475) (lf 12550627475)) (node (lf 8523341871) (lf 1144027563506122798) (lf 8523341871) (lf 8523341871)) (node (lf 17114603735) (lf 9298276029010826690656) (lf 17114603735) (lf 17114603735)) (node (lf 1711436585663037532) (lf 101165136543766) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 11342766245) (lf 117653516222469) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 8855446060660679245876) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 1044959919931719728) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 12751994942) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646727) (lf 3359083) (lf 972885284268736580) (lf 1646727)) (node (lf 97318323159184) (lf 1135039056419192944) (lf 97318323159184) (lf 97318323159184)) (node (lf 101553310987325458780586000) (lf 8486466156383682871372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735087) (lf 8117243010447808053262) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812111379) (lf 1144008871808172037) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 9371954890327439704108) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 1117015860944044116) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980549813) (lf 8117306064141126238228) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228046863) (lf 1116994970222804997) (lf 4228046863) (lf 4228046863)) (node (lf 14161600707) (lf 1035951066443415598) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 9298276037806919712880) (lf 15101305041) (lf 15101305041)) (node (lf 17114718399) (lf 990879889287249946) (lf 17114718399) (lf 17114718399))) (node (node (lf 3959775267) (lf 136347495596039) (lf 3959775267) (lf 3959775267)) (node (lf 13893197963) (lf 7896125300132025040954) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 1044959922616074328) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522875) (lf 15570567272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11476770955) (lf 3252619) (lf 114361960628286) (lf 11476770955)) (node (lf 1466515) (lf 837764092583591980) (lf 1466515) (lf 1466515)) (node (lf 8265082710607389065360) (lf 9150621000632472748108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507191877809) (lf 8117315068041846112270) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810731505810817156) (lf 126450682675205) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559987) (lf 927840484519739438) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117012018962432152) (lf 1144050653250650196) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089207) (lf 882808890990297108) (lf 2089207) (lf 2089207))) (node (node (lf 11476983971) (lf 1008918475777507404) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 1144052852273938478) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 1022413882503069718) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 118757591285786) (lf 3195149) (lf 3195149))) (node (node (lf 11068532857727317475340) (lf 1117010364258517078) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 1035930175722389562) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892971) (lf 720658413146783756) (lf 892971) (lf 892971)) (node (lf 3375437) (lf 8117459195324550135844) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p35817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x218444b880c8fa720ec3e951e58b6a17ca8f1c7710f5d478631d8686a3bf19443a851dd90c618228edc63d07bf0f741ef51d98e5a1bbc3aa51d78926009a8eac7671129474e3b888930e6d47463f1834ca39f0cdc3ab51cd8e5e1d5a8e5c1eb02820c528e4c06d00e205aa8e3c767107e155a8e2c65d0ead470e28e8baca3831cb431982490e7646fe1a691bd912a225c3f248458cce44ea27ec76d108913e627c807109f909968b187b884c30994035826087bf199c30f43db87be0f6c01351bb8f8646e639786ed0cae1d4a2d6c5750b5946de1e99186a36b145c8d9c73923631b345d651af8c621cfe366873ea35b07140df859ca35715e42be81a690bf1dc442f8608a3531cf48d3c6091126228c42f51a387c6468a8d2c08b027e468e1f08026a3430f641ea8026a33f0c743238222a33b094c33b519b8b9216aa8ccd17b114d465e2bd857d004d46563778750900b21cc402519386562f2a8c8c5330c8a1d2a1ffc62908a60f2404983fea31f1bbc5db518d8cee462e44a889710d94626861886aa30f192489d51858ca2460e3978752a30315dc36e863f0b3945fe2bb864322751f0e8b188a08edf1dbc3e151718e5e45c28bec7bd22f7221c42c517983b608f2868d0d10c1145de1c385aca2eb216c439882ca2e70344133517183aa0cd4124916f8eb2457411e516d90e6218a117c5ff0c0e19e41178430a2d7122c25a51698a722f023a8c72f0ea1459e45088a30ffd459609b82f0a2c7228c449516190e61efa8afc72f03b60cec122875922bb1efc43988a8a2b702dc05a801b00d204528acc8690ef1455e13f86bf01de0b5a8aac357072d454e02485b3034d0ad601b81bf02f6065a155c2ab0d620ad28a8c0d502e5026e01982150135039e07480e70d7d453e13a830ea29b1c1408a514b84e60b5a07fc03504e609fc07f5149806a1b6c08351478ace1a328a2c4bd09861afa7e6cfcb1f9a0e8c7e94fcb874a0eb47e551438af216e430f514182f6065289fc04903c6069a221c44306ba0e5289ec30d02fe07b285bd0b7227a0e6c1cc843b06ae106a89ec3b3076a106a85bc443216d44ee0f2861ea27319ac1e9861ea26f01240e18074800b039407f4001800a00040da8186a26b050c18691338a22187a898c3d70c3d44be0998168a25b3f7c3398fd6a25715e437d86bea253086c8905127a2420274892c6490445448e0678168a24300cc04d46a18d4a1a8434f86090b56218444b88568f5322443d4511f826605c23fac88f0fe91f5e3eb88970f41447619c911b8156058a88cc1e50452088c18a807d01a2027288bc18521b1445631f86dd0e8d444e1e18074a223444439e88930ee21f5443b82f50c0a1aa2888c5fb0bfe1aa417a887b110e1f62887c0e302094436397833d21e243a43ac50d98a4e0dac36880930ae6163c427876910071ecc40190d92217181c200510980d213ea432c8070c121db4432448391461f5223ec47d00da120a883c4510aad4416124834ca1b318d486c510383220892880c72f0676197c0ed875721d20be2873c5730da618bc87350ff84ea0aca87ec4d50aa143ee2bb859aa1f31c1435f50f787ae145287ac64507ae1d34879c6af0a2943c6397833d027a43be0eb82f8a1d722b41a690b98ede1faa6aac3bd0e4132ee13d86be96df430c41e4aeba172354c6ab8b6f1976355436b8747148219143238c7d15d63ecc0498e35019e028286dc33d21d5433e1b7802699771cbc86790db11261dc44508cbaa1b71cbc29187390d9a33ba68bc6cf0c661cda5e5c27b061d2dbe6ab83371aae1cbc86d8c2b1a2e1dc43f1889316de355429187390e761b3c3198bcb06322baa5b7c31d15d60d341248b6e9a2f228468b8d56a1b7436c8758d54a1db1cbc87650df8e5e437c3b8889321c21f5c3b388a521db1d543ab86930bf21cda870c2f70d324382875c72f027a148c86f877111261ce434986990eaa0bdc874c8a521c7225c3eb50df8e5e1f5445082f70d3e1d5286dc72f21c61f5c3b388a51a2d436604981fe9a2f1cbc65dc7550eae1bbc32e8d170a8632ea86bc26d05e942e685c86c719dd42e66ab90b9219f0cfc5b750b9a1b630ac86790df1aaa355c373872f0eaa22843b8879321b22f2c13a86df21ae18443228647062a31f485c8aeaa1af22843b8883d219e437c6aa874d0a2e435a873c1850b1d43666ab86e70e5e1d54450877111020b8486c8710a19f437c6aa8d570dce433c5b750dba1be35546ab86e70e5e0cf43aa88a50ece1f5c86d90e3827a438a872c2e10695438e17c82f703ae09b4575831f1795436e6ab86e70e5e0cf43aa88a50ece1f5c86f8d5521c604e417c82f703ae09b45758bcb0c8e1b7c3a6851721b5438e09e8f70a1bf148c86f50e185f217fc39b50df9aae1b9c39790df11261dc445083370ea9437e3618d570e5e1ce286ec3bf0be9436e4508771107a435a86cc4dd19dd435e67790d589ba1552869c72f0cbe07543a98609114a434644b8860a19f1cbc18e831b15d62f2c17090c6a19b136c37590cb8d920b8438850c986ae0ecc36c8376a18f092432f833506921d4c862c7e32187228c45050c18c661cea85fc76d115542f60498e0ca177145435e8314a17304e4290809302a505be28a8493092a009a0b6c16d00d205ba85bc35d073917be034806f04d117b62f680730bdd) (ReplayFast.packedGroup 6 0x1841238a4d121e196c02b8033001600e43dc8999083e39c41e980b28f731b442b9862d0b0e212c42888a310e61ee4411824103b6259c13d80fb0a4e1afc24484ac9f471b6c38d893d006a00e4763828b1f4536b648792490eae1774526865b0b8e00e49138a370d0a49046d69244a4930cd491d86f314f149162b9924511ba18bc12481d50b0e0904425924791461ee2922c035006600dc11281d303ca259c39882f504d609b449e924385ce0ac26d6c57300c2002c02b80391b5949063ab8685121e171c01c9227146e15cc03080330016015c01b86ab0db648ec49e818511ba08940e981e512ce1cc413682f51b5b1f54451884b0b0e18b44cc846901663a7a3abc757006e36b43ab8039244e28dc6e585811bd148fe0d58db48eaf3b643ab523d8cce11ac3434ed980c601840b4434785160d1a76ac03700723ff2415c06100ca097a3abced90eae293441586db127a279401c9227146e00d402b8011006e019c07d923d1db63b541b583971332199c2348686a47b00d401c8ec70b023b4291dc32b066a29e491cc6650ec148de01980370d1248d630b82249db31d5c02b800f00ca069a749c035006e03ec1948ed88eaf20ac35586630b7a1a1c21d882b0d5648c433186870b7a279401c9227146e018400580570022019c4da80b3072a3a4c23f92330eae29e2919d1f309820af43944e93921e00e423984ef13321ca41b582bd23e629e419a80ab1d2548c633185be9fe3415c7f88581209920ae4158a790de6199439186890ec2091c917c32b05be0d041738967121e24f4914c73103b609b41a382f51143120c3f1482b905626d43338687089e11ac2348a1b133248a437286f50dee293450186570ea22284451883d13ca48b628c90fca457075411e5229905626d4333868708d61c842a1806300ce13ea770c6f709de1c82415cee114361974397922b0cc6293448786ed066a1d64453888710561be439084ef245248b2915cee114361974343844f08e626641e4922b085a203c443882b245a1be4390522d89a613bc50189e50dde45aa915c37d245a1c842de84ef245548b637a86f724572934914c38714053b86487854d084e1cbc37c872305be0cd48e288a111461f8c7708691048e0d22770c06100ce1d5c23f4ed5806a00dc7708edd0b4e3b52913c577244d216642c8887101d1d5e50d8469136a113c1eb8756a44f1b642ef859a8eaf197439780330072108c9138757066a243a913c517127322844518938a44b21cc428487f8cae16a23bbc87f0eee0152231c463240b481402a520d80aa48340c35223909e221c44c522190621e2e447878aa43f13dc03a4879912e21e4354478591221e1290ec4f7243711ec03a5219808e012416e5217910e21ee43d86a88f97225c3e5483590fe20d23c1c88f0f05484e37686572426134290ac6ed0cae1134909c37d0eb246642d451758de212d48ba85a8902f205c3bfc8910efd48461a182d4a41f0d8c2524a0b9416283403a520d8f521dd2905c4ed22b301548ac8836a4130a7c1925205a40a1dda903c835240b21fc40c4a3d947628f403a520385b204240b05201a18a0d228ffc13700e90d7e246835f072947f616e82d501d604a408a51fb8366061a8fcc76d0a2a187c24a849303ce078c01351f78a46155a8fac0d702e201c424251f38df619a43b041df83ae077c0c351f1910e20aa8e3c8471025470e09b81cd01b201d28dac7ed0fbd216e439885aa2db18248b687daa367198405591a3849209028c7c3930b7945de45087d50ea71cbc3a9869f05e945a62418892a26b01cc134505ba32e187a5eac0ab1d592f360b68da6978f0c743a54b99912e20fa54cd1c7112924e641e85569017228c40548018aea45da3e8c33723b11de637686570ea11dc606580b08edb186435c85148ed70e1c2d4476982da3f723b3c16d1f651d962e4867687ff0ffc5834735839a0bc21ffc72f0cbe0cd48f888950e5e0ffc5ea87351782148c8d9473587fe2f548f388ab0eda1e8c454876b1022229c3b4882b11421dc43f18895066a197c3978937126614e429b8ba3176e02ac37791b502c605941a6834b0272042c126824f05ca1f443b2877900aa0dfc21a8433078e0eb428a848909690ffe8f388a10ee21f8c1ff8335063a441454c43ff866a197c39791a30e6a1d9c1ff8939226a200249cc53923862f02400c13923e51cd68d18139066a197c39787a1114a47d48c7875887ff468c0a08509126a200444a893907fe2f5439a86cb178e19043218b99013e2a645d6c0931c650ffe31086450c72191c31f8bad17322f3c54c8bc706d60ffc0498403174611648b44939926a24e48d1813f0282465c284833523f2416c8d183350cbe1cbc8fb86630f462f343b686ed11561d6289ac7a30eda22ac3ab505ba26a416a8fcd1a3179e14248fc874b17a947e639786250e7547de09c866723e51cd639786210e6947d62a191f3a2362e8a8f8c767114a1d5a8f7c3d30835468e19a865f0e5e24e449a90bb0a2e468c5ea875711421dc4449873b0c662a640f291ed84f60c528d1c935127242ec28b852f0a622f045d691a3173147ae22785c70d0d468e19a865f0e5e1d5c4508771107a155c2aa845109aa2e8c2a18bb6a17705bc18a90bb05020a0c8d151e9a2b201520b7c61d03d207ac0b751e78cbe473e39791ce90c3)) (q (ReplayFast.packedGroup 6 0x1f7a7dec6f324711ed643987b49db33fcc783828b20813a16019803908e610923dfc1711b4d0c8e0a28d88816702cc76c8da6816702cc01c922706463ef43df85851cd21cb449288e3122a18ac365865f1d0940ae01a80370db643fa3dfcfbd0e5a00e4913806100ca1be42c2892511c618ac36583350cbe40ac49585dd0cc616fc7da85bd0d0e066c123825f227610dc48d8737113621cc3df80ab048540ae7de858511c60cd401c9227124a21ee365862b10f540467a88ebf028a382a7dec039244e1be42c28925128218ac36592390656404476c8fbca023199437c80570022019c2ee85bf0b7a1a1c919843b07293ef6005806100ae02bc471872d001e01940d387371cf2225444b87e51f2208cc1a64f4fa18a0d2a39cc72d0e713af60ed90d69c133d3c70481451d793b5676981451c351f7e2ee86f524610fae102861e86473b6437c80b30d9e1cb401c922700c2019419188fd07d628ec19a87df12aa3b5412f88cb1f6a18cc43d8a228fbf197c01c922703b609b417a87db0fbe21cc3f687bf115a46e451185dd24623ed40cd824704793b56019803703ca08a47df803500660c0c408ced31c3605147b143eb8e5a00d401b923912b20cac4aa81db04da0bd43ea88a30fc63b4c1a5828b1f150c8e37c80b3050a0184032862b07d6097c7da8ed5064620443158573006e3ef40c28ff29f7b003c00581ed0e5a238445e88b911a219940ed826d065a196c30f82f5078e45b276ac62b12b23b54408cfbd030a20427dec6cf1172234419a887a9f6b17747d1c6630d113b56030806504be00dc48888e1049206147f64959868248e21f5c3eb102300dc7c543eb816625641f588109d0b076c6d6c73714a7458c8bb48118df248e440885dd14a62404431c3351f7d204601c8811066e420c2c09076902348e46d6451390e620421f5c6f9247218ac36785131d0a24444b58863065a48dc2e383ea9d0b21ec734c3350662239a431c62b0ae61cb401c891112d60cb443183eb040a160482c451380ca015c00785a5034e18ac37c8033006e09ec0f2831705aa08946f98dad0e3619f435f8513227537ce19b887a9b5b24441998dad0b023ef26d6c0391f692566059862b0d9e1cb41958dad0bba37cc4808e691d0a2562734c32b0d9e1cb4019803703ca089412391bf0e6d37ce6d6832b016618ac367828510f637cc19280351d860034005814300661d5e70681451ea50fae31585730d9e1cb4019803912d61d5c48881db04da0bd41e387d51146212c44985870e7a145c1f58423133937ce019803703ca0d0411282290cfa0c0c89d8e69006a00cc6f98eb50292141c7674e6981f627b2708c035006600e47638e11028a3d5a6d6c0b31cd2160491b8247065618ac01a86cf0e5a36b47914e8583b609b417a91d30fa939a691b8247065618ac01a80390d9e1cb478a8dad8e6e0a2c6cbc89f1adf42e41a4487b8e5a46ec39b4863806600e43ab83c70c3e199c33f89b9083e0f244ce475792d624440ed826d05ea196c8b640b381661acc3ab85dd149a171c01c9227146e243c91d8585127a218c46e8347830a0d1a431c90f0cb6186430d85c70ae600cc01b8039044a1a1420f899910c6259c76c887b1b29218e31686d30ae61cc40ed826d05ea1f543ed88a310e6212c43185870c120fb41f38d6890f7243c309861900c2002c02b834114f202bc3979215136a02ac6b6428d84da0a323f5c56b22a102ce76c80b2868f1b4c2b9862f049207542c481f9109e221c3d940b381661fac1a38ed48fd701840058057006e02bc73447b9927a161636d87b88513092491540b385120d1c05944898c2e1a321a3c90f0072489c51b803313ca0dac4cc83471b5a107a1a3c3d310a10a26059887b0072489c51b8033006e1ee449e818511ba365c14492350d190a2601c9227146e02cc43d8585121e49243ab85dd149a196c0328057001e069c2b982471d0a3e8c7df86f9121e196c3dc893d1d0a1afc2448061006a002c02b922f015e29e47288d6f0dda0d1c14487eb0d521fb443e4fa38df249043924e8584d609ec4b3873103b60bd412091610fb5365e01c9227146e02cc43d87b9127a061446e8757006600dc3428225045607943dc832490f700e49138a370db6279449e836b030a266446e8039006621ec1eb841e90f71d5c01980370d0a089411581e5064902ce487924900ca015c3ab85dd001e069c5268039244e28dc008806701663e8c742887b0d1a40443338233136a0e5c8168429205521ee487806100ca091c12f87b910f61b4c49e487b8b8e15cc01a80390df21ee449e92431d8e365c7da922f068e0a2415b8a790fce1afc3768887091221ea921c7b90df21c942b98033006e00e4920826b04f6259c39881db05ea1f54451884b0b0e18b44cc841f0c3a0c94114524180c6003402b86bf05b212fc08a4e859f4600e49138a370f7224f43698039121e489c51b81851d0a23727d1cfa30ead3a1692487570b8e00e49138a370ae600cc01b8685044a074c0f289670e6209b417a87d51146212c2c3862d133236b62348851815626d2059c0b313c91ee601a803710a102ce48792490eae17742e38039244e28dc3688dad1f4602cc37c87b88167243c03080330016015c01b80390d1a185c3338225016623741248e848f7300d401b87b9127a214613992428f73) (q (ReplayFast.packedGroup 6 0x1d52961c4db0aa94b0641f883d23aa430c39e85f90ea14afe0b68fbea57b0dac31686d109161294411881d244a206c2c384b52577171c1be85bca57303ec0a8504fa09e12cc79f52b78f861cda95ac17d03254ace07d84ad0e7a4ac6412889ca55f0d5c1ca52ad8a3e49a42289257a4ae2272955c73722d20bda954c62d09aa1b44245851906d612941fc88051045498e09e9262a54f02ac74752a58a6649ca951c6690df60edc1e285bca54319a437d87e18b8a16f40e285f680ab0db43f08054a53f136425a529d8c7e1b743a2529b88a20dac84952998ed61c3494bc829110142861e290a0a52b3f6c7e884b31e75166e2f2859a86e319041b890faa4eb18fc93a5293810602ba948d1d5110546a61e491a8a51f008c1cb528d826e140a945c6c50b961c3a944c12f02053d667ac84b31eb94a1e04180b6a50b039c08152839fbe3f6c3858fa6a503172c909c62d242549fe0c882aca4fb18cc39e527b86d6426293cc6db055d49de087878b0ee549d636e90faa4e719143a2477181061dc2938c083016149be37888a9114e216c8f88871096a171c2698728a4db161c252926b904a214a934c51f24cf18c439e52658c8a14c43a2526383b61cf4930d16905f1497e06680b4a4bb19143a3525b81ae05aa92bc4fd0aa143f628d90fca3531cb40ed91a8a4ab071c0cc52458dae1c8a90ec1cf0be1118e0558462a42b1b1c26e870ca4270dac2c351fd89b61c327a6c4b31e9947ee06580b4a3bb07544275175814a456a80bd0170b4e42828b8c357073145be2e5870ca2bf042c086915b80121dca893c4d90e1944463979212a1df1cbc90a50e180864952231c04308c53a4e1428e92845f198411750d98e5e45ba863c72d2221021e0228086a18315d48ba50b788f2487275ed21923f9228e0199126912f1cb487048918e5e431a2cdc5770b351dae378876a911f197c8b848878cbe457a442c04b216d21fe31a90d890fb1cbc92b48138aea204a43bc72f24891cae37b872a90e71cc475e48718aea21fa0efc02f03bd21a639890ee90cf00bc8fd48558e5a4302426c04722b50be639882f88b0f15cc2c345a98aea16a20c4c02f0311061e017818686db00c41b6409580560252087c03f021d03f601680fc815b00f405641a38082068a0d0c0410341062e017818a8717010c1c5438d80860e321c4c04307111d5639787548b5715d42d547b1912e1ec23cac8970f29207e44b881e908f225c426477d91461df2414c8a310a9206e45188288f3f228c3cf47f190d21fc23f6c86910351f3e3f687ce8f6f1fb43db47a58fda1e923cec7ed0f3920be423882e904b211c4124807908e201a3d1c8470f451e6e423879a909f21cc8ee483b90e621c241cc88711091f3644387cc9043221c41047f3910e213a3f0c7e10fe51ff63f088388ff71f843fd47c790761f1a3d6c83b0f591eae41d87aa87a322441e847ef91221fba004c88f00111aa643e86a88efb21dc354460990ce18221e8c7fd07a101563be80548ef71dec02a47758eea01523b9c77300a9466e32785752335471639791c485eb1cc417a42fd8e620bf217bc73105ed0bee39882fa8e7b1cb439e473b8e5a1cea2c4c5730b1116362b9858c8b1715cc2c5458f8ae6163a88bc635222d4936022924ca48318f4920522b8af648aa3b8c0450ee148c62bc9230a2db18ec8b64e858c763a121afc04b06bd4536023914ca2a707048a9409b81a2026a8d6c577235945560259154a33f07948cf51958cba4652221c04b088545060df9140a27b022489e4005806a001292cc07d2251069e02481a68733012c1cc439d80960e721cbc04b072d0e5602583948737012c1cd4195806e065287ac53121e9027e019809e813b00cc04e41818afa06021b0c57b06c1041601a8104820300d408040b7808a02da2e2c5790b89443e01a910e822b011c08a40b5808a02d2057c045015d02c602280b0814300cc0504103806a040a083c035020d16762bb859c8b4315dc2d045c38af2170a2e0c5790b8116fe2bc85be8b7b15e42de4193806e064a0ccc0370331065e01b819686eb00e41ba437380720dca1bcc03906f10dde01c837686f700e41bd4d178e5a345a2cfc5770b3d168e2bb85a2a44f18dc91351ab809246aa864c039219121864308608a4af0cfc922476389b63aaa004c7630011495606284638746118a043c0af010a021c30f5253a07e40e4385901c951b494c12882531519494e5bb824915e149465bd82511abd42fe6ff8eb1028a3c92247c48f0922009a409c6570b551d66397865d08621d6485f8812a49f1ab43598720a49b021c058524b8db2177c39052498c5e06140fc518f8dee199c2bc85dd231d491632d86ed0eb1490e1e484510861490612e846ca4771bb43778d18a3a70bac8e9472b85d6044416c459b8db235542cd47298e521aac3955233a43e15c2917c13502e548ae1db83bd06c1487e27a921ea3c704ac0948724a3a70ba403a51bf8df217ac17487229d933b2c72884291d9146ee7078ec502963eea798ce631bd605147284e719ce23cc40ac8f56a2ef3d7c79c81591ced3dd67898f75028a38f28b6c66708d21a32236c66708da1a328b1d0c31095435e31590778d9641660ed8b998676416244acb991129416632f8dad8e5a36b23ead1e30fa940b6365862b0e6f1cb439b47df8af2) (ReplayFast.packedGroup 6 0x3e7a8c6c62523194f6e312915b8d9e1cda0eec3af0ce608f412181d903ba02fc8ad53d984e64eca9ebc3510cee20ec3f453d58c8e1b7c3a64413880e104c30f42db836a00bc01f811b23d10b4e16d86b705a54f4e07886bea7a309cc35f42c581ca040215dc2c505761afa9e7c59706ed4f3603e809ca7970d5c8b885d906ed4f261ab8372a78f09fc01340ad80ee02b29e2c07b018e02c23a9d0c309061d4a9e1c7e50fc6438c8618752a7831aec35982d8a77f1cc49dd93bd909e1f6c4548752a7771a6c35293b9a3064ede87482f4a31b463439e43db87b64e4a9dac1c903294ece37c82d4a7631b3428d8738a75f035488f53ad90721c3a9d5c5f923054e369c68348a753488c2c353a78d3e0bd29d2c0bd1f314e7e05f8e6a9b9f197c0ed8dac9b63373c6d885a71bbd4e3e3d5877aa5671b3c95948718dda46e48cc8870a2e30ecc8b853819072229a9bdc21103294da61bb841a86e343ec1b89170a63f032c12f5315807200cc20f47d78672076c88e87d705f14bd649c91cc96731f0c98747598a124e1428b87590a5e14c49c7816d25ea4c5469e8cdd18da2efc68380fb0dde2ce418e8ad90126055c3c990c326922d8298ac7590a5e4e1497a854b0a2e1424298816d271e14142838fb30e861d0418e9315066e369c7b18fbf05fe0c0435f861f089639e40ac82cf1e754c5667d8c8917a6348457986d501f6135424580930952055c3ce882694c30794530936aa5eb1d6428292f496734e3c5df8cdd01f644547618b39020a07949d052f58a5e05b47d987411b4e3c4613d90f89a5304c40834b3999ba31b45df8d29222e2b62530c6b106291d669c28a610aba158429685390a6e4da459c8c87198a347c19b93810792197437787a3238e2ddc055875902ca058c21a84b31cea02d405b806d00d2031c00f801b1c2a0dcc080814507e23c4259cc5171f662ce498a833725e94c5639c931506324c7a59ccc610c622ce43e1873aa6d3145c6b18cfb1912331c69093690d9a122c1e487a3238e20945bc83330cc202ac0b28163086a12cc73a84a9016a05140638e14a6a702ac6f54a618a124e1428b816d273e4e945308a5d1a760cdc9bd9381115a1e6c27e8f632172155c2aa813b075a3ecc1a6834b018a0b7c0dc81230eea1dfc9a98d1f25d233e29a9c5170aaa134c2ab8543198a11449a98cf90dee1c9436d832917a207bc07d809502ad4e960b685050a2e369c3b393a504f64e9c45291d50e761ce431986c10d9e1b0c35f86f9179e0c6457753a7a3ce1f445aa53a59b4e150c13d87050d7e1b0439c889321862ce68f38b3927470cdc8e253a185060c529cfc16d270a145c6b18d3d26d21e6c27e85570aaa09ec9cf8d2125c233ea9cfc4d3089e369c28285070a2e150c6638451191233ec26e8d610dee1afc37b8cfb1f661b6c5e9832901f619240ab8ed3011e443c20f90c909a14e763e18738a6a74d4c67c539b89aa03ec9ccc48b09514e5e06780a0a72b032405a53938cd6187a9c8c1591cdd4e3e36f831b04ea1d1c3088314a71b1ec43f2538b81f60a3a9c4c33323654e1e2288c60a70b14249aa538389fa15529c0c8ab26d24dea9bfc65d26fb1bbc8c1537b9ac60cdc8e6865f16ed4da644e851726d24dec2968cfb235e32229bdc16d10aa4c3c7d98af306322f4a9bcc6c30e714d5613d834126aa4d5a9bbc27b06820c429bac4d50aa94cde3169336a6e709b417b522180d2099a274d22109d14dc63738754a57333ec95c8bd2a6df4db466884dd1a394db626d84d519ed4dae323831d0e8d4cfe37c933ea6d30cdc9ad53678186119440bc81701294d96318873aa6c703ac08a5361866647029afc33326bb0754986527985ce49e29adc8ab113a47343aa85f90d261cf25f9cbf308a22f9a9acc66d26af1bfc1a08760a6ab185c18b5353a1aa357a99fc6db267d4d46373932aa69f01a408050d98cbe43629a6c1830b11446613a9118a69719ac38083930b794d2619f8754a4f309cc93c5315a62a1cea9a3c6cd0e714d1636f8746a6871b5c392534184fa069a99fc2e70e494cf62ff873ca6771b8435f533981560e1c21a53158c624c5299bc36b0b1d4cd60c882b2a233064488c5333972e11445d05331860a1afa997cfbf06063d8a996c3db0c3d182605583c9048a1dbc304527f8dc249fa995c73d26531f0c3aa5327903e2292992c6cf24f94c8e03d8026a6431bd42e2531f8d9e1b345d5531d8d9e1cf298dc4d9096d4c6626c84a4a62f06442ce53158c662aba8eec66123b94c4e2e385bea623091c986530f8d9e1ce2986c0ab0cc20902985c6c30d9a33da3bec77d11254c26039806f0a054c1e055866124854c163619268a60719040ca530180d601bc0b552ff8d561ac43b08617061d416e0a0813f061a416a97ec1350a0601b40b852fb84920d2297cc4fd11154bde0348486a5eb1f0c8ec421d843a187a94fc48b253d4bce3c28774a5e30644977c6430b454bb618d874ca5d7122c25252e98dde1354973c75516de1552972c1e5061d4b8e13a86bea5c31b3426a92df8e724b7644a8554850f208441c921709520a1c38852dba40a118296cc3370ea94b5e31586cb0e794b5604280b6a29f07948a752d380fe4482968c13300e94b3e44e92cd8f36054a965c6cd0dde1354960d2c10aa94b261ad8372a58f18cc39b52c5a1d2)))) (q (q (ReplayFast.packedGroup 6 0x531e2cb8374a79f0efc9e7407780ee0fc404a54778c7a51da40bc12b26c51fde06391208fdf00cc067807488c30e9c05f83f100ee205c230438987420d541c4836d0fde1fdaa62c32d10e5530e3618736a9830cc40eb8752a7ab0c7c9ea54bf8c6e48f2a5ec06900e2121431d847e840301bc03885b50be907de0fb85ff04011eb62b0816a8b2b165415a41a18256131408a417582ea1eb43d581a0a97705d402087750ef61ea43d681a1830e09240d041a38f5a068aa5cc06f00e60ddc0118102a96f0094010837700e2040a264c06d00d60ddc012819681df13240778114a49b111492654b587360e7403694b3803e02c2a58c131020144260369108a95f152c1ee8514a95b112493854ab890a11fc31d8422a227036488942a5854a4562a54c6df0dba065aa44c2230452034404e523f89663612672c5cf19c936ae2bc8dab29120dac6428c7f8b9231fa6d5c5d10b9631f41b58cee9b5336a491f8daaa94f00dc0198228a94b04c428154a382020abaa50c0c5017a35d2a4fc2af05ae4f7e09293dea93b04b40b9549b819e05caa4cc4110139525e18a83429b6b15dc2bd8db49b5306dc0d88da8a71f4e3c0c5520d82ea48326dfc12f058936d620a83789b5f004c02c809c837706ec6df81ad1b6906ee0dd81b11b5d0bee42787db05f55256035806905e1524e038807305e1502e311940aa9232f343568647285d523e0968106a91b0bdca45c1510f361f72a44c5770af233dc678cce90b9233c2a43cc5518a2172c627548581ca0412a41c3bb28e9520624187c8a8ff0b849d691b8a8fb006c04e547b8d661ae42bc857b09a210ec1cb4dc59bd2378c3858dc4a8f3072c112526d8c5a0dac936547784ba1a32a3ac5770af60ddaa39c2df06914c5e20683bb06e94796030806302e545660978106a2af229487182f6a1c324dc3934ea38aee15ec74fc3bd06ed3a0615e87229cfb034c23f4a318dda433a4efc42921c124de2bb8579124f01c403785f0923f04f49b947f181b21212274c6dd0e99132e32886e72305131e370931685a30ee449342c985e21c1c274810e855300fc1548e608587456427342a980823a040218ea305920b0c74782d10db61b842638eab09960ee41d98eaf05523a7a265c6e10db6010474080431d46166474f89271d5e0aa638587f113be39f425082a91cb1131e09584c7076e13fa168c0411d020b0c74782c900863a8c8878e5909963aac09584c7076e13fc86486d90e323a7c15a82d11d5d132e8878e5900823a041618e8f0592010c751891f09423a7c1d984ca923f0104740891f051639f415a85950db23abc38589de8997443c72c82c900863a8c86483570b32164c2658eae924f07148f247f18e161604518459986ae0dda267c7f1106d132e16480411d020b0c747870b13be24dc250828b1d3e39f42cc837685a339f41458581124d0b2673c812700823a040218ea31aee0b2c16882c90586455c08a84cb099e1afa2ddc5b50b761c82a38c0d1224151be13d870305ad0c3e14081e9061d51b62d181cb21f55076362941ca8d7034406c841ea81b1374373940d0aa91a0e341867f0c3d51a606a922ea8cf07240cc543f8fbe3ed4a3281c1287d4dae36b936aa8cb198c2ee8686a8c72204a30d0c328bf0cdc9b853458c720c6c9a2545d8df20b5a348d2b70ea11a3e348860b0d1d516e31d84730d0d1dae2ba876aa8b3448421054578cca4d5aa2ac1270229514e35e85050a1e05bc18b5451a3aa4f6aa27d2c723164672a26d1971975512e36b9264a533194c2ba85cf2531512628790baa88f1be465d54458ba21c3289cc5792271510e0d382d4a8831724327919c8eff1dfc3e2541ba8361c32a1fc0d904bd50f68c1860305e912663e68839242e0a3c24c8710a87720e4437428d85c20a328cec629233950e62978748a86f217c3d74d5586f60efc6aa543583960662a19c3bf06f550c69448724a85f14bc3a2542d870e4302a15c6ff27a150a618f9114a84f075c17a54138e061afaa05c6510dce1744a059182a3df119c8f748f7a05a189432888f70e7614a458887370d260cc48c188a521c604f444b4b01a82622a247bc62511ee1cec39b85290d261b3c58083190ca22a0ca12c253219f0cdc875918291ef1894a1085170a5214ac39b86c10d9e2c0413a8b4511ee23d459290bb027e472c32094230322063c8679424a84709d4a11542587ae472c211841b01a64482a11d0ff055a04bc08054218c4a1ceaa0fc84710d94eb69d688a6a83b17442c3541b908e220a9a6d2252699496e09a925aa833430c8c154178a461ceaa0ac5c90b0d504e41d8676a82304248a5540f8df20b9c8a5540d96de1d4298bc643262d502e8c486749a63146c39f4aeb95d634c2a04c0ed0256045425f82c7280d03b607680ef280f1c6438a86bea80b03bc07686bea80701ec06380aea80303240b453ff81ba03f2990c60b0c2a107a212c5f1264217da20ec4250c1e10729fec4190816187a9fdc28103d20c529fcc12d02014fde321859ca7eb184430e8420a7e718dc2f953f18ad21a329f7c6e10b451e463fd87908f8f1dec3e38258a7db034c24253eb80e601bc27d522180de48829f4c267039a073c39453e787720e6a9f2c60b0c2a108255ed3e509ba136c55e53e5958a135456853e389064f863f1834aa7bf038c08053dd82da) (ReplayFast.packedGroup 6 0xc52ad0c5d12a1d567e1eb863b20b556761af84430a294aae81688930906430c365862b25560be434f86032305566e123868eab3318ac3658588a7571b9c36187e50fc6475486193ab0e6d543e32a950eab2f06940c0559587ae461aac9c18d030156462bc89d3232d563e87182fca75b17449d684ca85f7076c32d873105f52c06328862309961744580558d84920754924553fa6ae185ca9f511b9126180c88d558b83ca2f2aac4c3b907291d961288764ab0f345c3e191e6908b18f41ee8844aa33197c05595192305561632f825121d64732ac1c6550cbe33eaac0c60b0d561d82abfc62d0c46314a70ec0931c391ede0ea824b1a2e49243db889eaafb4adc8c1521b88f2486aa9bd15b22d221caa13c26d284d33962e88ce48c131984304515f807e457a1edc57907b544462ba9110a1df15d48774175836a05d2a68c3a129a14b8628d92e0a5d71b3497555338c4a54daa87c6252a65504e8d59412a8931b9ca8753bb8a0a51221b8c64106e1180630093baa67715dc99d4077817e01daabdc5232a19545e1f09516a7970efc9e5528b8dd24a2aaaec0d12ab90a5e220925e811b0f64046412583920a5a071c12501c553262b194c8a98f0efca63541d8c4650729ecc2e727b11dae32c876a94c30c7453040ad817602b29bdc1c726f54e9605f93a4a73f03149cf48138dda204aabcc1c1034d1fde03d87f68b3304b416242a9807a0aa21d9c3b30b314bc637092f0a55f0ecc9575155876645528a0c037228155de1289228aaeb09446cb93daaa7f0d045e5427984f254fa88cd11919ba18946708627189a14c4aba428d8d920a32abad11919ba18946708623253a3362ab7d56f238948a61969228aae346d444f8738a237120c17a5119a232338c88d8bfb2abf04f42a38c930fae2d0a8c9c3411f79446e88c945719c54466ab8911917f6446c8c9826d174e50a4aba8ce0a853557c5a15193866217e431085ff05ea55a43ed86e70dda458466f8cdb0fbe066c5a1823d048e3ed288dd11917f60cc4626862d19b2446c5d3826d2ad21b9437386ed19be336c2ef92270cc645fea7385bca23731343188ce10c5a3364a149570a23355c42fc8621138a079488d8c4d0c6218b46708cd9063a4dac8c98cdf0dce460c45690b921ca44645d3511baae207943a785f92aee33843158cd90aee54f4649957919be177c2638ba70d9e0f5c8bf86631686336c19a86ed2306229445591d50f461ce488d85172a4d55e6ab881e52aee33843158cd90aee54f4649874f0bf21b0c3738751114a22ac8ea87a30e72145c1eb8b432a4e446e19a8139223555deab881e50bf20c749b58cdf23261b9c8c188ad217255d48728ba6aaeb14c49ea55738492433aab8cabf0c6a31343178cd90c66338436e9264aadf22a4ab6d161261955ae37f8760aad317e42ff93b8aacf104434655658156198419f9183115245842899563848a181c21a5561878a140aaafc65f066a076caaf869f05ea54a68da9528aabf0cd432f81db0ea6224c8168cd91102460c45488a510b6438ca6282f905ea2e9c09c869904d61b8439c8737258e145c3128631157e337462684c70322171c2eb85df19b6337c2d5870f03360b7c15893df05b20f5c35a8514a3ff07348ff555d838e0844134555b838e064a152c12f05490db62a7836ca9ff0dcca7f8376aab30eb40628772aaaf034c0505555878213faaa9c3b508760e6a152c2a529b5554638085c2aa9f01cc0368266aa9b1b642ce554b819a110493855498c7a1a2aaa3c0d12a2155160659292aa8700641bb554186b20dca889c1cf2225022604580890c3d53de06994f6aa7f09dc013553d8cce0f4c31d861e899f09b4a629481051d0db61d3849d07de133c1b646fd8dfa48e2a9dc2e1205a4a4494555398196021a975c52525d50fe61e483f8aa6f094c9639535a31619e2a99c2510ced54c636b92a4aa5f1abc35a8724aa5b0ed41cb552b825a05a2120c655048113a631f84e8aa5322b48e655278a2a12342a5550baa16106aa92c70509a1548e44d92250b1d5466a8c8162a82b188ca0a5521a3be2dbe5b78558aa3f0324938551d824e546e07793630a2954663d188aa81d304b408082c501d21452a8bc01f0046124c0a18514aa2b1ac416b5513819e544603e9120a5331bc426c9298aa1f1b0c348408d812e079c046550d8a5614a4626550b8c92448420e55098cc616f2a83d0c3232954160c28fe4a1830e1c2e590c0a29b453407786be899b133408a5503a3d220dc27555018c6e16729e9c27f01e903ce07993d29c4b02ec71254ff8c821672a7ec413013953ee1db8074a9f311249e254f7881e0272a4cc56102d908ae069949884430884308822a8f23043c3c8838ca79f008c9e754f5826a1fbaa09c021034e09fca0954f380364482267c4cf09cd53c609b94dea9df0efc1bb54ed882a0272a75c0cf013953a60679120a67709cc99d54e786ae0ecc1b954e583a201d2a71c5df0c6e1a22a02d40502290b1e16382cf0d7d031e03d80c70139038e0718114a9c30b0415b86bea9bf074417854b181ca52c2a6ec00b002601d28a4d1490201536e0738100a9b301a40368502a9af50140d054d586b20dd2a69c1032293452407354d180860d5402a4297852e065aa67c1d10be5533603f80810c3d532e2628816a9930f0409584c509f5)) (q (ReplayFast.packedGroup 6 0x5ade26c906eac9b5ab4b5b870702da151427c964d2d7b05b41978fbeac9b0cacb2696bb89b23f6ab26cd0b2c9a2d42b5cc26120455ade13283e52d6e025469d56b784ca14c49ea9695ad2a2b62a55c13d29555ad682a91591e415ace5e18d3b2d122d92132c7070cca18ec1eb854509f25ad413296b30a6249943a586ab0d5a1abc91c91310a2a0c04a42816d1706302407d84d91d990996b5a82652d5a515c60e56b587ae18ec33282f32d6614c4932874b253a5ab435686af064244c428a8205041a57c434494ef08455ace383854509f2099468596b189b25abe0b68fdaad5b1b7c93256abac26520448f47d7827a1f5ab31c13d1ec54e26b119373160509969c48264a82346f41a542658cca15149ab854704c94e2633883e5012b1b1c29480950e71099638384f918122c545f784d90156378c75592d52261078656581e104ca4b1a04ac13d065e224c44e889f09061e6c85c9665012a0d2a64fd663062d1dfe24586eb2821078664f8acb27122d4204ac34d05c60304a55962310d2078412c877f01290a3e24584d9051d5aa6183861ead4f14a4ad756a5acc221e2b51c5d70d155a8619782f4ad3f0b84439904b16a12c165658b0515255a766048b051705504641c91f109b25042a55c32f05f14c56033803900660184a559314a823504482555e18c7611a4af0541185be504425b569b88d20f4c20f569782125a5a3e7c3bb06f50a3e36382e101f612a441388250f9e222c147569984a60944543558b863a562ab4bc2df22955a565b09693849257ba156c2ad054a0aca147c28f0e211f2e136832f0f954b9613d8341063a4b92b45d68b0ab55a461249228ac1b55841e2960cad1f19a42de55bd84a256f2b46c3bd06f5219643283f8ad1720ec421568584a25a12834c45309b241a2b44c2e12aed5a1e8a284f8ad0b195433c55f3807200dc2d155a9ab5257ca946d49325195a0e1f1809ead03224cb3fc4832cfb04f4b11531b89164c6ab3dc4730c7614b4b3cc3d7084159de0558f30aceb0ccc596567386660d2a0fec633258e09240ea81fd113559c6386849d0b0d1246089849101e959be3e7889eacdb1fdc226566b8d5a15dc0e44153811e054ab34c1d50492575ab33d4cd013d599609e8152abd31084af48422acc7079419456618c0a1a9417a565f8df21b6c173872686270c5c189827506515976b2d8fbaa89b04fc287944cacb70c0c7d7565986d60fe2b2bc0fb128159562e3836321f5594e37a85bcaca3047c254564f8792213a8d4c6310cc246a2b26c6cd0c4a1cdc44f90b92c89592e024804b0b89592630e8224ac8f58dc47e564584a20d32b21c2492bb12c16170904a952f2c141248a96ac831b84971563f86664c32b1ec17b034d58ee12895d8ac730d0477756378c86167ab1acc21098e2e12b19c02d006212b2b18c5cf0dd21c3ab17c6410b3d58b617083332ae958a609e9628ac570944af753138aea4c4ab14c32f26e5580e09e832f2c05589e0738104ac4b114c1fc5623865a076c17c56218c5e161ab09c2e12c25587e09e82f8ac3b15d432c884eac37123435f56198cb2217aaf7c1db065a57ba893c6c7224d412e363904aa633122c98c56178ca6581ab0ac3dd0c3d584e136938aac230daca0e560f8dd61c3a893c6eb224d0a3e34f828eac1b01bc2fb41fd8f6a07f2b05c2c10549582631185d10ce9581e2298674ac0b194c2e8862306d6114ca0e941f0ce9580eaff8868ac0321a412995ff89064742989c6f1242d08f68b0883b047a19dc0cd9312abfb066cac9c2df05a909de13b9592a09319a437d85be89331b1c24c4ef9877a0dca77bd0491dee3be2ac9c1e32b2557ee307861d045157e61ad95e6abef094c1a655f5806e00cc11055ef827a57baaf9d3ef2bca1672af8c01f0046050aaf7c2f909061f8caec55eda5e2131c99d95eb86b6579298dc6eb263557a62378376abcf4bc426395e5877e0dcaaf1c4672bc30f4c21055df8caa467299ac6e1266944c631d9130abbb1c0491855dba92a44baaecc3330699575e049863503f95756037806904bd574e1e48400aba30cccae7cf551d8a051470755cd89b2349aae5c635109d07360e6825eab93052c7d750499df2127c25190488f971b5407d87ca9def3bd424e8ef6a29f56549e64f6983ca09d418c83149ddf0c648a74e299dde3da40a28e28882f102420b861eab8f533404e5489a91201f411455c581a20282ae1c60b0c2a106aae0c35906f156fe1b1841a9ea33d447ce55bd8caa19daaddc6f50b7d3bf607d8efcab7303ec76155a9831e009aa51d4a32b520dcaadbc3c70c3d56d603695b380e205a27a8cebf028e3d42825c6eb09b21c423e5c28f06961f2c3f24a8fa0962a3c579439180960e4401341c38386069aad8c0d32a2156be26c8fd8ab5b17bc828c0d502d1412e129824916f1022e045807d08413be68288ef90942412a5dcc4d917712a3e1288a8eab571af41828514a3af0c5c35f80f30282475aa36c37328da17d487d55a9a94601cc1df95a8a35b46b40d355a98326167294bc6e90c9e173c2d592970e1d4a663639298a947168ca36819299a71b9c3778cd2a76b01f404f534d8ba21b143118b010996091c454934d0445072613a81c901ca43fc9da82ae839309d4a11819500de0724a5155a78b8e19daad2c2511601568e94380b7010a) (q (ReplayFast.packedGroup 6 0x2b5c17080fb0ae60dac24c86a709592e0e0f0827b012a472c04f8b83175a05b485e4dc7a1861eba5d6c70709f20254b5b8c5a970702540f0877f153a123438296c9175a305419b8b82982b31cc697911717892e0e0f0877f175a025413d91cb091a027c38296c9153a2e0cb7580931c692eb613d96f70afa186cb358314970702545b396931a5e4e345e24a9da6ee0d0437f901f02da1424b7385271f5d1dfe54e80950d8e2aac56e8a870a4a499c44990c30efe2b7c582c6e726911dfe363809515562b742929267113220e40f083410dfe1514565877f16092a760f086c70e0e2a743738b8309f241bc26c8d0b16a20cd432f92189707150c19b827b2b464e2474892192d892a7604a81e117062a74b764b83a6ee0d049da85352d725b9c2938bac953b0254363854518e62d9cb748d4283c3584c54e809503c241a43838b8309f2302426c8a9d17c2024c71893971f592e0e04a8c1517061b9c170889116293056382848d17c25bdc99d857b1b8e3052b7ccaab091a1c14b7b933b0af6371c56b56f7891a1c14b7756f5806e00d415956f18cba0f249df56ef8dbe4f42b5cc16d1f51584e834874f06625bca8bfcc712432197c5945069a2fe5bbc19586ff24720cbc60c809517c21c1c2a2854709f2302423e906917dd45fe0f0809522fe307c56f9613178a5bb4b49c48d0e0a5a4ab09c6c7284e1f643e69612ad2731cc36f827326761afc697857b1b8f0dac1bc8dc6a2ff0254b49870722fe151427c96f0a2ff1c1c8bf85452d2313e4b5b8acaa2ff02542a296f504925a44b5c866522fd5bd638384f92d6e2d4280fd2392dbe407ab49cbe115565a4c594501fa472098480f41e183c258b6197962c83c30784b79c34320b90786383854509f20784b78d6b71811078638384f90d8e151c83784d91a162b2c0eb81e0addf0cbc60f56ed8e0e13e4b5b8d0cadd71b9c5558b9316520b84448535f84924d7a724c4d91c915ba604981fc8f4f198c3d356e786662ca2b72c5d7269545fe88a86392dc61d1c83186df06d62eea3d3c5d722fe43ea138c27104de00243d38186ad230b84b4856e3a8660dec1dd8686adc3136485856dfad322b64b6dc24916c15b4679090b109424262821c0cf223d180639786009e13410c8ac8f08ad4b1cc487196a484cb197c8c14095812a0994b68966d2d8713640b6870709f23f6ab36c6e717660b8419b834b0fc6430c8c1865f16a1341e234966d2bc10996b568265012a0cdcb61426584ca1c1c04a84f91a0e5b6c0b696bb1766342c17093ab06955b6e38384f91a1a2f1426c82e120a6525488f8fda9a0f5b6c1328707012a13e436396c30dce05b42a596bb02da369c7df8fb306320c04a9e8d06ad87099438396c2adb70994b674d079a0e342c565865124315b461328707012a5b0e27c96b11a194e2632f96c2812b025419b848d07ae5b442988515027219140b69389265e1d2ab64c5770dba32ea9c4c48d07ae5b4429880950dce1d5445690b9114a438cb6d85150272150c13287072d92521409c816d0e0a0d0c8dd8097028603ac07882d705ba4a340cd84d106fa4e245f7956516295b26b6496dda1ca2e0ab6dd6ad2da15b5e32886252af95b4e2e8941d093a1c32b68c095066e5b4437386c70eaa229445691d521725b548728bc2ada30254b6883370dce12341eb86c72dae5b4ab6cd41911255b5e09c86e70d8e150c3aa88a523aa5b54658951916c95b562948738ada73da428a85170eaa229445691d521721ce456e910516c95b4604a8265066e5b3e0b683431f7d5b361938fb2812b099424683d702da025429885152d5a2f14a4296cb81f63b4a04ac26502da1b1c6a185291f661ce444f90b9012a34f4b59834d04a22d9a04ac5290d8e1ce444f90b904ca0f943388095183e2d9cb5991c12ce62b7c170831917895b2630296c8a71b0b84ac682492719181619886e70e5e1812354c7d92d95180630086a9242e46d4b65c8a728795b264348a928c0b0b8413696c9093218063028600ad930b8419887e706955b1eb318c1ead8b32c40558b64ad8719745995571aae221cab59c333066e2d9ab4ec65f066a4e748c15297a0de418c2508f06a43318ccabe4de186620cb45b34cad8382097a446c65d2af9099690c83d704ca1c1c6568d050a62151427c9265253a1abc28a81391bc25acc44684d925ca5a6413090389bc31c1c27c86c70e624a5c197848b09b21bac9c48de10fb220e490b912704da17445dd488dad3a2c5444682512d8342e4aec56b382da30245a896a786824b94128833304c23e5ab4fc141027e465ab16c33316294a5e5d9968916a1341637f86c70e0e151427c969f2c5a4d5c1a0935504f619a475e816d03365aec5d98d0505c24a5ab16cb83183a58b458a569fad661894a6188991126227c41c848321720cbcb4f9645160559361be968e995b099490c87070a8a13e468384d9177e0b84383854716c232b482980ab292a02d4755529981f63c1a90cd64d04ca1c1cb60816d0a8a13e490c929906824c56b5d8c08a533151c8f9938525314866383964d2d5a151427c816d24320d0460e96a71811486638383d72c9a0994b60854509f21bfc2a38273243247cc3b0860b0c264c5494c953f1dde514cb4c8261267632ec2f682a124a54a666048bef2532305ab60cc1916c20d04b5fc333257d) (ReplayFast.packedGroup 6 0x114c64d52f3a5e603f2b64c65d17415b1e32f96c6a59b183c30a868884274b343ee42038406084c30f56c78cba2cf2aacc6770cea556438656c588e61a3a247c6630b810e4624791a10722009a9aec24b26b95b0e0ea824b2bad4986b6a813d24c1498e2949262ad771914298874aad73079412f4b838c6e1b845c156b7aad255f2683c3d31a0d5ad607b82aaad2b144482d562d83b658b20fdc1d5049607eab49d2870a123ab2b48c32b0a2e43dcb36c1392a3159ae33187010bae16f2b2ac6c72da5593631e8688ac5b0bd48b4873cac331b1c1b5941a95bb198c56e54238c4a1cf2159c27505660394a11477d8ae61df496b4087819a021ab09c5170a29580601c8033084557b61da847eab9700840a155afa78a552c21055a983b63eb2a0dc5d128365072ad1d485020a0a0c188559b8792572a940c6c7250153ae37391dea90315e42f68de8a87b3c1ca428f70a78f01f4a754d078cce11a468383b308354ee6a408290a6ef024c1b5862f26ed4e3619e9426a6ef489440287b52426100caeb85c7089e566a962c4d909161b1c4108839258a12aa8d6d1ad05b14c5619d865f03b64ee2962d655224d4aee19e92aba58a43c294cc48d1e2102260448142a2ff04f419e915723054576986915d269142f6a9c844c9f5b19841e4885e9ebf172c8934f098a524c3a718c63d04490e461c8836f06c1343686184832879342e32e87509a0b172c4094d038c7a089a5ddc5752c3116b632b85ac9733075c3198b989607498439c4add8dd6136424591f1107212d495d9126950f09b43be915a911b226496b47cb867254da24cc57505f5078606480b0812b1c1c56e84990f96078418e888d012a13e4b5b8a86812b12643e581e1063a079413d8315111a521424687052d924a6456e84990f96078418e81e5012a191c13d83152912060c44686c717262f145818bbb0dce4d248b19336976742f45c94499812a14d424c876895bb07843e592e503c21f2c0f2888d012a09ec1a083170a6a1264a42851115ba341479080fb177d2b760f2816d0cca18f46d1861e8f971f2c56e93148f972b745d987cb05c22ece44696c31765302627c96ae95bb2b742a28c1f162a0cd4373865f230622b485c888d2db92e7e292926695bb1514718854515ba1c1444681e10d8e3024a488b9f05c218145b38c6b81f6133a5cfc48d16062f140ed865f0dce460c45290e305ea09ac2a186bf173e1b74b78862d177531a613e93c69813223419285452de52b76446809518e618145c9488d83c22b2c0f0888d15270c643b3488d8e0e2a4c04a853518d6223427c8add0a4e42c426c8d0b1a1a30246818331255604e47af4add8e0e13e429a8c5b26ee31c2446c0950a8631ac54986c7111a025429385351c62545c1bc909906d62b72446cc7318d231c45f08c430dce18ac198888c98d7025429a81e12a2e579a60ac33121bd2b763638d2d1a5e14947d64a9383c22a4c565c6df0c8e0c7c3a34a9383c258e42a280950dfe57b404a85352a2e0de438384f91526149c858909909b20dac6814a93812a316c6348c7109161364375902d113247c441c91270b8e172c25a964d18d50a3e83790730e1641020f0cadd012a30540f08aab15262b2c293828e83c307843838c1509f22b740b696bb150f59b468641e183c22b7419086ff068248e404a935504c22a1c9da8f09012638b285ecbbf08a62e7a784c1e115ba0c841a08707182a13e404a8b9318b60b8407d84d92dce3c2260ac1e115ba0c841948095091a1c14b648c1515562a4c56b852705c203ec1b596b50e823c442bd83791b9530560f08add06520c842468c150e822f347884c1595ba078419083290e0a1234b6480950a8a305485e80930a4e393488bc09f276a020428a50bd95ba0254b755069aaae57143464adfa76a386a56ec09503c22b7c18d85350d8e05b456e90bd20d21b9c88b833722fd4ddea8696e0a17b1c1c27c816d012a42f2834c70715be078418d8add09f205b404a853520d24ddc29380932b5e1b1c68581fd16a14dde04a96e6a0d31c1c27c816d012a14d483485272dc234341a08fbaa0d305b429a8c7318e20d04a868fba95bb0254363854520d24ddc5558527066e2b729bbc0950a8a41a419b86c7012a14d42a290690dce05b48bf91178a4e3f72834c16d0a6a350ca868fdc95bf2b7c0f083270e0e05b419b937709f24c5488b813920d25aec5655117a22e4c5638384f902da4c529bbc16d1b4e5bda834c869236a22b49b84e498c1a1d1256fd62d20d204e404a8e49183e2b7c63988690a4e024c3ee91cb8f365992724c50902da0254383854509f2392485ecaab217a2b2a724c1e1064e1b7c99d87070a8a13e404a93b50272472c5f08c090a4e024c724533b8c721d128e5d6012d2941a60b696c70e0e0784193854509f241a48e584d9222e30228e5c6ff1bc61414b77511782da598a834c7070a8a13e40b6809520d22f8460490bd89b2149c7ec50698e0e151427c816d012a5aec7afc16d18b6149c09e8f5ea03f0b84373889095bb2aac56e8adf1f5b18c49a84e31865e0cdc60f4bad807200d477b4b83abe656a254ec2990d7d2a1e12996da8eff4584b1f4499aa1a149c63841e18e0e2e0cb48809503c21dfc54e8b8315be2a1c19a86e70cbe460c45388210e5e2aac29386c7091a1c14b7c96c91526))))) (q (q (q (ReplayFast.packedGroup 6 0x2ff4b1c8b0519d9469644c88391136216c37486c10d621aac2d595fd0e1d416e19b9218844f49ec1134c3186621d52113cc31012a14ec1134d4b8c4a34c25b6c30d20b652240c691a4844f538c370832b184e1b042948739113a227c3cd90b9069a091c5b6834326c209445748d4b1ed2079418c863d0272054c11354e3984e1b8436085290e72224c2418b6d2cfa4d846148eef15d150be340861ea81b158485d53838a5a567c87b4a538cbe076c19d8a532d454ca60ed832d24c14b9e0168031095d4b86a77868ea5234a445cf52c189fa4dd2954c52d21ed49ee3738c270d8249d619b93292da948b645291d52d45353631d863d1559344e9c1888a99d74b749d84c3189ba309c28d92dd186132de26284f89863309c3608738984f1b8436f8c311aa21b6c6a68ceb184e025426e8b6b0a8e32dc055854509f23aac678d3951fb530c637086db0dbe35346758c27012a2dac32f851d281930b619b92be98571b0435591f1107212dcb4b8710984f14e436f86e1196e2dac37086db0dbe353429d8d510dce30ac613833d027a5462615c6e10dbe14ec6a886db1a9a33ac3558b6b066e4dc4453883923e21b9c29b85391a2632dc24584d9096a449ca8c8c2b0272223c7b48ae69857066c1be85c70b4e170c6a24aa19152229c9128839154130863298655167d305e6738cf70b9633ba605cce519e12ffe67c8cfd0ba233aa5f8c89b1076543a5f2c07100de17c4394459b8db2166a5c2c5df0d1d07ce0f984008dfb11441e492a88b371994379859a8bf314bc94e4549850e30bc37e86390bf2305c2a48c2d16331b5ca174549850e30bc37e86390a9230c458c87450dbe470c5c24b198bf2305c143852f185d2a8637396548dfb30ac5508be50dfa17e460b8287185e2ffc2979517253a30841bc927a95431bf42a48c310bf2305c1438c2f17fe54c461686e729d6229c29b8c0b0916136493a46fd8bf2305c2a48c31050e30bc5ff852717ca1914a988537185a302c36386e709b253ac45488a7244a20e438696550b8e308436e92c501f658d4a7145f9850e30bc37e86d724ca17e237ecc2d17fe14742a48c310dce2ffc26e85fb866e4b9a2fccbe50a9230c42fc91e7163117e65ff85f909aa302c28c88ab09fa441cbb045f997fe14642aa8841107a2084861854918622ffc19b8755239a4dc434e86930ca230b42529753185515262a28c0b17fe14ec60b84d5050e30bc2fc84f90a922f94298851d216115262a28c0b17fe14ec2a48c168bf314ec60b854518160a1c6178bff28962f942a4c54717e248b44218513260e2c62143cbff2e92305c28d86cd0e5a17e4960832b0dfa30c42a48c0b091613549ba8841107e20848ea84a50e7a49f496b974506c617ec5508c21185a4bc4375828717091bf619b92c08a93152437e8bf108aa30aa960d2e117fe5d2460b851b25964b046058c2d2e8a224c86191c52ec3150c5f845f997fe5d2460b851b0d9a155c41f91d50e7a5d142fc8c2d281a4b86618854525c2302a960c51b0d9a137437392c0a5c35d2460b92e117fd5d2629d8c310a6e302c5ff853917e2465445291d50d9a5d22bafc0e50106050aa71d4251541470e170975c8b3718dc2ef94e32496166c34391c30e452a663658a990e795d7619b8f4f26e109a606a8268a84b1944a12575b85c20d22bacc6310a561ceaa72c3c329c95d5e17086c90e1d5d56293927aaea70d8c1b5922718415d4626d90caa45b1144916574f8dde477aac2c3352b095d3637c8726ae9711543128551112a1cf2ba4c7390a522ffaba3c6e70ea15d1628d86cd1a624b5c93e862518422a8461585df261e58d293ac6c7104220e425294450e1a0d8c93a8c20ae87430c9a457418dba4a92b9fc8a92e7b144c21a520d83564832b9dc2152a8d5ce636b8744ae6f40e477984a120655cd67e48fdb09423b4ab99c12d00094bce09080df25e55cc63c380fcae5f027c05093b52b8a4e5c00d806902063d42a08d4112059200e049863510055cb629b8ad4ae57006c0348102ae5311a433391e0a3d7136c2a891eb0e195c5e31d9716ae4f145c39c54818aee5202b51c6cd2da9569619a95a4ad3718dcb5156418aee590299bc6d1266d16b637685ac973f1b345cf55978c765a6a909c6d1242505f613e9596824b05f409241dd8caa0772164c11d05910a1e3648286a97700bca5d57258b8e172c2de8d5cae4701ac2fb57218c761a22b8fcb5916e20e1c59e571d8c5a0fe2b8dc3c108fd5a3e37d968eae3311cc210841d27ca0f54a77945aae2f11cc3464b9b8a4e14a45cd57158a52149c63257138dbe49cab82c0712e095c462a3847eae1f1b7c95256ffadfe4b5ab86c63f2be50fe61b583f88baf175c2cf570b893a3c52b84c06908fd5bfe2e596fe90cb0f2443243f988a20fe2b83c83b2e0550ee2e8944528765c0ab82c06909015c0e32984550ce921861e48860ae0319a42df968f03360df412284330f83471c3e056ffa522485293ac5c724e95bf60ed82f4ac13194c22a9608adf7194433a56f98c4e2acaacdc65d2b355bceb758c56ade3115464356a38cc65a8ab77c51b21614cb6333932caddb132c45388392816153ca22564f8c62593ab75c5730c5a1cc432f81db109d5ba636f8748a88b1b14a2256e78a3a1552b70c45917195b7632e940cadb71b143168588ada7) (ReplayFast.packedGroup 6 0x58c09c8f690a8a2b42304c1b7044e146c96b889d09fa1b6c9ba854516ad12de29d80e10cca089c0db86db0d5a337c6018523169618ac9b08a99158a1144aca8c54836f1b6c36f81b7096e30e22e9c81f107d06de36f86db16f606dc6b285470fae332225bc0e1036e35943558958836f1b6c36f8b7b066a089c36d86df036e12dc07085d31a462dec304884b2186479a304cc8b0c5a2dec32f872f19fa15cc90985c70a8633241e48609109e066c45495dd10ee35622e9c6db0dbe089c0db8c8b0c5a33f41b58b7b0cbe12dc39785730d821bbc9a488a9114e213c41083c91992174c28c8864836f1b6c36f81b7187233f407086e10d5a18ec3d088451a0e14e42a185171a7e4ba469147a18db61b7c6648b7b096e55bc36d86df036e30e45bd80e10d5a1e843768d590cc656541248af48f431b7c36d8b7b015606dc61c865f096e4d24a8c88a9027245847b491a315e906de36f86db16f61e8469186ef027a06dca8c8cc8836f1b7c36d8b7b0f42348c3779349036e229c4108cfd14da33b429692e91a7d33b6070846907ae18ec36f86db19fa1b0429c841b1a7e0d8c4324a6d99fa14e428e8d3e8f431b7c36d84b716f604f42a18cc92a32447434f958f0f4106de36d86df16f633f45368a69044e0a143608c8b19da33240db85431a45473e2f9868e836f197c39785730dde122c9a4910d1152229c91296eb242e4cdc90983cd079606dc138486589162192676c3c92dd6309645491e690eb145cadf486589aa12922e9c5391a7d135e397865d07924ef225dc16d0a6a3f7225bc1d30dbe1b6c5358a6f01c21ab425b8c39066e12ec57a863d108a3bbc7b48319199204e45bd95190dda3564331913116d912ee0ea8b7a896f1b7c36d81db16f50386a0b8c250db6038467b8651044e1b7c67e902d08af224c86191cc83bb024c71f40e18dbe077436d80e11a7e33b461284571992115428e89392745115e36f81dd0db6038469f8c250a86348c37784d5045f14742fd41dd844e58d46128ced0ca2224c8619417239903866128ced044e03840ee902d1126430c36d91e70a6e2d5a0eed1cf044e465445291d52c6903866128ced239e194411386230db61b7c14286c10d5e29a453688650a2e55b46ac85371a461bbc8ca848b1152229c91291610a2647c42938c8b07ae43dc07084bb096a042c26b849d0b1e2decab2833f01564d7490684570865038609c86db0dbe465445491610a2e109c0708363093a2dec943833f01564d7457a86490836158c75540e187060df48ca88ab0f46229c8f88821115220ec2899161244a1b0411385730dde1cbc24592170db61b7c5368a690ca2188c35585870b8e174c2e18875033612ac25b8b7b01c2046419f80ab03ba08bc122556d8b921de4454885b0ed614dc6914865984a33b48e786db0dbe089c4328c8b0d5e14b487b86db0dbe109c5bd80ab2d2521d637785c303362decab2833f015612cc0b348658ca2188c397857306d6114cb1288650ffe201c4058875045e2dea8e7c651239e22948ea8539044e1b6c36f9635199133b636d8ced2ada14e4661556dacaa224c861956cacab1b6c36f8d5f044e58d629492d6aadb4e8c6124ced844e1b6c36f8d5f0c56309469c8d311126430c6768cc3238a505e19b8c2499db1b6c69c8c250dbe357c28d85432596347264ac6512399309636d8c25192a33b4a0b853b195d505e2a38c2499db32541138ced0c56309499ec6db0a8e326428d8d31113a13f49ba85451949325664a86db19ee33b4612853b1a72146c11392d7113a13f49ba9218992b089c6768c9508aa4b0631585231531325661286db192a309467692c10a5209440558653044e1b6c36092d7231a226c2e385c922c2144cb1f8607086a0df4b47853b1a654b0611386db16964b04315851b08aa2a62960c53b16c549ee8ea9416a433151468e51f58672498a87ec4551a62225487e514ba5822272676c6df0db633f46af8c250a76151c69f8cc908aa151469184f909aa42a48fa8fda992b14ec66f4c258db6309461d8c950db633fc36f8d650a5205b47d9831915ee33a69b08b7c992b1b6c67f86df1aca309461d86af192a14a41eb86ab0a5a14dc87b90711fba0a84181951d2295325636d8cff044e32341b586df1aca14946b08623173e226c44c9225100a208490996250b8e17246658d5b2696349497584d50a723502613c5252426488c39e4c258db61b7c6b28d61044e0cbc816889f217259145be4b69a1c6475499e82f8844f1b6c11386e116d21b8411386db184a2b941248bfd1929309664a889309061b6c11386e1184e353cb1c8c252cfa2da264ac6db044e1b846138c951a9d309e37086db044e33a461386c116d2479c45291d52da9325636d86e1044e33a461393b10a7634aa5fed6c1113d089e11386e124f62ff490c8b45184e1b04199963519da58e42a38ac1192a4b1c0ea82492ada226ab1ac2270dc22d1461386c10dce197cabe527b827a49eaacfc6a705f949ee11386e1184e2d1490c9169ac4645a4a6152198dc2089c6138b450d821abc90c889324f62ff439c959f19da148c29d8cd8ab3f145c1968631189e1b9c9a488a521c6225ca71c13921ed49ee3708227184e18cc5608631189e18946738b450d5a58e477781e51ed233b4195953d02721b9ca8c8c94a43318cc56090c32cfe)) (q (ReplayFast.packedGroup 6 0x5b1a271c8a7107222a442d922515a20b8c07080a503be025437382270dbe1b0435886af0d56149c5ab85cb09c64a2c682870d2ce20b7c0cd849d0c5e0b642c693df03060aac18c830325522aca5abc8a70d5e038405281df012a14e429391f105c61b9c36f86ab066e14dc5ab929f15ba320465f971f17eb59b49544b5781c21b9c36f86af18ca329c95481392a322d62569ceef06322db2568c2e304de1b7c07080a503be025437382270d5614e429b8bf51822197468584d9091643044538add185d2a8655094ea93cf59c496b44e38ef2138c45348878cc657742de819b15a10b4631e8b6c84df0384373822705a21d3c179834304dd138e41c917b01c2089c35886ab1a0a57f4945426f81c21b9c0ef84e304de038436f80a503be025409e910110cf14dc5ac44e5914a438cb0f44e38662229c9b8440189a6113c2b843e7a24e09de29b8ad284df038426c848b1855077e07086e7044e077c16881df04ee09ba168d02d1126430c618426f81c2089c31586e70d821a4432f8b1083bf09dc36f8c0503be1b7c070833d158e1b9c95541df8dbe09dc602833d01c2278c4f386e7044e1b8436d82850d8207bc1688cf917fe53ac3118c3916024eb4a0588a9114a048c1d681b9018a4894871877b0b121eac0ef886704de0bd2168c6df01c209dc60280a519c21b9c11386e10db618f45a69349114e20e4168840119e6172c07086e70e9e1b0435886ab07cd100636f86db0dc2089c07080a519c209dc602863d169a0b443739349114e20e435592310b8e1b9c3a786c10d620f9e1a195930e1d0b4637393491152216c0ed833d0336341444390d919e6028c05582470cc6326c235868b05a211341e383d32de50d3e3318b6c84ef1b7c17180a519c203843738227066e06dc45488a71156458442d88390f462d34ad28cf9069e09dc679866307ce2b1c0ea8249261a14e464d43e78dbe27a44f286af1dde3da431e938316d909de36f80e1044e2d34ad28cf9066e27a44f286e70d621ab435585cb1a0a4a2c0cd82df05b204241f38ac71ed2079431e8277027203ac99681670156326a1f3c65f066e15cc31790d303aa09241e391a3261a028c64d866708d643ba1a7c65f063255cc56342e3836e22948ea822fa05a089a052c0a50a4608bc36f80a501c2089c3738b4d067e5bb467c91e7115a42e4200854d0d5e1ab495f91050a422b1c62b88452d22326a052c0e1080208bc64c86df169a479c45690b9115613f44549161244a0cfc32f89e313ce1b9c11385730d8217ecad2855709c613945ab8f69158e18bc0ea91a30492434c05580a5069e1c2c171858707ce4b6a5abc6df01c208bc64c8b4d067e479c45584fd2586335437381392a322d5a64cc0e10dce089c360862b066e4caa61cc6e729d64e04a224ad186fa5592200c227036e1004304c8a523aa12e629192d6880308bc0db88ab0f46229487188a7107247c4454883b044e1b8436d86df180a10043048cf30972198c3358cf917fe326c31197028973076c19e80e10dce1b7c3558ad10b8e16fc2de819b06fa221cab28c9b2696335426d84b9096a0564acf4ad1867a1b7c07086e70d821c3c38682df09b63354568819b110e02ac5abc54319352b4636f80e109b6335435886ab0b8a0b641c98109193602ac0b24609836e22a4453883910b603843a782270d621aac682928b03360b7c90844018dbe2d32117c0e10dce137411741b7a8be038636d81b701c21004291822725ae224c8618b5715a2150c9d1860896af1bbc96c477f86621dfa568d1e716ad100607084010db615345688af7152630ec20086db036e33fc5be86c12651303e29a9098980718ac6984b4b89aa4e6259dc44f0aa52b4636d840119fe03840db851b19d129b62b0851483e720141e481f32b352566294852b18a9182636d91e7167512de0498e3c81c306dc11380e1114a054e8ea902c81c306dc07086db02a6479c5b14153866e1822070c4b70802089c0db862b01c21b6c36086af19fe350461d85290e7a22743cd8959191a18ec23983d70a5a4aa4210813902a5256611381b70c561b6c2008cff0a521b0439e889b100a489407083e506d64cdc0c187a115ee4ddc049910a8f430794427477fa39a1d5430193a68c1314e429b91d9238a329225bc401044e06dc31586db0d8212dc304832d06622df2304c1b70802089c36d902d1126430c3048b7d0a72471459d4609836e089c816889309061004315872d0ae61b6c36086af03b6373cb118139255232347d68539199512de6a08de11b9e2d8a200c6db0a7612dc5b184010a761b6c25b8227036e0cbc66f862b0d82498a25bc6db096e06dc1138401205a227427e88930906038433286ad0c1244c40e994aa8c13315428f91070a8e326225bc545080206dc113902d113a13f428d937511261b6c09e84832c462d5a200c401096e089c0db862b267912de29d86db0a8e32ba200c53b044e06dc31580e10ae61b6c36084b70c12306c3bf8c6f0a4a0dac1e487a10e7a226c9128805266e10040c1884f01262b6a427c63d1ed20c64a4447a18e5a074c5b18fad11261cf23bfc6650d821ab489895950a52074c56d8b630e7a09243bf889a8c1312dc11381b70db6146c96b889d09fa18249ba8545181d182611381b70a364b5c44e84fd11261e7c36d86090a364dd419980ab26c2) (q (ReplayFast.packedGroup 6 0x294151842f0a723302217c1dd044e03842e580a5047e0a8c641855919e90a8e151842f0cc614e40ee823f05a2149411386ab014a038429b880b0ab232a2217c2a3047e0b4435586632c96077405286c113da213c295873911361ed42178ac9111a2b4c7b44ad196da3bba446c1dd047e0b4405282270ae614ac3608c07169e46a429c8c9c909f0774052823f05a21b0431e8ac9258e226c3da842facd22d3a151c42f01c2077411f82d1014a338c982889d09fa147c37086ab0cc6171c2de83b32462089c36f85352132160480082a32282415431e870b16761a1a3ffc6870d12036423f442f8dc21aac33185c70b7a0ecc11f82d1044e077436f8525109d0e3e81985811fd908fe0708227014a172c11f8cf503ba18ac217838f1a6d10be07082270ba202942e5823f1aae18ec67a83d703ba1b0429b84730a5a346c20d84d909160d8c29484a51042223211fc22703ba18ac07085d10b8e029435786ab047e16f43358663198e2de467d842f0ffe14dc29692871a4202ac26c85291cee159475447ff9a7a0e3e0ef851b071d10be87b92a90a2e34f40ef838fa5ba34c211fc0e1044e1744052823f19f607741be85290c561b0439e8899113a47c427e838f1a7a077c2aa438f8a6e3484375929e847f1b841d983d70b8e1aac31d86632462450c11f868b083e51ac1038cac847f07740528227089e11cc11f92c119c508fe113862b01c202540ef851b24ae34c20eec0e1014a1b7c68081dd012a147407080a50dbe34040ee81df044e17446b185cb1aba198c2e386ab047e33349a597291a4e1ffc647423f81c2029436f8d0103ba077c04a86e10d56089c56883b306fa17446b185c70b9635749188663085e0e3c11f86870c764a6c647423f884e038405286df1a02077c11386e10db61ab411f8d010d1218f431d94bd15f245046478e7d0a060dac71d902f03ea3fea11fc44f084e066c12380d908fe44c40e98b7f0cc202ac21987c1047d10be1be86ab0cc6029436f8d0101c2089c3608d270dd6122c25a880b23e2206c1688841110218ec8f541dd814a1b7c07082270ba2358c2e58d5d0cc6171c680945b191e1aac217852715da33343708ad107660772576d34b1a4e202e26c87ff8dd64af2217c0a50dbe038411385d11ac611cc647846b199a3404316844f085e149cb2c442f8dbe02945bf866107921aac070822715a20df43ff880b015610ba0eec22701c2172c2e885c706d60f9405286df0ab2358c6ae868f0cc61a1c31e8af92b8a0772568c5cb0ba2358c6ae86632e491566292822706d60f9431580a501c21b8435792d72c0a175444d9225100a484c940965907f2171c04a855915da0ecc5684aed844e0384909836b20c60a84826870b212e15ac7e44ad18d5614dc69095091a3515662139099076657041bd90a30a2a01b421492711d590b4605282270dbe1b04168855918b2323c5f5862b23ea2cb22acc0e10ab2266c2ac853b1899156657682d117ba038456882270c5619a4360854518961bac26d8547187e50ec629832f298647543f2883f11060d342ac870d048e113c2e39549154e09245924aed95a2146c07084dd044e2b7696e8c0295a3038436d86df18ae14ec0ef8b2b0a8a151c27c8c471fb62ace05593951d550b4605286df05a2323c433c66926ad0b4616880a510ce14ecabd499b8a760252433c52918b10b46052886705a23da455942d1814a219c568899d133e266c0708227165a470496b8ab511360b4441d95a119110b46181866305a12b4605288671dde2ace55a80a510ce266c8e08b2c90cf2acc0708867044d2ace0708ab3044d266e05280e1044e266c62c8ab3a5ae227427e85450a76312c9618c4c9337029407082272cea219e29d809503be4b7496b484f87ca0dac60745d589b2138e1b58b9f25624baa1a7c32b23490b8e31585d1205a1944373889b1132224c41d8839218619dc3878345099509de9118b9e84df1744b0341f38baa06d4acc41df89ba02520dbd6d318ad029613b82e304de038405281df012a089c36f81b7186a30e426c8537182106de13b81f3036d09de0db8ad109c60b8c07080a503be025437382270dbe1b0445488a7244a216c410834f109e219c4cd85cb0cae16a413b85392e3d266e6408d190c7611cc29683d709b2122c907841a90cf0dac94093191a31213e07080a503be14dc04a434f81c202940ef80950a6e1aac07081df114e2b7456882e30dbe2d6413bc27706320d3a1f3c4d9091643021a7c2771ed204e4777832b11561e8c45388391152216c07082270d621aac1a7928b1a0a0b7c0cd9202869f1ab442280e103be3da409c8eef065622a491282e30dce089c36f834f2b2a198ca8c8cbe869f18f40f294a71ed23bbc4278183266e266c1a78c8084ef229c17180e1014a077c04a82270dbe1aac43383e70b962bb456e827687cf229c41c83e690cf22b485c964283e71b7c11380e103be029404a82e310ce138c3578ab3066a07ca559c0e1014a077c29c809483e7219c45492250e5e15cc5598b570c5a0dacb089337198a07cc0558af12d263da25abd5a5190d2ace37395a517ea3312433c8a710722ddc2e8912710cd138e17180e1014a077c04a86e7044e1b7c3578aa109c6149c29c8c87198a4aa419b81392a322dda271c2e301c202940ef80950dce138c3a886df0a72) (ReplayFast.packedGroup 6 0x15643b3417782ee226c00080a5169e03840ee817907ca1b7c6808227244a1ed4b6d81830a564b5c44984832cd22b24b3e818682ef029436f80011a021b040bb41ab8dd647f20c3c7a1180d05e611380a50dbe0004680862b03ba1b0467d817919c649a422c889b107619d4ac18b4e82f3029436f80011a02038467d82270c561b0429c8c9d0ca609bc43691d502ef14ac93340f78cb616a2004c7312b51000e29683d709c6108c23a95108003038400181df012a03dc36f8227014a00046b1862303ba14740048d270a863334b8184552d15002628e912725f24dd2001c003044e1b7c07b80a50002358c31181dd01c21b0429b85391a4e333426c86eb224e194ca0d888906c620ec33b8675089e138c3248b7f04962be2001c2270dbe03dc05280011ac6077407086c1191e0a8cb0280950a723332000c2272c6a03dc0ee80a501c2226444e883909fa449c00082d107f234f2000c0e103ba226441c9127000219540048543000500260528c20800702945ad400181c2226c41d81dd044e18ac0009703012a48940d586c10b0e0d8c44c8839224e089c31581dd0cea113c05284e300061924b96400383ba4672000c0e100061a7415581dd113220e48938821113620ec912889301ee029411382850d8205dc0bc8001140e26ec004853d03bd000631586770cea0314acc81b30b0e0da4017823f0eee206422f84dd00021c4a0bcc4e12ca21c4a0bbc0a501c2146c04a85370a7232a2004c0a50dc21b6c355804314aa281c4dd8393269619ac85087e0800318ac33b8675018a56640d9858706ca0da4017823f0e5a15cc3bd87750f5646740c3800102ee0f4442f4003844e18ac0ee86c1113648942c3836506d2566401780e1113220e4893883b112608fc39680a50ae60a14b38870d0e1e48540ef84e1092e07cc3be817907ce0bf48c68675018a000c004845f03e22064503877680131c3427081df224e1cb40048537140d000eacc817903e600bc001877b0f5646740c341f18a7a10ba004c675018a00bcaac877b00121eac1e7818703e2217a217c45f137648121f3c0e1113220e436081dd0e1a077c89380f705a10bf607b81dd0d82038444c88390e1a077c89382d10caa029429b8b5a85a3029416842ab844e077407088991072449c07b80a507ce0254155864f05a10aae360822701c2226441c81dd1136489431586e92ce2161c38684e107ce02541b49127107608fc07b80a5055619d4168c5371a410aae07086e903ba226c42d85a906fa16ac44c88390d821c342698227244a4a2c0f9959911261e7c05282850d5e1aac15580bf018a463469084d10baa4692155c041005e1ddca5d8819231a11920d5c2270c560774360889b244a161c1b49599113220e441d885b047e03dc05280e1050a32241688c830dd2193c8cd870d0cee19d40d584e1018a52ea07bc1dd044e0aac11f8227055618ac07b81dd014a038436082d119061ba41f3809505fa212c440889313cd0f9e374851b2dfd0bf641480a501ee0b4464181dd05fa14dc63342fd8ed614e462442ab8dbe029407086c1044e077407b8c8f0546025490992251112449c29b8d268547484c912888909ba146490a869d24d903de05280e10dbe0f9c17e83630ab2025421782a308ee11a4666851d01c2025422781df03ba1b042a88843108220fc41e9225104220e4871879f242a1c4c34e869f05be12a407b80a50dbe074c0ee82270d8212944278af90c5e16240c182ab2d4230f4180830702da57445bf484f83ca30f45bf881f827a4472252c0a50dbe1abc03f8411224243dc5bf81e50272447461e42a3814a1b7c21780e105fa0d8c2ac81df012a0f9c30e863b03ba089c360841b083e145c1518d130e190a8e04a851703be1a742aa884310824894410883909521c4c07b82df05460aac0c1820b0b1218bc57c42fd83ba038411386c1109e025417e862b275234c217ec0e1109e077c04a83e703ba029411386df0d820bf457c962110a648944128889242a1a7428e84a485fb074c0f28c3d16fe0ce428e813d05fa20fc2aa42fda1c6207c17e86a70949213e1f3861d0c2e18ec0ee80a501c2089c36f86c108e614dc2968421109e349cb8b9127040e222457c92252c41213e0ee82270d82213a405c2df06950f9e40586ad2a7a077405280e1044e1b7c36086af2262193433183e7012a077c4468ccd1aba2dfc37480ab0e1a2204445879f09fa0ccc569c55502c6145ca71488d83be02543158d310a36226c44c9225104220e4acc92150e26060c34e82df2d6a12a21f3c1dd014a038411386df0d8214dc2ac836307ce213e31585870fe62264b1a43e7999a0f9c6ae480b8d5a54f405280e1044e1b7c150842f199a44c432686631aba2dfc4058d430a6e0f9e1f38d26901702ac07086e903ba1ac435592151112220442d879f0b56066c16c82d50bab042419581648ab318ec2ac442f8c76077411386c10c5640b444d92250b0e0d8c217855988e6138e1eb852d083510be113902d113a13f4070809507f3077c28d85548547185c31d807f0136559a13bc20728e108fe13b921283bb038411385d1014a0a8c0ee823f1912172c6ab8cfb0b8e1754690934b0ab2331a151c23f044e077431580e10b9602941518c8319ea14942178d3703be34c4271889b1a3620141fc8543198110be11380e10b96)))) (q (q (ReplayFast.packedGroup 6 0x216c3b584f926da3aaca5a90168fab151c6618d1d0de20e1c0c68cf726da45aa3dec547198602ac32d82450f7a45ec1fc92188db704a49b14603a0c23c14250906c848753143ea958c8477090c301823a831b06340b345b78cbe1dda1e8c249205106360c6852f1abe14b464286312616145c39e889321860f443e885371a39063629d8d61066e06346af853b1ac214e466185371a3a4dfc45290e30b6e30cc36d86e18c8e2f1a36dc53b1ac214dc68e853919862bbc32e86ef219e09245ba469186365ba22dbc13d0db50ace09e90de831b33dc294930b0a76358429c8cc30cba14dc68e86ef14b629643708c330d220f5c400800110522bbc3248f6906320f3c77787d12d2a143c0a0813f05663524454861303060634315922525c6163c013836306c2138c2db955290534c2c82d4801979e14ec6b085371a3a2ce43e846918a76358429b853919864c2c32e8d1d0dde321431886908efb1bbc34846e19a3a19743778369114a0cf4985813d16d11b6e434937315de4f545e74475a39a197c5ba43d18a7635820b3c4750d3634fc37092650dc21a6c69f853102ce35041e88c1b0d5e000487b8bc1027209b417b91b5115a1b6a370c6e117820f4460d826d0efa0bd48da88ad02ce1b6c6a047e1a3724664409477d87a21df460d471385221aa63e686a88dc31a6c69f8acb18de337c2938adb01260f4460d91cb0dc1059e1e88c1b02ce34e4b158b628d4b0ed41cc416796c6059c1e88c1b03b6587a0b3c3d118361f6c5b181db22c21a6c69f86650a8a342431c84f90dc2471c3d183d118361a94123868d089e151c09e8caf24be19840558eab02ce12cc21946a58a8e4c3465746a38d321cda1fcc6f107f11a6e5b183d1183604f4b1191b5113e1c4a34ac5730c56469c81644038d461a5434d86a5218d0fee20185fd07f51e862bc85770be51df60ed8b628eef36b43bb8699276d1dde8c186931b591d8e93283d70a6243ca2ffc5ff05e91d5e31287368e275a8c66f46e18fba0f4460d967d16c50d762e285bf06ba562236fc28103d20c5a217d4cd01350f9e32f9105014a1f8c349941887a30f9c56d8b63049205b41e882611f3d0f461f38adb02da2d8c124847507a215e46ca8d330682196c5188d4087a30f441f38adb02da1b7c5b1824903aa09ec23a86e1062e0d046a0865f0eae44c463795d70f5e10bc92387130146468a217c6370c7210bc6954713a2620f9c30f96830e251d5e33186671a6632bc376915c8e270f9c56d861f22620f746378caf01264d4a370c16d07ce2b6c5b182490dbe11d4308861703d60c047cb8f5528e254e4ae88e6f27be056438943d187ce2b6c0b686df16c6092413d83151b263d4c7ca86110c2e07aca3895390eae39b41e8815927be3cb236fc3e715b6286450b8141027e465c370830d060605b436f8b628e2705b479746e188ea4afa36fc2491f2a0984aa395451c1a39b404980ab18de54f465746dba39a197c5b143f98cb220021f3c3e71a560fe469f864f863a44522eac105290a4e821fcc475257e2a4c5e083411a822d8c1fc8d3909c34f6c254c25117f90fe65b1816d07ce34ac2bb8a93178221141fc8caf114a02ac8ea8e79094a4c3c05a93c524be31bc28b93e528ed1296295863126390f9e1f3831d02da10bc23a849786823efa23ac33316c510be69f8d41205a224c86187d1274634242a18cae87f34e8c4228cae87cf09ec5498bc119be03ec0f28315290a0f460b68ec2879f0c647b48275266a36fc93f439380fa009a0c3c319030d0da619e918286cb1a9c34e869705fb0cc4ab496b722361cda168c1df1a82135469242ad800200dc01a82b0855700041564187800209d4b7a818683bb189cb42400183ba00020bbcf030946417a070ce7502be3cda000c00101c205dc36d84b109f25ac2151c841054314749ba422f83ca0c6489241798cc202acab14001800203840bb81791335089e28d8adc82f3089c070817902ee300c44e84fd0a3643520f8c66523c105e60bc842701c205dc26e854d00021b6c36f854509f22d640558cf11d564bf473c417980021b7c2a38545194d05de0bb81dd00021b6c2a28c0882ef03840bc84db02ee07c4113862b000215145a0813d22d105de07081f102f20a8411781dd02ee000411386db0d5a30045f6866505462f748988bed162202ac96a854509f21d8c5fc42a38c56147c2288a9882f307740bc8b4284df172c3b5417983ba05dc5fd822702f207c2117c1f101c2089c2e881dd0c5609bc329822f113620ecb81867704a22d0a117c22f03e109be0ee82a104de324a150c547000109be07082270ba207c431580010d82151c2a28c91035649ec44141f183ba07c20f9c5730c5a218492141f181c21b7c67080010db6151c2a28c9b09f2335426d8fdb15662d320bbc00101c21b6c36f81770a7605b4670854509f2335426d8fda82ef05dc000963903ba515c66e8b491586148c9b041dd8a7600020c3cad11ed105de07086db000219c411385d10dc20d04b1c826125fe47cc15085ed20ae40fc1a29082814b4b1c8de91048003029400081771592089c36f8d01205a227c85c9643169d05de00080a502ee0c646038227014a1b7c0008d01169e05e6b40902c82ef0294000817718b2077436080e10dbe3404113902d0c56226c912858706c620ec5a795a119f6) (q (ReplayFast.packedGroup 6 0x1ab46b3802b0646052405d8ea31b46364c6cf8bcf18662da47e58d9b089a36641bc94ef1b221c9c21483e51b4a048c38585cc87772f541dd4a559bd229546ed4c338aee0eca1ddcdcb077651d403680710f592f565ea8dca986301c4a3a4bd5819e56cca3a4835826a05a21ddc3bb28e9206609393628727372ca418dcb0af2369c1c9915522e214f40b64393903205b42b0947500be0eec1c980eb1b0d206630c86130146113435986b90aee15ec084947506f23a8c0368071073e47241f284d10f5a15345ea8dd51bb602fc214845f103220d46f1811d0966379c2738529194d17362bb8579197a32d42e485cd25b530be038810098571acc35c804700961342610c0452645306e208853498231044aab4c0f80364fe2352c5790af61a921c9c57d0af600cc1c94c09838246aa602c0cf225d300e87591b897ff172c2e4818c97fb462c3ab4bf980de05a25fac0c92a552fb66be81591ad92f660b68d948fd704d43f54bd58aee15ec35692a506f12f1e5e38d98979f15dc2bd9316978f36342d38da4978318ac365952325ad2dd65ba8ce30a52350a5bac5230a3a34025b6c4b32a052da614f915895332a646de4b63a9ba44825abc1cf0f412d061709228967701b4238809c95df04cc82846e98dd254ea576c1c5034d0c8e1918d7895bb369c2b7925a95b7365c8164ad18af215f4abc93c095671bc42d54a999af612846db4a938aee15e452cc06d00d617c252ac6731b8528c6067952a943315dc2be820f038e06521ddc6190aee18342bd83bb08420de250bc725140f0f142f849e7a9b227161e0848492d325a40b349bb97b203ec680496d8c22185c3444969812a338a4b1cf630292386a4a5c94b1da516b63bc91990b59255e7c58e1b03ea3e7a4a6c09502cd252e0a58e1a8f7718cca6147b18f621eea4a3c335128b094481448e98f2a0542434cc9f0621069601281a5072d170e04a89c48b83092412989048aa75d0c440455183be1c4225ccc6921f1123e2f485eb00e90a5602f805b09f508de11b89470b82016c02f854309f508de11b8969091e1b344a54237846e12e436c85770b82254402d805f09a613ec4a584c3228a0a5428e8551107a430c2a293a312d90a5636c8017089e11544ae85df23021c8c3479115052a083caad448f897208dc2e0895100b6012c024805f09a6170cba5895d0bbe123c27d85490aa6210e41e85548aa7430c2a945c38a4625422a9c7790a8a25b225cc5c1108508de11b855312d108de4ab86cb0096012426984b912da21a411b89630dce161c45388390e1a171c2e595510a9108de21380590b82017c11b848512ae01243ef85c30a9121a621385c10a9512e602c85c100b6012c4dd85490a8a25341c381711fa108de4ab85c112a2134c2a989690d9608dc4b184b91132224c41c90c30b0e25b44dd85490dd245ba2c3c65d2e8d12e625c8956846f255c2a98969046e01243ef85490b861b2c2e0895109a64ab44a281f10c76171c2c388570ed615144a645878c561b2c42391d50b0e4b5c1b1851707ae106a2e1c5c112a225b43048778846f255c2a989690c561cb42b985c112a2012c024804512ba194c22a886912da279c2a486f50b86171cb818ea7213e4054474886d085608dc86849e78c561de42e49707115121a62e0895112ba11544ab805d00be26ec2a485f10b9242b2421c05b00be140a2a9c9570b822544269886912c61b5c932894b128a1464228971d100a210c2a948698b82016c02f87070a0517062b1855d10d214e44a38537129a016c02f84ff1296170429489688b83252c02580490032017402f86d724ca4a743a2894506e6255c305863906d6257421284530b8242141c38548937719a437d964a93371b5c939486990d214e44a348698aba21a2446cfcf08523f52434c04517aa23a2430c6670c1e10e4343468b8cce0f7485e868a909f1774b294841a61e59bc148418981fa001c0c443e7866a0f9a416c6d7288d20a6366969c903f1b3c9c5966f2da920561b592b2896f0dac25b427d84fa1afa400c0fb1ca11f5619f95188ec70274050863d2999176e02594fa86bb18743089600831b176c642835d186606342a68763027205b43ea88011ac20cdc7ee932f0a465aec6af48018faa06342a6816d0a8a347440084f926da3f62400c18d0a3a33da3eac35d0eb230ca3b1c18d06ba30cc2a68cf70a3a1d8c2a2816d1a3a13e49b687591fb11d8e2ed8c851ac21d8c0c685db190a33dc28e83d706ba30cc6af92cb1a3a12343ac85148f7b45dc07785148edf191c3a645db86ba30cc0c6854d02da148423ac7591fb9084e049821310d10d761ae8d6106620d746b08475114a438c3b785db06ba3584878891f15de2f3ca4896f68edf0d746b0818d21b6357a2edccf71a3a06342ed88ab09fa0a822edc35d1ac20cf423a435d86ba2dd21fbc4510a3e42aa1aec35d0fba1e8c2a3881f19850d7619c81db0e6206342a687bd1aa615e437d86690a8e1514661866101561f54642847d079211440f992432e02352440688150bb61dbc122819b0b8a0d749578395003e02dc6b98e9b21a20fdc31086310c6a37bc30f8d5f15de083488a47d58f7a354c2a28d1d031a153467b84f926da53145e7800104e65ab48958d5f0a0a5bba3dec33903b606342a685a50a8e330c05587bd0336151468e87d5105a) (ReplayFast.packedGroup 6 0x23d413a82ad05be23e469f88cb1122024c34981fc9a7f0cd413a82ad05be202c56d824911892eb601a8037175a000469f831921fd34fe5d6803925e223e43188d3f11ce255432f83350d9655f4373858512c134fe47c8631101639a42db88f4975b23e4318880b1a7e35046a48dcf101635246a0865f1a7e23e431887372afa226c449889f0dce1ed485c8d57175a25826abc63d006600dc0f28225048e57626a4c6cf1239350640588f49a7f202c6a448f9901634fc6a08d3311f2352619a88f491f334ac01b803911f218ac48e86cf1396489c2cf85d713ba171c4e886e728fd23e648e86cf1a924adc47c4d498e661b9c6a44d538cc6213a6a4cd2b016627726a0cd3f101634cc01b80391a564fbc46281a30632350431589ca9a8323d44e59077129116de0ed85b69a7f202c69f800112ea342c4e586cb11ea092419a8b9915b6252416f8275055934fe40588f52b0e2472699c80b13ad34c631b85d691f300cc01c8265230623ac32e959711dd202e69888f910161614699889b11261ed424187331cd22eb447388e3284e34fa5d6ce690e66197c5d681db0ea52eb601c922712aa2454ac68d391179202e405890b14a62582405c6e71cd21b349d58bad11ce18141b2860111c609ac40582ac975b1b9c73486cd00ae003400580110cbe0994abe88a50c5618c48ea93472762145c4a68e851286260c3028b83122d23e66a0827b175a068c156831905be5a8c449889f218642e447c890b11b20cd497d48f98dce4d2447c93a311dd2eb60198039175a0cd4b51889b11264894861826523721b9c52393a30dde26c44ff959726965b944c985c7242628ba5d6c06500c60bc448588e30dce0b8447c88ef2746229c452883923aa432c9a384d30a2e2eb247cc6e70d9a00cc01c959711d618c45cf889910721c3c82585c711f24d2c6f989009a831ccc0198039244e161469988932186479c47e88e3274623bcacb88eb198234fe45c8d398c7a02ca699cb9f0d9a1ccc9638d2b0165205629288149a63241432f96a31126430c19a91cc8baf00dc01c85d69a5718ec31e88c09a3b00e491387df1445346e07d891699830dac2928cc09a3328a44c686d91a151dfe24190c30efd344e90989169a1f23741c488ca9a1700dc01c86410b45342686183371929341e07d892e9a0b194433b4cfd87ae108a67bcca5131933c631c97388f93430c3e44ced82e6255a674c36b2065337e81983f11c59330e328919c953300dc01c8a9899834c9491190e6996b00e451b922714bd32be37a85dd0e41329e31b859e994b1914019803907ae14c421144b7806600e465288bb096e2492652c035007232941b580fb1e25329601a80331196024c07d8dfa993f14dc27f4c9986523872648c03f24ed321631b85a298df3b3470a81451eb930c673c8f3b02b23d8a610cf5527223cba604c4fb1f352fb631290fc95a314747ee4a998db24bba42fc64904491fe61b580931c4d1fd618d902a8f230b8477b46b9864e068a352c9550712259a2dcc2df05c224742bdc273055912b653989ed00c601944a082f12cae0b840318061006a05a476044498ae6217c3d7924887b300dc01c86412be6167c36c85f4873b4a44893438d8e0a0004139961a87131b74b86422b867a09b4b5b41a3800209ccb7a40918092011c35e86b505b901ee21e807b016216e41ec80850c3d01ee06683b5087a52cc1cb404f866e0cbc590404d9a520004a6d4007809e001c2b3816d009d001e027800700f6013405c912e80f702e405183630c321ae4306841b279a1452028c215065101365688051000e1ae435d807b009a142407a407ba94235c405f8dba80a3013c5188006809f001c0278091000e186435c8051000e01ec6c44091800e02446b680bd0346363a048c0912a96366a0d1d73b1b25024605c80bf252635b203dc04d17d9014600d822b0a29013e6cd80bf1ada01ec05c80ae809b00cc2be857b1841001e6b580c1073a11243fa8c310d4a001c6dc8d7f018236f42598d8f0172527406080bb1ae202e405183631af62a640a280911b160e242139270800f302456887f5095a112461886a5073a0134028804f0172028c637911f1b3e36345e38d9906aa12cc1c687910ff2001c0d14c6f95a20e7405c911f1af930c635986b918de13423fac39d1ad6030406180b91b3636ec88f8ad088930e7405c922f1b4d0e766b5839d0ac6030c6ed439d9ad6030c35986b9073a134429e8c311bb50e766b5839d0892321464887f50ace35f2648c5671b3d321605183630c321834211856d1b4d1fd62a680c1009a014405185770af2159c6c78d99095a30241aa84b3178e0e3462f8d0f0fea0dac41884e688930e746b580c301460d8c30c860d083e366c6c08dcd1bae12cc2b08dd7014637641fa849d18950e766b580bb018615e42bd86a5073a11246ba4c6f876a51ea619c12d0f5930c62bc857b2a5912b61e184ac837715dc2be81bb26f636a2512c5770af217442e78a2488bf0eb422f920709cd2f5625982c287770eec6e84bcf812a2e9a5abcddf247e374a051c0a31b4e372c6bb8c31280120d602c81728b9b184c2bb860d0af217b45ab868c895b15dc2bc868524390eee6ee84b31b050e4e24584ac8647033c41a40a39b96186435c83930776028c6da85148147362401e80a30d66184c30c85770af6))) (q (ReplayFast.packedGroup 6 0x3fb40c28a22851319c45358a4d196a1f7cac6819b0f5e491c14445ab85c60f2c2c4c249066a154e875934887970b8c03d83cb0b1216ac31c81a30cf216f4afa94a7048e07942a945bd879601ec17185890b56068c31c8d0f1176236436286e7105616f233cc3cb05c616240d186791176236413686e7262919e61e595f5048e0b8c19d865f00f616242d581a30cf224d43739349115245848bc819b00c61cd417986390e9e1d1c35586b1242119e617185bf8676197ca9494c48b57237453595f50c7a091ca5381a303ca24f45a089668b130f2c03d84e51a722372272c639079b1b5c3a343cb80f60f2c46e863d079a02cc53543cd8c7a0b8c03d8033006e1b9c132896703ca0c64112893d066a4d2412382e12401099637382e30676076c2728264879716fc33c83cb0799156e07d8ece886f019403182f1006a00e44b089150f2225221e6c31d05c60f3412384370aa7258448a86e705c20cd49008264886f091c17181db0cbe0cec202d3c306990f3631c838905c6197c0198037044a48dc0e986170b8e0f3419d8753109610144928ca51a262472202c2e30cbe0cec01a8033006e00e413693150dce28bc2028ee31bfa3c54769858323ca4efcb8b83ed1325101607d89dc879b0b8c03d89610d4a245437386c505c2154c38743cb8cf20c7431c82e3006600dc03386d72e7210141e585490dda0cd49a488ab115a13f485c86f9079a091c11286170696091c346844f0a2e0b7c39284d327e2156c4a743cd85c60cd460143cb80ce18e433c86d72e7210142df8389006600dc3bb822512da171c65282e30676197c0ed87531096003c03281a7086e0f2c3768d1d130e484c4e843cb85c60cec32f81db277e1d4c425802904ca4c54454869904da216c48b88af124a24ac1e683cb0b1216ac0ce82708eef0b8c0ed833b00ce18e436b9739080a52441c4865f006600e410287770cce565c30f8437078e4efa3bbc24705c6076c19d86390712197c6528437277e0f1c30f867d0eee4c5413689170792246a3bbc2e30676197c0ed93c30dca51cc9224437801e01940d382e3086e09b498a86ed1a3a18b44c34437922e18b449244058cc617747da86f50fbe213ca3282050e42450c2b48437080a1ffa33cc5bf117618e417183350cf22364b9c943f11a246e445290e310e622f4297872780c6018401a803302e63b54997467985c620ac03d8d0f0b7e22ec36986390dce16f61709349114e20e42de45bf8c720b8c32f807b063e0c6c4158d0f1cd222f40ed8753110209cc2c282ad11b20b7c37386c50b7b1c3c94585c71f462342171c07b121e0b8c0d1831f117201ec48782e30b7a07bc005800f063607b42df807b121e18e4326865d0cae23bc48085792c2916fe1718273055a0b7c03d890f0636239c0eb8e6927860d2a2dec2e300f6243c1c488fd120a0d3c45c85bd0636239c19885c11602161448545bd83460b8a1a7c06100ca0c7c13395f485c723d4471807b121e0e2447e8035007203ec78a836b194a23aa115c5c70b021c9c26984aa80f70d3c338865110162ff403d8bad045623d417188e311721ccca2785c7050e23f40c28e9285c719c45d688b900021614685890b11fa1744a27422b80f609ec1a7880b17fa08ac15682df0eae227c19a82511add0a1e01b80392c5d08ae1a786510456092c4058bfd23ce189401980391152229441d91d50cf2508c2278517083908ae1a78671101601ec5d688bb23ce5144452407b90162ff41a786250eee08ac03d9059117901ee40583d7069e202c5fe86510eae226c41d82e30c4a08ac47c85b712aa25243248061006600dc01c8423083e145c22786750cf2171c2e885c9048e258414382250df215e430b85bf0b7a03ec03d8b83046a55f434e869f256616044204b83806a00dc01c8e530b023952529c6490c4a00cc01b8039044257ec1238423083e145c2279535284523e611588f9122a294c48e42e39016342c36c822b069e18942db896110160d3c373862504562ff4328833f2af908ae3bb880b17fa0d3c328803911ce22e417188fd15324bc448588e30dce08aa171c80b17fa0d3c5c188e30b0a0b8c4854b8391ce0d3c9ed8893090609b44058777117219243388061006600dc032833705ea074c5c14777869e18943288b9911ce075c73487769733202c5fe834f0c4a194401b80391732092c47c89150e6e1edc44d895510761904ad3859e97fb1b0436686cb1a16272a5d6c061006600dc032864903ca2e0e133822490172e0c19a834f175a2ff44058d1713ba132c45291d50a56508a68bcd1710172eb45fe834f0c4a194440589929a2f0d3c5cf88931a13430c64a4bfd8d861b344ee4bad869e16145d6891717fa32664528c9497fb51441a74bad8b0a2eb445291d5173e129448e4bad992a0d3a5c1c34f11d623d45cf8d09112523e61a786250ca216142db894912c21b34734880b8dce55f22dbc33b0b6d175e3128bfd0ce90d3e69988f90c62202c01b8039175a2e0c6a48c99244e18dc2cf85d7123a277447a88c50b46171c4e88d170dce197c1a7957c99332e0c5d688f91a7e238c45c88fd030a22e43998033006e326269fcbad101623145c1880b139623e4049902d11361ed447c81d50c62202c0ff818512392e0e5d688f907ca015c69f87330d71015e02b800d001600445c14d3f9016) (q (ReplayFast.packedGroup 6 0x184006800b00ce1a743b281f3071232942a3847f02e2050c0f6438980ce0e2403285f300c60bc439986a512c224542a482e10eed0e563a28647064107ce131854504c61a741c4801100ce151c0f98395254107ce13185450c72018c030822b04c605c433485790dfe1d94032869d05e200440338501072a32942e2847f0d1a32b4102861f0a0e10dc39885b91216076c1158389145e059c4d889930cc202ac0f945b98b863e9c56885b88eef172c82b476580ca018c34e82f104c6003c37f935704f60d0433494428d3b098c34e88670d3a098c1a0800f00ca069c13186f30dae0e240338fbd0ec217c4309872129ae1cd613d82dc8e4f00d401990108d3b002c006814300c60184115817104c6019ca25854708fe1a740f6c035006604f47088eb51c0607b47ad469d8e661a944a1894906d638421a7c1db03ae22e20f6c3f103d9098e03d822b00c60184032826314e60d3c4a082f105c216ae0b98fa6869f01ec56588e10456018c0308033006e20ac676426380f627b403d83891476329434e85850456018c0308035007205ccb2b8ec6845708ac13182e38c722c62131c07b05c614bc03d853b122229942d5822b2a62267436b806100ca1d1432388e104c6092c1a745ab871201ec031806100ca019c2d5422b871201ec031806100ca019c11585ab8a7628f22a9c001285508ae03d822b0a762442115c07b045614ec539434f806600e43fc422b845620ac565834e896f01ec256434f80f614ec256422b80f608ac171c53b13d908ae1718251049214bc362834f0c721d14000874b04560e242a9831d1182149c25b45538d8a0b8c1288249069e18e4033838900ca154c2f986630d1a018c297874500020bc4115807b0e6a1c9c2d5473580f6018c4b584370a7e5552393c53b2cad16ae3628035006600e42d582e11e423c546fe83f5122d16ae01a80391dea133c1b58916869f00dc469834f233e24bc4ad89d705c231aa2a9c07b0d1248dc33288e085c70e2417185330aa616ac31c869d0cca157c346469d80f626741b589ec8b57019403385f7080a275c1b5898c8aa700e481942e38712018c01a803300720194171863904561d1400082f10aa6389c775814b2061154e2a982e1122e0dac48e4553806a00cc7738e2320360fd40f642e380f6004403280670bee101453282e30b962904b4785410a7e0e52171c035006638ac1718ef0880b174481f42e3829640ea132c5730aea28dc6988a4c845714cc74241ed9a3625d203dc2e30cbe0cd4115825100f6074e0ed840480f7154c2c282e30456094419a855300c201940f6826704ca197c03d8033006e1a74323919f044a1a940e986170b56188c2a486f9047a1fa41a6469d8d3a0b8c1158251066a154c030806503da099c132865f00f600e468788bb117a1c9ca9888c519d22302393c7270c4600d401b80391fca3ba4810828b0b024f5a34ec22b05c60944030806503da099c81182e304560944030806503da099c03d803500661d9434e87350d491d96171822b04a2018403281ed04ce00d401989150e6b3bcc7168947028a0c0c7b5469d84560b8c128806100ca07b4133803700720e3c1a3422b8aa6018403281ed04ce09941c482e3006e00e4514822b12b61fd48cf892f11a60d1c33cc5c1071d08ae132838903da28a42a986d705c619e449786d3298a09b43ed87d90892489441087cd0d3a1b944eb8d0727160a4416f822b242633da33cc5850aa709940f682e30cf21b9c3b288ad21720cd43bb87350aa60d3c88288d28e6b1ddc33c806100ca07b4133826505c600dc8cf88d3203e1cd449747778cf2018403281ed04ce09941c482e300f600dcad287770d4a467c465901f0e6a24923bbc2e30cf2569419a86e70eca22b485c8265071207b4b448925069e57dc4654765a6920b8a33cc06503da019c13283890bee018413382e3006a063451782510b56291c2bc867926921bbc4ff934b136232941c689dd1326120449a80fb08a63bb239ac31b034519e60f6818d05c609441328389145e01840328267006e00e431188a910760e3cade45ab8c460cd432f8765231246e22a9c6e703da0b8c4ad8449125d099613281ed00c200dc032855304ce3fb22a9c07b03da297c12882e284cb01ec0f68a5f05c6094403d81ed14be0b8c0308035006e00e4032826504ce0cd47798585127a154c14588dd06922a643f48a371076188c1c78d048aa7099403d81ed14be0b8c32f872f00c200cc01c806503de0754314818504c628dc8198e2d1b821b642a98d0b10da26641f690d084cb01ec53585ab04ca2374373807b03da297c171865f2b4a407c9a48a37127a22a4000883b0aa5099603d8a6b00c60194afa826512ce0c6449e82f10b7b0b8480e45ab83da018403282668aa700dc01c95f30b421884ad3444984da4c521e5c7530f5d07b61718335079607b43739349051322b485c910483db0b8c19a83cb0492154c144807b03da1ee453541ed8dda0a241e581ef0c7207b4a1f8585125507b631c838905120b8c19a83cb03aa07bc32f800b001e28bc52389350c5e15e433181a3063625840f695b7277d0a261e581ef10560b8c124833503aa197c03d872f006e407c2d586ed05120e2431c85bd145e291c3178243030a15e4331844912c23f947f383c70602187a2dec639071207bc4158037287e) (ReplayFast.packedGroup 6 0x5e4133803700720d1c33c88fc868f090c2e3828703fa0d1c12581d5095a4f6c44d87b722c258fc4d44347886e090c2e3828700c201940bc826703fa07b401b8a290b820ca4a82424380c201940bc82670af607f4031868106ba263421b88d3068e170468c82f104850d76340835d00c201940bc82670af607f40f6806300ce09442e18999086e23741a38a3707b2176417885bd14d510de030806502f2099c0f68bad086d170e5f893da86bb0d742eb832b00c201940bc8267001612b405881fd03da00d401b82511d163bc47f5828b2aea21421aec5d706560184032817904ce15ec0fe81ed006600dc52f898d050e28a4315834711a62eb4324822512b60d7413685170b851a060bc857b095a07f40f6890f120a23bc47586cf0ca6513c45c8bad064a294a2ebc3ed0016018425680b103fa05e40f6801100ce47cc1cb8681121e241447786cf0ca63abc2eb842921491a06340800f00ca0fb48f981a70d3601840bc8267001612b4058869d04a23a2c8138239200d1a76030806502f2099c2bd83ed03fa00cc01b898d145206341a386f311a61d8432492348d03003c03283ed23e6069c34d800b00c212b4058869d0d023aba34ec1fd03da243c48086e911f91a6e01b80390b4256042cf46958c161d82340d083047240622e1c6cf2c5915ee0bc8061006600e403285c30af6099c66f457b895a15ec0bc89af04a223ba2e1c4ad0af605e44d788ef04a201840bc806504ce12b40bc806100ce0f9424090368af715ec0bc89050ca607f40f6890f0d9e114c2e195331171170e0bc857b120a114c32981ed121e18c41e4806100ce12b41f2848107da07f4007803700ca1a04252889b0a2620ec216867506fa171c2e1968f034e24042d38fe08d0300e484945c3806e00e42e385812c8d15ee1f681790b8615ec228853b142515ee0bc81ed0b86297c31881fd0d9e1cb4330806100ce12b41f2848107da002c0588065015635cc2bd92671136224cb27800904ce256c7438341045a3a522e1c06100ce05e425683e50902114c0bc806100ca099c2dcc251206d15ee01980391d360fd46f744b78c3a107a256c54707db01ec0bc8a6503da29e448881fd27b6226c41d950f0b8e01840328267006e00e41f68a3b0b421b6425b43ed80f624440f68a7927b6226c41d950f04a20e6601b8039071d0b560af8f2a848716f40c641fd82f224bc471825100c20194133800b015e07f448d822b81563a320fec07b128215040308179125e238c128806504ce018c0b88f9e82f3090c0f6822b127a1cb4471803902f224d491385dd124a02cc49586cb0c7618f4340865b122e22ec0ea824903fa1a541f6903282f3090c11581ed127a00cc01c86c307321a1416a8631123a245c0bc972708390b5611581ed127a530c48e817983da08ac49e86c302f2226441c88e305aa2454196889309065bf434f870d00f6250489381df0a7e24821ccc2d503da0e6421bc3252be90e6611588e305aa245419681ed127a1b0c05288ba85ab08ac03d94571281090e0bc806300c2090c0b88fde848708ac03d853b128105e611588e303da00dc01c85c705aa24940bc8935016618f441588bb04920e3a0bcc1ed045624f42e382d5124a01ec4a088e300c6019438385cb05e224ac37d90492d1e066c1be8333205a090c44d889911261c2438591610a2647c42418399122a5bf435384b512424d2c0bc891a8733018c0068398848708ac471833305aa249403d89410cca07b449e8adb048e0924b2688ba845701ec115824309590e661a0827b099a0b5a16ac0370072329a121c22b00ca018c17882430732242c16a8a2f205a224c24194c528ae258216ac90b0d9e018c006800f006e00e403286371a62168c4ee81a70d561ac416c82d5022a0cac1a0853f12c21a6c28d95708733019403382e1073215fc21b857b0be516ae11a87c68af740b444f90b923e60cac1a5443787320b8401b80391fe10e661708061001610dc29f839911fa150405892a713510e6601a8efb00724134031800d0022019c69884ff0732414c2508115209e270221bc2e100c601842d5424380ca018c11582f103da0184006800f006e00e40338a6b05c2090c51b86371a6227942d181a70d561ac416c81150a7e05c428181df1f49090e11581ed14d60b84487806500c60bc412188dd0c7a515c4b38437246e091c9144437845607b4535890f28ae259ca6287d90b8e10dc2a28a02886f20e436482e12c1d090e01b81ef049206144158fe2845707b403d8039244e08ac53c890f146e3ef4059863d11ba090c1a08966845707b403d822b13da10dc4ce863b016510de03d806500c601840338039244e28f40f68cc11a722382115c6cf0072489c0f68fbd01660cac310863d045610dc47e89cb119614940ea873d1136151c8b091b3135110de11581ed016618f4415843711ea330445c443783da02cc31e863b0c423ef4367806100ce10dc4628c270b8e1a3c29d9710886f090c6608341129108ae0f680b30c763ef401c92271a56260c47582430682250a0f9c7df0bba1be47408fbc83db07b4115806300c205c47d941ed83e608ac031806103da05cc18f882b063600cc47388bd0492382c0498ca512850e262e082511171098e8f99049057a15ea0f9c22b00c601840f681730636003400581432cc507b6131822b00c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3c290899e871f4a741c74347802e016400a80130c720d1c4cf83d7071e59e4a93834f09d10d1e00b82bb937a287c22885210711005e00b82bb07ae0fb215dc3d905760d1c02d8059008a05ac4bb851d06ba39da1fbc15f1e690fb602c80130032017c1bb950a87b30aec1a380170032017c1f2837508a20e241f2805b00b236bc1ec83f502e23f0a1ecc05b00b205c470943998d561abc2684389808a0e221a3c0170576006402f89ab068e26dc1c7837512e2016c02c816b1b5e148470b8fd507e23f1a1c7c01900be0f5c3229368869f5cec92c8143233e44821a3c609069d005e15d8017068e0d3c45291d52762268a1a7d1e711e10d1e00b82bb0a460d3c15d8347002e01142a58389091a012c22a838f123224c487b966b027224b437687d511c90e3e22a804b071e263cb35898916721de21c7c48d0c8259e487b808f02724b3c98743899d4a0d7602d8059009605c4446434f802e0fdc15d4017802e0d1e2bb838d0a95005e15d834f06ba15dc00b84e914de1b641c48a6308aa0d1ca90804b00921bbc3768a05149e1764aa8434789a6152c0258047068d0e2649f872f00b601640258049002a011402387df149e05c42ba86ed0ef2229445584fd0a96123437b84d10d7e040c4f484d304d63b2436a8555093621e200bc2bb069e0d7402d8059253a29bc00b8a6308aa05c47eb4017802e01742ef800f0d1e083c0c94347891a0d1a1aed29d136d0d3e2a5870700b6012c023805f091a140ca9242bb934e0aec4e3434986924f544a8910d118d0d2618d84e8868f1bdc26842fb80b2004c89042bb929a016c02c801900ba017c17d944b12fe0dcc94e8a0b06d6149c15d42fb80b601640258045143a14a40b5888d1ced0aee0258045211e3a7421490888563016c41a41cfae5245b40e784690c76199c1e995e1083603441b180a3236e097a156c44b088a187a143c001056103be09480ef057509c68fd844b2a71099600594e484c700ac061877a848700ac05d8772846b0ba49d94231aaae027410c94cc845f01b403585f4845716a442c842c83fb002c35a87212a5e074496841ed85a64d0416b41a3927232520bcc6c30d9e46c2059d0791d2e10a483e404d82620132054c2e7000209ec93c82b10632450203dc3c90ca610b2033c2350466403a032ce891cfe08c474b40639f7e0d147d340618c92079c04b822480af11642298bee80731b5c2e385c90e421bd42a44037a07a57147264035895e1a5c2534033801601d48ff81cf0e45004600580d9222647fc391400f8c6e177caa6400daaf20b62005c00d006605e413982ad05be161448580350016504447e400b801a00d4005803311ce05e401b803927de4bc4310863700220d3c00794c2806b002c019832f11cd00ce1998057001600e40bc8033117a4bc401a895480af05e41968273055a0b7c1a588a12cf900d613982ad05be5044006403383de002c0bc81ed0d71003e0bc8893113e120c85c82f5069209ac16f82ac801700340bc8001006a00dc87f831900f6003c47086331222002c4ce852b2cd21ed4014c89b0e75002e005807b02f2003c4888001006a00dc87f831911c20924415800d00c60184019803900ca019c6859597147a29943658655071e513a005c07b001e26e40058061016205e44888001006a00dc87f831911c20924415806302d202ac735400f82f201840318001006a00dc87f816900521bfc18c882b0066003a014c179000200d401b90ff0632515c008c5c10712234a007ce0b1d7e363c393814b25c6142c7ce400d83da00344cc81790022000401a803721fe0c6446e8093121e0924007806300c200cc0b48e0a802307b44b381ed121e05e413982ad065a0b7c1a581ed02f21614535800d121e0cb4008802900ae28dc36289990c5a099450d8273055a0b7c0ed87e70fca1f8c41c90e300124a2c17a89b5149a1a7c38787110b8e136c9a58a02805307b450d800f001a2664487806100ce297c24384590b7100460f6807b0a7629e2007c82b048e07b4487817903460c64af78966801b07b40bc80011a1607f452f800d006600e4acb89b500160184058890f045607b403d8a7902f2000468581fd14be18ec059806700ca003c0d187a10cca20ac1029130801f07b40bc80011a1628dc03d8a7903fa297c31d80b314d6098c52685cb006600e4acb806700220e5c0078065034e199434489b5001601840588573116a243c1428035005200dc0d1882b2136400c75790a51c9e3c8c80c831903de160c0548355085606744b38271028a0bea059c1ed01650036019803903da05e40008d0b03fa297cacb8037048e243c12488dd045e18ec112861d083e11cc8f281ed136a002c03080b1121e00d4019800d028659da0fec1ed121e09440f68a370ce20184032806703fa29ac2fb8267080907f62c2817983da0184005803700ca05e40fe84ad016215ec13382430b8e0d1c4878a5f136a2664143843704a228dc46e8185015639ea1a3c2430b8e0184032817904ce15ec1f684ad03fa018c01b803900ce0d1c475898d12de09449ed8625113620ecb42845512fa0d744c185a10db214fc178899309fe494a1aec57b068e05e44c688eb04a2090c030806504ce0e621a3c2430b8e0184032817904ce00dc01c8287086e0d1c46988b9119609441c743478486171c143806100ca) (ReplayFast.packedGroup 6 0x1e740ab415583f6292c0aa8a210c7e1b7429d8a0f005600b42a289f5139e1474962879702ad05560fd8a4b0a76283c458802b005e00c401686c5035628fc31c86650a8a273c4fa851d1696208c41392250f3a163c99b81550c5e261409c88cf07ae14c42dc41ab8a76283c01886c5283a17443f9922510de2224b0481ab0d9226b2148c1d704da00ac017802d271a0cc43ed87d90f6a1f340ff82910d2655a20fdc1fb119e18cc015802f091e1cdc44d87b503fe075447f438590421f34b1986a7052107ee0fd8a0f005600b429181570f3a227c9d889ce83f707ec2a482fb14420f3c49486cf0a6e27d44e796a30a52122c958963283f70bec51088ff0dc624a426385c70322190c19681db03f626b43308031014600ac01786fb2cc21ba444d889310760e143a9950f130a294451f84730cca1a347f9842f1c3d1bee8da889f0dd35a8c4e746e3805e00b436794c504da4ee217dc62b205a488c17d46b9805600c4ae94029900a00a20fdc031005a1ae44e786cd03f61b8c3ec41fb83f628fc01880a30dd218cc46788ff108a59f42a446e9939e1b3435c8031005a1cf444c86e390420e4c364c54313e91ae629489ce85f700bc01886cb0b1d07ee0fd85490c4a23fc2db854714a107ee0fd889b091e1d5a0fdc48f0f6a48943128031005e163c51088ff03f6233c1e789290c4a00bc018802d139e0bec29486a7108107ee015802f03f5123e36689ce8017002c24745db8016176a25cc00b0971166e005859a8d4b002ca06439180160e4234ec00b2d291a6e0058c688d2f002ca2646898016475a340c00b2b2119e6005921a84f3002c13c4653801647fa304c00b28a517fe00593ba87b7002c1ed45f7801648ca2ebc00b23a51706005921e8b7b002c85b416f801605ba2dcc00b23f1168600590ba8b2b002c8d04585801644da013c00b004d01d600580748b0704745ea45738b3215ca2bdcb2704922aa22b9d279060605b429d8342895f0c0c19244ad87f246649bf44a79cf2057c79d449b823a12cc214845e89231b34930438f80020e3a243c62d2cb1111636691f481231474048407b88a601ea21bc1270f590da632e8368885718dc6a6427f84fe124220fc00125c5101600094b8855f000415743ed80021b8a1ecc12f02621ca21c7c273293d072600081c8871318ecb8c43858e5a593a1c0c6cf2ae10d7637792ba869f18dc3d34349806253421a3cdab01450bf628d92ca85f714a495942bb86b653ba0eec0010b29067e108954682e3199c234863b07ae14c42a195e108360d8c0519403299a11348b883b32d36026c274416ba3aa438c13685ff22b5029e37782fc81231b549cd403b80165a7c3b64017808a012c00b82bb0076029c1ee844d0cce19ac0488a15120e27ec575833f10ee229c45288ad104220e487191d5217205ac53181712cfa257418e910511a905c60b884e913b2296c7af8a2a82d7148c0b586cd13b105ae934898f08360d8c43289d88123005c01d80a7009601141ee844d0cd6193415d816b012223ec508887d114a47540cf8a1d284614a44e3419f93e221f445492250dde067c506834909d2248c2248951063a5094463419f8b9250541b1841b12fe484c4e3409182d6005c01d80a7009601141ee82bb0032017c0cf8779114a22ac8ea84fd03ba0bec20d8091140a0a844f442fb8076029c0cf8779115613f417d897b054225da0cfc03b02d6005c053804b008a0f74226866b13ee5d3c45291d5033e293c0eec5232845067e01d80170096011405383dd089a19ac4fb974f115220ec48182bb0032017c0cf89890836024604886dd06ed05ae00b803b009601141ee844d0cd61b04349816b1422477c45288ab23aa13f40ee8a4f01220bec4c441dd9a96274a0b5c0170076012c02283dd057605ac47d887d11521ed40ee8a1d0d9a271a0eec6990d261b0402c80130e9a4c540ee895112fe0c74a2c41dd8d321a4c360874d262a254418e96c3118d05ae349803b014e477c45584fd02d6077417d897a83bb1a4c01d91df114a475436080a7012228146a589c282d71a4c01d91df115613f40b581dd05f71164290855683bb5614476416b8d2600ec8ef88ab09fa1b04048805b00b205ac0258047054207747e78f39096615520eec52313d1024600b804b008a0f7415d8421002a004c92e82fb063a050c1a180910a29067e22c81dc82e31b5c3a6410d9e960564756410ba9d6458ca0e40a78a86005a01dc0170a86287c01d8a7b0a46016c02c816b1fb900ee0258045002e0d1c30a82bb0076267c20d866b0cce016c02c80a702160d3c0b887bc8217282452b8a67143e016c02e805f14ea437428085cf09b642ba053ca1f014e153c00b83470cce299c489805b00b2017402f817104ce094460440a7868e005c3338a671226016c02c805d02e2099c1288f988077005c1a3866b14ae199c5338913116e287c22c8543141214840258049007601140238f4720264274752810b021a067c0ce8381070a029c8ba4347808a012c00b83dd08990aee305860f0899005e00b83470576267a1a3c347002e0f5ca93834f14f60e241ae434f80b2005400986d70c8a49741a796788713148c50f435d802e26f4022835d1d590d1e00b89bd143e016c022805f14ea0d1c53d89ef0a06146c0ef835d1d510d1e00b89bd143e0d1c53384550712)) (q (ReplayFast.packedGroup 6 0x392c2598e42806b01f40a1402982aa00d401481710a5214ac4b9814f0a7627aa0a7c2fb1392190436c814f0a6e26fc1c384e90b5a171c0cd859d06e223cc36c83870062028c015802d07ce230c37c86d32c4e37e410d8f0082e314a429c89a08053055401a873302e207dc4ea81fb134200a44b9852d07ae11cc31d8559084206ac0a7802f005a12c41c391711ffe3c5c832821b054e0ca2014c63100521ae20fdc02f006207ec5e089c883ef00ac01686250e7622743cd815682e300ac01681570f3a227cb514155806a055429489da82ab14dc4fe802b005a055c3c990c30fa214ec5384035829e05c401a89db029e05c401a81f70c8e18e431f88d7031a055451641f78a7629c432b852f03ee235c14889910e9618d4015802f070a257c0eb8331079607fa1c2c02f006200b418d89330daa149c1c28802852314ec53886570dda14bcb5d829112be0c6c4998337230622a494e89090f6a5634516429185225c3c49941f78a7629c4376853b14e214bc3a593d512661b54017802d063a257c198826d0e2500d601a81f72a6200bc58c86470c7e22fc4649337109614ec861877911bd07de01a88c30323191c58c403583220b8c01a9531005600bc01883931316094c0fb87b30fe614bc353929d13010e4e36b9439005e0e4c43f852f253a07bca98802b144e254c129831b0a4e5cbc726439383de0bcc99f8320806b00d40c8c19105c627520c8c1550bf2272201ac4ef09a654c40178031005a0644368862f0b1e214c4038825095600d4245851712f233c429c89f907fa26920c8d5310bf25a34269802f006200b44c0819119e2145c01a8821100506460188a2704a640cc015802f00623ff4aae8e3e82e3053c4598a690726134c27789e314021bc40c88a5d07f6236c0b88a3503f6166c4d98a77070e45ac41788ab269224320b8c9e3005e00c4368862f0b1e49ac0b843fb829e22cc1fd84050b82096c213c5630d1d101623d825d0d1d0fee45984f7051a26cc4f184ef1402122c26985c70bd6002c1fd85bd28ee199453b428d8c7a4904005923c8323278c2778a010916134c0a78031014600bc016840511b60a3445488a7244a208435384ab146a1b5449d84c703221c540268ee2851b053c146868b13650a360a784ef14021bc44f184f509ee134c213838707360a340b8881d103645aa146c9e30062028c36086d10daa28d449d84c70e2a536c146440593c628040a786f1080a26cc1c3848f0f6647c48b5448f84a600ac01781f6880b094c015802f080a1a2a1c9ca69029e123c1c989e2880b22a43da81f682ab0554a0f944082ab188c0aa439394d210142a08a770cae1cbc01880a3005a122c34588a9114e489442d883b10421f342c68a5d0d4e28d436c86a90bca179c2e38ab3233a066c46d86430df21b4c49d86d526260e4c136851712ca511c371859723de149c4cb46e38c86297401880a3005e00b42d192c92bc6589c486917304a23b5a369c6f905ce09cc0c882d927be0a1a354c6d9005e00b4b2f974d12760b7c35446a78da250522c6c02f006207ec3338a350da24cdc2c689970b8e516a345c5410ef229da247c9b30d4e280424786f90d161b2636c87208d531b54149468bacbe24ec39482df0d1614ec8ca8a768d1728d4369802f005a1a2a353c48f029e26cc32c802f005a14fc3948ee114ee0b7c36080010dda24ec19b91830d17229c3e6829287fb00ac01883c90c4e114c1fe458b8df2492a247c5c71366123c0a744e98ed646648ca448f8a7629dc19b8871070e101629b8a0087f7195ca16428d805e00c40168edd0b2e3c3a0fdc5df297d06ae29b89be82e300c401684d309de12ac2458a0082ab00bc01885c90b15053e01781fb1496053c507852f02aa2914a988985253a5ce45108647119e21fc4e7415582aa05c44c2415582aa294437381fb149600bc0d583fb147e194420285490662460c45388ad0f9a42e4afb828d119e0c7c494440582aa29440fd8a4b063a509446743fb83f6292c0a78a0f0a5e00bc018802d0c721d144e7929d0002149c84c8f2120021014a5b94a8835707ec525814f141e14bc2748a21035614dc4fa41ab8d8a00c4017862d0b1e214c41289cf0a4e1364973417183f6292c0a78a0f0a5e19143a5815514a21b9c0fd8a4b005e05c418f831d12521524136828d06621aa20b8c15514a207ec52581710a920c6c8e1892882e3233c0a78a0f0a6e27d40aa835d14a1053e0a7851d139d053e0aa8a5103f6292c0d589850a6205c44d6814f0f261e7486188490b0e29146788a3f08aa155a0a7c14f13ea0fec4e7414f83f6292c0d589850a6200ac016848d029e43da1fdc171135a05545288031005a135401a9507103905c60fd8a4b035626140aa8a51006200b42a189f50dde273c26a8035103a430c8ef8171147d06ae0aa8a510356291435389ad0dce0f942a681fb149600c4051802b005e273c2478823104a4894402888b266e0fec90a8a21089e11642e386dd0c7e43ec51f94e70d151a9e015803108a2161c8b383fa83571a9c3cc81aa829f04e40a746a783f6292c015802f0062489440283fb089e11642288a3f135a18e43338687139e177c99b8a20835700ac016815682ab07ec525802b006200b429d8a0f02aa2914a2589850a8e14844d6845107f606ac404448f806200b40ef80348357) (q (ReplayFast.packedGroup 6 0xfae10b83ea8413182c30b861309d60892030c6bf0412018413c406780ce01923dcc137292614023dbc2a70449001600288690649086610382190c3d1ecea85809c8f5f154ca4a45cf9c1a572476143b78ba2173c63a439b9da238640a28f60843b0edc1cd4209841208723d6c1451c2501de0518bc71ada366c6cc80771acd1e9e32484208f2f09cc143479184a6094453e4087810e3fda3c1c60f2c911b46368816683ef09440fb478186663e5a314c6250c525be23bbc67117661154b704041808200fc794430b86161afa3b2ceb11d8a057c7284713807e1d9235ccc210d72398c0af8f248487090c389477385fe1afa388c1b303723e1a121c0c50e2102b6121878301591d96020803d1cb9070602481c100e91d4e7468f6b02b23cf2253c4a71f7d1cee39d8eb48b3b01142ce473b9d62056472847278e761c9a1fbc3f71ce51cee06180bf1bd51c9e70980bb1ce518fe37c863e87ef0fdc7db4713a74a4e7c7434711817a39ca385c40f298d1c2606e810e8b0700fc2c146fb8242046479b405580620152374c6e9203606cc7f746e9836a06e47f446e3a01606b480e46d1831a116422a8c448d8f39b47a981591e591ae6610815d02b6396a354c53b02d90fc635483f11c9a0fbc71f43f187e20fcc84c46a9a126391c1fa90aa8d4f3a3421490348d47328c1288b308d4321bcb8146999fba051c769468b83ae18cc35182f48d0b094c5414643800215e438193d080231bd40084595863a4642132c13301ae0992275c00115390e2e08e84b309d5048e09081231d81062608f828b031101de1d08355085201dc1c587fb0f01120606c868507861202101c17b22a601241df85972282080c2ca94d48c8304d427d462f8e5a2a1a053c26d0d9e029a311c00125d907de19681f68bcf1474ba793271695179648f90e926f916b67398f8f04663e622d2c45115750c3e22c830e89db0eb4276459d819601d22c7c6512d911636290813d042515463bf8842838b01240e28074893304f4a4596a0885734a4a1843118da21b545e4430f88a62ada02bc05717e6306202bc05717c211545ed41ff9ed63df43398f8283933e847c4828b1d89021e785828b20890036006830f15cd003604381c9153e00341818311152a00043a481ff0a5e2b5a188cac101f60a140e48a9f010e00341818139287900360ff8ad703922a7c043832b001a2ba4466830f15ce14bc29c85a115720c6c8e28a95115a42e454495d904a20d2c57182e106210c3e1878ac087d31bbc3aa41ff958207fc573830fa45a0c3a0ffc51d03fe2ab429880870656003457492e9159a150c2a88ab915c65b74188ccf115c907fe28c80870656003457492e9159a07fc45584fd220e163a187ca89001a479c5744087810e2a7c0e4c00d15d204f48808a88810f188c0e48ae5061e2b9c56080870a3a149c18840878dae0034574808715ae4ba45668bd925310c46556953115ad0c3e0e48ae50e660c3c54a83291582568c77e430fa81e4f7c1c041c9801a2ba437381c915ce188c544865f09562b020e4ca8903920c6c54a82e1001a2ba437383351e9e4d220e4c00d15d21b9c13d830f06222a2419a9349115a42e40e490e515290e069ec9141091d07fe00685e515d1021e2979080801b2a240068ae5010e2a7c1a0945723e62b8c13085ed0bce2b82043c3e9010e2b9c544800d15ca151c2a28ab9159a07fc17dd0e32cf907fe375880d11064c1cba88aad2d5a2a52043c53b15ae003457286c3010e20fc291855509ba2b02043d1d50b19003654486ff001a2b8433491f326ae0cac54f808715ce07fc21581f315c5021e0068ae10cd24d5c54f91f3151216b457182510c5d00362ce8ae328ae2a7c2d68ae71f7a0cac3328a890dfe0bec0439023085646fc006931f04be2a5474880d107021f2c05585170c622ae4af08aac8857000454a8ac10702146c1f4c53b15ad021e2d68ae706562a244668247010e3ecc1f48001152a2b041c087cb0a3618848a38ad687d346fc1f44087848e372454482e7057a2a5480687cb0466188474880870d190fa61238dc903b6196c39287231f660f14a6b85c729ea04d47a18e3500ea035c064906b0d1a3a44310842b02b208cc1f486a109310bee2ce8ae328ae2a7c2d68326801b000417387230b8e4cfc13985a50c8215f46e18195001a0bec24746418cb6535c8a282d9159a066c8bc917d1565167654482510c5e167231fc00105ce1c8a317c341153e57bc544459d95121bfc2ce862386662a222f3c5cf04a240fa17cc1db06760be22f2d1c523724dc464a8ab915c22b948c78ae28b7b09b417a45ad99e214bc0b6813d0a123d8a2abc557112a1cea2ced23915c609844a245518b3a14742ab883d218615422cec4550b1f150c55c458d8a461ce22a8d1e7151112aeb6c96a2891f09cc173828687fb1b1c2a843fb8de648e48f98a170e45074603892f68397072c0e882868797592c5244393a99a53f21c2c0c929590dc62bb86d90d7d0bee26280e285231bd42ec86d90e45004636b85dd1f6a5194b2592450e420f0409b8010847b197c5ac918f2d8d07fe0ed865504a2189411e87db11365bf434c8756837f06fcb1e41fb8cc618e430f41f7869a228443941ab813e028400d934e805700ac0178031005a3b7c6fa84151db505c6379872482ab177c263414f9c02) (ReplayFast.packedGroup 6 0x1f7418f879b257111d637b806109a61234026816d0f7e107c4518cf919ba148c23a48a382da228cb658bbe91473b4c451851b19d5228e07d8bd0914301842698d3d1ac633ec5ba8cea911b03ec39d488b803a572a444d3971c9913166008ceb1831130e292851b18e50c8e2ef95430015056e19e8c3480c301840ad94691b4d056e2a18545098a130c030804d28d2056c10a85f082b701840ad84c509860134338888906450a660e38298911351a44cd8888898b056c03087eb098a1424445831d23f60d0c35c488b8ce20982444c7ff0be1221e74f95c28fe30bfc1a14033808a00ca0adc54302b51dce3b9832482b7018424687f1042a51a40ad84c50986013444385350be1221e10a82172cf21424440d1fb18611fc6030867106520c9c19186f7083d0c8e2f794d9226a140a041c0830646115462447bf871a0c920adc67100c20f042a187f080c301840ad8add14a9056e0308671126e2a4c3df408388b20c8a030c16d00c1019e033808302b6057473040839cce057c79340679d323d140ac8f7280c3019c284806080cf019c44080832ac204ac429488180ce0f1404188809107059c04a8c4c9103529440847cd891e0c82041c4c500ce1bdc38c80830f9a214ea018c308f9b01f443f408380c2214c37b80670e321f34408808310ff03cc0a183052c35214e2848c3080cf05b426280610a1219c43f4806718611fe6723814b1e391e2e9ef85f080cf1104429406180c2019c095887f25fa1e2a3d6c48d21ed019e033887f02da0184098878baac21fa2033c06100ce1eb2384c78b0e111eb60b694d90f5a4f342f847ad8a861fe2033c06102da21fca6c848d0a8643dc1eb92710986019c1e287e880cf05b4440850300ce04dc3d3881d0f5a129a440c671253a58343f4487f80c219c42a189e690fb42047a5815f1d59068e19b81a287170e941c540118c72004243cc11927fd20d60678834903b03c440e470982321c2238fc71f29e107ee2bc81fa90ef1ad4026486d8e02221a3fdc02d25e51f36098914884571964115469782821a5a191ccb308a631ca16acf9705aa39aa030c6f700c252c43b6804c80c3082419180610dee12f42628543278a30c43e693cd00d61fec43647cd86461f34436c86d0e321fa2436c6bf01e62072264d403047108260b685f080c313c4338820910ee018400083250652079436c84f10ce2150c242847d0c9208942648cfc80c313c433880610413150c9f640618ce2150c23e886d10ee1bdc2788671090a0164030961b07ae56aa030c327072a12341eb95170412018243bc6711336150c23e404f8666013a1c0c3430701099ea66826690e70c7c3fb48718d5a3922436cea30845219e78b8f79028a3902432c0d70909216618187b280c7018c7cf4853819a2712428cdff02963ac2427cdeb02963942425c0010649099e133912090173c340a38f72900f201c404814b10151c463888f85036a3e4a41fc33506622c321dbc3b7107d03b612882531509036e06d80ec883b3b0c20e8fae9093099cad848439cae37c40a28e64904f051c413417f803a05fc451484192c63f7241fcc7f18f120d6a3e93f883ff201c405814903fd20ae35882d88f670c9c192821b050d1eb610d8287095d031605f80c51d191d6e4048807028e07fa1cac395064915f631295350ead0fee7c08f21028a3932185cf5b0f5a3b2a076d47900e901de03b94b101d90a563ad86be80ef14ec03b84f884471d7418540778a7619c403b91090a8e271203bc0ed052a4424a88829501da1bcc03b87190ce20f1427d893701e644249f582230ebe453c01a42238a1201f438c871f0de61d841fd850f0a22182c30b837122e6207411185970f650a560768077078a190428485f084fb0a04013407781da1424884857d07ae03b403b807d02da1bcca6587cd0a1e151c9e2827d0db2129c3af829500fa1eccaf88e9e852b5654a88427d852a1c8c079827d026e009c91584fa903b01f418281428afb03b4415807782da03b403b85090b9d01de41a80ed060605b428785470a12442493880770dae00042574077a2124fac3798723026e13ec2ed92a3103a15f43068a552af25ce419381ef00ed20d60b680ed2996151c94384a6905744249e6441d828e3d4a1eac41d0c8a4a7421083d506ed03b629d80ed0ce244244e2844129920f043208c3084cf1924106861e81db13e49f586712212099c9178547016a30c407681a08d331a647b1482782963812412c1451c69208e8558f1d028e3df240ed4e10e451d2636b874890373a9c7be81591e9104360868f808f7b1ef47ea480d9ec63cec0ad8fbe901738b472786731c8d20267798f230ce63c72058c0b11861201e8558803a07a19cc85a47bd8f7a3b2a3ffc2152b8903b63f48da701d9090612882408ff719c42bc8577140e29523fcc5f1278a30c2019c0cb006517c64a58fdc84733cd473981591eb5019e3388329064e590420f82750af229540e585f080cb019c032823920491fd618983268fe73c6c72281451ef51fa68968f9e85330a6495a47e59e72057c73b47e39f6e3cd40ad8f5a896f184425b47cd9d461f2e30686190835108e306861908451f1e1818326847308e480242af84e60aba3dec1471eb513ae06386b8877b0ef4aa0407380e613aa021c043007e3cca27fc06d00d213fa275c06f09fd)))) (q (q (ReplayFast.packedGroup 6 0x274420488d8dde2232450c31d0edd20262948808912b0cc48ab91cc911b4d246e39668842308449bf482983b62c0a404c6ef10510be607d8808842343a417c41e981a208445b140ad83d20a040c0403d807a02b243fc27b28b920f630786150d0d20ae35b87228feb1abc35a87228f6f20ac28a4005800a1edc3fa482b8c1e18541eb95c6900b1bec7664201835e06e480441c5877208040e245e38c12145226dc4db0bc5200603880690909178e62584dd18c517862f185e100e905767dc8f5d02ba39d207ad3fb061207ac07a80268fe3035c88f47eb8df213ca3f2c6f910561c923e6c71b0e2e1afa26dc4db09aa3152301cf631cf205747df417782ee180a3e0c7e51f750c3e555830f15b11efe39487250db250ca39ace0d02923d4a396cce122325122316d50d18e2149c670417782ee127424f8efe8947128c78f40d981b218b22e6c0d30b9a555a316c2310432173696984128b3b42c47a584b32145164632296788b1f1aaca8a418f8b22063c8d6458d8a4614745a6455b8a46147467c455181a64f320ebc06d2e45020e04181d68a3f3ee47dd854f1f6d13ce00093d089e31b3436586cf1751135e3619350899f09b4b5242d185a2335c26d84d519fd13160418d3c8977148463242f585ea3f7223fc13d182911d6177858e8807002c39043f588ee11c403a43a180e25c220f1c1e3004d0c8e1a1804f1f510bd67ed854f1fad0a662f48322846f083473e84070c3d0816209868c83af32242288cc68393198c03091ce82b7028c1fa83ef1ad104de309860d0b9a1a1a04dc27b05ae04dca4a94930b0a1cd2030c3c507821a3a019c0a307560e846e94009979a13cc37b84f10012026c0ad86d7009a018467880330fd6072494c88ae839333c418f82f7008e271c4918509111901860ad800900c20c74130406182b6026c03086f70dae586c135804d001230640eb831f041e51a45b08545177e337436a80fb099e0b7c196961b0fe207220ebc1d70a8a34f20ebcc1915b2075c12383312bfe0bd20adc48d0136002427986f709e211d42a2815b083e51a4102825b108a0bdc2ce88fb009a271c49189a701562002102c5450532056e27884f30012026c23a8327041e0bdc47d800f143a08dc50f90d71419026e0ad84bb0806056c00484f30dee13c4246841f098601642a2809b0a86005c23f867f21ee0c1c898409b89e213cc00484030dee056c246841f0986004c04d80190a6a0ca41eb8205041e5654341800f1d3e4c82261c2f70651100e0ad840309771b5c94c440382b6002437b80610806085402694690eb217c2201c15b05331bdc246841f0651056e2a2800909e61bdc278815b0f7e1b5c67880330fd60a6412d825d05ee0d0ca6e804710fe1ae214cc0090f7e1bdc36b804d2c360a643e642f784b6097403a415b8012091c03084030012056ca3486f7009a1b5c03084d32c360bdc1c692650aa23b4a17bc26b186e0cbc17b87f10a3a32242988fba82b70024123806102b6100e67d8c01066e121a0adc0610012091c0ad84d30805056e6b18c3502b6121e3bf91d08807146c45093b1098a1dfc44940098a8a100c37b86d7091a32ec2a18009068630b46038c9d0fae2d3a201c009091a163437b84d30f7e107c2018ce319c244645d386cf0e6e37cc4498cdb2186463c9d18c9288071bdc246841f0652211424383370806148c45944ab8a464c3a201c3371936100c9d188ab169a13f43d180ab15a5121e6808bb116ea22542aa44039936315c9d1845116dd0ef6318851f08a2155a004c48d00121b5ca23823d868608b602792be801312342c686f7047a12ac2a18009083e08b41de83372d46224c86193a3237232ac2608d52877b31c45e1853502da0134293855a845b00242558543047a16346a18cb318e61cb436684c30c620f2439e889b112620141de84c11aa634dc5dd853502da2d9ca938f9d045a5972004c4ab0a8608f4246858d00120cdc20188b917de310c31885b71665100e37b8c71183a32c45b283c90cba076c05584031a6a15d48dc84d7114a18b48718d2d107a5bf2201c7df1aa6066c1be82450f8210d2004c4ab0a8608f46a18cb318e6307c36684c30c620cbc201873d112600245b343bd98e60ef445b9227089e121c69744ab847a12342c686f722da12ec3df841f009a0ca49c495950cc60cdc45a84ab117348b49d144ab99561bb425548b582da107c6588bc316ca03ec45c483d84d60dc225dc58d22da08f424686f7196612ec20f8bc502da01345b380fb117512ee11e858d22da32cc60f87d716cd08f62c684d3096212ec2a18337116a22f441e90c327461de48e6823d197d22f626996e6916b0cdc45a44bb917a2dd425d48bd8b1a1efc37b848d09a645b45ba816d19d6013420f8ccd13762dfc45dc333117302ac7628e5105fe497ca03868e916f183c30a868c916b146c459c55509fa4d6a458c6cf174d225644a930e915f0e3419048a3865a5bf22c7c2ed00e9163623a86d725321bdc23a86d72c3609ac932858d009a0184269816d0b1e306466e8c6d066204f42938213291a2b6407d831f177d163e769838d0aa30e5428b858f01f61544600458f970e2e5c19885431742163c22892f48fbb1fdc618458d8dee11d436b80611a7a1234932961b191209ac17b8cbb186d0bde67d851d065e163409e82f715e6) (ReplayFast.packedGroup 6 0x19bc13f839085ab111c1d191e90ef61e1c3d58ed32e6a06247c54271805e08e4a01816d025208142088329042a02640f28419002e0f7c347848d0bc230c2102c535025308e400b940302da1a6404dd10f1861005e11c8017005e1d9c0b683032e760c74a88949500c5005e284876702da08e4017940306065cec00b84a700c604a416a4017847200bc04d846d0652087c183816d002e0bd421c8167012a105c3268270802f08e40178017065211b404c821f0436103c16e84850a960f0c2d1409b84725cec017830302da532c03187b90e0a026a00bc02f08da0c1c11c8329043e5cec181816d00fa081433286630a1e0f7c2d580170d1e10e41df86d106de164c25c46d1a99e018a2d5c239005e5cec1838329043e11b4102866507be086c207867b0b4758dc01783ed253111b611c93cd292a5cec017830302da018a21cc51108350b562a2936284e31cb44b44239979a0b5411c910f02da20340b68fb304e200bc180816d0472443c16a884118621d0c156891284e30b5411c816d108200bc887816d18620ca4489844b236e14d211cc2d5047102de05b827108da02ba1efc3df0a950ce6333861f08721a3216ac50905a90b7621c843f2d510b560b68208846f0b4ca3781a6841352142f8415d82ba46ec0af88510f8105764278e76805f08240178766810f0d0c031402f846e00bc88783250e8252442829627020e04148ac80870dfe2462043c06f0a8e0d0c459402f846e0c9429883252922191c11b802f05aa0b74a01821b042a1d04043816d0a0e238419c86690ebe151427c83a10fd224540ae43a1845e17b404e85a3003e579219cc16d0686180a16ec411122d07b648286d0805f0c9416a9403041a086c10a8671046e52440f7816d0a0e14c48ed88e10cca0d0c2a582dd048607b47cf8fbf05523f5c769802f1fb63e2c73c83ad024206cc2d541ed842a0c949469309196e07b216ec34302da39f4a49806285ab021c11cc16d102108de1928647010e05b41ca929d0d5e08e48878d29020e0414038802306ee08da11cc08702da1a6211bc069123a43dc92683dd07420bd444191771ce20fbc11c4087810e08261908766810f52140b68fb3046e0c94a488511111614240b68395253a1aac3588209006a085410d940311c203ac45a85450a8e1d7c33484f905ba0bd419c88e7010e0b540e1890685bb034c40082dc810f17b40b3833911ca02543678ce5010d22d6104803501d6500c0b683998686129a11bc511064a5244323888b0a1257c41ca86ab041200d403e8215041a2384075890903f6199411b854b06860e6498488b484131424104491da1e61d1248bc0d3122e10fcae3491ba806180a48cc7050a95245e208847c8673059c04a88e706722fea48ac18d26de1b3a489c0b72e5602d2488c68f27e61a32432c43f10c9243e00e8192904f209c6fb81491d6d23c6346868f0f6f198c2f945e1808e0b1c08885e087473f5c47883a284c71db43db404191c63f5c0208e1b1e76046c131490d8af20f749c9490b81ca00d2484d24122da0272483cf8d046639ba0bfc17f034d2416170877692070c0c1904901805a00c478a43cd8dee13bc9a143978dee1b5c1e680090e4907b624488b703f607b211bc90101a60ed41cb823692031a3c34683b9072f198c1cb45b5834a16d247fd0551df6052c71745e18bc20fb247dc8fb20e123f60f292d291f738d40a58f0691f33dc4783814720e123d608d8c9091e71bdca9784d083eb3fd481281f51c6d1226308848891e30e941d4908a8b6b16d457648ef9d8e051c7ab48ed820e041403494f28727034c1c941ed8e0a07b21d1c3a70746421a470c20d043e187a402ce3311c23dba39ac7351f5d1bee7aa81471d8910f63238645276900be016802f1d750336066843c875f1bec402811d1d610eae1d788ed214e0eac84641c5838a16d411748e391c63f4c1d48fc291c70eb41d38fc4875f0eb41d74123824623ba21ec43d11c523be7d2811f1d990ebe1d383af212923b61d483b1212105fe0bd817e91d745640838d2921c2589a262c5b10cdd020e04184c491cf059c04a8b4291cb2f3c0b347918f222a5a3bbc7771765238e1da84848eef15343bb933291c305147824849880e212246fc12d29a5237619588b88977148c25d46a18dce0b8413683311a1a4f822fed17b0bfa1a8246dc5210a3a312a46cc8d91882116465148d988aa4e1a46bc1451efd0046331801091ab5214082849521ed234e22896f091a314742908c588b0b027c05095570ffe41a400f801d00da01ac3478663294617ca16ec2dd05ae524c2c248cf84922b3a464c63503aa23221e8c33507a1054e9a483e7114a054c006465389ea194a466c83920963272210c4730c761082465cb5b18ce59a456a485590aa4de49b28ab0919350dcb3444cf8dde0cc49bf84cf114922c636b88b0918f1364b0c47c380021f0a462d3df1021230e71c908102963c32120c1db065a09023e1c4750e490cee2c387c326f1084619d821091830e1c93748bf8df24cfc0269278917b19acadd48bb8d6e1c9245cc27b10d100de1298036899f122c267422b870e08aa274c5c709d122c61ca87488d9f025466e462f8d9e18ba133c6cd116108de3b1863d042a099c11b88b6916b07b40d3916504e60b72459d41305a507260e4868c899f1b5426748af8036)) (q (ReplayFast.packedGroup 6 0x37c07e4115822a07b219cc00725310b7600394468563001c2859330853b1ac445d422587720d7a08ac1151f66001c305860f11c2192c36c8327042f001c2829446822b141c08a4205a38a46e49be8ca083fb47149be8c40822b3ecc29d85370a7215340c481150bb219ba08ac7ff0a12031c08a85b10b660aa41218707074630c40dd8123013624047ed9735241506ee003871b01dd0456063892714b2045404e4189800e2384b334115803604520adc32b0c0504de2b3886481470f341cb404b8a621642024c6af03f900ee05f849a806706d40c44031867a1792003c031000e0ac46d340079b4e15942a68031000e056a018cbcd0062369c1e180a306c61f2c2b7847306dd00c620b8da70146184c30680330ade00c43438391076d00ce1e188710786369c30c876d01d200ec9e38567044a23ea018c29d0af215dc2f68da70ade0f1409b4007853a081402580470a9a0f0c05185770d5a30ac10b800708e6106416e8b57006214941b5933b147100c600a8013053a15dc34089e10b962732003c21707860a74102804b0092011c05183630d66184c1a3840f084606ec00383db144a12746d883ca800f00cc00380a30062377c6c283391ba5085e615829d040a012c0248047078615e46f28db31ba20eec10b415b8786028c1b187cb053a08140258033008e001c024803118560b741dd841902b60fbc0dd8dd71b9a0ce46c044198096011c14e820518560b745ab80490af226544c4841909b236c21dbc29d29020a742bc8577076e31dc5ff8c7c88330a742bb8579290d102e627887b18a10dbe051841706de0a7420544178786379a1a3c04700960a741028c2b05ba2d5c2bb840f144a0d1c519440f98560a74102804b008e15dc2bc89fb1456290c5ff8b568787369c1e1816c881752041edc29d0aee15e460583da878715846d342258d760c9c192822501aa28648978286844b186c306822507850f6e14e85770af2305a1e1c29d0c2615dc30685790d1a17b452a8dc503190e461f78dda86df12746f14339893a160a004c4ef00110b76051857712f6270c1b589f285ab002427d42d1a39a197c3aa86ef0ef22d4a14ecda705a205b2112c29d04490b466d38565249e1ab435987250266159c309860d225e41443468a92852b10f43a6403581d600d213fc0610a0109c631c8746847303947d942178b4e27da072c16d01c9081602f805d0f4103966d380e48403392c46b8f1e81cb05b407241d1907e2cb41968bea8303199448841298e0608ba072c01703a2039443981290302081442040e5802e0744b5681290a8a06040728201013e028400d8069022b04546184201830220449ef8c3083a304a40c080e526aa0c9a094c129071a005a094c1d10302039400b80010a965ab409487430a0a080427993df01de1adc1438811013e1ffc0509667003e007403f833900da01ac335946d0329080600b818103a20c6c100420f8cce1104a9c868c83a3005c07283270002083c0e885051e2105d60ba8f90841f074400b80e5064e09d40c080010a0a1afc372821727be5a1c107854b01ca30c4406844b060244c411c8fdb0eb22af4a1282d08473059c04a8abf19c65094367421783a214140728181002e000440887f718620b1c301420f8a6a07460728181039f1a641078840825304a434c4181802e0e340728217058a005c14d829f0002073c0e885090a1e4cec35f85ef030107460e7821727be08e20e7c0e5042e0b1403495112962005c000854b0a12073c18d96ad0e8a4a74af8863906f207441f882f51105073e10b82c5002e0a7c07283270f8e09c40e785ef00c509c60728327060e1f1c10b8511058a52c400b829f04e20bd40e8868300c509c60b3809512d2338488c862d066e135a11cc0e50f8e005c10b829f0a8e018c3b884a6842f142410b80e5002e00042f887f72e76018c07784a6842f039400b87c72d5a143c88b85f0841f4f7c3ee41738cfa50ba094c1ab108103960b680e5041e04a2072c0e5002e0c6418f8173042e005c07283190686246a10bc509002e0c7c0728319025205ce067904302e604b413987b282530394094821727be214a10bc0170252039418c890a8253039400b831f0d3201f418c80010286500c40e80eb01e61ecc16084a681cb0394094820f802e0816282855281cb05b410282170252005c18c80010be20a6c42080e50112143c14a420582da210400b81290be20a6c14f80010a1e1afc0c0c75d00c504a60b68017063204a40c093df04030d0c4064129825207b62848810825307b41078017025245449d7812d0f2d04a600b8319108204a42f841ed82da005c18f81810632204490480868303142400b816d0be20c64094d75f0f160e6200bcbcd0ece00bc015831d047223b401580170e82499411c802f00560c7400b8c1102da04a47eb87431b5e1ffc050809f00da01aca4a801d003607ac7d381ed07b617d43f4875882531d0493287410e86161200bc16d002e1a62015c16d00563eca04dc2010dc500ae015801726aa00ba015c017005e22e400b816d0472500c04d816d0472005ca01802b011b0afc618402b805e005c11c8329042a05b40948205082209c417f94030486102c8c3808d043607943888505002e3e9c0948517005608e4a0182a908221054618804705960b1c65b818107da048c2bf82d50a96) (q (ReplayFast.packedGroup 6 0x81600394e083fb001c8a641ed800e45220e1c007197506c600385528357001ca04419d800e4ff20bac007280d055e003841281cf001c0734153800e461a094c00722890456003913a8203001c30f40b7800e1afa002c52d000902c62549420811b18eca324043866e4eac1a64041800e199c308861d0201001629d80048053001c3f540058162010401485090a7200141a1804f2b9e02340fe8007000209cc07783a0800b4f7c02196cd0c7a0d0c35c80c7033a4b5405a91fb053601a40024029816201042848505005202dc7b4804302520a7c1f685930d1d02de05b8001077102de282850904f604a408a80430c6e02dca808687054e185c18a40b7800e4f7c1df8373003e02dc618411586f20dec0118c2e808704140838023022900a60038505008202c4a2394e71aa61c1c01485390a12153435580010db21efc1dc837928660dec8ac836f003e00943478405073e0ebc02181c323f653b43938c6f1c120e6c0d890bf1e62540c0ac8f588203083c22640b1808202c408085090a0a3ecc425812882031d642848505020102c602094e727be14dc2848153252a3d8c09e80b11819054e29c85090a6e539c7e693df008615343ac81530e0e3f6c7d98fd11e7622041ce8b69023a0e2c7cf9433052220dc12b8255005247a208ac07106e502c69ef85390a1202c41d14101822a0d8a058c3bf06e6007c011810100d202c20a9c1ed07450456a1985930251021e0038222808314ec0204079a6f24d1c9b28c54808314dc04380790a2e142428285390a0e010406fc343009e3efa020c007008218f47b4913b0c9a198c06f811502a65d741a382e12e6a2eba0a9d449067618c40ab4115822a2dec6458d231992356419b83c926fa02ac1c3973e822b05e419b939d0409037e08a80df02a50456666811516fe26ec0558ecd122639d206fd379113e3f6c1a390b9058e037c19590e482a72df467f8ccb1aca32346928d5b235e02ac1e483872e7a226a020c23f02a60b3c1dc80070dce5b1c1428001083e0cdc8678fb302525d747df81b927be06ac15382cd008205d47c542cf95ea2dec645888d1a45054e0a988550487518444941538772054c18986110c2e4b5483488c50d71054e003841f0dca00041678fb3025200040d582a7190a054c4408957151508fe11f8ccd191e2be408a8b7f079236846ce8661119108fe1dc8001047e0c4c96a86b927be04a211fc007083e000416786431f6604a400082a7190a08fc44d87b511021a3c9f39295119508fe96b823f001a18d463d423f8e7a4b5c3618d4e80f314dc03c823e833b031c96a91fb1a0501e603c808705a2001c28487070c7a51940148507227619340f2933f0a7214142a6944704f621a418a832b033a45641b7871b057a0ebc1d584050d1e02d43ff871307363824637872703620f2c905419d800e489c338872902e606746478c5718ca311c640923b2306122c460419d8e524f9c2e383232476460c45488ab244a216c3d183bb0b52204cb8f819b033a1f94084910f109a0594091824308c616b21ddccf324263512191cd271aa235746808ccd06d60e1c7e042d1a67e0ee203cc08700f208fe99f81fd864a0c8a03cc0070a0e14e428492270ce2153428b933f077207bc31e913b28ca193413d8869065608fc27880790e72224c86181fc82af30fc5918809188101e66248c67190631ec5ce8c59165a0e1c96b80fb0156238c44d8893113a144c3cf879b086610d40b1815700f24d9a11fc517244e142499f84f1077218f4a32827b0c621cf444990c310d20cac16880070a2e489c2848539267e13c41dc81e50a0e18f489d946504f60c54318873d1136216c289864d07760f241e1823f0b8e1ca4202868f22b202d43ff8c6f06de0f2e39d84a11ce108fe11f8d150ed6351a1e1ccd719ea4ce45a743bb8c6232746548cb9174a122c40a43b986523eca1dbc65d0cae2cda1cbc65108ae50821c8c303094d021e1c88087072e0edc2848007031a4f7c406960b25050ede043839107474f7c2848539073b22043f443978722021cb2f83d9020d0e461c8839700020e721d0c7b3055d0e76284850502510e5e7d9875906490e4604383638a120d8a1b7c2bf11710d8e3f4829f9f661ffc408408d89d6573a043c08d06c60dbc28385390a7614142848007068e00047d9829b0d7e001c14f832725e217b42d783eb010d0dbe29c85370a7607b600385050a124f7c2e38517068e107c7b48fdb101a0dbc08a81ed0eb10dbe372851706561d5445291d510aa09845468f9e86c7023429c933f0a120d1e9ef8107020a01a400d80b0854b001c38b82a483db215444d8899107620e40f695df156a2bdc564839d15a907b60f68b4e858f2ec45dc8bd683db2df48938b5a8253001c40880df018e0b1c61841159aca573468040df90223efc063815a811b045429d85390a0e141428485171f6620443ff808d064e0c9410f821b0002190c1d0408d800e2044046841f1ed204a4050408d800e20447d9832911c223747d988110652086c06382a91f3e090c48085c71f7e07b404681231f4e1c4426283a30eea1e1406f8bd7031a49442e18b7c83db3efc3268fb310220ca410d8f9f018e090c8e688a523aa023438880071f4e048c1548fb3120219bc26285af07461dcc3ba86c10f0a1ce492880df82463b4c17097351ec6) (ReplayFast.packedGroup 6 0x20f4210863b083603442e081c72a9a0ddc00f9470812b059c04a802a83ab039c2154189a3c60e72017d463209500ae0c48ce3005e2fec5a1802b157e09241a0945704c20752015c18919c600bc5fd92e5168600bc5fd8ce100562afc1338eef174e07e42708cdc83f3062467182671f7a07e444f90b902ce00ac55f802f17f6099c7778ba705c259cc5a142678312338c017834117f507e60158abf19c200bc5fd8267079e40b466c402b805607bc1308b4304924f720eacb4302da1e02015c02b005e2fec0c4919319c500ae0c48ce319c22d0c12481d5005e2fec88c81670f76226c3da81f9030609ec37f802b01ca0aaa133d11904ce1cda0c4c431031200bc5fd863b05e63384298862319e22e9c8e1816685e72d0c19f802f17f644641f383e9157e22948ea8737205a099c1e78cd8831300bc5fd82f307ba10c433382a7189a2afc0498b43067e00bc5fd816d04920f9c1f68ce10c72062408083011c1d10c666e958516850bce6268b430cbe324c05583c905e63374229833b8862144c61242f396860cfc3a7802f17f644641798ba7000209d419d8ce10c5a135c0b3844d0a950cee0178bfb0636139412042f3989a324c1e48b4301560cfc32f872f005e2fec88c828505e6338419d88a90a2610d41be845b19b615d48ee8abf26d6005a22dc2851aa6005a19dcb43067e4d248dc86e719b600440b342f3989a0f245a1865f2a1a129419d889b1126059c28990c3086a46e41be8d5319b500be0178ba72abe338c19e82f319ba50a464a8ce1115a2b2c85c95f7157d115e0d8933f097a01da179c2f308ae338c22d89c70d861b2c0b3859b19b104c609881bf091d116e5a182f322325a0439b4457a8520bca1adc009267d0bce0178ba719c20bcc2208cf085e700bc5d3800101ca09c2120c16d047100be0178ce3066258a48da88ad07d100be1798cdd04da00bc67093db0482224a179c28505e6115c22d835b08ae00bc67186a102cd116e5a18457005e338c198826d0cbe228c8da88ad08c64df422d8cce88c72c140b3445b8c72271c36b801109ca1bdc0518cdb00121bb439083690bd2324c92085d688af338488c915b112609b4120c48311462d0a017c241050a0bcc01742418482151c6494241ac521f6c3989119289631341e4824119ba004466d961d03b62d0a120d6290fb645845a180ab0481113637b82d087d34714649854307d2333a1e8c25304a22a0212acacb04c1092e5c790cd18a9047e08f804318ca14bc0218c6504aa2e44000933b0495095612a8c6707a2470c63143d184aa319c0218c65023e2c9c2978cf12b0a31821adc32109c90cb629788b084973184593804318ca2b2c554824b04aa319c130902307a20c6c1a140438086319c12ac53b023d074e36186e72dad010e23f8bdf04f6074c19b825518ba0a246318043275643945c883cf0af50a2637c922706e2492c1ad8ef884ab0cdc23f8bdf03a640b4449889f218642e49d1834d18820a9c2bd41d398c2074c3498757113e42e4b1d8b2683a7312c36683372dad068e19e877f02d6224c45290ec823f0cb4631811f18ce1134593411f823e2aa45938151866e0a248f3411f82da0cb463181d308ae4dac29a403d866e325445690b911561e8c452879521c6068c22a845b027a59f4b3284870696058c0a88255023e00f222bc33708ae1b5c6788c61192a229445690e3217257dc55493d50ede2e4418e962917bd115e62d84bb1fb90cb6196845718cd0cb61968b2688af316c46d8c5b0dce1c1c26d85fa865b0cb40b6846c889b118c196c44d0d520cb2226c485089a0d0422b444d890a318c630865504a2316c2268c650d8615f49ac88d8889b0c6c5c8816d08991216630962b17bd11b611c8463a326074e0e98bde889b31841968c632d122f7cb538c60865b074c5ef8333092d074e1798463164e074c63084e5002211342368c5f18ce15ec376831f08922e420e9c6d704a2074c6338077267e05c45c882df2451074e32a8251065a074a236cb27065a004462f844d1806319a231cc6517be2c9c19681db0922312a22bd05d06662c9a226cb270a8e1f5c62043238c724a948c885332e2e1b7419183888883141401441e383ce078a054c2e70151063e257887e815309ec37c80010c7e02a4247839d0522063a21ec71d10fd10e60ba87e888671be4000839d281d10be2ae83ea815309ec37c800105ce02a41ce82d888472cb45ce8c7b2b1a2ad208ac63d0229107e1e78bb4883303bc392441784a21a121f5c52f07d5104e36e8703069d103e13680fb29191016197821287db3834ae28f9487d7157c002422b8de208aa1efc3371f7d001e003913282e7001c0b9402b800e00aa1c9c00707250f6e00383de87b3001cb5443cd800e23821e5c00711bd0f0e0039284877f001c45f43bb800e1f3206cc00701b1086600382188773001c2e643af800e476a1d5c00709e50e8e003882c8113001c04443a1800e4cc21cec00728090e6e0038848871b001c3d74203800e080a077c00701dd08c60038230855b001c156438b800e21da1b7c00707190136003804c86c7001c3b14323800e10ba189c00709710b46003961a8557001c15542cf800e589a166c0070d110b1e0039130854f001c422429f800e565212bc0072a7908fe003841e8447001ca6640f3800e03ca107c00729b5))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0cabd92de8087010c62c853b008631647de832b0022315c6a994e7244e313c0528bdd02d62e3c3159537164905ae6a986f50bba0004657872309824fac88482ef0bb502960218c591f7a0cac0088c571aa6539c9138c4f0d9617743318b25014a2a9c31e81152c9a5194430825d2bd9010e0088c571aa6539c9138c4f0c561b2c592865f02d61df4021416b82d62f74331834f154e04541e38b250cbe354c1be918f187e0db48f3434f8022315c59287df03360d3c08f958706de2e3a1a7c6ef111d05ae008841282ab05546298079069e313a0aac33119320d9419890e323aa05ac44b868b205a2e3c09c8aa7189e0f4caf3815525e20d646299613284111861988d0910d5106e328841a84cf0d943238b1918a61944234826718961bbc230831f02da3ec2133cc5306ca1b5c328813d04ce2252234c5c7164a0d942df863f171d104e5928c570b6e18943158c4f00f2314a1b2cc550dce2c942349348869f18ac2db8b2480f30cc403c88a5069e11d462b434f86620d948dc8c510e060d3c36080010db22e3c62a826d0dce180203cc33121c647542098c57112e05ac3458139171e2a9c1e995e702aa0f84b0980788827104c6288331237211a645290e308d111d620991b918a111a6b3e8b2488c32e3c136917e880b04f420241f585c20cbc9f19628816738dc83e80b303ea3a5c230907484fb0dbc2a5425784e60b42020c25708d2017402084b681cf039c9444013802609f213cc01304f10236009808c83c7004c0f1446d80261f0a132c01304c903d600980f488cb004c2f144038026100a231c01308e90fd600983f485ef004c17b445f8026130a06dc01301b50a36009828c8093004c024400b8026002a189c0130625061e009818688b7004c2cd443b80261a92218c0130d3910ae009869a8803004c34b42cd80260b321ffc0130cf10e4600987ee83d3004c304416f802617fa03ac0130bad0166009816e80a3004c2dc404780261682013c013004d01160098074802b23f49fa401380a200540098045008e0ffc0288fb300a20114023839100b1016e0f487c080b3016402d8169080104063328100883753044358cc288130cf48e24401808a011c61843ff828630c21f6c6f3268509f6078827d02850fa61308a8f00750f9e4678b5487a757e497843b387a60eca13cc00104f202da1d9c64902010b1e33282c6872b197c9be43898a324ba219dc65d01560cea1b6c0ab2e7d0d56102872485e708749f3872080830ecc020421185e62e2409e832302ce14ec29c8bd7174614dc5db8211160d0c8e2a6801685e70ffc5eb853b002d0b6e2b0842e85ab198c19142bb876a4fb2156c1b9037a19da042c08505590aae197805685331a543a2426784d611320d5c261007502261ec8088826300a428593d4825300043798fbd05ce09cc31f933f0bd206ac09482d9026213ea12dd4d90012442201dc03b1f3d07862d8844727cd047616a850281370024281403b82da00ec08e90390242026c779411d8aca3e7a01dcf9f0076159481c403b80763cf408e93df1de5047608e903d093e00ec79e81471ed63e7c40c85670a7a078481b951f0189078601d8f3d103212c409380eb023a40f42a68567099a14f481b951f0d4e117c1f283f304b5047608e90390ad63e7a08ec4d30ac20faa04dc09b00773e7c2b0856704ce40f42b2903900763bcc14c811d206640dc7b581e10576047c155840901d10aee1f283f3106a38b208ed037023a3dac084836d06aa1d4c81a94f905550a667b58299055705247164299896640d408494f90ea5099e13385991de5099e2b0803ba07a00ec06494031c5a54ac779814b0ac240f201dc14b1c5a00ec891425ba78e38b20f0c09b1f3e166408487530a7a303c0f041c588764aba04dd3df1e7901be1dd94de807700ec2b39036807701c4037854d024e3cf409a9039025a3bcc0998117019e3a3404d90350ea615849e3903d07ca00ea04dd0391de6026c24f9737207a10549e4409b875a0314016901d1e7a0aa411a8fed038a026c1f293cd0ea5071643c8285204644a410d890e81370eb480e87870f121fb48f487fd08ca026c0de84ed0ce240fc38381c4846b037416d828b2e6100ee24f803a843322a4453883b107219d4200870c83f3147419892e883d3596c8bb417fa0a21a3a046c5d7022223ca02fcd01237233ca02ec63b07a6199c8b68223043251c2028c05b00b205a200cc01900a2177c29683888033017423980190a5a15c200cc05f003201442ef8e9f0ab1017e028953108e601742f5805f000a1c6406897170df2177c29695c305760eac0e183951f650016002857080bf54c42fb85c10009017637c80510bd217ac239808d2a62033c02e88b700be170402480750bae1f0c1e58127053a0b5c3f2817f10b229b202fc52d00a2016c02e9717019e11cc14c95c280bb014433e80cf0bd6097c1eb821880a311cc31d96c5107a14b4210841b00a2017c00c837700ba1b64a7f405188e620f429684212a625b140fc863f00a21be4068863b0d0e185c0f881e90d62096c12f9513195a525c11a425bad8a11cc41e852d084203440fc825b0b8244bc39441e98e42194c391405d80b6017402f81e883f35b14239883d0a5a108431d841b0ae213dc27a81f900ba006474f81e9001d07e6b6284730a5a15c427b84f505ee) (ReplayFast.packedGroup 6 0xa261448e3520e209c40a48f70851309c47b881b51e86500c13ac1591d2109c62cc8fb2838b0714831426da55e45c486493cb0b7622f2101c8251ee106d60da8fb30b322064093949911f614dca4d41b59f664f7c7838f7111f220940678436835f41040da81af1fe506f62b688fa835f41040d781b9037a40348119073279e080a12ac3a50752419c1ab9062813709542b78135013509561e0856f0c81090e08c802d007e0e945b6423d8d6e0a6c1e142278dae10620fbc13d00ad07ce12187ba823b04d42b2811c83c715343b341ab800207cc0944191892a009a098c1ef04a9040e2b683ea81d730a494e8c3c800b34a4a4780048117575482840718ce206aa028c46d00e2100a01bc093006d00e6081808b000200e40288b130dd603ac58f853b159614bc99d8b2114fe509458d40eb80a22c4c58896a31126430c3e880ea8117022c075c53b1641022e0288b1300722bec170802f1621014602880eb161e022c2a6810380721c1c12040eb962200e429b8587114e20e437383fd05c20dbc57d408b8a722c52028c545164100e658e8051009e0d0c0458b0f01d608f40288b212a622c341718b1b192a114c31388a920fe20ec2af85632c2e4a7401c8b1681d70144590808b161e013c58f91c5114a475408180eb00322c345cf8b1081d72c3c8e288a523aa03aa081c08b161e0144590804f238a22948ea8b15163e4ec458840eb91ee2c6a045c0511642150c58986ef009e14e458a8755115a42e458882fd07124ba458f8b0d0a2e33c458d808b2bee29fa04bc2bd084901462a28b130a8e14ec5878b1500a22c6c22d8b171622135437e8b0d2896089c58f40518d52151403b853b162a2c4c7ed84d5162100c66a5851b2295008e08183d7011614cc32380232bd21654a8b402387ae022c081867107ca00c429980970046014409f80eb0132191cad780f30ace0e62079c4e31d3e0ddcad98570812f025c0288595028501461eb85330c8e4aa487a8051092a124c07995e882075d0404540f383c6025c10d802702fa19ba045c1912b1619c41f280311596191c0b680170a961b5c37c85312a2e12343d680f30626022c4008103009e04c20c8c191068507d69ef804d020e04142688071251d00f6337829e806300c401e8191863a5aea098d5172376025c21580b7092a050c051c6fb1f7500f629c823c80632b2c018831d0a7200f4596826d18e500f601880a52b160cac64a88ab09fa00f41508543023d00f629c8b9303ea0252018c0310c8e0d0c0e88fbf02da44bc58c9494806302940fb86d7006206443238131007a03ec36a85e70146047a01ec51d15fa0cd4974803d023e0ce45c041318df20c7c1c781311ed20d0a0fbc03115960c8a018c1910a7200c20fac6d703ea2f8453088a10a160e8a0fac1f7165100c6328864715962e4c0b680f71f66059c18e80a317c200c408f419184e206446468acb173a0b84820831d03ea2faa0c8c19118e509c65968acb173a09b418e81f717d509b65ce854d014a234407d826d17d607942ea827084db076c136849884e305b4769426797c618145ca425d97561a846004229a27e06fc11442578e0a0eaa0d5c4170355095612986710355092e45290e3123d03de19b84cb218a4392052c043164a094433881ab030e2f740528c59164a0cd407b8c570086092c26582548497061c5ee80f718ae0c740f28647014a316459283350086092c627934d04ab4dac62a424b915a42e40c38bdd014a31645928335008609441e78b8f04965d6c62a424b830e2f7407b936b18ad061e0528c59164a0cd4021825101ee315c328867106ca11a423081db083619dc553957f04ce313c2ec8c5123721f84452819b0da6438c2de8b8e81ef2c9402180f7171e4f6c44f90b9014a31641288335069903de1b780a518b2010c3288c4b0dde2c9412890ce814b010c07b854500ee029401584db2d5d02962a080f70a8a029207bc0430a8a01dc07b8c5707da0b7c0c38bdd008619c459282512aee00ec12a8b8e830f19c49b583d103550556217857081ef061c2a6873302da14d42918fdc814b010c03b8671187e14ec015847d08aa136c85440798156196c07b84350b8e181c988868e8087010c5928c5328ae2f742a387d7187d010e0218c51164a196c6298c590dda0cd403c8c5702aa460c5ee88ad217202945c7840b04f60a248728c54814b010c5928c5900f2315c0aa8bdd066a09d412580a5154d092e0218b2518b201e4628865b0dda0cd462b9183114a475462987bb08160a2462a40a5879e102a03ccb2518b20cd40218c5100f231541b28bdd2372229c41c80a5171e0b8480f928b154e193c62740a598b201e41b28bdd268a314a03ccc53164a31640218c510dda196c27280a5171e0c6c18f8bdd00f205ae37c933f009a0e02052c4e50c72029408f80a305be22442248aa7063a2f72052c03117ba4dac0a88aa68087314c0528b25049631640218c550dce05ac5c79349114e20e4bab85c700863154373934b10da30fa125c16b0a7e010c00b416b82d631640218c4b171e2c94a2b8bdd298a1f6441c824b030f14ec015416b971e010c8e18c54814b314c0528c570002010c99d827105b60392052c001014a1c0412b40a5808631543318c4b014a31641b28bdd0fa222948ea87bb154e18f40c340a5808614ec01584db18aa)) (q (ReplayFast.packedGroup 6 0x149c07d8b2b191e0a4c3e4839480c71ca400c851702ae15c423584810cf611ec99f8cf10a6e0d8c7d98063095e497c61880e30be1071e24f970a82af1be439287290bba00643df952f053a4cfc28b8cf10a6e159cb8a80050a7614e40ab8515116e4144093858f05b20cac0cd81e30a4e323c62384ad1901055e28b88190b1e12bc0bb400f8b16006400785df09ee13d42b18b8505ee071c31f815683c714ac29480a481b713d427b81e3051a0bdc31e81fd250e15942b1850f0d1e12240ba881d01b507f62b2855d09ee13d40f182f70d3201341c58715259a14520f1c55d19e213d427b81fd03c6109a0fec55d19e213dc29b81fc840707a411f41fd8e2a07b419380a90651078e31f845e83bf10ac05b41cb891612d4269849f093a3c641368f14836b0ed42f4868e835f1bcc36441a98c8a01b42379121003e06a411140f3abe20f5caf4409f81e62104079800d0b2a027a0d4c00d253a221c0d740f38b2a003407995112b6201b40348c9f035d03ce0068208809701ac00680a511aa012c2f8800d00d602944cd80170a7619143a286af21ee1d2c07995b108e60c74011818d04ba33ea079c06b014a19143a286af21ee01f4025800d1336005c29b874b253a06bc27184ff1d3e448418e95f08097003403580a51336005c32287450d5e43dc3a5929d0352012c067973b24b2544c8cf951701e50416429884080d70f940358647020a06d49e380cf013a020448e41b580d6191cb9c800d002e003403586472e721d140da81af020a1abc1f2853709fe4f3413141b580d6191c3a58105041a0f942a883930c2a24720d7c571002d05ae1b58367271d041608283e5253a05ac2f8410587ca0034a479485020e041403488ae813f23b434c4021a53a33c431c802081270034694857080d70f940358093035e027c56f8698813f00344768e1a80d701ac29383e5001a027c9da81b502da5ccc29d8ac9066e00fc48188c2836b027c006948507ca027c9da894b00d5027e03583e5001a4a740d788412aae0284476809f0f7a01b400f83ef06ea23ba0d7c3e5253a4e5c0b541a98ace005a035cfdd00d60f94047929d02d705b4ada837b0ace0fc2035c3e511123f7201bc06d00d6035c06a88f08043555cae280a120d21a3c036806b0f6d003600087450c725ba418d800d006e4f54551971317ce024c94e8c232a2e0de4600836b0a4e3f1c9cb8e3c801b00dc01080010e8a18e49ea800d02d614ec579416b801a00dc01080010e8a18e4b89853b191233ec2938404801b00dc01080010e8a18e4b8993d5001a2abc29b835d023d00360108537006e00043a286392dd20c6cb8993d5253a05ac006951706f25d54561416b806e00043a28639066204f41ae82130a4e334201bc1af00021d1431c971327aa5ba401b97132dd20c6c0109517253a0de400087450a6e05ac32881af0c424f5400681a92eaa2b1454d8cd30ba21b14198918528160864227939707e106a6b74831b02d61d3c9ea81b482d70084b74831b27aa4a740d4853b02d506a69ea929d035200340d780210a7614dc57b8ad50dd6231c56441a9835e00043a286392dd25c4c9ea803784a606a401b803b276a17bc82882c5129506beb898021035e071629b811e835f06bcb8993d507a25ba418d81c517d6580c55a41c58ca206f637790ce836b4a740b541af8a7600820d4c03b0bde1ffc8288840804306a413980012e264f54b74929d0df20b9c31f933f009a02fc0e5848f032a450400e802105b2027ca2a85f083530394b74419fa8661f3c347406f856e01ba060c0c1017a3892060ce83018237b20c9c49306c1059e358882a82af064c92a802506e6489a07ec13301f901460008050828b03b41f3411b823608d207ac30101e904de061884282331ac411e41038ad2040a07ac30d01e9043e09381fc81fb04d45f240d9904e2012061d40310822fd41fd40bf8dee002439240bb9c420514772405580d62fe2029d5db0df20f2a01fcfb3007e02e40298e91017e02ec05e906b1c6a408c2b380550186472409b40c3877208c4103815680ab19fc1b1840701b1014ea01803f1c6a030c8358271037a05b201fc1e304ea41bc0da8f4300a612cc8338055007e3ecc1388f0729f20e14101405584ea41bc0da8f430966419c25883ad0752071201fc053096209d40da8fb31d2241bc7a184b320ce059c1388f07023200b401f80fd208208d47f981591ee2526447d93c72a26067c1f28649041600ec442913903724abc9059063051e01541a9958881fb09c460280dda93223ea029c27520de06d47a182711e0e037408c8053021e06bc0d481df09ce20cc3c280fd050a3ecc09982c883bf043c7d9827520de09c4783849f20e215848218509040506be029827520de06d47a182711e0e0464016803f0586540c24f828903bd043e02981b51e8609c478380dd005a410447a827520de06d47a182711e0e04640d7929709ce1c24418405384ea41bc0da8f4304e23c1c06e811900a60eb41d483b104aa41ac83190731f660994820810f0f1e1e343e9878505363b6443c84df05c90a6ea63870b081a23ea0e2c1c520d5059e13a906f036a3d0c2599067096209c494b84d9053609b40b3429b84ea41bc1388f07093e0a2616d907084eb3ecc2b2876684e33ecc0da8f4304e23dc414480c904e90a261448c331f65) (q (ReplayFast.packedGroup 6 0x340178065020e024c29c970480cb14bc006804b01f601ac0328aaf18ee470c0c285f1031a3aec0b9911680cb14bc035800d07a25cbc2f8402f8bf2000c007852f001a56d4a47837b001a012c012813500c9006600780030a5e003400c821119e214dc035802382ae2e5a00cc00f00061b9c297800d00d62a442c48afc801f000c297800d0bf2191cb9c874b063a14e40258023042201ac373800f17022e3409e801906d22e5c0858c391542229425088e8804714bc001804b0a5e191c3a5831d0a72470cb9c806b17d2311426781c4800714bc02580030c8a14bc1eb891d2d7614dc4cd9265001a17e42ca951701e608541e6864d02ce1ac43558023031a0cdc8e691c3114e2ed48f8802e82cf156423992e081d714bc00685f900d6012c18881670c8e1d14b9c874b0d5e0c7429c951702ee14dc1eb8023255257a409c808f001a03ac5c58ba50fae2c2a075c73301f605343cc879310b6120cb1480eb18762fdc6098c3704de0b542a44177973a07445f596ab1919059e001853902cd05cea3394350fe9059e297806b189214bc035800d0bf22ad459684230f624d7a001c52f0c8a266c1eb8003123a159cada951307a9055e32883d1037a047a0a4c6f906a904deada80550be9049600688b0805f00bc98d82df02120d0c16b40dd8e0a0b4206dcb4904922b0a06bd4e9272e0074981822281a312fc12b40bb88b2169205cc13d081d02ce0f58026813f0c9c01f400b80161a3a04bd3df0d31004e099801280a7153c24f802a804b004c82895b502da01540b48391004a041c02980970a5e035cada83d5253a01ac0eb80a5100e02cc5cb82e111fd025e029802502d2035cada805502da414445b868f091207ec2fc85f280a7041cada80550722004c828816d00a60b6c47f405380a600ec0b682db11f612bc1a288c280a705b402982db07f6017e0a481471bf9014e0b68eb91c0e052c16d83fa804b1aa40b680130df2009436b85650e490096083816d05b605b400995b500aa0e44012805309de205c47d818f0175014e009829d0df20094a9783710e4a05a406b816d0e524144ada80550722014c29c85370a22546c00287e50b1e296415a84af0b6608841a1864b0861014e0b680d707ae14b43d3809e804b05a4ada80550722004c82886f901ae01540b695b5293202e429b853904f610ec1948565000a1ca4a978a6d06e218542218783056a1092009c02520a205b402a82f102d2035c00986f92b6a0e4416d85650a72014c02f86d7065a5ce494e87210386182c0f4835f012d017e0b682db002602e421d827b0652017c9f2829e80bf05b416d85652b6a017c53683bb2a82034202fd2c900be018a05cc32501b1009602a82f102da02e405d8303060a0c1cb99905102d2035c00986f92b6a0e440608329004a0b3438e86d90e36065c42f837b05b60342012c0b920a2015417895b5072205a406b816d05b600940b680132e6602ec18280c1065256d408e85110a1e1e9c1dd837301a3201c1f880a5190e14a4b6840c18df21b5c20040bb865a0c9205cc0552b6a0e44b9980dc8027004c38f868e8167063417c8210813f0ca447d406580de019203cc00d04122102037c1c72da101968588f1f0296051c72595131efd017e1fd8201093e37f40a48eb880074a94357809f0c8a4a7487b80032a2e03cc0d48376803333c40068539171a197410883310dce460c45290e32cfa2bf2007c26718f100162b08cf100261be43928001000a003c00c85370a9a017c093951d20a222da02fc70719e21ca414e85dd0bd6177c392800127ce1f9416b8065278e1444a8f84af00de44f40b980c100bd01be31e822880cb54bc28a88b723f60432031c3f10149017e68181990dd23c148368f4104864192009c53905b6018c02f800f003214dc2a6807908f60354064868f0376004c15c83bb0a1e0432009c0d5170a1a3c38d87171aaa17749f388b70192033c33880650172143c03783bb06c23ef409280130166050402740b98fe604dc4338f7508522cbc591836b166901960dd80c9019e035405c870700ca01bc71480d101763d9a037c1330ae6143c03740d1835a08cc7548ea11cae090c72f4079a25e018e06d815480bf017c0aa847b08f2118c8ac405f825e456415282ed07fe05fa007c00f0a2e0064052805f0fbe354c2ee94e700c61ca427b84f5084e070423d80d080c7145c02f8d530fbe1bd403180db0a7201e403680d506be15c438e82b9016d01e606d94650c7a0732031c05f0bba354c34781b502ad017e007851719e2018c02f853b1a01017e29c851719e2003c0318cf30a6e335464d84e90a2e33c429b800f00c6335400c80a507921cbc02f807919e61bc42ba868f0e5213dc27a82f7169a2b1c9a4863523ba22a202fc0790a2e33c429b800f00c633546798019014a113c2358c9b07920e1c32c853b045610b42e3880f0a26059c8bd88a907f2017c0cd832b276501e628b8cf1001e018c29b8cd519e61bc429d85391a02326c1c380db066e017c4548b4d22c2144c42d807881b711ec23c807481a303441f840638032078a007c0631f66036c007415788f601d2031c565001f003c28b8cf1003214dc37c933f00c60b7c17482eb07fe0554b8a8005225e2e6c828853b019e1a3c45b8489033e1c6c0bb8329064a56ac7188401030621a419581e30daa) (ReplayFast.packedGroup 6 0xde4af593f680c3004434c80cf013a007c06382a911f24e5c10d81ef0ffe00ec7c08f211d5a400401680bd0366067c04d8061216204843fd877b2da21eac1bc857f0315018634c8f2111f200449cb821b2002067c3ff803b0366031c75680bd005a033c04e801f0552087c0f78ef9213204741e08061078a208c40190b50b3e16046738c7701f205aa08ec699023a23e204dc39f06e642641d483a70135067e142828b0026415204dd0ab013642c20ccd3df002300441fd4197a5ae508c6884191832209e2001c0031835063e00188d2830f000c2ad4185800618b20c1c0030b1905fe00187b282ef000c314417380061f1a0b3c00310d1056600184ae82af000c5ba4151800606da0a5c0032e3d051600197148287000c52e413180060c9a092c00316e104660018b088217000c5ac41078006322a080c0031a7503fe0018bd081eb000c68040f380062d32078c0031a8503b60018b7a81d7000c5b240cd80062cf2061c00316fd03060018d268177000c68f40b980063312059c00316ed02be0018ccc813f000c64740958006358a049c003186902160018c868107000c578407f80062daa039c00319f101c6001832480b3016436f8465062e0f841f1806b8506009a032c0030a69018e00c806280bf122403f827680af000c1944047a78a02d494392d50e6a17c40348119062d00de0619176805f030c0864023828e28c4010ceb302b23962008c05f1d72052c703400f87920cea006c09f00070044001816d001a008400780170dae008c2a5944b006e1bcc23e8189005e22c416785170a1201943bb80570172061c2288459192d00be001800f001a005c011854b006e512c23e86f30dae00440b6936b059e00bc039804705ea17c412d80a0805f003400180170dae003c011854b0de60b3c0b6803726d60624a25847d0a121d64032813100e1008e001816d0042008c7d48003001a005c37b8009044e003400180170012008c37b86d7089a1234008816d0042003c268802f0a122032017c00319e2147c40082bb019a03fc0ae40238006003400b86d7091a081405f802e8023000c04a806b0056003401b801109ca33c436b816d0042003c2a585050dee00240fa82270e42171c04180fb0045020e5e29111177901ae001800f00d6152c041806b0006003c042847d012a1b5c0b6800d0de6062401582cf00ca1ddc07d873b0113500c4084083810601ac00180950dae003400780890de6143c28483a111610226001854a8107020c00180950a121d22041c06b0006003c042847d012a1b5c0b6800d0056152c379818903aa020c032406b8006003c042847d012a1b5c0b6800d0dee01ac167802b1f56020eadc877680d7000c04a86d70672020c00180950012123436b816d0042052403540838006025436b8545091a021400780832a4e0f8c1f0831281071b5c226826b0dee1234001800f08fa05b40068021027203c41d0814306420f8c3238089068619347db8057112a020a042c00328960252006c00f0006003413e4071861e02ec5528455155d01ae00780030a62142423e8f5503ee3eda006c00d0a0a06c201bc5450dae1bcc0c4944b001e18e47de866508b6004467896e305e6141c0ea8505032600dc07a81008097148428e80a48047052476240218046013c2a280230656003c02586d70de61aa47de944b03120a64284800308fa0cac01087e2804700bc00180e5065601c2010c0030555003e1ee8021004600bc3a1800f00d60c6c18e83d90cce09843c8803a80d7151c02780230a8e00bc3a0804b001e142c0498003257d003e2a1804b004600bc3a087430a8e14140358093001e000c12d816d0d720214057400f8256003a049c2dd068501ae025806b004600bc3a0804b0a0a0524001816d101901ae37c8226809700bc00180e4805f000c3b3402380460494001800d002d008e001816d005e1b84011402f800633c411c4023805e151c2a18021001a266c0358023173900be0018691002d00860108547068600842a3800304590086010800302da08e46788505074500862a38021005e150c69080031a7a33ec0488821054500be017833700065b3a017c021005e06340608021005e0634049804b02de0e8a049c02f031a01c60f483a280970c74001816d004200bc0c686d70a860a14195804b05ba1be4282826111d63d440a286ef0eaa229c410809100df2b0c0a88b488097000c0b68021005e06342a1828500561d6407d806f04c25b7c75f40218a8e000c0b680df016600842a386710006098436b816d050a0ce437c82cf00960cac03880fb01e63afc28b9699151e4ba4076404b850a1b5c37c82cf05ba124c24a827b0ce2000c130816d01d6024c158804b01e719c4001826101f63afc767851d2d3103ae14295a31f2a56e420b40b3a6d60086001802081271b7c059831680f3129c943880c80e7000c0b6850f07420a542e7406f80061b5c47594850d6a52ba032c4c9061500de2a281250a0e1bcc2a3944b0dae18e4332845b09ca004408096e30a0a0c8417981e70326077a017c0030e0e00861428016800714ec001401980de5b442519096801f1be41ce4003803203ac00785f90a6e000c29782e30c7200842b895b500aa00dc02295d511e1008631c8073039213fc12f40038a5e003c0018567004201e200cc0eb0bf2000c00780190a5e)))) (q (q (ReplayFast.packedGroup 6 0x4963388268824319c4493410f8ce208ba081cb3b001d04060f8800e81ff5c8400740fb88b6003a077c2a7001d039ea2b800e81b7519400740d19f7a003a065c7df001d02ee2ef800e8173177400740b38cf6003a053c665001d0276331800e812b18f400740858c76003a03fc5e9001d01ee338866e80e711dc007407188e6003a037c471001d01ae343800e80b31a3c007404b850201aa021c16d1fad008e1a0953f0dfe0484777853b0046005a01ec04b030900ce13d8166800b00140aa40038206000a015c3e10325003e019800f00560dbc5d5854519f60cdc0d1816b180242e419c834b05c2063436c8ce7205a224c86185432746325a015c033001e334401e8cfb0dfe01bc038853b04f60d0402c96390056151c75e8bab0a46325c0cd930f077a226c021885b07ae054c1fc866919dd01c60198c0119f6151c64b87d7169101be0198070807b00f4019806e807b00cc007803f19a201cc3a787d1066e229445691d5217240b4673807b06322eac255834b2eb200ac16f80430a720a4401e407b80663344039874f001e3004053807b175501ce019800f031a00fc19b807305663002039c033001e07cc561831923862eaa038c261013900ce00780330a361b3439c889f2172227427e854d0aaa134c26e818d00e60cac1a582df007e1da4a9787590292000403840738066153495f8033001e146c3668739113a13f42aa84dd031a008c19b833316f100ce0198073010a01fc00786cd16aa1bbc93a4085810a076c019807f067e12440074085806601fc0398085181a479c45291d5001e14a4366927d159e065c784841e810b00cc03f833f072a22948ea96a3001d00ce29d803280ff021403f83e901270c6401f407f97a603ec007852900660b6c03f948f1e4102160078c37065e12440ed8b7880f700041a180d080e714dc019cb6100e6003c019832f027a1b34414407380e600cc60c816d00f60c645df80fb0eb201fe7679485221e00da03dc75901b501ce5b0800f15b218cc2228c1900661d640b682612dbe3e72019c529001f00cc03980950a8602e40078139066e4e8c45587a302c602ac059400f8066150c05c8537020201cc03d87590f5a02140c78095001e02ca03dc03306de03fc039809501260cf42a180b90496102404a40738a8a00ce019807f006601cc29c810080e701cc049807b0175020e28783aa80e700cc039853901660ccc05d8083068202541ca88ab09fa0a84080408381660ccc041803281230cdc041c539257d00ce05d80b901060254377803302721f54059408381061bfc29d810f020203fc05d8073030e4dd42e980908107024c05c87d7016500ce01980950a8e020a02cc3410eb20162041c0b9006602549aa80b30fae024a03fc547012900ce05d86ef0066067c3aa88ab09fa0a840394033820214e401980b880f707e40394033806602cc049865d01761bbc19b918305f62292019c65d01761bbc19b918311561e8c4538821115245840a1827b016602ac9af80831ed203fc8e1818d02c6059437c813b021201cc07d8091020200cc0cd82d922b2004c39d940300730b6c2f84033815619743778337230622a48b09565048a08ec1bf838303b2093c126915e80631e143d480328047151437987610cda3ef4018803b244201ec011803900f24d8c301407b9f7a00c401d92212a9e151429d84fa806300c42a286f30ec219b47de86a300623ef42a286f30ec219b403d8b55066602ac7df93951d3101ee01885450a7609445a884550a8a00c408586250a762d4429185568073032c9f44031806214ecb5f40318a8a1bcc3b0866d23e614ec0778077006203ac5af8b330c4a00e43b5885723aa01ec39f802a80f7151407780770de614ec01887610c16185407591f316be19b459980390ed6215c42391d5070e21748e3807b16521934312917b10de19d4227807f16ba1b64392882f0de200ac0e580e7025e10ca03fd2d70d9621d4a0a40398b8e17240d78b5c80631514077807723e600c409280390b8e17240d7807f17da2d12092c12517da2d1a01cc455045617f43b540318de600c401c854501de01dc3b0866d23e62cdc0a5933f15fd052e3788575019a1894317848b165d00c607785450de61d8433691f30062052c066845526aa14240c181ac806303bc37987610cda148c0d8845500622cba0d8c0ef0de6151403b87610cda18547de91f30a764e1485588012aa6546c2ce41ada146554c85540ef8a8a1bcc3b0866d1f7a14ec5b080b301de00e43ac8059250e148c7ee881910f903be29d96bc817f03bc05f41898002034637c940f267e03440c441a9894e532c301409f813e149c07a4081810223e204ec09d0075067e19a80b28317454434740518002014439183c108c5023639585b5011905ae44f88ad21d9057e098823f00ad04861018056823b015c01f410f8682080a07cc0e502da3da40e78001042d036e0b68fae81ab1c0c000820e818f4d8c04b40a5a14a3d34859409d882e036a04dd0471d1e057c79f4081aa2623ea030d2d5250e0c5a011c0d527d1007e038803e8037002c13f401980221a64067809d0102007c47c93970436018428a809b0036147400c85650309006e0088699272e23e410d80cf013a007c04080610a2a026c357801b0d7a043c06380a50a4206142b3881b00460fbc7bb409b8d5e) (q (ReplayFast.packedGroup 6 0x1e2a01bc16d0aa20bd40c28fdc804305b42c7815d00420bac174812f0aa1009e246816d003e0c0c87b851507c60f84013803d006d009e00f910f02260b2c2f88027043602b2025c6f9009a4cfa000c07d00020b04025820480a702540a1910301f901060ff8058805b05b411c80410a0a14240b6802d089e110400f8d29023a016c02980890c05016e0f28649029200248f640539f66204417f8215087100ce0bf8810805300a4019404182da01242848505010a08e4016844f01b63ecc0298b690e5202ec020933f0df207d42a54053889e00b47d9808504722044a01805f00ba30c40a480bf06b61ac402b800b842a026402c800b00fe0232024c16d1f6614140728029005a14240b683d70a2e007c08e81e502a6014c22e845500b61894a10889b112620ec8618049068e2044031940302b63252031c0b1167d012632685090a86112c618860301c60afc0918fa7055a012202dcfdb003e09ec0b3832b00b602bc07a854309aa030202dcc95115622b427e90b92c8a03cc06682a10a86042a029d6b300a603c4ac280ea80a70e5c0588b6680930f944088415033a5cd47e4844706923f4201dc53f00ee003a01cc035007214ec2b3830301bd00e62b38fb2806b159c7d9954b0ace00d49ef84a6806b14ec29b954b0ac6159c01c8551073656c410d807d29ee101c069881d00e2119c237850f006a00ec09f80450e5207841b08027015a16cc03d40458db6129a01dc01f08c605fa01ac4a7002e00d201cc567007100c616d94b10ae100ae29b853b0a72159c2b2856100320014a8f859910324f1c0158063255e00ec00b818302ee201c2e38045006221f2022c09f008a1fe40f18150808b19440a2814f0dde1d4445488a7107620e4b7d912707e62564083403b800a4f1c2cc80190ac215942b3803b0e522bbc403403b8ace15942b08005278e1664031802b0a1e50cc2c982dc805756d42b385650ac200149e3859900c6545c1b94005ab6a016c29c85370ac2567401585650ace00ec099812d000a014c0318273050e0abc10d9396800b04b4099812700d2159429c80490df21f9414e872914da02dc9e981dd000a18741f180788077159401d933f004900ee02a95b5008a03242b3856100b600648288391007614e429b959d0aca014c03183f100c2035408f881b026e19cc052405ba5925504536401980b6159c2b08019025a03a4828813c80b7158402d93c70b3223ea02dc5390a7614dc2b093c710321664a8f805b10fa230c19b809e80b70c0c1a140538122007a028c53b00590086010805b0eca014c1fb402d8482008c00f8457001d006e04b8104801f14ec073800f003605b400f8239000205c2007c0e7003600b4053956b057a1bfc11c8547014e04cc3f893af223e4c04007806d071a052c11285c48097124c0c8401b814e151427c93eb22121bcc00d818d009603fc08096b900a2007a025c01b031a151427c86f301a21c640258301061205bc05b404b8a8a024c27c401b8a8a13e42a391092e36006c05c80cb01b6016404a8cac8037151488484f90a8e02d4b8d80fb2d1a48bc068821d0056012c00d805902561c6403580870127064c00f4087810e30c2035c50f1861012e053854509f244249f5825f012a01ac094801f022a0f8c286804b02e900ce019801e8123005c08e408f86de007a030c12702d2033c40c8561033100b699f801e804303847dc4017807e005c030802d0126056404795db272a04d4012812d024e0b6c2b38011021a206c10d8215018a00847b68f271efe3d9475c849f075a046a010c1470041023e1a382db0d3101e60be802680c314e400b4031860623ea00bc093002d00b604980170a7200c4030833f257e024c0f2827b062e00c4030833f00f2197c09c854d10c6576cada8055004a206411b811705a60b5c0bd81a50dca4d2486788a51156091c128824d0f2a1e8c0c0808f278e0534038802d20fe058c4ef907a80f314dc00b406184f600c4049806100f20ccc7df40798e0a576c012811105ad0186018802301260ccc0308ccb19522e9417090e5119a1f9a030c27b00c202ac74c403180f2024403c827b03ca0c5c09c8093018600c419b816b0f4a42e40b0818b069500c603c8093018609ec0f2831701360edc19b813903de47340b588a50f3a1e9485c91d502c605841a5834d2d4640b405e810905be06e412382d304b206fc3e28181011e05340188ff8818704648e180ec8137026c08c80f701d9026e0bc87571126430c31283371be64e8c0e98cbc80f307945e5827b062e008c0498b0b16fa0b84061813b00c2039429b80792bb6206404d407980f21b6c7d340c381862df40bc8b0b05c21d5c44c889d113e20e427e90b92c620d445b9818f0e1e19cc8fb8b670a6e2d6c0cb8b4e831f030c5be8b0b05c21a7c40f8b4e81fb02540c740058ace00141b880fc8337049c0124135826a009204fc1e3013d065e41c91f120964c6c0c5c2df021251ba007c18b001d064e0d5800e80a30144007401b8036003a02fc05f001d04de3388136831f23c4007418d858e003a002c005001d002e005800e80bb017400740fd8ce203f20c3d67b001d060e33895ac830338c400740418082003a08ac115001d04a6094800e82cb1084007414b8302003a0a4c3db001d050e244800e827b22dc007413b875e003a097c3f5001d) (ReplayFast.packedGroup 4 0x222c0b680552b6a018401c80830e06069c169912f15de033c02940078002000c00b80e50a6e0b6c007800700060394002c2db0035000600282db0002006c0288003002e000400282db011e001e030802f0686013c0338bf5101500060018017000a007c04180392be21c0c00095b5026e00ac263864906ee138a000c539111600e416d808f003e09cc0aa84ff296249c42f881a9000205fa002c0e500071be4002816d0006007c041827305ce012c0194003800a000c0b686f906320794011854b01de001c2848303080252142f886d92806087c02281a9094e24343948121018d001e0b6801b00ca00b41d9843f008500160038565267e007c009819b2a5e21fc18192a90009001e003827b0632000c0048167006a05542878817087a0b72004c00705b60c0c00d400780061be400f933f0aba020c01d8343009e503c07180a2800714dc003835b003e008c0b6800900160c0c013854300ca01241a38fd700062042005c48d02da00a42848fdd07be055a003c53702da0d6c00f81e504f6002437c848d0276001c2848065005a141c0a9809d03ea002c18580b300de01cc026400b80121044005400786b6007c0f28537027609ec04a848d01ba05b400480270052011ca4280070282008401e8037001602640598103009b01d4394403d82da))) (q (ReplayFast.packedGroup 3 0x15a002c2db000600042b2933f00ae007c012827b00d204b406c8315002a0282001c00305b600142b38007001204b4518816920a2010400580d5021d002e16d80050ace001c004812d20a228c409e81650031002600180050ace015416d8001011600449cb94e9019e0074897879701ae0654ae185970eb60162002c0030009001e000811c8007001c001813f05b600e4000800902e6002c0aa81a10002129c3fb85f08017143c000800900ae190c00382db00720154a89802b030e049409b88068013001c16d800101023eca003c0390b3200c2001c00d000300fc00180170002001c00780df002e003c00f834306de) (q (ReplayFast.packedGroup 2 0xc00080e50262015c00480f880070014003859905b6001400080072a26000c37c850f02be23ea004c1730311001e00186f9000a0004287815f1f65001600180010a6e0b6c00285670ac64cfc02b8297083a038c3634005800a0b6c29b80030002055427b8007003e04c41df40078df200040f6841d0152) (ReplayFast.packedGroup 0 0x7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35817 : (runProg 6 (evenMask 217) (s35817,get4 s35817 0) p35817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h30 h32 h64 h78 h79 h87 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s35817 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R (R Z7563 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z1102 u30 30),Z4613,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1949,(R Z5547 u106 106),Z1949,Z1949⟩,⟨(R u53 Z2726 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3858,(R (R Z7793 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),(R Z5061 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2079,Z5700,Z2079,Z2079⟩,⟨Z2898,(R (R Z6970 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4234 u87 87),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1475,(R (R Z5198 u87 87) u106 106),Z1475,Z1475⟩,⟨Z2293,(R Z5788 u106 106),Z2293,Z2293⟩,⟨(R u121 Z3039 121),(R Z7130 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z859,Z4489,Z859,Z859⟩,⟨Z1773,Z5328,Z1773,Z1773⟩,⟨Z2576,Z6210,Z2576,Z2576⟩,⟨Z3380,(R (R Z7394 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R Z7644 u30 30),(R u65 Z31 65)⟩,⟨Z1123,Z4673,Z1123,Z1123⟩,⟨Z1974,Z5572,Z1974,Z1974⟩,⟨Z2753,Z6814,Z2753,Z2753⟩⟩,⟨⟨(R Z280 u78 78),Z3880,(R (R Z7826 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1327,Z5110,Z1327,Z1327⟩,⟨Z2151,Z5720,Z2151,Z2151⟩,⟨(R u57 Z2925 57),Z7018,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4278,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5234 u87 87),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u14 Z2363 14),Z5813,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3099 u128 128),(R (R Z7169 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4513 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),Z5369,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2610,(R Z6331 u16 16),Z2610,Z2610⟩,⟨Z3462,(R Z7435 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3760,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1153,Z4694,Z1153,Z1153⟩,⟨(R u111 Z2012 111),Z5654,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2785 117),Z6865,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4142,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1374 91),(R Z5151 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u111 Z2220 111),Z5746,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z2946,(R Z7071 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z645 109),Z4310,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u91 Z1592 91),(R (R Z5268 u87 87) u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u111 Z2435 111),Z5851,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3203,(R Z7253 u30 30),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4554 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),Z5400,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2662,(R (R Z6489 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3542,(R Z7461 u16 16),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R Z7744 u30 30),(R u68 Z164 68)⟩,⟨(R (R Z1230 u87 87) u96 96),Z4715,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2053,Z5676,Z2053,Z2053⟩,⟨(R u53 Z2822 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4186,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1407 32),Z5178,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2258,(R Z5772 u106 106),Z2258,Z2258⟩,⟨(R u121 Z2981 121),Z7093,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u16 16) u47 47),Z4410,(R (R (R u15 Z728 15) u16 16) u47 47),(R (R (R u15 Z728 15) u16 16) u47 47)⟩,⟨Z1706,(R Z5294 u87 87),Z1706,Z1706⟩,⟨(R u111 Z2484 111),Z5870,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7305 u16 16),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u53 Z1043 53),(R Z4580 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5525,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2704,(R (R Z6685 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3613,Z7495,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3679,(R (R Z7577 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1107,Z4620,Z1107,Z1107⟩,⟨Z1957,Z5552,Z1957,Z1957⟩,⟨(R u53 Z2736 53),(R Z6780 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3862,Z7799,(R u65 Z218 65)⟩,⟨Z1296,(R Z5067 u87 87),Z1296,Z1296⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨(R Z2907 u128 128),Z6978,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z493,(R Z4241 u87 87),Z493,Z493⟩,⟨Z1484,(R Z5206 u87 87),Z1484,Z1484⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5799,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3061,Z7140,Z3061,Z3061⟩⟩,⟨⟨Z888,Z4496,Z888,Z888⟩,⟨Z1787,Z5337,Z1787,Z1787⟩,⟨Z2582,(R Z6234 u16 16),Z2582,Z2582⟩,⟨Z3420,(R Z7402 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R (R Z7659 u64 64) u128 128),Z35⟩,⟨Z1127,Z4678,Z1127,Z1127⟩,⟨Z1984,Z5576,Z1984,Z1984⟩,⟨(R u53 Z2757 53),Z6825,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z297,Z3884,(R (R Z7836 u64 64) u128 128),Z297⟩,⟨Z1334,Z5129,Z1334,Z1334⟩,⟨Z2159,Z5724,Z2159,Z2159⟩,⟨(R u57 Z2929 57),Z7027,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4293,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5251 u87 87),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u14 Z2367 14),Z5839,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3103 u128 128),(R Z7189 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z970,Z4530,Z970,Z970⟩,⟨(R u4 Z1833 4),(R Z5376 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2634,Z6350,Z2634,Z2634⟩,⟨Z3489,(R (R Z7444 u16 16) u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3764,Z7707,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1184 32),Z4700,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2021 111),Z5662,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2789 117),Z6874,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4165,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1381 91),(R Z5156 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 Z2228 111),Z5750,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2950 57),(R Z7075 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4382 u106 106),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5273 u87 87) u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u111 Z2444 111),Z5857,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7282 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4565 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),Z5407,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2667,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2667,Z2667⟩,⟨Z3563,(R (R (R Z7467 u16 16) u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,(R Z7754 u30 30),(R u68 Z168 68)⟩,⟨(R Z1234 u96 96),Z4721,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2059,Z5687,Z2059,Z2059⟩,⟨(R u117 Z2843 117),(R Z6932 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4200 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1429 91),Z5182,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2266,(R Z5776 u106 106),Z2266,Z2266⟩,⟨(R u57 Z3001 57),(R Z7108 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4416,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1726,(R Z5300 u87 87),Z1726,Z1726⟩,⟨Z2491,Z6006,Z2491,Z2491⟩,⟨Z3333,Z7339,Z3333,Z3333⟩⟩,⟨⟨(R u117 Z1067 117),(R Z4584 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1928,Z5529,Z1928,Z1928⟩,⟨Z2709,(R (R Z6710 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3617,Z7508,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R (R Z7611 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1114,Z4656,Z1114,Z1114⟩,⟨Z1965,Z5557,Z1965,Z1965⟩,⟨(R u117 Z2741 117),(R Z6785 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u14 Z243 14),Z3868,Z7806,(R u14 Z243 14)⟩,⟨(R Z1313 u30 30),Z5076,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 Z2125 121),(R Z5708 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2911 u128 128),(R (R (R Z7000 u30 30) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4250 u87 87),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1496 u125 125),(R (R Z5225 u87 87) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z5803,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3075 u64 64),Z7147,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z908,Z4501,Z908,Z908⟩,⟨Z1805,Z5354,Z1805,Z1805⟩,⟨Z2599,(R Z6306 u16 16),Z2599,Z2599⟩,⟨Z3430,(R (R (R Z7422 u16 16) u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3725,Z7663,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,Z4683,Z1134,Z1134⟩,⟨(R Z2001 u47 47),Z5580,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2761 53),(R Z6843 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3954,(R (R Z7845 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1338,Z5135,Z1338,Z1338⟩,⟨Z2189,Z5736,Z2189,Z2189⟩,⟨(R u121 Z2934 121),(R Z7038 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4300,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1557 32),(R Z5259 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u109 Z2382 109),Z5843,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7194 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z980 4),Z4542,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R Z5381 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2645,Z6430,Z2645,Z2645⟩,⟨Z3528,(R (R Z7451 u16 16) u30 30),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3780,Z7723,(R u4 Z154 4)⟩,⟨(R u32 Z1191 32),Z4705,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2032,(R Z5667 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2808 53),(R Z6886 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4170,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1387 91),Z5162,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2239,(R Z5757 u106 106),Z2239,Z2239⟩,⟨(R u57 Z2954 57),(R Z7080 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4396,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5278 u87 87),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R (R Z2475 u47 47) u64 64),Z5862,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7295 u16 16),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4570 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1893 u45 45),Z5413,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2677,Z6638,Z2677,Z2677⟩,⟨Z3585,(R (R (R Z7473 u16 16) u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3829,(R (R (R Z7765 u30 30) u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u57 Z1254 57),Z4725,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2068,Z5691,Z2068,Z2068⟩,⟨Z2859,(R Z6938 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R Z4212 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1446 u96 96),Z5188,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2276,(R Z5780 u106 106),Z2276,Z2276⟩,⟨(R u57 Z3013 57),Z7116,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4472,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1750,(R Z5305 u87 87),Z1750,Z1750⟩,⟨(R Z2506 u128 128),Z6054,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3341,(R (R (R Z7361 u30 30) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z1077,Z4596,Z1077,Z1077⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨Z2715,Z6727,Z2715,Z2715⟩,⟨Z3637,(R (R Z7521 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R (R Z7632 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1118,Z4664,Z1118,Z1118⟩,⟨Z1970,Z5568,Z1970,Z1970⟩,⟨(R u117 Z2747 117),(R Z6791 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z270,Z3876,(R (R Z7814 u64 64) u128 128),Z270⟩,⟨Z1319,Z5085,Z1319,Z1319⟩,⟨Z2140,(R Z5714 u106 106),Z2140,Z2140⟩,⟨(R u57 Z2918 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4268,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1531,(R Z5230 u87 87),Z1531,Z1531⟩,⟨Z2359,Z5809,Z2359,Z2359⟩,⟨Z3092,(R (R Z7157 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z916,Z4506,Z916,Z916⟩,⟨Z1815,Z5360,Z1815,Z1815⟩,⟨Z2606,(R Z6322 u16 16),Z2606,Z2606⟩,⟨Z3455,(R Z7428 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,Z4688,Z1146,Z1146⟩,⟨(R u111 Z2005 111),Z5584,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2781 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z334,(R Z4122 u87 87),Z334,Z334⟩,⟨(R u91 Z1369 91),Z5142,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2214 u47 47),Z5742,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2942 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,Z4304,Z599,Z599⟩,⟨(R u15 Z1567 15),(R Z5264 u87 87),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5847,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7198 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z987 4),Z4550,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z5389,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,Z6466,Z2658,Z2658⟩,⟨Z3536,(R Z7456 u16 16),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,(R Z7733 u30 30),(R u68 Z160 68)⟩,⟨Z1205,Z4710,Z1205,Z1205⟩,⟨Z2044,(R Z5671 u106 106),Z2044,Z2044⟩,⟨(R u53 Z2818 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4178,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1391 91),Z5174,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2245,(R Z5768 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2974 121),(R Z7085 u30 30),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4402,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1692 65),(R Z5283 u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z5866,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨(R Z3237 u47 47),(R Z7300 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u53 Z1036 53),(R Z4576 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1907 117),Z5417,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2694,Z6658,Z2694,Z2694⟩,⟨Z3593,(R Z7479 u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3835,Z7778,(R u1 Z193 1)⟩,⟨(R u121 Z1271 121),Z4730,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2073,Z5695,Z2073,Z2073⟩,⟨(R Z2883 u64 64),(R (R (R Z6945 u16 16) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4218 u87 87),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1471 u30 30),Z5192,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2289 u106 106),(R Z5784 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7124,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4477,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1763 u106 106),(R Z5309 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6110 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3355,Z7379,Z3355,Z3355⟩⟩,⟨⟨(R Z1098 u30 30),Z4605,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1945,(R Z5542 u106 106),Z1945,Z1945⟩,⟨(R u53 Z2721 53),Z6741,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3649,(R (R Z7538 u64 64) u128 128),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3674,(R (R Z7566 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z1103,Z4614,Z1103,Z1103⟩,⟨Z1950,(R Z5548 u106 106),Z1950,Z1950⟩,⟨(R u53 Z2729 53),(R Z6764 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3859,(R (R Z7796 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u121 Z1280 121),(R (R Z5063 u87 87) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2080,Z5701,Z2080,Z2080⟩,⟨Z2901,(R Z6972 u30 30),Z2901,Z2901⟩⟩,⟨⟨(R Z490 u106 106),(R Z4236 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1476,(R Z5201 u87 87),Z1476,Z1476⟩,⟨(R Z2294 u106 106),Z5796,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7132 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z864,Z4490,Z864,Z864⟩,⟨Z1776,Z5333,Z1776,Z1776⟩,⟨Z2579,Z6218,Z2579,Z2579⟩,⟨Z3382,(R (R Z7397 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R (R (R Z7651 u30 30) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1124,Z4674,Z1124,Z1124⟩,⟨Z1975,Z5573,Z1975,Z1975⟩,⟨(R u53 Z2754 53),Z6818,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z281,Z3881,(R (R Z7829 u64 64) u128 128),Z281⟩,⟨Z1329,Z5111,Z1329,Z1329⟩,⟨Z2154,Z5721,Z2154,Z2154⟩,⟨(R u57 Z2926 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4288,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1548 u96 96),(R Z5247 u87 87),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u14 Z2364 14),Z5814,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3100 u128 128),(R (R Z7172 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4516 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),Z5370,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,(R Z6334 u16 16),Z2611,Z2611⟩,⟨Z3465,(R Z7436 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3761,Z7700,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1154,Z4696,Z1154,Z1154⟩,⟨(R u111 Z2014 111),Z5656,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2786 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4149 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1375 91),(R Z5153 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u111 Z2221 111),Z5747,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2947 57),(R (R Z7072 u16 16) u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4374,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5270 u87 87) u106 106),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z5852,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3204,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4556 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),Z5401,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2663,(R (R Z6490 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3543,(R Z7462 u16 16),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R Z1231 u87 87),Z4716,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2055,Z5677,Z2055,Z2055⟩,⟨(R u117 Z2833 117),(R Z6917 u16 16),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4190 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1412 32),Z5179,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2259,(R Z5773 u106 106),Z2259,Z2259⟩,⟨(R Z2998 u106 106),(R (R Z7094 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u16 16) u47 47),Z4412,(R (R (R u15 Z729 15) u16 16) u47 47),(R (R (R u15 Z729 15) u16 16) u47 47)⟩,⟨Z1712,(R Z5295 u87 87),Z1712,Z1712⟩,⟨(R u111 Z2485 111),Z5871,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3317,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u117 Z1056 117),(R Z4581 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5526,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2705,(R (R Z6686 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3614,Z7501,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R (R Z7587 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1108,Z4650,Z1108,Z1108⟩,⟨Z1959,Z5554,Z1959,Z1959⟩,⟨(R u117 Z2737 117),(R Z6781 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3863,(R (R Z7802 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1302,(R Z5070 u87 87),Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z5705,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,Z6980,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z500 15),(R Z4242 u87 87),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1485,(R Z5207 u87 87),Z1485,Z1485⟩,⟨(R u109 Z2328 109),Z5800,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3072,Z7143,Z3072,Z3072⟩⟩,⟨⟨Z890,Z4497,Z890,Z890⟩,⟨Z1788,Z5339,Z1788,Z1788⟩,⟨Z2583,Z6246,Z2583,Z2583⟩,⟨Z3422,(R (R (R Z7410 u16 16) u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,Z7660,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1128,Z4680,Z1128,Z1128⟩,⟨Z1990,Z5577,Z1990,Z1990⟩,⟨(R u53 Z2758 53),Z6827,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3885,(R (R Z7839 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1335,Z5131,Z1335,Z1335⟩,⟨Z2160,Z5733,Z2160,Z2160⟩,⟨(R u121 Z2930 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4294,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,(R Z5256 u87 87),Z1553,Z1553⟩,⟨(R u14 Z2368 14),Z5840,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3104 u128 128),(R Z7190 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z973 4),Z4532,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R Z5378 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2635,Z6394,Z2635,Z2635⟩,⟨Z3495,(R (R Z7447 u16 16) u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3775,Z7708,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1186,Z4701,Z1186,Z1186⟩,⟨(R u111 Z2023 111),(R Z5663 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2805,(R (R Z6877 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u68 Z366 68),Z4166,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1384 91),Z5158,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2230,Z5751,Z2230,Z2230⟩,⟨(R u57 Z2951 57),(R Z7076 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4384 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z5274 u87 87) u106 106),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5859,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7289 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4566 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1877 53),Z5408,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2668,(R (R Z6626 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3564,(R Z7468 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3826,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1235,Z4722,Z1235,Z1235⟩,⟨Z2064,Z5688,Z2064,Z2064⟩,⟨(R u117 Z2844 117),(R Z6934 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4206 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1430 91),Z5183,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2267,(R Z5777 u106 106),Z2267,Z2267⟩,⟨(R u57 Z3002 57),Z7110,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4418,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1729,(R Z5301 u87 87),Z1729,Z1729⟩,⟨Z2493,(R (R Z6026 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3335,(R (R Z7342 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u117 Z1069 117),(R Z4585 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1929,Z5531,Z1929,Z1929⟩,⟨Z2710,(R Z6716 u16 16),Z2710,Z2710⟩,⟨Z3619,Z7510,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7619,(R u65 Z24 65)⟩,⟨Z1115,Z4658,Z1115,Z1115⟩,⟨Z1966,Z5558,Z1966,Z1966⟩,⟨(R u117 Z2742 117),(R Z6787 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z248 14),Z3873,(R (R Z7807 u64 64) u128 128),(R u14 Z248 14)⟩,⟨(R Z1314 u30 30),Z5081,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5710 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2914 57),Z7001,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4252 u87 87),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1497 u125 125),(R Z5226 u87 87),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2339 109),Z5805,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R Z3078 u64 64),Z7148,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z911,Z4502,Z911,Z911⟩,⟨Z1808,Z5356,Z1808,Z1808⟩,⟨Z2600,(R (R Z6310 u16 16) u30 30),Z2600,Z2600⟩,⟨Z3451,(R Z7423 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R (R Z7666 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,Z4684,Z1135,Z1135⟩,⟨(R Z2002 u47 47),Z5581,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2762 53),(R Z6844 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3966,(R (R Z7848 u64 64) u128 128),(R Z330 u87 87)⟩,⟨Z1339,Z5136,Z1339,Z1339⟩,⟨Z2198,Z5737,Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4301,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5261 u87 87),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2388,Z5844,Z2388,Z2388⟩,⟨Z3158,(R Z7195 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z982 4),Z4545,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z5383,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2646,Z6434,Z2646,Z2646⟩,⟨Z3530,(R (R (R (R Z7452 u16 16) u30 30) u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3782,(R (R Z7726 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u32 Z1197 32),Z4706,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2033,(R Z5668 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2809 53),Z6887,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4174,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1388 91),Z5163,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2242,(R Z5758 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2955 57),(R (R (R Z7081 u16 16) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4397,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1659,(R Z5280 u87 87),Z1659,Z1659⟩,⟨(R (R Z2476 u16 16) u47 47),Z5863,(R (R Z2476 u16 16) u47 47),(R (R Z2476 u16 16) u47 47)⟩,⟨(R Z3233 u64 64),(R (R Z7297 u16 16) u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1023,(R Z4572 u106 106),Z1023,Z1023⟩,⟨(R u117 Z1900 117),Z5414,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2679,Z6646,Z2679,Z2679⟩,⟨Z3586,(R Z7474 u16 16),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3830,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4726,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2070,Z5692,Z2070,Z2070⟩,⟨Z2878,(R Z6940 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4213 u87 87) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z5189,Z1447,Z1447⟩,⟨Z2278,(R Z5781 u106 106),Z2278,Z2278⟩,⟨(R u121 Z3026 121),(R (R Z7117 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4473 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1760 u106 106),(R Z5306 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6077,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R (R Z7369 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z1082,Z4600,Z1082,Z1082⟩,⟨Z1939,Z5538,Z1939,Z1939⟩,⟨Z2716,(R Z6733 u16 16),Z2716,Z2716⟩,⟨Z3641,(R (R (R Z7530 u30 30) u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3692,Z7639,(R u65 Z28 65)⟩,⟨Z1119,Z4666,Z1119,Z1119⟩,⟨Z1971,Z5569,Z1971,Z1971⟩,⟨(R u117 Z2748 117),(R (R (R Z6792 u16 16) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3877,(R (R Z7817 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1320,(R Z5105 u106 106),Z1320,Z1320⟩,⟨Z2143,(R Z5715 u106 106),Z2143,Z2143⟩,⟨(R u57 Z2920 57),Z7010,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4270,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1533,(R Z5231 u87 87),Z1533,Z1533⟩,⟨Z2360,Z5810,Z2360,Z2360⟩,⟨Z3093,Z7159,Z3093,Z3093⟩⟩,⟨⟨Z917,Z4508,Z917,Z917⟩,⟨Z1816,Z5361,Z1816,Z1816⟩,⟨Z2607,(R Z6326 u16 16),Z2607,Z2607⟩,⟨Z3456,(R Z7429 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z7683,Z88⟩,⟨Z1150,Z4690,Z1150,Z1150⟩,⟨(R u111 Z2008 111),Z5585,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2782 117),Z6858,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4126,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1370 91),Z5144,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2215 u47 47),Z5743,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2943 121),(R Z7068 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),Z4305,(R u15 (R u14 Z601 14) 15),(R u15 (R u14 Z601 14) 15)⟩,⟨Z1568,(R Z5265 u87 87),Z1568,Z1568⟩,⟨(R u111 (R u109 Z2430 109) 111),Z5848,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7201 u16 16) u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z989 4),Z4551,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z5397,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2659,Z6470,Z2659,Z2659⟩,⟨Z3538,(R Z7457 u16 16),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,(R Z7737 u30 30),(R u68 Z161 68)⟩,⟨Z1221,Z4712,Z1221,Z1221⟩,⟨Z2047,Z5673,Z2047,Z2047⟩,⟨(R u53 Z2819 53),(R Z6902 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z384,Z4181,Z384,Z384⟩,⟨(R u91 Z1392 91),Z5175,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2248,(R Z5769 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2976 121),Z7087,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4406,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1694 65),(R Z5284 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u16 16) u64 64),Z5867,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨(R u111 Z3254 111),(R Z7301 u16 16),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u53 Z1038 53),(R Z4577 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1909 117),Z5521,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2695,(R (R Z6670 u64 64) u128 128),Z2695,Z2695⟩,⟨Z3594,(R (R (R Z7482 u16 16) u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3837,(R (R Z7781 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4732,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2076,Z5697,Z2076,Z2076⟩,⟨Z2891,Z6947,Z2891,Z2891⟩⟩,⟨⟨(R u14 Z459 14),(R Z4228 u87 87),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1472 u30 30),(R Z5194 u87 87),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2290 u106 106),(R Z5785 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),(R (R Z7127 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4480,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),(R Z5310 u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6122,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3357,Z7384,Z3357,Z3357⟩⟩,⟨⟨Z1099,Z4608,Z1099,Z1099⟩,⟨Z1946,(R Z5544 u106 106),Z1946,Z1946⟩,⟨(R u53 Z2722 53),Z6744,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,Z7541,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3675,Z7574,(R u1 Z13 1)⟩,⟨Z1104,Z4616,Z1104,Z1104⟩,⟨Z1952,(R Z5549 u106 106),Z1952,Z1952⟩,⟨(R u53 Z2732 53),(R Z6769 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3860,Z7797,(R u65 Z213 65)⟩,⟨Z1288,(R Z5064 u87 87),Z1288,Z1288⟩,⟨Z2081,Z5702,Z2081,Z2081⟩,⟨Z2904,Z6974,Z2904,Z2904⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4238 u87 87),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1479,(R Z5204 u87 87),Z1479,Z1479⟩,⟨(R u111 (R u109 Z2322 109) 111),Z5797,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7133 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z882,Z4493,Z882,Z882⟩,⟨Z1779,Z5335,Z1779,Z1779⟩,⟨Z2580,Z6226,Z2580,Z2580⟩,⟨Z3413,(R Z7399 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,Z7656,(R u65 Z33 65)⟩,⟨Z1125,Z4676,Z1125,Z1125⟩,⟨Z1976,Z5574,Z1976,Z1976⟩,⟨(R u53 Z2755 53),(R Z6819 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3882,(R (R Z7832 u64 64) u128 128),(R u15 Z289 15)⟩,⟨Z1330,Z5127,Z1330,Z1330⟩,⟨Z2157,Z5722,Z2157,Z2157⟩,⟨(R u57 Z2927 57),Z7023,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4290,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5248 u87 87) u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2365,Z5815,Z2365,Z2365⟩,⟨(R Z3101 u128 128),(R Z7173 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u91 Z958 91),Z4517,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1827 4),Z5372,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,(R Z6342 u16 16),Z2613,Z2613⟩,⟨Z3467,(R Z7439 u16 16),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3762,Z7703,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,Z4697,Z1155,Z1155⟩,⟨(R u111 Z2018 111),Z5660,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2787 117),Z6870,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4150 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1377 91),(R Z5154 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 Z2222 111),Z5748,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2948 57),(R Z7073 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4376,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 Z1611 32),(R (R Z5271 u87 87) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z5855,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7264 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4562 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z5402,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,(R (R Z6530 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3546,(R Z7463 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3808,(R Z7750 u30 30),(R u68 Z166 68)⟩,⟨(R (R Z1232 u87 87) u96 96),Z4718,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2056,Z5678,Z2056,Z2056⟩,⟨(R u117 Z2834 117),Z6928,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4192 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1418 u27 27),Z5180,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2261,(R Z5774 u106 106),Z2261,Z2261⟩,⟨Z2999,Z7103,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u15 Z730 15) u16 16) u47 47),Z4413,(R (R (R u15 Z730 15) u16 16) u47 47),(R (R (R u15 Z730 15) u16 16) u47 47)⟩,⟨Z1720,(R Z5296 u87 87),Z1720,Z1720⟩,⟨(R u111 Z2487 111),Z5872,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3324,(R (R Z7319 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u117 Z1058 117),(R Z4582 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z5527,Z1924,Z1924⟩,⟨Z2706,Z6694,Z2706,Z2706⟩,⟨Z3615,(R Z7502 u30 30),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R (R (R Z7596 u30 30) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1110,Z4652,Z1110,Z1110⟩,⟨Z1961,Z5555,Z1961,Z1961⟩,⟨(R u117 Z2738 117),(R (R Z6783 u16 16) u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3864,Z7803,Z225⟩,⟨(R Z1310 u30 30),(R Z5071 u87 87),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5706,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2909 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4245 u87 87),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1487,(R Z5223 u87 87),Z1487,Z1487⟩,⟨(R u111 (R u109 Z2332 109) 111),Z5801,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨(R Z3073 u64 64),(R (R Z7144 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z895,Z4498,Z895,Z895⟩,⟨Z1789,Z5352,Z1789,Z1789⟩,⟨Z2584,(R Z6298 u16 16),Z2584,Z2584⟩,⟨Z3424,(R Z7414 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3721,Z7661,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1131,Z4681,Z1131,Z1131⟩,⟨(R Z1998 u47 47),Z5578,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2759 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z304,Z3886,(R (R Z7842 u64 64) u128 128),Z304⟩,⟨Z1336,Z5132,Z1336,Z1336⟩,⟨Z2161,Z5734,Z2161,Z2161⟩,⟨(R u121 Z2932 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4296,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1555 32),(R Z5257 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u109 Z2376 109),Z5841,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7192 u16 16) u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z976 4),Z4533,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z5379 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,(R (R Z6398 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3505,(R (R Z7448 u16 16) u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3776,(R (R Z7711 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u32 Z1187 32),Z4702,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2026,(R Z5665 u106 106),Z2026,Z2026⟩,⟨Z2806,(R (R Z6880 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),Z4168,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1385 91),Z5159,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 Z2233 111),Z5752,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z2952 57),(R Z7077 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4388,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z5275 u87 87) u106 106),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2454,Z5860,Z2454,Z2454⟩,⟨(R Z3209 u125 125),(R (R Z7292 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u68 Z1013 68),(R Z4568 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1881 53),Z5409,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2670,Z6630,Z2670,Z2670⟩,⟨Z3566,(R Z7469 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3827,(R Z7759 u30 30),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),Z4723,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2066,Z5689,Z2066,Z2066⟩,⟨(R u117 Z2846 117),(R (R Z6936 u16 16) u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4208 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1435,Z5185,Z1435,Z1435⟩,⟨Z2268,(R Z5778 u106 106),Z2268,Z2268⟩,⟨(R u57 Z3010 57),Z7112,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4420,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1734,(R Z5302 u87 87),Z1734,Z1734⟩,⟨Z2495,(R Z6042 u16 16),Z2495,Z2495⟩,⟨Z3337,(R (R Z7352 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z1070 u87 87),(R Z4586 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1931,(R Z5532 u106 106),Z1931,Z1931⟩,⟨Z2713,(R Z6721 u30 30),Z2713,Z2713⟩,⟨Z3620,(R (R Z7511 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R (R Z7622 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1116,Z4660,Z1116,Z1116⟩,⟨Z1968,Z5566,Z1968,Z1968⟩,⟨(R u117 Z2744 117),(R Z6788 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z251,Z3874,Z7810,Z251⟩,⟨Z1315,Z5082,Z1315,Z1315⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5711 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2916 57),Z7003,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4258,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1498 u125 125),(R Z5228 u87 87),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5806,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3086,(R (R Z7151 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z913,Z4504,Z913,Z913⟩,⟨Z1813,Z5357,Z1813,Z1813⟩,⟨Z2601,(R Z6314 u16 16),Z2601,Z2601⟩,⟨Z3452,(R (R Z7424 u16 16) u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,Z4685,Z1137,Z1137⟩,⟨(R Z2003 u47 47),Z5582,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2763 53),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3967,(R (R Z7851 u64 64) u128 128),(R (R Z332 u79 79) u87 87)⟩,⟨Z1340,Z5137,Z1340,Z1340⟩,⟨(R Z2210 u47 47),Z5740,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2937 121),(R Z7053 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4302,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1562 32),(R Z5262 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5845,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3179 u64 64),(R Z7196 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z984 4),Z4546,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z5386,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z6442,Z2649,Z2649⟩,⟨Z3531,(R Z7453 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,(R (R Z7729 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u32 Z1200 32),Z4707,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2038,(R Z5669 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2810 53),Z6893,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4176,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1389 91),Z5164,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2243,(R Z5759 u106 106),Z2243,Z2243⟩,⟨(R u57 Z2956 57),Z7082,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4398,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u1 Z1663 1),(R Z5281 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),Z5864,(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7298 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4573 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),Z5415,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2681,(R (R Z6650 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3589,(R Z7475 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3831,Z7772,(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),Z4728,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2071,Z5693,Z2071,Z2071⟩,⟨(R Z2880 u64 64),(R Z6941 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4214 u87 87) u106 106),Z436,Z436⟩,⟨(R Z1469 u30 30),Z5190,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2285,(R Z5782 u106 106),Z2285,Z2285⟩,⟨(R u121 Z3027 121),Z7120,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4474 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R Z5307 u87 87),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6078,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,Z7373,Z3352,Z3352⟩⟩,⟨⟨Z1088,Z4601,Z1088,Z1088⟩,⟨Z1942,Z5540,Z1942,Z1942⟩,⟨Z2717,Z6734,Z2717,Z2717⟩,⟨Z3642,Z7535,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R (R Z7642 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1120,Z4668,Z1120,Z1120⟩,⟨Z1972,Z5570,Z1972,Z1972⟩,⟨(R u117 Z2751 117),(R Z6796 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3878,Z7819,(R Z276 u78 78)⟩,⟨Z1325,Z5108,Z1325,Z1325⟩,⟨Z2147,(R Z5716 u106 106),Z2147,Z2147⟩,⟨(R u57 Z2921 57),Z7012,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4274 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1535,(R Z5232 u87 87),Z1535,Z1535⟩,⟨(R u14 Z2361 14),Z5811,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3094,(R (R Z7162 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z924,Z4510,Z924,Z924⟩,⟨Z1817,Z5362,Z1817,Z1817⟩,⟨Z2608,(R Z6329 u16 16),Z2608,Z2608⟩,⟨Z3458,(R Z7430 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,(R (R Z7684 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,Z4692,Z1151,Z1151⟩,⟨Z2010,Z5586,Z2010,Z2010⟩,⟨(R u117 Z2783 117),Z6859,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4134,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1372 91),(R Z5148 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2216 111),Z5744,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2944 121),(R Z7069 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4306,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u15 Z1569 15),(R Z5266 u87 87),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u111 Z2432 111),Z5849,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R Z3183 u30 30),(R (R Z7237 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u4 Z990 4),Z4552,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z5398,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,Z6474,Z2660,Z2660⟩,⟨Z3539,(R Z7459 u16 16),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3791,(R (R (R Z7740 u30 30) u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1224,Z4713,Z1224,Z1224⟩,⟨Z2050,Z5674,Z2050,Z2050⟩,⟨(R u53 Z2820 53),Z6904,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4182,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1393 91),Z5176,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2254,(R Z5770 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2977 121),Z7088,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4408,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1698 65),(R Z5292 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2481 111),Z5868,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨(R u111 Z3256 111),(R Z7302 u16 16),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u53 Z1039 53),(R Z4578 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5522 u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2697,Z6674,Z2697,Z2697⟩,⟨Z3595,(R (R (R Z7485 u16 16) u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3841,Z7783,(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5057 u87 87),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2077,Z5698,Z2077,Z2077⟩,⟨Z2892,(R (R Z6958 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z464,(R Z4230 u87 87),Z464,Z464⟩,⟨Z1473,(R Z5196 u87 87),Z1473,Z1473⟩,⟨(R Z2291 u106 106),(R Z5786 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3037 121),(R Z7128 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4486,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5311 u87 87),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6174 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3359,(R (R Z7387 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z1100 u30 30),Z4609,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1947,(R Z5545 u106 106),Z1947,Z1947⟩,⟨(R u53 Z2724 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3663,(R (R Z7545 u64 64) u128 128),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3677,Z7576,(R u1 Z15 1)⟩,⟨Z1105,Z4619,Z1105,Z1105⟩,⟨Z1954,(R Z5550 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2735 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3861,Z7798,(R u65 Z214 65)⟩,⟨Z1291,(R Z5066 u87 87),Z1291,Z1291⟩,⟨Z2082,Z5703,Z2082,Z2082⟩,⟨(R Z2906 u128 128),Z6976,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4240 u87 87),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1481,(R Z5205 u87 87),Z1481,Z1481⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5798,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3052,(R (R (R Z7136 u30 30) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z885,Z4494,Z885,Z885⟩,⟨Z1782,Z5336,Z1782,Z1782⟩,⟨Z2581,(R (R Z6230 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3417,(R Z7400 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,Z7658,(R u65 Z34 65)⟩,⟨Z1126,Z4677,Z1126,Z1126⟩,⟨Z1977,Z5575,Z1977,Z1977⟩,⟨(R u53 Z2756 53),Z6821,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z295 15),Z3883,Z7835,(R u15 Z295 15)⟩,⟨Z1331,(R Z5128 u106 106),Z1331,Z1331⟩,⟨Z2158,Z5723,Z2158,Z2158⟩,⟨(R u57 Z2928 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4291,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5249 u87 87),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u14 Z2366 14),Z5816,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3102,(R (R Z7187 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z966 u87 87),Z4528,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1831 4),(R Z5375 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2623,(R (R (R Z6346 u16 16) u64 64) u128 128),Z2623,Z2623⟩,⟨Z3488,(R (R (R Z7443 u16 16) u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,(R (R Z7704 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,Z4698,Z1182,Z1182⟩,⟨(R u111 Z2020 111),Z5661,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2788 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4164,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1379 91),(R Z5155 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2224,Z5749,Z2224,Z2224⟩,⟨(R u57 Z2949 57),(R Z7074 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z659 14),Z4380,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R (R Z5272 u87 87) u106 106),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z5856,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7279,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4564 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z5405,Z1871,Z1871⟩,⟨Z2666,(R Z6538 u30 30),Z2666,Z2666⟩,⟨Z3550,(R Z7464 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3809,(R (R (R Z7753 u30 30) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z4720,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2058,Z5679,Z2058,Z2058⟩,⟨(R u117 Z2835 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4198 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1424 91),Z5181,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2264,(R Z5775 u106 106),Z2264,Z2264⟩,⟨(R u57 Z3000 57),Z7107,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4414,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1723,(R Z5297 u87 87),Z1723,Z1723⟩,⟨(R u111 Z2489 111),(R Z5970 u16 16),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3331,Z7328,Z3331,Z3331⟩⟩,⟨⟨(R u117 Z1059 117),(R Z4583 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1925,Z5528,Z1925,Z1925⟩,⟨Z2707,(R (R Z6698 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3616,Z7503,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,Z7601,(R u65 Z22 65)⟩,⟨Z1113,Z4653,Z1113,Z1113⟩,⟨Z1963,Z5556,Z1963,Z1963⟩,⟨(R u117 Z2740 117),(R Z6784 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z3866,Z7804,Z228⟩,⟨(R Z1311 u30 30),(R Z5072 u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 Z2123 121),Z5707,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2910 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4246 u87 87),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1495 u125 125),(R Z5224 u87 87),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5802,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3074 u64 64),Z7145,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z899,Z4500,Z899,Z899⟩,⟨Z1799,(R Z5353 u106 106),Z1799,Z1799⟩,⟨Z2585,(R Z6302 u16 16),Z2585,Z2585⟩,⟨Z3428,(R Z7417 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3722,Z7662,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1132,Z4682,Z1132,Z1132⟩,⟨Z2000,Z5579,Z2000,Z2000⟩,⟨(R u53 Z2760 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3911,Z7844,(R (R Z328 u79 79) u87 87)⟩,⟨Z1337,Z5134,Z1337,Z1337⟩,⟨Z2162,Z5735,Z2162,Z2162⟩,⟨(R u121 Z2933 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4298,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z5258 u87 87) u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u109 Z2377 109),Z5842,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7193 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z978 4),Z4538,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z5380 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2644,Z6402,Z2644,Z2644⟩,⟨Z3527,(R (R Z7449 u16 16) u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3778,(R (R Z7717 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u32 Z1190 32),Z4704,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2030,(R Z5666 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2807 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4169,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1386 91),Z5161,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2235,(R Z5754 u106 106),Z2235,Z2235⟩,⟨(R u57 Z2953 57),(R Z7078 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u14 Z674 14) u16 16),Z4394,(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5276 u87 87) u106 106),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2465,Z5861,Z2465,Z2465⟩,⟨Z3211,(R Z7294 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4569 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1887 53),Z5412,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2671,Z6634,Z2671,Z2671⟩,⟨Z3570,(R Z7470 u16 16),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3828,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u57 Z1253 57),Z4724,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2067,Z5690,Z2067,Z2067⟩,⟨(R Z2857 u87 87),(R Z6937 u16 16),(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4210 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1436,Z5187,Z1436,Z1436⟩,⟨Z2274,(R Z5779 u106 106),Z2274,Z2274⟩,⟨(R u57 Z3011 57),Z7114,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4470,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1744,(R Z5303 u87 87),Z1744,Z1744⟩,⟨Z2498,(R Z6043 u16 16),Z2498,Z2498⟩,⟨Z3339,(R Z7358 u30 30),Z3339,Z3339⟩⟩,⟨⟨Z1076,(R Z4588 u106 106),Z1076,Z1076⟩,⟨Z1935,Z5535,Z1935,Z1935⟩,⟨Z2714,Z6725,Z2714,Z2714⟩,⟨Z3633,Z7518,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R (R Z7626 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1117,Z4662,Z1117,Z1117⟩,⟨Z1969,Z5567,Z1969,Z1969⟩,⟨(R u117 Z2745 117),(R Z6789 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,Z3875,(R (R Z7811 u64 64) u128 128),Z264⟩,⟨Z1316,Z5084,Z1316,Z1316⟩,⟨Z2138,(R Z5713 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2917 57),Z7005,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z546,Z4266,Z546,Z546⟩,⟨(R Z1499 u125 125),(R Z5229 u87 87),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2348,Z5807,Z2348,Z2348⟩,⟨Z3087,Z7154,Z3087,Z3087⟩⟩,⟨⟨Z914,Z4505,Z914,Z914⟩,⟨Z1814,Z5359,Z1814,Z1814⟩,⟨Z2602,(R Z6319 u16 16),Z2602,Z2602⟩,⟨Z3454,(R Z7425 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R (R Z7677 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1141,Z4686,Z1141,Z1141⟩,⟨Z2004,Z5583,Z2004,Z2004⟩,⟨(R u117 Z2780 117),Z6852,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3970,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u91 Z1368 91),Z5141,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2212 u47 47),Z5741,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2938 121),(R Z7058 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4303,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5263 u87 87),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5846,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7197 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z986 4),Z4548,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z5387,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2656,Z6462,Z2656,Z2656⟩,⟨Z3534,(R Z7455 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3786,(R (R Z7732 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u32 Z1202 32),Z4708,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2040,(R Z5670 u106 106),Z2040,Z2040⟩,⟨(R u53 Z2817 53),Z6897,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4177,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1390 91),Z5172,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2244,(R Z5760 u106 106),Z2244,Z2244⟩,⟨(R u121 Z2973 121),Z7083,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4400,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u65 Z1689 65),(R Z5282 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),Z5865,(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7299 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4574 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5416,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2693,Z6654,Z2693,Z2693⟩,⟨Z3591,(R (R (R Z7478 u16 16) u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,(R (R Z7775 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),Z4729,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,Z5694,Z2072,Z2072⟩,⟨(R Z2881 u64 64),(R Z6942 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4216 u87 87) u106 106),Z440,Z440⟩,⟨(R Z1470 u30 30),Z5191,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2287,(R Z5783 u106 106),Z2287,Z2287⟩,⟨(R u121 Z3028 121),Z7123,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4476 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u106 106),(R Z5308 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3353,(R (R Z7376 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z1097 u30 30),Z4604,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1943,Z5541,Z1943,Z1943⟩,⟨Z2718,(R Z6738 u30 30),Z2718,Z2718⟩,⟨Z3644,Z7537,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R Z7643 u30 30),(R u65 Z30 65)⟩,⟨Z1122,Z4672,Z1122,Z1122⟩,⟨Z1973,Z5571,Z1973,Z1973⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z6805 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z279 u78 78),Z3879,(R (R Z7822 u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1326,Z5109,Z1326,Z1326⟩,⟨Z2149,Z5718,Z2149,Z2149⟩,⟨(R u57 Z2922 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4275 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1544,(R Z5233 u87 87),Z1544,Z1544⟩,⟨Z2362,Z5812,Z2362,Z2362⟩,⟨Z3098,(R (R Z7166 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z930,Z4512,Z930,Z930⟩,⟨Z1818,Z5366,Z1818,Z1818⟩,⟨Z2609,(R Z6330 u16 16),Z2609,Z2609⟩,⟨Z3460,(R (R (R Z7433 u16 16) u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,(R (R Z7687 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1152,Z4693,Z1152,Z1152⟩,⟨(R u111 Z2011 111),(R Z5653 u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2784 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4141,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1373 91),(R Z5150 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2219,Z5745,Z2219,Z2219⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7070 u16 16),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u109 Z644 109),Z4308,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u15 Z1573 15),(R Z5267 u87 87),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 Z2433 111),Z5850,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7247 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4553 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z5399,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z6486,Z2661,Z2661⟩,⟨Z3540,(R (R (R Z7460 u16 16) u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R Z7743 u30 30),(R u68 Z163 68)⟩,⟨(R (R Z1229 u87 87) u96 96),Z4714,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2052,Z5675,Z2052,Z2052⟩,⟨(R u53 Z2821 53),Z6913,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4185,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,Z5177,Z1394,Z1394⟩,⟨Z2256,(R Z5771 u106 106),Z2256,Z2256⟩,⟨(R u121 Z2979 121),Z7091,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4409,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1700 65),(R Z5293 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2482 111),Z5869,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨(R u111 Z3257 111),(R Z7303 u16 16),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u53 Z1041 53),(R Z4579 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1913 117),Z5523,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2703,Z6682,Z2703,Z2703⟩,⟨Z3596,(R (R (R Z7488 u16 16) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3854,(R (R Z7786 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5059 u87 87),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2078,Z5699,Z2078,Z2078⟩,⟨Z2895,Z6967,Z2895,Z2895⟩⟩,⟨⟨(R Z487 u78 78),(R Z4233 u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1474,(R Z5197 u87 87),Z1474,Z1474⟩,⟨(R Z2292 u106 106),(R Z5787 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7129 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4488,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,(R Z5312 u87 87),Z1770,Z1770⟩,⟨Z2560,Z6186,Z2560,Z2560⟩,⟨Z3373,(R (R Z7391 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z1101 u30 30),Z4610,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1948,(R Z5546 u106 106),Z1948,Z1948⟩,⟨(R u53 Z2725 53),(R Z6749 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3671,Z7548,Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35817 ok35817)
