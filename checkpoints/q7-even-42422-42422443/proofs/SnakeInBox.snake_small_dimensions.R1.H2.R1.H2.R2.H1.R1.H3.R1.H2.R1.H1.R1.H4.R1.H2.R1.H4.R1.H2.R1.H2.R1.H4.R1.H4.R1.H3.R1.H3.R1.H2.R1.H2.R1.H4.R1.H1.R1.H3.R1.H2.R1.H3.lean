import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s37778 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 8560081975002093977638) (lf 90117)) (node (lf 3825541157) (lf 9371927861033094037534) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 1117018059967430756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210991) (lf 1153006176531857422) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 963857190736281630) (lf 8191210153817619808312) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 1117012562409111596) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 1022424877887946778) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 6789122477532624715798) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 918836587625283642) (lf 8560226107782356140102) (lf 1269787)) (node (lf 11585104751532957909018) (lf 1116994970222805044) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6376054815) (lf 124807858847814) (lf 6376054815) (lf 6376054815)) (node (lf 141304358887647) (lf 720660608948895770) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606218043535) (lf 1144050653250650119) (lf 122606218043535) (lf 122606218043535)) (node (lf 13758963909) (lf 1135009369001164858) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755045) (lf 6493974566855176880140) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391789) (lf 8560118000500578123808) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106663500660870) (lf 3285391) (lf 8560118009296671146032) (lf 106663500660870)) (node (lf 1400875) (lf 95661001654316) (lf 1400875) (lf 1400875)) (node (lf 16040845521) (lf 1022401787203895308) (lf 16040845521) (lf 16040845521)) (node (lf 974965) (lf 8191102044336818536462) (lf 974965) (lf 974965))) (node (node (lf 9961448981879765196806) (lf 102263641554988) (lf 1153043562746331192) (lf 9961448981879765196806)) (node (lf 3557187619) (lf 1144050653250650156) (lf 3557187619) (lf 3557187619)) (node (lf 122609976631447) (lf 140752723378208) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456441) (lf 846773497035620374) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319067) (lf 963882476215304199) (lf 1153049061915164752) (lf 1319067)) (node (lf 16912982202) (lf 1035947767908483124) (lf 16912982202) (lf 16912982202)) (node (lf 1144036915530088606) (lf 1130525565012131902) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3162371) (lf 103364428529690) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 7527055295275178770462) (lf 270353) (lf 270353)) (node (lf 8486466154191170060422) (lf 8486529206778466173004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425608) (lf 846773496364531724) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440955) (lf 8191210140623480274976) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598021) (lf 3424633) (lf 7305793455477668479024) (lf 598021)) (node (lf 11068262641749675245580) (lf 126450682724396) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7583965261) (lf 140752723214348) (lf 7583965261) (lf 7583965261)) (node (lf 2023651) (lf 936852086116188174) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 139647037456428) (lf 114361826508880) (lf 5435957261)) (node (lf 12819308711) (lf 9297996778346138517550) (lf 12819308711) (lf 12819308711)) (node (lf 12691900403601495359512) (lf 1022431475763118118) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1040507) (lf 891816090379272214) (lf 1040507) (lf 1040507))) (node (node (lf 18144022421519) (lf 1135024762902249558) (lf 18144022421519) (lf 18144022421519)) (node (lf 140200551866543) (lf 1144050653250650164) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 1022439175163199568) (lf 843875) (lf 843875)) (node (lf 3195149) (lf 6125057710773940551712) (lf 3195149) (lf 3195149))) (node (node (lf 55528357437477) (lf 1116979577059967006) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399365) (lf 9371927891819419615318) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 140750105968652) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342661) (lf 1153035864554209312) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006739467) (lf 3408255) (lf 999895880608481328) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 1026932871938015276) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698602707) (lf 140754333843470) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 999877188910809102) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422773267) (lf 112155286732807) (lf 8191291221909447508030) (lf 3422773267)) (node (lf 1107989974287171734) (lf 8486529190285791756334) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245066907) (lf 1044959919931719728) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153060609606975724) (lf 8191291199919214952470) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88521357615255) (lf 1117018060974129252) (lf 88521357615255) (lf 88521357615255)) (node (lf 1597507) (lf 8412697184591615311930) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 6789041407241773760524) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244315) (lf 846773497706709024) (lf 3244315) (lf 3244315))) (node (node (lf 10847144904496058220550) (lf 918821192918990878) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1794251) (lf 9298185953719744233562) (lf 1794251) (lf 1794251)) (node (lf 8389533805) (lf 846759202847375374) (lf 8389533805) (lf 8389533805)) (node (lf 3473751) (lf 846777896021721124) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548871) (lf 3457381) (lf 140750106181670) (lf 548871)) (node (lf 7046897705) (lf 9298185920734395400222) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 9372063007504822370404) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 6789122473134578204686) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 1035914784774340638) (lf 882806688208945208) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 125351842578476) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151126) (lf 1022413883174158368) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023655) (lf 7305631311597431685142) (lf 2023655) (lf 2023655))) (node (node (lf 10404224882845061103626) (lf 1026922976333217799) (lf 140750776664134) (lf 10404224882845061103626)) (node (lf 105016045559987) (lf 981896874993221684) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364451359) (lf 124809066807384) (lf 69825364451359) (lf 69825364451359)) (node (lf 140203773386943) (lf 6789194537325686030362) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8191075032088930599054) (lf 86864908615710) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 8043744298613848326220) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 7231844329804901122060) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 891816091050360864) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3457393) (lf 936852088397889584) (lf 1105927)) (node (lf 3020251147) (lf 981880382318559276) (lf 3020251147) (lf 3020251147)) (node (lf 13624729743) (lf 1022413881831981068) (lf 13624729743) (lf 13624729743)) (node (lf 974947) (lf 7231916388498450808846) (lf 974947) (lf 974947))) (node (node (lf 96217938911371) (lf 119852807585797) (lf 104466221858878) (lf 96217938911371)) (node (lf 1532083) (lf 981880382318608430) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571270) (lf 1022418281489170468) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283577) (lf 792716003963699222) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1548443) (lf 1026932874287022156) (lf 8560289168072744091736) (lf 1548443)) (node (lf 8523341883) (lf 1144034160575987764) (lf 8523341883) (lf 8523341883)) (node (lf 6376071249) (lf 124807723843652) (lf 6376071249) (lf 6376071249)) (node (lf 3293443) (lf 7969849208440028119066) (lf 3293443) (lf 3293443))) (node (node (lf 2617548835) (lf 8486285987109820284958) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 9371972922318135263308) (lf 5973286983) (lf 5973286983)) (node (lf 1117020816129196200) (lf 7674638245168773726220) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3350935) (lf 7674728328156437577760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335897) (lf 3539321) (lf 1153029268558086192) (lf 335897)) (node (lf 11068532857727317475340) (lf 139646432870444) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027432137) (lf 1022407284896333838) (lf 14027432137) (lf 14027432137)) (node (lf 1859795) (lf 140750105985038) (lf 1859795) (lf 1859795))) (node (node (lf 9731956877) (lf 981880385338818606) (lf 118759873019992) (lf 9731956877)) (node (lf 16577405095) (lf 918829989012013102) (lf 16577405095) (lf 16577405095)) (node (lf 16711885001) (lf 140752723427366) (lf 16711885001) (lf 16711885001)) (node (lf 2089211) (lf 999902481436360726) (lf 2089211) (lf 2089211))) (node (node (lf 52229017165839) (lf 1035947770123173978) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325151) (lf 8486421110491804434490) (lf 17114325151) (lf 17114325151)) (node (lf 1892579) (lf 999917871176597592) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 7010501426313609642016) (lf 3162383) (lf 3162383))) (node (node (lf 88255274378863047984037892) (lf 7896044219945569435678) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 1035945569556414550) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 1153025967607234572) (lf 1941707) (lf 1941707)) (node (lf 3293511) (lf 1153040262600785952) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1812062219) (lf 3539327) (lf 1153043562209460272) (lf 1812062219)) (node (lf 97318524477583) (lf 1135019264605519916) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777875) (lf 1022418280549646358) (lf 1777875) (lf 1777875)) (node (lf 2007269) (lf 1153049057485979662) (lf 2007269) (lf 2007269))) (node (node (lf 10256524826167014998022) (lf 126450682724357) (lf 1153040264614051902) (lf 10256524826167014998022)) (node (lf 3825639449) (lf 1035923579323858990) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331803290) (lf 124807187726392) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1139548161054703804) (lf 1044917583902113814) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105014166282391) (lf 126451354222599) (lf 105014166282391) (lf 105014166282391)) (node (lf 8338874188302428700867) (lf 9298140900131284402234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1152999579327774732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178789) (lf 7969786161343779700768) (lf 3178789) (lf 3178789))) (node (node (lf 15503532199) (lf 8043744273325080887326) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 9298194960918998990938) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 675618015605342222) (lf 7315693645) (lf 7315693645)) (node (lf 3359067) (lf 8560118002699601379364) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 1153040263003439142) (lf 286739)) (node (lf 15637749927) (lf 9298194927933650157598) (lf 15637749927) (lf 15637749927)) (node (lf 936861435992506508) (lf 9298276032309361573990) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718383) (lf 7674566188674247294990) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758505101) (lf 1134993975837704199) (lf 8560226100085774745656) (lf 13758505101)) (node (lf 91882494582086001678942224) (lf 126451354222636) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110882003) (lf 1022421579755667488) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164312) (lf 8560009908611962896406) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698143899) (lf 1035930177937129530) (lf 8191327260602071187536) (lf 14698143899)) (node (lf 105015911276699) (lf 1117004865827602484) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099679) (lf 124809469460574) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099197104318) (lf 8191147086930162090010) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140077751713934) (lf 981871586225520670) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736542807803314182) (lf 9150548943038434689100) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642313) (lf 8191075021639542636556) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 999902482107449376) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3359091) (lf 1044938479454978096) (lf 581639)) (node (lf 11745452195) (lf 1116988373152940076) (lf 11745452195) (lf 11745452195)) (node (lf 16040845455) (lf 1022421578413490188) (lf 16040845455) (lf 16040845455)) (node (lf 811059) (lf 8560081961807954444302) (lf 811059) (lf 811059))) (node (node (lf 6420178585566483398790) (lf 125351036813319) (lf 107764756742212) (lf 6420178585566483398790)) (node (lf 1387139475112869924) (lf 1144009971319865390) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9076798002144061472918) (lf 1022431475628900388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 7231952421693516349462) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12684894349) (lf 1117004866834595916) (lf 140752387293276) (lf 12684894349)) (node (lf 34638576082975) (lf 1144039658134208564) (lf 34638576082975) (lf 34638576082975)) (node (lf 6241853473) (lf 1022431477910601798) (lf 6241853473) (lf 6241853473)) (node (lf 3383707) (lf 936833391063072794) (lf 3383707) (lf 3383707))) (node (node (lf 11476983971) (lf 9371729702649489375262) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 1117004865827897420) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 7010591487311040937996) (lf 892971) (lf 892971)) (node (lf 3473729) (lf 1153029267484344352) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1187975) (lf 3391869) (lf 936845485690978352) (lf 1187975)) (node (lf 26941189316623) (lf 1026922976333217836) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 124807187382286) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 8560145012202737745934) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 1035923578652311557) (lf 17181409372) (lf 10805715085)) (node (lf 12013854871) (lf 8486466139891008454702) (lf 12013854871) (lf 12013854871)) (node (lf 51133398212635) (lf 1022425978875985968) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 855766398747000854) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 34636696870927) (lf 1117012563415990362) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228325409) (lf 9371864826031473524794) (lf 4228325409) (lf 4228325409)) (node (lf 57731139018789) (lf 124809468690524) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293455) (lf 8560027928508030550048) (lf 3293455) (lf 3293455))) (node (node (lf 125355601207458) (lf 837756399626174494) (lf 125355601207458) (lf 125355601207458)) (node (lf 6107521091) (lf 1117010363386036310) (lf 6107521091) (lf 6107521091)) (node (lf 1958059) (lf 999876089399181324) (lf 1958059) (lf 1958059)) (node (lf 3440973) (lf 8560289137286418513952) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10403029131) (lf 86864371630087) (lf 936852088934760504) (lf 10403029131)) (node (lf 131403384938639) (lf 1035945568885194796) (lf 131403384938639) (lf 131403384938639)) (node (lf 2007257) (lf 1022425977131155478) (lf 2007257) (lf 2007257)) (node (lf 8121147479) (lf 7010456384819777716246) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429708439) (lf 9060614196) (lf 8560181070686570725444) (lf 14429708439)) (node (lf 8120639513) (lf 1144009971320356910) (lf 8120639513) (lf 8120639513)) (node (lf 8389369947) (lf 1044959920468590648) (lf 8389369947) (lf 8389369947)) (node (lf 69826438225983) (lf 1153049058022850582) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 122608365609119) (lf 1135033558256893957) (lf 122608365609119) (lf 122608365609119)) (node (lf 11953832472922519257092) (lf 9150611983537613340730) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 7231799293808627335180) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326245) (lf 1153018272367902752) (lf 3326245) (lf 3326245))) (node (node (lf 15503581351) (lf 9150548917749667250206) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 1144034160576168026) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 5903651735997144842254) (lf 7315497005) (lf 7315497005)) (node (lf 3490139) (lf 7674728330355460833316) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 7674674293757002055728) (lf 1138823)) (node (lf 12416589993) (lf 1144001175227334686) (lf 12416589993) (lf 12416589993)) (node (lf 14966989003) (lf 1144052852273938544) (lf 14966989003) (lf 14966989003)) (node (lf 13577312605488510992432) (lf 8560009904213916385294) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 25840603750411) (lf 3490021381) (lf 999900278654992440) (lf 25840603750411)) (node (lf 97318457376912) (lf 136347495825452) (lf 97318457376912) (lf 97318457376912)) (node (lf 122610110881943) (lf 1022435873407041568) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496542763149099064) (lf 7231871356900223533078) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 102815008776331) (lf 1116994971229945914) (lf 1044949469739319376) (lf 102815008776331)) (node (lf 9224227824150619963546) (lf 117655261069364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587351) (lf 17181728956) (lf 17114587351) (lf 17114587351)) (node (lf 141304291885304) (lf 7674674281662374150170) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 2214846481) (lf 1116979577059901470) (lf 2214846481) (lf 2214846481)) (node (lf 14430036163) (lf 8486484170782192386124) (lf 14430036163) (lf 14430036163)) (node (lf 136904835916005) (lf 6789140486433576091660) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277113) (lf 7305766425083811184672) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1630343) (lf 3506547) (lf 855780692398161968) (lf 1630343)) (node (lf 12550758539) (lf 112155286732844) (lf 12550758539) (lf 12550758539)) (node (lf 1071978771065159822) (lf 1022435872064864268) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007267) (lf 8191183109130111352846) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 9060614188) (lf 108864268369990) (lf 3288473615)) (node (lf 1387172460663054372) (lf 8412553062806469427246) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 8120901719) (lf 140752723410980) (lf 8120901719) (lf 8120901719)) (node (lf 9187586568371679461560) (lf 8560117995003019984918) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18144022454295) (lf 1026938371845161046) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819325103) (lf 136347495825460) (lf 12819325103) (lf 12819325103)) (node (lf 1585318752055656480) (lf 1044959921408114758) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3260681) (lf 140747823874074) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 981871586225586206) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 9372062994310682837068) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 828739303424589836) (lf 909355) (lf 909355)) (node (lf 3178821) (lf 7969930276531855818784) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646737) (lf 3506557) (lf 972874282710007856) (lf 1646737)) (node (lf 91276186993368266130636814) (lf 1135009369000722476) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6107586579) (lf 1022435872199081998) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 1153030365788028942) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071633) (lf 1116988374160179246) (lf 7674737351848366751806) (lf 14027071633)) (node (lf 855785096216887446) (lf 981880383795314734) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584825608357357895706) (lf 1022435874480783408) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1711436586065690716) (lf 882787996511272982) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 52228882882575) (lf 1035953265466703879) (lf 52228882882575) (lf 52228882882575)) (node (lf 175926021652512) (lf 963872582355566650) (lf 175926021652512) (lf 175926021652512)) (node (lf 134705812644005) (lf 140752723886174) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 7010510433512864399392) (lf 3277079) (lf 3277079))) (node (node (lf 56628003282983) (lf 7896125284738862252062) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980291) (lf 9372081014206750490710) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 5682272792713718054926) (lf 1663147) (lf 1663147)) (node (lf 3342673) (lf 6789194542823244169252) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11476787339) (lf 837756401169678366) (lf 140750106329144) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 1144031961552699436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106587207) (lf 1044959918186889238) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114800375) (lf 8559982887014198624278) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893719) (lf 139646432870405) (lf 140750642446404) (lf 5972893719)) (node (lf 1531963) (lf 981886979388424244) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 124807321976894) (lf 6376087639) (lf 6376087639)) (node (lf 14093884496544365527102) (lf 7010483408616565243930) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014032031887) (lf 136348502524016) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953940561512800755716) (lf 9150620990736868098106) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076843046387410583718) (lf 6493947545257412608012) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260711) (lf 7674674284960909033504) (lf 3260711) (lf 3260711))) (node (node (lf 3288670247) (lf 8486484145493424947230) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947140) (lf 1035953266137808996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 138554371768524) (lf 7969687072256372719630) (lf 138554371768524) (lf 138554371768524)) (node (lf 3408225) (lf 1044925280483508260) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 1153018272770555942) (lf 155653)) (node (lf 7046766629) (lf 8486529181489698734110) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 1135032458745348196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735143) (lf 6051252710184853962766) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 981871589245796382) (lf 8560145035292481929272) (lf 1155085)) (node (lf 62125695688749) (lf 1135026961187029036) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 124804905271322) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783959) (lf 846764700942467094) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738740763) (lf 963872583899070522) (lf 1153040265150922822) (lf 50031738740763)) (node (lf 11585104751532957843482) (lf 1135009369000722484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8523603999) (lf 114361826566224) (lf 8523603999) (lf 8523603999)) (node (lf 141304358887615) (lf 8191075029336124031002) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122608365592727) (lf 1144050653854679160) (lf 122608365592727) (lf 122608365592727)) (node (lf 15369576645) (lf 1144016568390123578) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642343) (lf 6789122472035066576908) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440941) (lf 1153022670414479392) (lf 3440941) (lf 3440941)))) (node (node (node (lf 106501) (lf 3375473) (lf 1153022671488221232) (lf 106501)) (node (lf 3154485291) (lf 837765192095219756) (lf 3154485291) (lf 3154485291)) (node (lf 14966988943) (lf 1022405085738827788) (lf 14966988943) (lf 14966988943)) (node (lf 958563) (lf 1153012773601722382) (lf 958563) (lf 958563))) (node (node (lf 9961448981879698046982) (lf 112155286667269) (lf 1153049060304551992) (lf 9961448981879698046982)) (node (lf 3557187603) (lf 1144052852273938476) (lf 3557187603) (lf 3557187603)) (node (lf 118211661586583) (lf 140754333990944) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 7010555464011580047382) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805797005) (lf 963882479503720524) (lf 999917870841036888) (lf 10805797005)) (node (lf 1564735) (lf 119854284357684) (lf 1564735) (lf 1564735)) (node (lf 6376104025) (lf 1044959920871243838) (lf 6376104025) (lf 6376104025)) (node (lf 3195139) (lf 1044938477978583066) (lf 3195139) (lf 3195139))) (node (node (lf 10805829777) (lf 7895990176750040891422) (lf 10805829777) (lf 10805829777)) (node (lf 1646665) (lf 1026932872743518284) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425576) (lf 7010555458514021908492) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473723) (lf 8560145022098342395936) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204817) (lf 3449251) (lf 7674728336952530599984) (lf 204817)) (node (lf 11068532859376786292772) (lf 7516618796) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7583965257) (lf 1022399588314824718) (lf 7583965257) (lf 7583965257)) (node (lf 2023635) (lf 103363623223310) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 95666571739182) (lf 999913479102775376) (lf 3288604689)) (node (lf 12819308695) (lf 9371783754641110941742) (lf 12819308695) (lf 12819308695)) (node (lf 14564384969) (lf 1022435873809694758) (lf 14564384969) (lf 14564384969)) (node (lf 1007707) (lf 936852086653059094) (lf 1007707) (lf 1007707))) (node (node (lf 34636831121431) (lf 1144031962157006934) (lf 34636831121431) (lf 34636831121431)) (node (lf 140200551866527) (lf 7896125300132025040954) (lf 140200551866527) (lf 140200551866527)) (node (lf 811075) (lf 1044959922079203408) (lf 811075) (lf 811075)) (node (lf 3244301) (lf 6493992592248802672672) (lf 3244301) (lf 3244301))) (node (node (lf 55528894308389) (lf 1134993975837884446) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 8486529212276024311894) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 7674701295563557027852) (lf 1958125) (lf 1958125)) (node (lf 3162439) (lf 972865486616985632) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1812045835) (lf 3441023) (lf 1044931877553274928) (lf 1812045835)) (node (lf 105015240155307) (lf 1035940071326973996) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430134467) (lf 1022401787874983958) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 1044913185855602702) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 112159246352436) (lf 8560226103384309628990) (lf 1237015)) (node (lf 1107989973884518550) (lf 1026916380069101614) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610245001371) (lf 140752723509296) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445872513900345131196) (lf 1153035863883120662) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521357615247) (lf 1135032459483644004) (lf 88521357615247) (lf 88521357615247)) (node (lf 4765294659) (lf 8486484160886587736122) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 7010402336126691033100) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 7010555469509138186272) (lf 3277083) (lf 3277083))) (node (node (lf 10847144907794660253702) (lf 9150503881753393463326) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1663115) (lf 9371972930014716657754) (lf 1663115) (lf 1663115)) (node (lf 7584194637) (lf 7010438366023221690382) (lf 7584194637) (lf 7584194637)) (node (lf 3490135) (lf 7674674287159932289060) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3506533) (lf 7674701309857208188966) (lf 155659)) (node (lf 11342766245) (lf 9371972897029367824414) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 1117019159479058534) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958119) (lf 846764700405596174) (lf 1958119) (lf 1958119))) (node (node (lf 9887797121270128132100) (lf 86870479208478) (lf 8560172056890246201400) (lf 9887797121270128132100)) (node (lf 7583703085) (lf 1117018059967332396) (lf 7583703085) (lf 7583703085)) (node (lf 103367511405016791359471638) (lf 1022418281220735008) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023639) (lf 7674566193072293806102) (lf 2023639) (lf 2023639))) (node (node (lf 10404368998033136959498) (lf 1026922978682372154) (lf 1153043563685855302) (lf 10404368998033136959498)) (node (lf 105016045559963) (lf 1026932871938015284) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 12617277532) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106334) (lf 846773497304055834) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191210140627843104918) (lf 837756396002181150) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630687899719) (lf 8412679180088710447180) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 7305631306099873546252) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457327) (lf 936852087324147744) (lf 3457327) (lf 3457327)))) (node (node (node (lf 122887) (lf 3482023) (lf 972880885416919088) (lf 122887)) (node (lf 3959808043) (lf 1026916379263352876) (lf 3959808043) (lf 3959808043)) (node (lf 14966939791) (lf 1022418279878557708) (lf 14966939791) (lf 14966939791)) (node (lf 974931) (lf 7674638246268285353998) (lf 974931) (lf 974931))) (node (node (lf 10671480971) (lf 119852807585799) (lf 999903583498125374) (lf 10671480971)) (node (lf 1466531) (lf 1026916379263402030) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 103365099675684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 8191147084731138834454) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12684845197) (lf 1035940071326973957) (lf 1153043564893814872) (lf 12684845197)) (node (lf 4228243487) (lf 1035953265466703924) (lf 4228243487) (lf 4228243487)) (node (lf 6376071201) (lf 1022439174357893188) (lf 6376071201) (lf 6376071201)) (node (lf 3416479) (lf 8560145018799807512602) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 783713204097630238) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 1035940071998275660) (lf 7047028807) (lf 7047028807)) (node (lf 1117020815994978472) (lf 792710506405560332) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3375425) (lf 882793494069411872) (lf 3375425) (lf 3375425)))) (node (node (node (lf 598041) (lf 3187075) (lf 8560181059691454447664) (lf 598041)) (node (lf 11068532859376786243596) (lf 918836583665713196) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027432081) (lf 1022408384407977998) (lf 14027432081) (lf 14027432081)) (node (lf 1859763) (lf 7674701296663068655630) (lf 1859763) (lf 1859763))) (node (node (lf 10805715087) (lf 1026916379263352837) (lf 999917877149286488) (lf 10805715087)) (node (lf 16577405079) (lf 9150503890549486485550) (lf 16577405079) (lf 16577405079)) (node (lf 136354006221000) (lf 1022418282294476848) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056411) (lf 1044938477710147606) (lf 2056411) (lf 2056411))) (node (node (lf 17044242358287) (lf 119854284357637) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551768223) (lf 918836586081779770) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 1022439175700070488) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 7231862355198526914592) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414891845003001860) (lf 8043618172535514284062) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638143177) (lf 9150621006130030886998) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 882782498953134092) (lf 1941675) (lf 1941675)) (node (lf 3342663) (lf 999887084515459104) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033287691) (lf 126452897726469) (lf 1153049059767681072) (lf 5033287691)) (node (lf 105015240155279) (lf 1144026463994478636) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728709) (lf 103364160151574) (lf 1728709) (lf 1728709)) (node (lf 2023543) (lf 5903651740395191353366) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 126452897726516) (lf 999903577189875774) (lf 84023517438318590189256710)) (node (lf 8120639541) (lf 9371981913024715604014) (lf 8120639541) (lf 8120639541)) (node (lf 1126020317460381850) (lf 1022431476971077688) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089087) (lf 140747555438614) (lf 2089087) (lf 2089087))) (node (node (lf 122606352326807) (lf 126452897808486) (lf 122606352326807) (lf 122606352326807)) (node (lf 1613893) (lf 9371927876426256826426) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 5903633720499123699724) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 792721501521838112) (lf 3195173) (lf 3195173))) (node (node (lf 11745419427) (lf 8412679154799943008286) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921869) (lf 9371981937213971415130) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 8191029986742780477454) (lf 7315693613) (lf 7315693613)) (node (lf 3391835) (lf 936852087592583204) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 999890383050342438) (lf 548883)) (node (lf 11879653541) (lf 9371981904228622581790) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027697804) (lf 9372063008604333998182) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958063) (lf 7969714093854136991758) (lf 1958063) (lf 1958063))) (node (node (lf 112159850864778) (lf 1134993976576671774) (lf 1153035866164822072) (lf 112159850864778)) (node (lf 97318457376912) (lf 1117019159478976556) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311441748119) (lf 1022424878290599968) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 1153009475603660822) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 102262098051077) (lf 8560262142076933308496) (lf 12550627467)) (node (lf 105015911211163) (lf 1144026463994478644) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587355) (lf 127555966140515) (lf 17114587355) (lf 17114587355)) (node (lf 9408965512754617893054) (lf 8560081968405024210970) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1318945) (lf 1026907583170314270) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 9298122895628379537484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 8560009903114404757516) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 1044938478381236256) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171591) (lf 3391859) (lf 140750106263600) (lf 1171591)) (node (lf 12550791339) (lf 1135002771930857516) (lf 12550791339) (lf 12550791339)) (node (lf 1071978771065159878) (lf 1022424876948422668) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 679987) (lf 1153018271159943182) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 125353386082348) (lf 1044942878306795588) (lf 1187857)) (node (lf 11363716797751741530148) (lf 7527109347266800336942) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798001593970114710) (lf 1022435873675477028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360920) (lf 7674674279463350894614) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1548429) (lf 1135019265344110668) (lf 140753058463836) (lf 1548429)) (node (lf 69823216705583) (lf 126451354222644) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241787937) (lf 1022435875957178438) (lf 6241787937) (lf 6241787937)) (node (lf 3178761) (lf 8191291202118238208026) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 837756396002246686) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 1135019264605814860) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 7231952416195958210572) (lf 909411) (lf 909411)) (node (lf 3506497) (lf 7674737335355692335136) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1384583) (lf 3416479) (lf 8191291214212866113584) (lf 1384583)) (node (lf 25841409253391) (lf 1035930175722176556) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839151171) (lf 1022424877082640398) (lf 5839151171) (lf 5839151171)) (node (lf 8389599349) (lf 1153025967741452302) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879456909) (lf 1035923580867362862) (lf 140752388063326) (lf 11879456909)) (node (lf 12819161239) (lf 963865985285799982) (lf 12819161239) (lf 12819161239)) (node (lf 52232909840411) (lf 936845486160740400) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020088513050675347548) (lf 8560145016600784257046) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52228882915343) (lf 1135026961925505114) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228259873) (lf 8043744288718243676218) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280644) (lf 127558583386204) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 1153011675298037792) (lf 3162391) (lf 3162391))) (node (node (lf 15302172834) (lf 9150422816960100646942) (lf 15302172834) (lf 15302172834)) (node (lf 6107521035) (lf 1135024762163953750) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 140746884349964) (lf 1859787) (lf 1859787)) (node (lf 3457357) (lf 1153043561135718432) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11476770955) (lf 86870478651422) (lf 972880885953790008) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 117655261069356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 2007237) (lf 1022435872735952918) (lf 2007237) (lf 2007237)) (node (lf 8523800679) (lf 7231817313704694988822) (lf 8523800679) (lf 8523800679))) (node (node (lf 117658348609670) (lf 136347495333893) (lf 8560226106682844512324) (lf 117658348609670)) (node (lf 11511308765289616048152) (lf 9372080992216517935150) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718605901) (lf 140752723574840) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544902529118) (lf 6051252716781923729434) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 87421577519247) (lf 1135033558995271782) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681079912863791333380) (lf 9298185936127558189114) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 675616916093714444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 846777895753285664) (lf 3162407) (lf 3162407))) (node (node (lf 8486285992611741450374) (lf 9298122870339612098590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140365) (lf 9298276025712291807322) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 6493947546356924235790) (lf 16980484325) (lf 16980484325)) (node (lf 3539291) (lf 936838888621211684) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3359083) (lf 7969822198936891752496) (lf 1335431)) (node (lf 15637815465) (lf 9298275992726942973982) (lf 15637815465) (lf 15637815465)) (node (lf 14966988999) (lf 16845865059) (lf 14966988999) (lf 14966988999)) (node (lf 13577312605488510795824) (lf 1153009475066789902) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81604190059559036492267526) (lf 9060122668) (lf 1044936275599786040) (lf 81604190059559036492267526)) (node (lf 11879645328) (lf 138546787516460) (lf 11879645328) (lf 11879645328)) (node (lf 135804250415303) (lf 124805307924512) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956300009) (lf 7305658333195195957270) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 120409073901723) (lf 1135009369739460666) (lf 140751447752784) (lf 120409073901723)) (node (lf 9224218816401005428890) (lf 1117010363385823284) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967038111) (lf 17181925564) (lf 14967038111) (lf 14967038111)) (node (lf 17249059068) (lf 828747000005984282) (lf 17249059068) (lf 17249059068))) (node (node (lf 2214846481) (lf 1134993975837818910) (lf 2214846481) (lf 2214846481)) (node (lf 15503777987) (lf 981896876469731404) (lf 15503777987) (lf 15503777987)) (node (lf 136904835915945) (lf 7231862344203410636812) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309881) (lf 7674701306558673305632) (lf 3309881) (lf 3309881)))) (node (node (node (lf 204807) (lf 3252619) (lf 8191210149419573297200) (lf 204807)) (node (lf 837765199679471754) (lf 117653515960364) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978771065127054) (lf 124803965747212) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2007251) (lf 8560117990604973473806) (lf 2007251) (lf 2007251))) (node (node (lf 5435957263) (lf 138546786959365) (lf 999907981544636486) (lf 5435957263)) (node (lf 12819308723) (lf 8486340039101441851438) (lf 12819308723) (lf 12819308723)) (node (lf 5973401625) (lf 103365233893414) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302006923448) (lf 1153022669743390742) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 18144022454287) (lf 1035945571099918422) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325087) (lf 138546787516468) (lf 12819325087) (lf 12819325087)) (node (lf 1585318752055590944) (lf 140752723689542) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3293449) (lf 8560289133987883630618) (lf 3293449) (lf 3293449))) (node (node (lf 29140078338083) (lf 1026907583170379806) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027399367) (lf 8412697199984778100822) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 8191183108030599725068) (lf 811083) (lf 811083)) (node (lf 3195205) (lf 936836689597956128) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646761) (lf 3539325) (lf 8191327243009885143088) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 1144016568389681196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761491) (lf 124804099964942) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 936826793993306126) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027202705) (lf 1135002772669693998) (lf 891817185998585918) (lf 14027202705)) (node (lf 1107989974287270054) (lf 9150566940944269787182) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584816600607743361050) (lf 96763667775536) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675347548) (lf 8560172038198548529174) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86441664369572614550798358) (lf 1035953267681312868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 175926021586976) (lf 9150548933142830039098) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074085041039229124) (lf 140753059471464) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 7674593220167616217120) (lf 3326231) (lf 3326231))) (node (node (lf 56628003266595) (lf 8043699237328807100446) (lf 56628003266595) (lf 56628003266595)) (node (lf 14698520779) (lf 8486529214475047567450) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 5903633721598635327502) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359063) (lf 846773497975144484) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624270987) (lf 918821194462494750) (lf 7674701319752812838968) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 1026940568519524396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106587159) (lf 140752723296278) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130791) (lf 1153006177068728342) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825475609) (lf 139647037456436) (lf 1153043563551637572) (lf 3825475609)) (node (lf 34638576115739) (lf 1026922976333217844) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523604059) (lf 107764756799556) (lf 8523604059) (lf 8523604059)) (node (lf 115457101795695841518534718) (lf 7231844337501482516506) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122606218076303) (lf 138547525812336) (lf 122606218076303) (lf 122606218076303)) (node (lf 13758931139) (lf 9298194943326812946490) (lf 13758931139) (lf 13758931139)) (node (lf 9076870067985174806694) (lf 8559982881516640485388) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 7969822190140798730272) (lf 3309863) (lf 3309863))) (node (node (lf 3825541159) (lf 981871587702292510) (lf 3825541159) (lf 3825541159)) (node (lf 100344237589254090412032012) (lf 9150621013826612281444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 693632414114856974) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 140748494962724) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 828753597075750950) (lf 548869)) (node (lf 3825606697) (lf 1026907583976079390) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082885) (lf 1144039658134306916) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 6125039686479826386958) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652990688889487364) (lf 1026907585519583262) (lf 1153025970560024632) (lf 9887652990688889487364)) (node (lf 7583703087) (lf 1144034160575987756) (lf 7583703087) (lf 7583703087)) (node (lf 52232641372183) (lf 1022407286104293408) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089207) (lf 7010483406417541988374) (lf 2089207) (lf 2089207))) (node (node (lf 50031738707987) (lf 981886982408585274) (lf 999907975236386886) (lf 50031738707987)) (node (lf 11585104749883086422042) (lf 1144016568389681204) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451415) (lf 124808529936464) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358756543) (lf 8560009910810986151962) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122608365592719) (lf 1144052852877934716) (lf 122608365592719) (lf 122608365592719)) (node (lf 15369609413) (lf 9372062984415078187066) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243913) (lf 846764700271378444) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457325) (lf 855787294031331360) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3408241) (lf 855787295105073200) (lf 303109)) (node (lf 3020251171) (lf 918829986595848236) (lf 3020251171) (lf 3020251171)) (node (lf 16040730767) (lf 1022407284762116108) (lf 16040730767) (lf 16040730767)) (node (lf 958547) (lf 846773496498749454) (lf 958547) (lf 958547))) (node (node (lf 96216999387275) (lf 112155286667271) (lf 936853188714823742) (lf 96216999387275)) (node (lf 3959840803) (lf 837765192095268910) (lf 3959840803) (lf 3959840803)) (node (lf 122609976533143) (lf 1022408385884373028) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956283625) (lf 7231916392896497319958) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12684894363) (lf 981896878013235276) (lf 1044953867785830488) (lf 12684894363)) (node (lf 4228341807) (lf 1117012562409111604) (lf 4228341807) (lf 4228341807)) (node (lf 6376104017) (lf 140752723623998) (lf 6376104017) (lf 6376104017)) (node (lf 3227907) (lf 140750106083354) (lf 3227907) (lf 3227907))) (node (node (lf 10805821584) (lf 8043564129339985739806) (lf 10805821584) (lf 10805821584)) (node (lf 4899528773) (lf 9150611993433217990732) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 7231916387398939181068) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506491) (lf 1153025968949411872) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335889) (lf 3473785) (lf 882802290162434096) (lf 335889)) (node (lf 90673421184014633310388236) (lf 136347495333932) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7583965201) (lf 1022401787338113038) (lf 7583965201) (lf 7583965201)) (node (lf 2023603) (lf 999902480899489806) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 837765197262700590) (lf 1044949475376562256) (lf 5436088337)) (node (lf 16577454265) (lf 7896125293534955274286) (lf 16577454265) (lf 16577454265)) (node (lf 16711885015) (lf 124805710577702) (lf 16711885015) (lf 16711885015)) (node (lf 1007675) (lf 972880883672088598) (lf 1007675) (lf 1007675))) (node (node (lf 52229017165847) (lf 1026940570868416602) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819226783) (lf 8043699252721969889338) (lf 12819226783) (lf 12819226783)) (node (lf 811043) (lf 140752723771472) (lf 811043) (lf 811043)) (node (lf 3293453) (lf 6789140497428692369440) (lf 3293453) (lf 3293453))) (node (node (lf 55528894341157) (lf 1144001175226843166) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 1026938370301657174) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 855760901188861964) (lf 1941731) (lf 1941731)) (node (lf 3211591) (lf 8191327234213792120864) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2885787659) (lf 3473791) (lf 140749300269104) (lf 2885787659)) (node (lf 97318524510351) (lf 112157702848556) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569923) (lf 1022405086409916438) (lf 14698569923) (lf 14698569923)) (node (lf 16980549861) (lf 140747018567694) (lf 16980549861) (lf 16980549861))) (node (node (lf 47830836387863) (lf 119855827861556) (lf 972881979291402302) (lf 47830836387863)) (node (lf 1515577) (lf 9298185929530488422446) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868874) (lf 140754334122032) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975676) (lf 1153040261929697302) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 122606352326811) (lf 1144039658738401380) (lf 122606352326811) (lf 122606352326811)) (node (lf 13356277955) (lf 981886980865081402) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7674485122781442850828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359007) (lf 7231916398394055458848) (lf 3359007) (lf 3359007))) (node (node (lf 10847144907794593103878) (lf 9298077834343338311710) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504387) (lf 1035947768579670106) (lf 14698504387) (lf 14698504387)) (node (lf 7584194605) (lf 7231799294908138962958) (lf 7584194605) (lf 7584194605)) (node (lf 3211609) (lf 828752497564123172) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 286731) (lf 3539301) (lf 8191210143922015158310) (lf 286731)) (node (lf 11879653543) (lf 1035914783230836766) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 1135033558256975974) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 7010483402019495477262) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270329483268) (lf 1116979578067157022) (lf 7969930289725995352120) (lf 9887797121270329483268)) (node (lf 7583703081) (lf 1135032458745249836) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215052822) (lf 103364831240224) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 720658409925640214) (lf 2039929) (lf 2039929))) (node (node (lf 10671579275) (lf 1035930175722176517) (lf 1153049061244076102) (lf 10671579275)) (node (lf 103916399648923) (lf 1035940071326974004) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967070935) (lf 15235252316) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099734106302) (lf 7010555466210603302938) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8191210140627843104910) (lf 918821190502809630) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 56630687883331) (lf 8486466156383682871372) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454227497) (lf 7674566187574735667212) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309873) (lf 972880884343177248) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3506545) (lf 103365904924720) (lf 188423)) (node (lf 3959775267) (lf 1035923578652311596) (lf 3959775267) (lf 3959775267)) (node (lf 16040845511) (lf 103363489062924) (lf 16040845511) (lf 16040845511)) (node (lf 974899) (lf 792711605917188110) (lf 974899) (lf 974899))) (node (node (lf 11745222795) (lf 119855827861548) (lf 140750240579646) (lf 11745222795)) (node (lf 12550824099) (lf 95665028235310) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 124807187562532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185273) (lf 8560081966206000955414) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1319053) (lf 1035940073541779532) (lf 1153049062452035672) (lf 1319053)) (node (lf 8523341871) (lf 125351842578484) (lf 8523341871) (lf 8523341871)) (node (lf 6376005665) (lf 1044959921273897028) (lf 6376005665) (lf 6376005665)) (node (lf 3514795) (lf 882790195534528538) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 9150368773764572102686) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 9150621000632472748108) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 8560081960708442816524) (lf 909421) (lf 909421)) (node (lf 3408193) (lf 8191237162221244547104) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598057) (lf 3219847) (lf 1153030368069730352) (lf 598057)) (node (lf 1433647) (lf 963872580610506796) (lf 1433647) (lf 1433647)) (node (lf 114912656949392) (lf 1022413881966198798) (lf 114912656949392) (lf 114912656949392)) (node (lf 1728691) (lf 7969849201842958352398) (lf 1728691) (lf 1728691))) (node (node (lf 11879456911) (lf 1026916379263352839) (lf 140751985410136) (lf 11879456911)) (node (lf 12819259559) (lf 9298077843139431333934) (lf 12819259559) (lf 12819259559)) (node (lf 1794139) (lf 103365904982064) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 140750106050582) (lf 2056379) (lf 2056379))) (node (node (lf 34636696870935) (lf 119854284357639) (lf 34636696870935) (lf 34636696870935)) (node (lf 1144019321196232862) (lf 9150503897146556252218) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 1044959922616074328) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 7674584212968361459744) (lf 3244303) (lf 3244303))) (node (node (lf 11275640994) (lf 8412553054010376405022) (lf 11275640994) (lf 11275640994)) (node (lf 1663051) (lf 9298194958719975735382) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 1153029266142167052) (lf 1958115) (lf 1958115)) (node (lf 3195211) (lf 1044923081460252704) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2885902347) (lf 139647037456389) (lf 855787295641944120) (lf 2885902347)) (node (lf 131404458762415) (lf 981902372551442476) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443449541) (lf 124807187447830) (lf 16443449541) (lf 16443449541)) (node (lf 8523817079) (lf 6493947550754970746902) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777027746147745798) (lf 7516618757) (lf 140750239793214) (lf 10256777027746147745798)) (node (lf 66524279119897) (lf 1116988373153480750) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 1022435875017654328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69826975227967) (lf 8560289131788860375062) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 105014166282383) (lf 1117019159478976517) (lf 105014166282383) (lf 105014166282383)) (node (lf 55530236715075) (lf 8486529196882861523002) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108608413863) (lf 6493929530858903093260) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 8191147090228696973344) (lf 3227941) (lf 3227941))) (node (node (lf 127005338427555) (lf 8486466131094915432478) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132458688525) (lf 1117012562409291866) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 8559964868217642598414) (lf 8389501005) (lf 8389501005)) (node (lf 3440987) (lf 103365099618340) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3178857) (lf 1044926379995136038) (lf 548899)) (node (lf 12416524453) (lf 1116979577060458526) (lf 12416524453) (lf 12416524453)) (node (lf 1062962225558880396) (lf 1135043453861691504) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454063665) (lf 720654011879129102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 1144001175831429150) (lf 972878680756518968) (lf 1171471)) (node (lf 11879694504) (lf 1135033558256893996) (lf 11879694504) (lf 11879694504)) (node (lf 122610110881991) (lf 1022425977802244128) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466033208) (lf 6789140491931134230550) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698111115) (lf 102262098051079) (lf 1153040265822011472) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 981902372551442484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070879) (lf 127558584074344) (lf 14967070879) (lf 14967070879)) (node (lf 141304359002361) (lf 1153018271965249562) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 2214846489) (lf 1035914782559272990) (lf 2214846489) (lf 2214846489)) (node (lf 14430052551) (lf 9371909871923351961676) (lf 14430052551) (lf 14430052551)) (node (lf 108807456308923179341512744) (lf 1153009474932572172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473717) (lf 140750106132512) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3424627) (lf 7674701315354766327856) (lf 1237127)) (node (lf 11745452171) (lf 1144009971319816236) (lf 11745452171) (lf 11745452171)) (node (lf 999913480043151502) (lf 1022425976460066828) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 111830139851395718072385586) (lf 7231952417295469838350) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 126450682658821) (lf 140750643232836) (lf 1140973581)) (node (lf 1387172460663054386) (lf 7896044228741662457902) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1777753) (lf 124805576359972) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360888) (lf 828744800982728726) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103364831690892) (lf 1144026464598868044) (lf 1153049062854688862) (lf 103364831690892)) (node (lf 69823216705567) (lf 1117019159478976564) (lf 69823216705567) (lf 69823216705567)) (node (lf 5973352481) (lf 124807858061382) (lf 5973352481) (lf 5973352481)) (node (lf 3211529) (lf 1153035864151556122) (lf 3211529) (lf 3211529))) (node (node (lf 12013887651) (lf 918821190502875166) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 1144026463994773580) (lf 7047094345) (lf 7047094345)) (node (lf 1007727) (lf 7305739392490930634764) (lf 1007727) (lf 1007727)) (node (lf 3522881) (lf 8560181050895361425440) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646727) (lf 3441021) (lf 8560226095687728234544) (lf 1646727)) (node (lf 34637770743823) (lf 102262098051116) (lf 34637770743823) (lf 34637770743823)) (node (lf 5839151123) (lf 1022425976594284558) (lf 5839151123) (lf 5839151123)) (node (lf 8121131109) (lf 882783598464761870) (lf 8121131109) (lf 8121131109))) (node (node (lf 14026940557) (lf 95666572230702) (lf 140753059151976) (lf 14026940557)) (node (lf 16577454231) (lf 9371909855430677545006) (lf 16577454231) (lf 16577454231)) (node (lf 104576584825608357357961290) (lf 1022431476434206768) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1711436586065756268) (lf 1153025968278323222) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 52231030431771) (lf 1144034161180262490) (lf 52231030431771) (lf 52231030431771)) (node (lf 3825606689) (lf 8412679170193105797178) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280612) (lf 17181728860) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 6789149504627947126816) (lf 3211543) (lf 3211543))) (node (node (lf 15302197413) (lf 9297996769550045495326) (lf 15302197413) (lf 15302197413)) (node (lf 12175256454401242972170) (lf 1144031961552912470) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1859755) (lf 1153043559793541132) (lf 1859755) (lf 1859755)) (node (lf 3490125) (lf 1153049058693939232) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13624254603) (lf 783713205641134110) (lf 103366441795640) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 1117010363385823276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134154915823812) (lf 124804636835862) (lf 134154915823812) (lf 134154915823812)) (node (lf 8523800663) (lf 7674539171474529533974) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 136347495333895) (lf 1153035866970128452) (lf 2214797335)) (node (lf 16711622825) (lf 918836583665713204) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 140754334187576) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529086) (lf 6493974574551758274586) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014032031895) (lf 1144040757645852677) (lf 105014032031895) (lf 105014032031895)) (node (lf 11953940559313576148996) (lf 9371972912422530613306) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 8559964867118130970636) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211559) (lf 7010591498306157215776) (lf 3211559) (lf 3211559))) (node (node (lf 1384489) (lf 9371909846634584522782) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 9372063002007264231514) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 7010456380421731205134) (lf 15906676941) (lf 15906676941)) (node (lf 3318163) (lf 8560226089090658467876) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3391851) (lf 828759094633889840) (lf 1597579)) (node (lf 15637881001) (lf 9372062969021915398174) (lf 15637881001) (lf 15637881001)) (node (lf 16040730823) (lf 1022395190134030348) (lf 16040730823) (lf 16040730823)) (node (lf 13577312605488242360368) (lf 738668410388643854) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9961376916589078724614) (lf 102258474057733) (lf 140749837140024) (lf 9961376916589078724614)) (node (lf 1466419) (lf 139646433361964) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1022439171941974048) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956299993) (lf 1153012774138593302) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 120409073868939) (lf 1144016568994218042) (lf 8560289163674697580624) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 1144031961552699444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699579551) (lf 972881979761164350) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249059064) (lf 1153022670011826202) (lf 17249059064) (lf 17249059064))) (node (node (lf 270367) (lf 1144001175226777630) (lf 270367) (lf 270367)) (node (lf 127008023044291) (lf 9150566957436944203852) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899593) (lf 7674584201973245181964) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 7969849211738563002400) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598023) (lf 3375481) (lf 8560145030894435418160) (lf 598023)) (node (lf 24741897609229) (lf 119852807651372) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770662473870) (lf 1022439170599796748) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007219) (lf 1153022669206519822) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 138546786959367) (lf 140750777450566) (lf 2214731789)) (node (lf 12416606375) (lf 837765195719196718) (lf 12416606375) (lf 12416606375)) (node (lf 8120901705) (lf 1022424878693253158) (lf 8120901705) (lf 8120901705)) (node (lf 9445854496202495295672) (lf 855787293360242710) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 34636831121435) (lf 117656804786262) (lf 34636831121435) (lf 34636831121435)) (node (lf 17114325179) (lf 139646433361972) (lf 17114325179) (lf 17114325179)) (node (lf 1585318751787155488) (lf 1022435876628267088) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3326217) (lf 1153043560733065242) (lf 3326217) (lf 3326217))) (node (node (lf 55528357404707) (lf 1035914782559338526) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564270279) (lf 981902374027870294) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 8560117989505461846028) (lf 811051) (lf 811051)) (node (lf 3227973) (lf 8191291205416773091360) (lf 3227973) (lf 3227973)))) (node (node (node (lf 109962438246534) (lf 3359103) (lf 8560262124484747264048) (lf 109962438246534)) (node (lf 91277957880799342247591950) (lf 963882476215304236) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1794259) (lf 1044959917650018318) (lf 1794259) (lf 1794259)) (node (lf 7852564533) (lf 1153035863346249742) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812127763) (lf 1144009971924451374) (lf 7969930293024530235454) (lf 1812127763)) (node (lf 1107989974287270038) (lf 9298140893534214635566) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584825607806998102042) (lf 124806381666352) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719037) (lf 1153030366324899862) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86441664369572614550798350) (lf 125353386180708) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1441185969377509408) (lf 9298122885732774887482) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003074085041039229092) (lf 5903597691702104670220) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 8560036935707285307424) (lf 3162395) (lf 3162395))) (node (node (lf 10846892702916925472774) (lf 8412634118803669221406) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980235) (lf 1026940569324912730) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 6493929531958414721038) (lf 1941613) (lf 1941613)) (node (lf 3408215) (lf 8560081973902582349860) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476885643) (lf 963857187447488517) (lf 7969849224932702535736) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 1035947767908483116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232775721031) (lf 1022405086678351898) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 6051252714582900473878) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959257) (lf 918836583665713157) (lf 1153049061109858372) (lf 5972959257)) (node (lf 32439015923739) (lf 1035930175722176564) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087583) (lf 124807724630084) (lf 6376087583) (lf 6376087583)) (node (lf 141304358953183) (lf 7674566195271317061658) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 122608365592731) (lf 139647037456496) (lf 122608365592731) (lf 122608365592731)) (node (lf 125907840311491) (lf 9371981919621785370682) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 6051252709085342334988) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 828750298540867616) (lf 3326247) (lf 3326247))) (node (node (lf 7046766631) (lf 9150566932148176764958) (lf 7046766631) (lf 7046766631)) (node (lf 100344827885064449117683724) (lf 9298194966416557129828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 8191048001141289992206) (lf 7584211047) (lf 7584211047)) (node (lf 3473761) (lf 6789194543922755797030) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90119) (lf 3424613) (lf 8560118003799113007142) (lf 90119)) (node (lf 7046832169) (lf 9150611968144450551838) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 9298276031209849946212) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 6493974567954688507918) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797105876965343236) (lf 1035914782559158279) (lf 7674728341350577111096) (lf 9887797105876965343236)) (node (lf 3288703017) (lf 1035953265466703916) (lf 3288703017) (lf 3288703017)) (node (lf 103367511432038939215151174) (lf 1022408385615937568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 7231844335302459260950) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707979) (lf 1026922976333217797) (lf 1044943972181180486) (lf 50031738707979)) (node (lf 94905178124557991190806554) (lf 963882476215304244) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938719) (lf 118759873077336) (lf 52232909938719) (lf 52232909938719)) (node (lf 140204310257855) (lf 1153009475872096282) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7010483411371519295630) (lf 783713199668428830) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1026932878649893058) (lf 9372080998813587701818) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129454243881) (lf 7010483400919983849484) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522861) (lf 882808891795603488) (lf 3522861) (lf 3522861)))) (node (node (node (lf 565253) (lf 3441009) (lf 882808892869345328) (lf 565253)) (node (lf 3959791659) (lf 963865983540641836) (lf 3959791659) (lf 3959791659)) (node (lf 14966939847) (lf 1022408384273760268) (lf 14966939847) (lf 14966939847)) (node (lf 958515) (lf 7010555459613533536270) (lf 958515) (lf 958515))) (node (node (lf 10671497359) (lf 112159246352428) (lf 972881985733853246) (lf 10671497359)) (node (lf 3959840787) (lf 918829986595897390) (lf 3959840787) (lf 3959840787)) (node (lf 135804116066455) (lf 1022413883442593828) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283609) (lf 7674638250666331865110) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269901) (lf 1026932871938015239) (lf 140751984623704) (lf 1269901)) (node (lf 4228341791) (lf 1135026961187029044) (lf 4228341791) (lf 4228341791)) (node (lf 6376103969) (lf 1022425980218163268) (lf 6376103969) (lf 6376103969)) (node (lf 3260675) (lf 7674701303260138422298) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 8412499010814847860766) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 9298185946023162839116) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 7305703363693911605260) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522875) (lf 7305793446681575456800) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598033) (lf 3506553) (lf 8560172052492199690288) (lf 598033)) (node (lf 11068532859376786292748) (lf 138546787024940) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396716465226405969936) (lf 1022405085873045518) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056419) (lf 1044938477173276686) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 963865986829303854) (lf 140751448539216) (lf 5436219409)) (node (lf 12416508055) (lf 8043699246124900122670) (lf 12416508055) (lf 12416508055)) (node (lf 136903762043081) (lf 1044959919260631078) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072827) (lf 103364160094230) (lf 2072827) (lf 2072827))) (node (node (lf 34636831121423) (lf 1035947767908483077) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325167) (lf 8412634134196832010298) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 124809066020952) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 846766900636844064) (lf 3326221) (lf 3326221))) (node (node (lf 88253503491431971867082756) (lf 7527109338470707314718) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 9371972927815693402198) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 8191210129628363997196) (lf 2056429) (lf 2056429)) (node (lf 3260743) (lf 8560262115688654241824) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033271307) (lf 3506559) (lf 8560289146082511536176) (lf 5033271307)) (node (lf 105015240155303) (lf 1117004865827602476) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564352197) (lf 1022413882503069718) (lf 14564352197) (lf 14564352197)) (node (lf 2072821) (lf 1153043559927758862) (lf 2072821) (lf 2072821))) (node (node (lf 47830836371475) (lf 125351036878853) (lf 8191327250706466537534) (lf 47830836371475)) (node (lf 3825639465) (lf 9371972905825460846638) (lf 3825639465) (lf 3825639465)) (node (lf 1126021967331868826) (lf 103366441852984) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606910140) (lf 999881586957320214) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 88521357582479) (lf 126451354222597) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161600707) (lf 9150566947541339553850) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 8190993956846249820172) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490079) (lf 7674638256163890004000) (lf 3490079) (lf 3490079))) (node (node (lf 11745435815) (lf 9371864810638310735902) (lf 11745435815) (lf 11745435815)) (node (lf 14698504331) (lf 9150621008329054142554) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 7674521152677973508110) (lf 8389501029) (lf 8389501029)) (node (lf 3277145) (lf 8191183121224739258404) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 936839988132839462) (lf 548875)) (node (lf 12416524455) (lf 9150620975343705309214) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697860) (lf 1144040757645934694) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2089199) (lf 7231844330904412749838) (lf 2089199) (lf 2089199))) (node (node (lf 13758472331) (lf 1134993975837704197) (lf 936849883737489464) (lf 13758472331)) (node (lf 7583703057) (lf 1144039658134208556) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038389123694614) (lf 124807187529760) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66527500640313) (lf 8191075027137100775446) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550660251) (lf 1035930175722176519) (lf 972891874896052304) (lf 12550660251)) (node (lf 105015911276715) (lf 112157702848564) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699612375) (lf 122058407960670) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 7231916395095520575514) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843072142) (lf 963857187447603230) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12027664485213765386246) (lf 963882477960216652) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500738633) (lf 720652912367501324) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375413) (lf 103364831182880) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3539313) (lf 999902483181191216) (lf 319495)) (node (lf 3959775243) (lf 95665028186156) (lf 3959775243) (lf 3959775243)) (node (lf 14966907023) (lf 124807187365900) (lf 14966907023) (lf 14966907023)) (node (lf 811091) (lf 8191147080333092323342) (lf 811091) (lf 811091))) (node (node (lf 11745353871) (lf 125351036813317) (lf 936856487249707076) (lf 11745353871)) (node (lf 64325255864357) (lf 1116988373152989230) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 1022425978070679588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303956054201) (lf 1153018271696814102) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1548449) (lf 112159246647372) (lf 1044957166320730204) (lf 1548449)) (node (lf 8523341855) (lf 1117018059967332404) (lf 8523341855) (lf 8523341855)) (node (lf 6241853521) (lf 140752723673156) (lf 6241853521) (lf 6241853521)) (node (lf 3547567) (lf 8560172040397571784730) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 9297942726354516951070) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 9371981929517390020684) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 1153018271025725452) (lf 893003) (lf 893003)) (node (lf 3440961) (lf 8560172043696106668064) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 7969930285327948841008) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 981886979388424236) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728595) (lf 103363623280654) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 855762000700489742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940559) (lf 1026916381612605486) (lf 122058407919708) (lf 14026940559)) (node (lf 12819259543) (lf 9371864819434403758126) (lf 12819259543) (lf 12819259543)) (node (lf 52233044189211) (lf 124807187660848) (lf 52233044189211) (lf 52233044189211)) (node (lf 2072701) (lf 7674701301061115166742) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 119855828041818) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228325425) (lf 9298077849736501100602) (lf 4228325425) (lf 4228325425)) (node (lf 1876069) (lf 140752723837016) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 738678305993293856) (lf 3260687) (lf 3260687))) (node (node (lf 125355601207458) (lf 8486340030305348829214) (lf 125355601207458) (lf 125355601207458)) (node (lf 6107537483) (lf 9371981935014948159574) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 1153035863212032012) (lf 1958091) (lf 1958091)) (node (lf 3375437) (lf 140748226527264) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9597722763) (lf 86864371630085) (lf 882808893406216248) (lf 9597722763)) (node (lf 131403519221903) (lf 1026938369496236076) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777861) (lf 1022424877619511318) (lf 1777861) (lf 1777861)) (node (lf 8121147495) (lf 846761402407534614) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044749778950) (lf 7516618759) (lf 1153043563148984382) (lf 10256777031044749778950)) (node (lf 8120639529) (lf 1135002771931398190) (lf 8120639529) (lf 8120639529)) (node (lf 6241869901) (lf 124806918537272) (lf 6241869901) (lf 6241869901)) (node (lf 69826975096895) (lf 1153043560464629782) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 122606352326799) (lf 1117019160485757030) (lf 122606352326799) (lf 122606352326799)) (node (lf 55530505183301) (lf 1026922977138868282) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 6789077436038792790028) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309861) (lf 8560081971703559094304) (lf 3309861) (lf 3309861))) (node (node (lf 15503515811) (lf 963857189192777758) (lf 15503515811) (lf 15503515811)) (node (lf 51132727140421) (lf 1135026961187209306) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 1153003977508569102) (lf 8389500973) (lf 8389500973)) (node (lf 3473755) (lf 140750106165284) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 7231952435987167510576) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 1134993975838375966) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027648652) (lf 1144050653250650224) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488510992464) (lf 8191075022739054264334) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 25840603766799) (lf 95666571690028) (lf 8560262128882793775160) (lf 25840603766799)) (node (lf 11879694480) (lf 1144040757645852716) (lf 11879694480) (lf 11879694480)) (node (lf 135804653084887) (lf 1022431475360464928) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543862660726840) (lf 7674584207470803320854) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14698373275) (lf 102263641997370) (lf 999913472794525776) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 1035945568885194804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612319) (lf 17181409379) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304291885304) (lf 7231952423892539605018) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 2214846489) (lf 86868935147550) (lf 2214846489) (lf 2214846489)) (node (lf 15503794375) (lf 8412697194487219961932) (lf 15503794375) (lf 15503794375)) (node (lf 108807751456828358694338600) (lf 6493992581253686394892) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522869) (lf 7231979448788838760480) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3473779) (lf 7969849220534656024624) (lf 1368199)) (node (lf 12550758563) (lf 102258474123308) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074081079438) (lf 1022431474018287628) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023669) (lf 828740402936217614) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 126452897726508) (lf 972886383780364358) (lf 2214731791)) (node (lf 1387172460461703204) (lf 8043618181331607306286) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5973401673) (lf 1044959919126413348) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 8191183113528157863958) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302559) (lf 981902375571374166) (lf 1302559) (lf 1302559)) (node (lf 69823216607263) (lf 1144040757645852724) (lf 69823216607263) (lf 69823216607263)) (node (lf 1585318752055656528) (lf 1022439174492110918) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3227913) (lf 1044919782925369370) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 963857187447668766) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 9298276018015710412876) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 7674674273965792755724) (lf 909387) (lf 909387)) (node (lf 3547567) (lf 1153030366995988512) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384593) (lf 3473789) (lf 1153035865627951152) (lf 1384593)) (node (lf 34637770711055) (lf 1116994970222805036) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586627) (lf 1022431474152505358) (lf 6107586627) (lf 6107586627)) (node (lf 8121131061) (lf 1153029266276384782) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879587985) (lf 1116988373152940039) (lf 882809986743828542) (lf 11879587985)) (node (lf 16577257623) (lf 8412697177994545545262) (lf 16577257623) (lf 16577257623)) (node (lf 104576584825608357357961242) (lf 936845487771353136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1711436586065756252) (lf 7674728322658879438870) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 34636696838159) (lf 1035953265466703877) (lf 34636696838159) (lf 34636696838159)) (node (lf 175926021652528) (lf 8486466146488078221370) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076771388835266596) (lf 1044959923018727518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 846768000148488224) (lf 3227927) (lf 3227927))) (node (node (lf 1368103) (lf 9371783745845017919518) (lf 1368103) (lf 1368103)) (node (lf 1679563) (lf 9372062999808240975958) (lf 1679563) (lf 1679563)) (node (lf 2056395) (lf 1153049057351761932) (lf 2056395) (lf 2056395)) (node (lf 3244369) (lf 6789149506826970382372) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10403045515) (lf 86870478716958) (lf 1044938479991849016) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 1135024762163740716) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 1022439171270885398) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 8191048005539336503318) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410071) (lf 136348502523956) (lf 1044942872669552708) (lf 3825410071)) (node (lf 16644513960) (lf 963872580610506804) (lf 16644513960) (lf 16644513960)) (node (lf 1826911) (lf 104466221916222) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 846764701210902554) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122606218076311) (lf 1144040758250029158) (lf 122606218076311) (lf 122606218076311)) (node (lf 11953940561512599404548) (lf 1035930176393625658) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8781695141208057757862) (lf 5903651734897633214476) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227943) (lf 7231952427191074488352) (lf 3227943) (lf 3227943))) (node (node (lf 2751782949) (lf 8412697169198452523038) (lf 2751782949) (lf 2751782949)) (node (lf 59929625468941) (lf 9372081016405773746266) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980484301) (lf 7674539167076483022862) (lf 16980484301) (lf 16980484301)) (node (lf 3375457) (lf 1153035864822644772) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597603) (lf 3457387) (lf 8191183127821809025072) (lf 1597603)) (node (lf 8560118009301034123428) (lf 9372080983420424912926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027382927) (lf 1022399588180606988) (lf 14027382927) (lf 14027382927)) (node (lf 13577312604388730732592) (lf 1153011674090078222) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961448974183116652550) (lf 102258474057735) (lf 8560289150480558047288) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 1135043453861691436) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415255) (lf 1044959918857977888) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956299961) (lf 6789194535126662774806) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 981886983952621706) (lf 963882476215304197) (lf 1153043564356943952) (lf 981886983952621706)) (node (lf 16980091067) (lf 1026940568519524404) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 1022435875420307518) (lf 17114587295) (lf 17114587295)) (node (lf 17249042680) (lf 855787293628678170) (lf 17249042680) (lf 17249042680))) (node (node (lf 270361) (lf 6862972508620426952734) (lf 270361) (lf 270361)) (node (lf 15503909063) (lf 9371927886321861476428) (lf 15503909063) (lf 15503909063)) (node (lf 136904835899561) (lf 6789194529629104635916) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 855771896305139744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204805) (lf 3408249) (lf 1153025970023153712) (lf 204805)) (node (lf 26941055082509) (lf 125351036878892) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1044959917515800588) (lf 1712209) (lf 1712209)) (node (lf 2056439) (lf 855787292823371790) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 138547525812268) (lf 972891881338503248) (lf 3288473613)) (node (lf 12416606359) (lf 9150422825756193669166) (lf 12416606359) (lf 12416606359)) (node (lf 8120901657) (lf 1022425978204897318) (lf 8120901657) (lf 8120901657)) (node (lf 1024123) (lf 882808891124514838) (lf 1024123) (lf 1024123))) (node (node (lf 52229017165851) (lf 1117010364392734806) (lf 52229017165851) (lf 52229017165851)) (node (lf 105015911243935) (lf 1135043453861691444) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 124808529150032) (lf 827491) (lf 827491)) (node (lf 3178765) (lf 1153049058291286042) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 86868935213086) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012103) (lf 9298140915524447191126) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 936852085981970444) (lf 614443) (lf 614443)) (node (lf 3293509) (lf 8560226086891635212320) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1138699) (lf 3383707) (lf 1153040263674527792) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 981896874993221676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728707) (lf 140752723230734) (lf 1728707) (lf 1728707)) (node (lf 16980582645) (lf 1153040261392826382) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422740499) (lf 102263641554996) (lf 936853182272372798) (lf 3422740499)) (node (lf 1107986675349635222) (lf 9371927869829187059758) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245066955) (lf 1022439173015715888) (lf 122610245066955) (lf 122610245066955)) (node (lf 141304224653501) (lf 936831192039817238) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86441664369572614550765582) (lf 1117018059967332359) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 175925618933792) (lf 9371909862027747311674) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003056068993060733092) (lf 6493893502061884063756) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195163) (lf 6789194540624220913696) (lf 3195163) (lf 3195163))) (node (node (lf 88859811084653856798556166) (lf 8486421095098641645598) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 9150612001129799385178) (lf 1663171) (lf 1663171)) (node (lf 7584194661) (lf 6789077437138304417806) (lf 7584194661) (lf 7584194661)) (node (lf 3424599) (lf 1153018272636338212) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624369291) (lf 963857187447488519) (lf 855785090444673080) (lf 13624369291)) (node (lf 1450033) (lf 119854284357676) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 103364428587034) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040055) (lf 6493974572352735019030) (lf 2040055) (lf 2040055))) (node (node (lf 5973155865) (lf 918836583665713159) (lf 936857580318883910) (lf 5973155865)) (node (lf 11585104751532957909034) (lf 102262098051124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523604055) (lf 108864268427334) (lf 8523604055) (lf 8523604055)) (node (lf 141304358953151) (lf 7969714100451206758426) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014031999119) (lf 1135043454599921784) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369543875) (lf 1116994970223247418) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 6125039685380314759180) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375405) (lf 8191183119025716002848) (lf 3375405) (lf 3375405))) (node (node (lf 3288670245) (lf 9298140884738121613342) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 9371981942711529554020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523751535) (lf 8559982882616152113166) (lf 8523751535) (lf 8523751535)) (node (lf 3490145) (lf 7674638259462424887334) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p37778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89c8bd8323219e0bfc1818171030a060c15381071f1e390c76380b701ea03a404e91a18eae20ec3a6517b981e2a441948c0f235630345e484fb22ce42a28b8c68b0c9d451e54884fb22ce1b1c36090cf228e2ba48b887f10e5a1e948bd8b770552043c19f8316a2f7089c19491a0a2e31b048bd51678d820c7c5bb8b33044e0ca414f82ff0f3e1e94395872d10c21fc437b86f90c5645c25e4d1ab181a1b1c8a08a0d181e1b048b48be509f613bc5d585f722ce199c374831f16ee2ccc1138329053e0bfc3cf872b10c21bdc3358675179203c426291ad88b6146c25651698d8e044428a9168a35716d4398884f2282283460786c1229613c427a8be51756469e36581110a2a0f6c274516f88ba1bb636583db09d516d68a08a0d181e1e743f4885d22de30348d385b509f613fc5f28bc90d9604448af45b5981e45045068c0d234e1b042da862b0cea2f2407886ed0df20c8c8d58191015e0cb457451ab820204445f284f109ad1bb633a8bc901e218b436085b90c0e1bb457482ff068a02bc5bb810f032116d68d385b517ca46a6365811122d30f8427445b58d821bcc2db86f7064613c426a916908a22ddc2da8bc8a34f1b0427b851517ca13c48bdc51b179219d4228917aa3431b0417f83030c5a040437b84f709f613fc5f28bc923071b2c8af516f8f3a303c360916f063e2ddc5998227065245fa8b7c6c7228228348b78be5022246848c186e8a3431b1c2e4851509d1460e363863b2305467636385f707b61ba431d84eaa2df1b1c8a08a0d181e45bc5d591818bee45228bdc6f322e316dc26a516f89f61fa436084ef079e13542288bc90a36433a8a0d16f22e2302c607850322f630348a087f10e5a1e948c05141981e45c4605916f22f6303432f86c70dd2303c8b88c0b22de45045f2917b181a1b1c28186c10b9617dc5d583cf09de1364080810322c22dda8a0d17b181a197c36385030d821ba437285c30b8a17248a08a9115d20cbc0ce91470502462e43487b586b61cbe39787b4a303197c3638c0f0d82219c8c086e90dca170c2e285c9228e4504574518190ce303c5f286c70d820cbc8a386f70df22ba431685b923322ddc1549181231546660818306a31f45343fb51818d8246828bdc5030d8246045bb8335231e1cc4427919d10c21cac3cf91990c4e45ea8d2c6d90b620bfa8cec6c10dee1be431086750b5a2f2436984f117ca45163659144a31f0cd4360879d10ba1bdc37c862d0cea16e45e483070202040c5f291898d96463a8c0c5030d8246048ce9189109e1cc442e91a18df2181c19c8ae8a313467436091a12311468e2a383850ac1462636091a5231204048d186210c4a1bdc43081170e562f943f584d6a34b1b3418d85d91522452c278913f17c9468e360810123121b4c2d685af0df2218408b872b17ca1fac26c51a186220c3c599865b0dae1b3427884f517ca2eac1ed9142a33f196c2f786d4a33b1b048cd823315d22a4430385ef0df22174398884f1666196c36a519b8d9a46361548314a31313c48c451818d9a46328b7cc0f065e303c281916f0d8e1b2c3668c0d17ca2ddc0819190a2df303c360918116ee466c398884f063e30348b784f109ea2f945d583db022e44fa8b7d16f0db1466e42e87e9181e46045bb85030d821bdc37c82a90c5616dc3038ae904660ce418e810109ba46228bdd17b05fd46668b786d4a32f1b048cb51918d824644398884f22e61e7c3958861232f1bdc37c86210b5a1b528b9c3010c4e45ca8cac8612327214c3cf51918d821e7442e83010c5a1bda8c0c6c123021e7c3d2872b0e5a21843f885030d821bdc37c862b0cea16dc5e4919109ba2f948a2c46107c245128c8c10102062f948c7c46123070f84275518195222ccc113917f853e0bfa8b8d171181a1b1c607917f16ee46048c1918d86460cdc57482a9231708cc18a5183a3062cca8c4c11717c9461e29f9185838a155a8c1cc0f0a0619b436086f710ba1cc43d5917ca30345c418f8c0ca2ff303c33685030d820cd437b885d0e621eac599917d833a0bac1ac517b844e2a428bac6c722e945e6363868d22ef199c8bac71d0dc945c6607866d0a061b04329917109e213d45f28bab0d960f6c22e84eb0202045c5bb83350dee217443087310e56213c3cf9173860616c436a5171981e19b428186c122e2213c398885d065e1bda8b8c653181e1b04369916f8bde2a428b6c3c50b5145ae36087e90fd61cc4395884f10c21b4c2d686f2a2d31b3436086f3055216dc30384d915d20404119831ca2c7040c115916309ad459e2788c0d22cb1b1c33385f70e3a1b828b1c633060d4586154831aa2bf0f8423084eca2bb17048adc86122b3214c40e46f18ca617b436a45b58c6616e42da82ff0a36181c57480af0b6e16d419186f101e2064408084f109b1455e25c867122ab195c1758694a2a71b0c0818302a2a30a04303832d06ae1bd48a7c7ab229b217c42e514b8bde1b628a4c6670dd1451e303832d0df14506363914116ee08cc2ed86df022e450e275864d06354506360832922861cac8a0514386521b04363886122861bdc33a8bc908c2451628684e4a28713dc27f84e508c22f228a0c79f0d8e2a441138303020244fe22e84eaa27b13ac89dc465004144e62a4860d03e215ea89bc6850e25168e1158227146116862d0805b0b45) (ReplayFast.packedGroup 6 0x49f61eb840ea45b0f1402e46d38fd62074916455ba5362c9419686070d820a5c37c885d0e62208c42792a3167e480c5888a450d8249f42f786d30ca219641eb855b165d4a8e14b832d0c0e1b0437c88610e56207494d8b250d9a4a868a4929f8bba17dc2f98b11148a2cbc1e782230a7e170294ec6d90bda2c441ed913ea53723dc94cc6cd227a0c6c8a182ad244d4a5e3759177863e1b348bb5181863e46022adc5f5070a156c207857d087e185c59c51818d9a46023aec84b0eb91ce639c804ea27b1b342ec8237047244f294ac6c124014a4e10b85a88f371fd43cd529188a21222947c6850e151c4636683410e214a36398877ea4db17fc936528b8c8a0c52944c5ff0de54a1e40f85c0a50b117427252838d061c2a940c6bf0cea1bda912c6cd0c9a0ab491284eca4ff1cac42852038d860f3c2f69202a4fb0a5c36685470a9217543258b2f166a0c6c2f586730c060c7c3798b3f10ba196493dc731109e1b5291bc5ef246e480293cc2330bb549de91185daa4eb1b3411983410c221c4c322831ca4e702bc21c5271870a103a936c6c30ffe49b490c5249821e4922937c7ab06b549b63f486f30e62188442786d2a483217c3f45201852e480492052198d86136426b85b72431490614b86f90de60c8c19786751382490458d526b8d821be2934c44124cf067429d52658cea2cd4931caaf163649861cf9138a4bf0c7c36692538cce1b92374d253063e1ba414b90cea4b70ce455746e9a4a61b3418f86e9022e2c94277918116211ba692986cd24b60c6c31e864d0dd2139c2fb8b2524bb13bc588525b8b964522929c6cd167e496c9289252a4b71c7c14b9130a4b31afc2f782810db2495e1ad925590a2214c3d6525389e2493c2748b24a36b13c459247ff8d7e217443087310e56213c3f591b48e5b1cb43ff525189e2477a927c4f109ea2c941ed8b10a49b08e408c921aa497043c90dc33b0d9a486a8f4c6cd055247a2924c6cd05520cec18b52478bde48dc379524588be0082258c6cd06861c4a14bc4b1047208dc2ec84f70d9a23dc14b8b25022e44ea14bc29709f62d02920c2a9241d476e8eb8788852f12c42e886cd067a13dc89b4295852e015c14a44b1a48212c41f08b24896349249228b1b09622d0427b86cd23b549069249245163612c45a084f70d9a490459291db8a0e27041a187130c8a476a920c4f70d9a491c92484b1168213dc366864324814926258860f1681491e08b84eca48b12c45a0868309ee1b343079241867a1c4a907c68b01e20b8a258d20f0d9a0aa418e84b1138214248efc117164912c6366920f23bd12ae25886430955483e920920ea4870f8c1ef8020a483043c28189c0a47f1b04369923da3e648ee36086730c061bd22b5c5410ad5483e366920f22bf13dc284850b164a457c58d52398a92182c1cf86870af548de8f986d8a46b0d043865233868e1c32918c5490a9a07ca917d15d0de548b626a862f0b8148ae398881b0b811fc639687f0a40b1b34902522990a61faa913c3e7244b0f94010522387ba0f640105221a2ce1faa90fc28b0c3148762bf856890232044431521b85520c7290cc62b0de5485e2a5854d004148562fb85f5167e485459752018d821bcc37c8673065a480459a47d390561f4a90ac6590da9484e30c921190a2214c412520f86762702906d14d1045482e22d84aea4131e2442f8822a40f0f3c3609202a40b0c7c374520390c21cac3f5885d0e62213c27986d30c4a1352900c1f1155d47fe2ff91fd8d821bd28fdc28b0c3547e615486cd067608cc8ed51f78a8e19942f9855ca3eb1a2c07882dca3e7475c42e51f18c9a12ca408c843102147be115825aa3db088c141825aa2b345642e051eb81a60a628f4c33b0629479e230868b0a2203c425946f38d821bca8f2c6670dc1478e26a83ff0fd2217c3e751e19ec63a8c09c8f0ca3bf0aa48ed48158f8620528eec22b050a096a8edc10f063947663f491d790be213a3c5c82b0f1547563c5882b10c9474e02787990e73208439c51cd841647328e8c68b01e544e634491388923124424b864ea39f473c7af82091edd473e10282071f0147360d581cea397151c2a583869f67472c7d783ad1f7d3e9e7d383a7074a3ea27d3cfb3075a3e9a7dad1cd1f6a0e947d751cd87560ec47d351cb876a0ec47d451c9884e47241d0841b06ca103a8e4c3b90776103a8e3c60b07ae176a8e2c037041e01728e1c039077e01728e0cfd50c2a3f028dfcfd10e0a3f528decf6d0e0a3dc28ddc5490d921a0432751b987921ab42d4476b909a1daa3e1c84b0f8546de35f879d0f4a1cc4396884f0fe246d626b84d90c4a16bc36d51b38c66136a8d8c6c70be6199437151af879201728d5c6130879461642f879ca2f7463c29b516990be1fda8b3c72b10c1451e0788190a27744ec2765141815e09e2606c6c10666181c1158bc98df246541814a918a7e19742f5918492d31b1c37445b5952246ac6069141141a16d48b48be48f3f151c2ad45b5981e2a448d58c0d179213ec8b386c7228228343cf8b77021e16d41918317063218f42e586e88b6b4504506810f181e46ac6068bc909f6459c36385b50e621dfc86790d1215205c419f81350e3a2ba4041865f0502088c37485dd048d1e7e6079141141a2a448d58c0d1792451c430872b0f3e13ec8b386c112d2)) (q (ReplayFast.packedGroup 6 0x201c4218854a55f099c0f952ad892a12740c7475390961d4a419c853106618d2955c04f010a4aa63a0873499eb33d4672835519454a9601a803705c54a8632e8835908620d431a479190a61e423a4c84b0e911d064268740a51f060c16f528b81ae0172932c0d900b9498e4a2805ca4b7013c0e4876b0e691f5e39b883b0fad1db641d876ca46b259402e5215819e0172903d14f06ad47961138302a2d303dc07f8488a2931b1c8a451678606207c26e515f81e60b8a8adc6cb0c1e0f84389864309c92f261b3836508e92cbe36486112469207e3d387b70fe5207636486810c121c3240dc53b0fbf45a43f446f98d964792374c6c723c9170636184fb0df1138e5e485c11602138c92f8b3e89c7138c59284f1167229142e08b01052e2d043748bc90a3e2704145819d20ca3f3c369c0d70349188e945870c8b8f210c3ef44e38b82138c58045c18bba188c59f85f716722c4452285c7164a17042db86d309ee144c5a084412552217c41191fa8b83171c5928623167e291411385f3165e14fc59c86c50bba1b4c27b8513168217fc2e0915b24c91b4e95285c78c462cfc52282270bee2c4459c86c50bba0f3c2e384f710362c6c28c8b410bfe13bc93291670da5206e2ee86c50c462cfc59c85f3165e14fc52282270bee2c441e7915f1682171c27b851f138213bc22081030e5613622e3c623167e17dc58883cf148a089c2f98b2f0a7e2ce43628bc90bba171c2e1881b0afe2cd440e8b1b22be2d04340870a903b188c59f8b390be62cbc40d857f166a15f42e285c30d0e0e7c2b9481b8c462cfc2fb8b11079e291411385f3165e14fc59c86c5179217742e485c70b86207458d9283168217fc2e0881b103e217c415882310ca185c30c843f05062abc93284390a1202bc4e0481d8c462cfc2fb8b11079e291411385f3165e14fc59c86c50bba457c40e8b40a2bf17fc2828675245d44fe06d805c90bb1edc3d346238c462912409c82b102520765e485c70b864a3a311c62310be213c36285dd24b6485427a8b108c47089c36285c70f3a21743118b25103a2d0489f89c1066a0c0c17f81010c5a457c37b513f8c462c9428a8623164a04442e485c7254120765e485c70b861a14289870a8ddf0a0412f46238f3a089c5e485c70b86188c4e09153227e0c8c5a086850e19188e3118b410a3e4a52311c2270d8a172c903832306662abc40e881b0646217440785cb0b86188c58885f5165e2ce429f80af24ca09f437781d703e2487459a46238bba172c2e183cf0b8215040578622a40f089c3ce86c505fe18b442e923b254e1bdc59a86070a0a498a5e4cbc9167144fe19a9152979344fc5a09207179213ec5925207a27e2d042ff829716021b0490386f986521be2903d13f16821b042ee885d10be213c90392151621481e432882b103e44fc5a085ff17922c9414b8b010d8217741e79207167e17cc5978a450a7e089c2e052a990ba499614b8b010d821bcc37c923f06664992953c85d0f3a1bd636086f50c5a0bfa5e4c45d1672171c2e484eb0202139427b913f16820a5c58086c10bfe2914113811113820cd45e4513fa27e2c94289913f254b2c942e485c725094a8622e84eca53f4614427529d8c3209fc13a52958b8e170c1a49136a3671b1419381030e620c042df91b2a4b71b142ee86d8a4a3114427c84d4a4331b1408184fd09b144fe89f871f0bee1b7c59c8b11148a11041459201a18240b48efc0db089a463602d829aa27f13c42778b3f0bee2c42398c32722a51cae3f4819d0e621fdc29d455b90a61fe21efc6cd068218441ef44e38dd20a5c2898b4087bf176c27183e707ca4a7418e429787be1fac39588610fd21cc4427918d167e156c55782330d820a5c900919706460cbc4e0881d815e20721efd18d167e1b04374829724322c441ef92950b6e13d489f8b2509aa18ac22886f716360cbc28d89c0a27f0f7c8c68b3f0dd20a5c28a850d13822c6c197928087bf486458891df07be17248c68b3f052e1b34901913f164948fe33986030de548661ef85dd0d822ce42ff921523e648021efd18d167e156c55782330d9a477c90c83df0a8e15243258b2f166a0c7432c85e7064648fa1efc6c123be48649288b25052e1b342ad8aaf0466496c26a862b0c4a463459f88f70dae213c398885d252a1bdc2fd83230bb60c741ef83e3253b0ab40105251a31a2cfc2ad8aaf04661b043669251252a2174398884f25394a6e2e9864909d549462fd924f87c2176a90cd219164a463459f86cd08ba493c2755219a31a13c459f51df8202463459f829724a2477c3ff9218a4b70f348dac6130bb5463618f855b155e08cc36691b5231948de2bf8618a36b156c92d516184320bda40ec5fb0c06188e13e81f11669156e36082970c0e0cb494d855b0c0e1b043c0881d10a20c7c59f8a45044617bc1409237048e1b5404186230cb2170459783cd07da2c4490a83850829156e2ad91df0c0e1b043669161167e46d4395881d254146d619686070d820a5c8da5161a2c2156c080832d0c0e0a5c36087ff0df1458619686070d820a5c8b085dd253e2cfc2798b110bea2cbc32c86f924f6217294fd161065a181c3608297253e207494dc72b236b218437c51618d9a45848a48b3ea2c349442adc6cd0ab62cfc8a486cd0b9645822adc55b253646d2951c28106b5) (q (ReplayFast.packedGroup 6 0x1edc1bc5353a45213529a8c371269f1ea402747db8fb620f29a6cfc91f6e120474948339066218231ac7f10c694c9e2f99326a69701dc05853498cbe4afc1e586b6a68f198c26486b6a68b49fc41f53438cbe4c1a9a0c21d0b494cfe32a85810d254cf633186b2a67707f439b533984660c5299bc29f06014cd62d286b2a55f17d495753338f760dc297ed31b09de4bf2998c45d265f0e1423a532d8e461d2a995c7530e4d4ca6334879ea64f19943cf53258bea49c2991c611264319e4385531f8be61ba298ec3e125094c6e27783cf10514c6627a9130a60713bc9815317833a3f3a98ac4f5262717b436d52b38bea4aca988c5f70dd14c3e8ec86da8dc717dc371530d8c1e4a0a985c49509954c263968536a60f17dc370530588a213cc981c3cf09a94c0670d81431bdd4bf692087f725c3067429c52db8426075295fc65f0d694ad610d85a4a56719a4957c3850f3d4aa625c8690a54f08ac183528b843616a2943c67924a3183c38552478b8e121a8f6c09723d910d62e78434a02340442b29102a4670d941d051ed8e421c9a8f2c65d25b5478e01192a887bf08cc1ef51678d8a459a8e4c6c323c5469635f9246a2c70cc48b151998d7e46928bfc03325f945ce35f92b4a2bf4a948af513b8d9644ea8a8c6bf22e5452e36091508c471b2431151438072472242fc6cd2285214e36291988c0b1b04302484d8d964b82425c6c92465210e36692be90831b148bf483b8a824aca41cc037255d20de10c928a90631b04953482b8d8a4792414c6c324a1208635f914a901f18048f6480581a60a6a181c6c50605154e29f85528acf15042b341c9804a07220e5c0250395071e01281c686ef009c1bb4373804e0dca1b8c02706e10dd601383748113008c044408b8046022a042c0230109021e0118086811b008c04640ed805a03b2075c02d01d503be01680ee81d300b4074409b8056026a04fc02b013d0276015809c814700ac05140a1805602820efc02f03bd078601781e083bb00bc0ee41e5805e07921bcc02706f1078e01781e2872300c41c8439380620e4a1c7c031071d1bde36086f68ad315042b4478190a61e02400c85310091cee42f873a8fb7217c40747c790be1f6a3b2c85f0ec9005e41080168ef320843bc474f90421d3a3dec8210f8d1c9641d87248f6f20ec3de477790761dda3abc83b0ead1e5e3db87968f0f1edc3c347e390021f8a3eac8010fa91d9e4008766903320ac9434817905620a2403c84310811e4e42187928f83210c40347a98f521f023fac7a910311f663d487d88f971ea43e547cd8fea205a3c6c7f50f191dee3fa877a8edf1fd43b743d5909a0f52391c84d0e451eee42687ba8ebf21343af472190961c823b9c84b0ee518d641c86348e7b20dc31a473b906218d21eac7cd07a9013e39e804e8e6b1cec02747338e6a013a393c733009d005e39380168e531ca400b47258e4a005a391c723002d48762fe854124391fae284833502060c0431986c1060616fc31685b90df6218442987eb09b90bfe36282fe860f1b1418343018d8a0c02182c6c506091b6e35f86da8db31afc36c46f18d7e1bc237dc6c10df5136636184d889bb1b0c26e44d58d86135226bc6c309ad136e36184da8aab14fc2aa45578a7e155a8adc51322b51c463088710a5071b2494151d1806a4742929c6c724a546e610e91b883e700dc0f943a180720e82387c6c90e1d1c36364870c8e171b2438547138d921c4a89bc6c9226d13a636584e889cf1b2c273431d8d9a0c72276c6cb09d9139636584e489d71b2c27552858d964a12372c6c70dc906de2a681b686d3152c1b4457b8a9215ea079c03501e502c601980b08abb151c2ae455f8a8e157a2bcc5490af115de2a485768aeb15242ba45738a9215ca18ac6cd06290c5e366831686331b3418c431b8d9a0c6a8cfc6bf233d15862a385608dcf1b1c37346e38d8e1b8a370c6c70dc14a6e365929aa46300dc91847218e42005a97fc3551fa94bf6058807900f701ec2ed52fba5f60a141458a32a5f72bbc1408a9a86cf0e842a583670c9d4be62ea8239046e193c97bc46300414bd67ca90c70a6a4332979c5d50ba6020490b528fa51e0b6a978cf9520f20d5481952ef84660ce413c52ed806600dc13b52eb8bd6071412152e985520cec90746058c0a19cc37d52e78cfa198c35ec4c50d6d1aee35d86370d794b961f180ab01014b8e1eb8438a5c3198c22e864ea5bf19fc95282db25bb0bd402e52cb80a6006c0e84f019e023a340a58e148f4f1e9c3db92caa4f71afc93d528da47e21468a688028ab7156c42851d78d7e475a3ced28d0f394b6e29f88030f1e1554159857d05ca1ad296cc6590bce1b5635f86d4a5af0cbc91e52d58f2a1e164158784a5a7453c1ac46d78d7e1b5a8bfc22b22fd4a9e228850509ad475e36a91d7254d4b4628286f2a4f749ec3ce52cf90b61cbc1ab523d8d7e48f436a52c7838a4b1a966c29f05654b2e434923aa5930acc404c80910561e52963c65d0a7e17ac14082230aaa090c962c80710861e0a95dc28125751e2642f8788a587071465652c18aa2356a663c1f7198d4afe132826b06394aa602792a901194af68c287aaa577088c12d47e98fd2217c3fb8536a573131425452b79056202295ac4f109f6491a959c6030acd1cde41d8737009d1f5e3eb804ea563) (ReplayFast.packedGroup 6 0x45c8b75493a41a185aa48c34901e5523e22680cf087952360a59454a917095c0ee46a38d621a8c1638574a913520c3935487893a03ca20bc5a5275a16aa208c4170b921042a42c007010d520e3a9877301d2077409b824d0161518e2e585d908251f2e1e4844c8eb70f2ca31443b8f961d6a21ac435087552063048712a4b71cd43c682908ed300bc01281a924b6077c3b987690e4e162c0e4474786e21ea43a3547f835a176aa3ec0db08994046808912ca8f70b84226401181d200440ee547990960a52a3bcf710a4e4192a3ac28b010951ce3429250a8a7053c2679452a8e31a143875469a30a519e3d58358a26b185489a525b804a16142bf925aa8cb1dac0e454638d6216a2a1fc5e1287d51861d58736a8b31784a1cc65b0da947c634580f123e2483a7d1c6890c1a07c42ba4f9786be186420ec8170f610b86203840d0bb50b66170864505b10dbe233846d0c9d00f6a308f9d007a3d8c1b780db1f360eb4a32436f807a3d8ca338f9707620e947cc8fa30436470a01ec36f1f320e9c7cd803d1b0e0e947cb840b01aa0e8c226436fa8c23e741b783a3083a1254a2c441d883a3e6c7cf85251f413d660649438883b0dbca308f9d0746106c20e8fa50d56132c24d87130d561c72020c1af03a100f601e8f4928c23e74023804d074611bc7cb8f9f07620e941d683f51f463e647cd82172386033c7068061010e1d0c3bb87b70082158c2b68f5904a2078a020c36d0a9e0ddc1b08041074100f6a338f97075a3e6c1d28f9906de08fc01e946904223d640d48f9f07ea518aa34d4611f3a470c7cc83a528cb11bc7cb403d807a0dbe7d183b128ce3e5a01ed4671f2e0eb47cd80cf1c1a018411f804728d2015ca338f97075a3e6c0678e0d007a00441d28f99047e01341d181c90a9e0dbc1b685630ada51947ac436d80ae169201ec061074a3e6411f8047009a02143a1873f0eda1d2401e81c9034e06a47ac856d03e60934a2e4041898a16a201ec3a51f32010401e83a30a9e0db439081a91eb215b42d2546f85960afc327546d85a2193aa35c76f0e8951a63b687430109519ea30846f1f39518ea31841f1c19518e023804d04a20184a3181dca8cb011c026825100c2077ca31c0890e821dd2a30c3a91f320ecc7cd8f9f0836148c7d0545580c25152a2fc7410e955176030809ea8b7509c3a65455813a51543a5545989961aac7d2545781ba042c07587570ec151563a08086a8a7018c04294518216513e3ae873e8deb45348c286f4a89b1eb43d59193229a1bd2a25c64b0c820b7aa24c6c5288e20643d188650de9511e3148631288b47f4a21d19505fd510610981d0a87f484c36d543d828203d4a1480dd0e9a1d5c075543b8e72013c3ac87cb01da004c1c7543980de024aa1bc8070d254e262829388a86b19c425c84f9090d50ce86590bf0a5a3e32a18c6550cda1a4c422883d256e45342a985ad23f950be39d883ca5634ac42a9542d8c5a0bfaa15c0dd01d150a6034809ca84f1d5c07454258d1215eaa11c1a903c150866998cc30aca3532a0fc219052550767b590590a6a4142a0dd2f709595066339923b102220eaa0bc6450c9a12b2a0ac22b04bd48ce1dc9232a827201c43141c78352071aa08c09d00d2318aa07c26b019a0a4aa06c19d281749ac8c7d18f0a7550261c4848ea80f1b341549170a80b47cc36c53f385524fcaa01c27f04ed500630581ef0af54ffe0a58e0ca7fb0aa416e53fb84061ce29fcc34104662cbc322831ca7ef194c36b53f585520cf49e993d4a7e70ce49f8c23306391f9e39c87e6a7df19b437b539b86824e6a3f3c7e709814fb632f86b2a7d719d437b53e983e20b8a9ecc10327b14f9e2f686d8a7cb18ac9f1c5b709a94f861959258a7bf219c42c93dda4d61bdc2d686210db54f6e081832722a14f66193939ea7af183c9eac685067a1c329e9c5d106394f46154864ea78b1fcc3f8885d10ce4f129e7c60b0d0e0e7c2b953cd879616aa9e5c1c50cba1552183c5bf060d4f26430919310a54f1e19b86f6a78b0cd493586f70b7218b418353c3866e181c93553c185ca0b72425c6850c22212a9dfc65f0d6d4ef615581f2a777071415953ab8bda4eaa9dcc5e70bde2a229dbc61106821c4a9dac30d0c9d4ece7d2830b1e0d4ec61e79218a5f34be418d53818c164e022ddc5bb09a94ebe32d85ef0db54eb633d857a95d3181c57453ab8bde29929d4c3b50fad4e9e3ff86f6a74b16fc26c53a38afa15d29d0c7370e994e7e8db8300a73b15f42ae539b8c2208cc311539980b206929cbc5bf09b94e561bd8474a7271cb442353918b5e1b6a94cc11725311bb608b86eca71f201c3d0538d8ab614e23ebc7d7088d4e2e17582b4a71319b4329916aa70f179c32c86daa70b08dc11c9244a7070f842725381873e10ca9bfc3db25094df694285c90df11c2e34086090e154dee2f786d4a2d745ac26a85af0b6e1b6c8f986f2a6f3465437b5377865e1bda9bac4b90a714dce3fc87f724fe453436d85ad0de54dc68a684d50b6e1bca9b7c7f109ad4db622e8474a6d747cc36a5369835e0732998c0cf04f14abe99892af26cf0f2c2655309a61221629b2c6d5253e0c029b1c1411cc94d863048681077a0f2c2b9535f8c121a042bd857326bb08442d5535b86d64d6622d8474814b08d40528278a6af1f143dd8372a6ab)))) (q (q (ReplayFast.packedGroup 6 0x57460b781a4ab9f03041f88086ab9b0fccae5c063010d572634185192b11571e10e805cab8b570471255c388ba13aaae0c0cb0349515605a83f528a956fe05a9454ab7b172421e55bb80c202d404e55b9826e0692adbc533205956d616782d50c9d56ce0bf80f2858b0b1415d864ea387085c8e155a78e821eecad355b188ba139aad7c89500b956b610e82f6ab570f1c26555a988d211c4a3755a787ea0dc40078086a8c300c4a3055a580320172ad1c1772afd004e009800b07ea1d1c04355a187ea021aa55c0592955567e018836326a1567610e85a680eb182c2ba407380e601d42ed559b84ae026a105c20b2a3156660a582510135565e0a59428ab2b0d8c2b2839082f305e49a5559388b612caac8c0d100b9563e06d829aab1b0f1c226558b874a0d8c1c783710f761f12ac4c60f0e25561e1928840ab0b194c36a55838652089c37a530d8a324c32ac0c51509c909be132826f0bb551ae0bb80f2838f1204075408b811651ac0e3424b803e0e6c0f94241848216c412545598ab24732abfc49901e555f601783ab0aca1cd4abdc77b03c155e601280f9005a0edc9fd44a1894203ca9ccd3990995072e0fb81a9039555de10e82150ab900163de8739000a0e3a8d7c0db235d55d6034809aaae70d4467c5571999e0d54674556f9a9a14ac6ab556d80ee485aa1ec0b7287955ae01a8037289555a605b8c56aacf185464b55658c82192c0b6816705c5558e40b87ee998f15fc5d64ca5994a331c65b5561819201bc058555f80c60212aaec5470a9a5102aadc16f04f9329610181fd194954d605e80c5186d352e1de95349a7b34f464c8c9d0a52325a69ecd4b1a7a14ac6a04d4b8a6a14b46a5555980ae0bdaaabc05b05ed555630a8cdca927177ca495553965a16045995551816a1ce2aa7c75301d107462a3854d03a155368c2878eaa971544649554981ea03aaaa3c031005a31c2aa2cc8b0a6233baaa1c6410c9212bc20d84ac99e7356c6a7868f19e5029e0538438aa83190432585490a9a07cc1a382dcaa7f1c1438e553daa7654ce64d9533193154eea9d85350a66351aa9dcd3f0a6234f2a9cc4f908a2135aa36c5470a924d0495a946caa6f1f3439a55358a92152c24a83a0aa6714bc64b55318c82192c2a4854d05ba0b7c1a281f2aa5f013c3d48378aa5b04048c99336aa570f0406a840b089954a643091930601549e2a3854900aa014c2d2552582ce0b72a91ccf106aa3382a90cc9b19de0d5466e551f815a485aa8ec7730e4d074610a81d0a8db3284679835519c531de69b8d4b090231da9a3c18104f901c6038921698c319944b44981822a00824afc60f0a3e44da351d2bd06b515c62ff866d23f915be27f8b52894700b42518dee894f170c2e58278894700c40178e591c46128c2b6856f0ae2260425386b30d461ad2253cc5f18c200bc71180311cb2128c2b889810ada257c2538e5f05a207a41b795190abd129e0178e23058e38f425182d31ca62074253495f805e388c1638e3d18be31840188e59094615c44c0856d239a4d1c72f895f08d651b29a3c02f1c46317c63080311cb2128c2b8898105a211a43274981806239640178e23094615b47348669058e473471e951f1c3d128e0178e230062396401a8c6118be0b5c16882c71c7a4d1c24e84a325ce397c33491cd2a3a387c4c08e68a68f38f40178e23006239649a386630cd2473470f951d1cd2547e4c084711cbd5476108951ca68f00c472c92331c7a00bc7118c6106ce016c1de83bf268e397ca8c895f9cd2395c70f855f12bd54761df85a6930319a4331895f08e6395a4afc68f0aa2257a46bc3e10871129e0178e23006239642b681f11cd21a3c4c0832d11ad128e25184a70c9d546e8e8946caa3306ac0e65517841a086c2bc543588a250d2a8ac65b0cb22aaaa89c2ad046e0c52a88c561042e1e7aa54c6552951543e34f86a90c9d543601a80330321542e08d9225023644ec18e52258c9a489289dc5d9046e08e489d550988a21372a83c33d226d526ea4d883caa0b08540ea55038e9e1d8aa7fc67508a253faa80d36b0de553fe278916aa9fb055c70544b18c1e147c25854fba6f6484490f54f98d0a4f422b3c5670d220e2425a84a88ed3080c3b454f78cbe53d638a9306a9e73d9c7cd834f1ef153c642b88170c2d489627683e7244953be1cf868709514b4633a92d0a9db19fc9e854eb887e15f430b54e98b121a428e3c549238d539e1b58552a7a31b349e854e5a29a48fa8d1c6692345538e0f982daa95b17ac17581c5295953862bf94df8bfa487aa6ec51b01e212aaa6dd4a70d214b8627e92e0a9b347f42dc82fea9af1a4c4038826a9ab0a2c12154d385d64b3290fc5e5243d5346a0991fca99f1f5440554cd842e0752a65c5ff06525122a64c329044e5112a63c5990d7153163f888590db1530e0819336a9834af41ab54bf85160d5aa5ec5ff0bc652ee2208616a973089c17f54b78afa09fc30c54938bfe19b42c4949323f952d61b58414a93f527c43254b3820213dc8c854b190022092a1bd43710c552be2c494ad8aaa529c34954ab88b6132aa54c5890aa5529e400883ea94b03640d254a3a29a47f22cfc787105d16762fa840f082a1e7c06a859f0b3a0172a50c57f0aa5527e40b8618a93b190c35c549ba29a1bcaa4cc11b22dd525e90686f2a92b) (q (ReplayFast.packedGroup 6 0x5bfa0f6c1ed296d5bfe17286b8adfb5af480e43738aa20dcaa4ec63b29395bee1da8736adf3088ca6a56f78236486ab7ac57d06d61e7a3a2c79b0e890c6619f8318ade72a3c2bf8a96ade300bc0158260addf18f432286b8addb15f4b75c5f52c355ba6b4f8ad8adcf1ddc0f051d3a3a60bcab63d42901f65b1ab72c1b904855b8e2be8fa2adc300dc01c857a8ef307743bc8758adbf0a1430096bb282a04ec1ad56958bfa5a52b6ec997050226aab6dcaad0502290ab6cca7f05022b62b5ed6bd20715b5e19594beadab17f42c1866f0ad152fe9bd9255297d5b4e1a783551f3d5b462c1866f0d255b3e55a93cf15755b36145902ca7a70aa419e93d32a0d5b2e19195c8ad9315f435c56c7876a4e82b54c5412d511ca63bd8728acb30aacb2c481f903e4cdab62c23504620082b61c3e124e55b06afc8822ad7f0d149f456bd86a23daab5dc32504560c0ab5cc08308215ade2f58552ad6b005c3ac437d803e0df4b3056b389b616fc181524f8c26493ab2dcfa32cb644e2b58c3551f255abe6db83ef1b655ab63c28246a95f17940e28589295e155431692c8a9835304a5c56ab841e09ca9d1c6010f16205c40793a3243d5aa633b8834ad4f1e2c40b825b0c324e8e0eb93a2ad4b18243408574ad470a2c1ad56a1a9021682b4fc611068e44da1f5c3eb0c355a761eb8412ad373db477a814f1cfd5a6670781591d0d5a5e7058e8302b23e4275bca17050a26ba740ce151d1a05647e54e459c8a3b240a48de09c8b05140a08e449c7338e47bf8e8102b2382271cce391d6e05246ef4f099e123d7ab4ac5830c31489689d922506353c26784813f203d30462c48c10ad270c742e885d90e2613b632184eca7e30d049f856918cfa12b2a57c5df295d5a3e3978848ad1b180430c568b8b325a2633d85749c87390c7c781411d8d4ce619c9338acff287417589c4ace759fcb398a9caa6f0ed4a9b52e980720e7401051f5855247d4974820f03e55a1e2e784ecad0b177c2bf94e129624f2ab41c43f08215a0610d829aacff0a2c1408af0a7d31a249f45677acee0d3c1a88f68acfb160c5ff567b8c1a07b40db94cd0ae959e602c918cacef406c1a98f7aaceb00d4019818eace70a1451a56718b521572b37c1eb04e5599e1059666acdb598402d83c5039a15723edc66f0bfa160c2b487db0d2559ae2f28246acd3488c20956678aba45b42b05665819a0a6ab31d13b244a0c72b30c5612a220732940c32f0a164a02939c61324e5597e119833f06395976197850924d54d4e96884510a0a4d4c430565b843a0efc2d554b78c1a09d4a5b8574acb308c40f581b6acaf4b644279185229a19642f39365060618b42dc91fcabdb1804af6565587ca260427483e787ce0082b29c1ef036d0f9623283e509c950dea1b8570aca308742d5549f8bfe177c2b88589293d534e0e294b92a9a534ab27c5df2c961e74a5c564d8502088c975564b838a089ca6a529d8c1a3e8c0f8857d253958b642785b92c59459e284810324d61bdc2dc85b70c56459a91bc285246d59268cf91f32785591e154831aac8b181c1429643a31649aaa6bd4d70c314dae9b591fcac8350e494f8840a9730a7ca5c547b81aa51ea2cec6610b3900160168004a5f31b3497c56378cd24cbab0bc6c12c6d567e1d2959e811707dc045557d83fa55f2a56c65d29590d9e01c8366a3930f3c8e451638d8a458ab01c3b72c2d57fe2f09602abdb1784aff545b8296516a0f1c1fd03c5569e33695ecaa9f0374aa7548d81765232accc0bd2b4d511e03495988adf13ec2b7475b843a1d6a2d9c5b3288d4abe33492aea4cb00d49325595876256520e3c0f9038d4cfe337933eac4b034cb12558187c25602a54c5df295150063449400a8bb02d4a2e53ab8bc24eaa9dcc5e1277120ee339883a9073083441c563f84322012251c02b0945257e1a4895ea9031a04a40563d8bee4522b1dc613015e09f2b1cc5990e3958de2a0915d247501fe03f811eac6b0a14b184e398282051471c5633867a466aa69c65729a558c619294c12b0d58be0d1805cac5b461417f562b87b613a2b14c5ad0b625112b13c21900b95896109829aac47084c0e656218cd2157aa1dc46b08e6193a076c6870af10016a1d8005000603b2b0fc02d01f21cdab0ec1fd0aa206a40e4561b8cc21572138c23504e201eab0cc613086d585e10480ff0e6d002601387b70e6e00241b856158ba2176421e5613a6be1682b08c13b2ae946be10d91aeac1f01fc03e85daac1b0364226560b80e6024ab04c61106961c32b03c2eb25b24d1499f56058226485a8bfc26f019a45fab01c28b26f65806908861aabff0a1430c545bab2e0374a2d55fd8e921d4c04e800b01d109ee02c84ca84e709ec2e88272abf7180412f55f98a8217f491555f78b323e8a630c5f318c157d6434926aabe74adc2ab533985524ce2af8c5df294157be230850f09c957b63299500abd7170c38955e989d6059427255e7838a3f6aaf2c4a501e5578e3a095caabc3015c0d25537aa6e165aaefc075074157761f995db80c2576a8d1c5f52345078e12b81e2abb702d404340ed8eb203b2aecc1a903b9575e01383ad0e7157561b183a506e1574e1de805caa9f008c06280f5027200b4aa78726a91b0fcca4641e38aca078a3dec74d01391d1e1f887472b9d0e3e3ac87bd071d) (ReplayFast.packedGroup 6 0x455457e40e196ee2d2441185ff14a62bf490f80e10afa1974c0340e1a3e22d5c27f86752512218c2e38b49234e2d8c228848710c248a42ff88230f56200c09b890f121a4b8c41885bb1052038415083d107a6005a971cb49121a294c2f2828b243e186c2be8533088a4acc1af8b6d05d20b9c0e2959f0aad46965bd962b25c62df48f88b570cea13fc5bb8a530bfe4692b15c4f509e22d248d38b62a5c72dec971851f06925daa971cb772c56178428f947330260c8c1a5870315760a14c0188570f16205cb8b844116924b8c04a95fb0446294ab15c4f509e258ac5a458138cf25622b15d62b16c560465298afd301f071415b578b8bc22ddaa6ec4f1270d506e1e0948ea3e3257c488818f01e21a2c28d845b095a13145be8b790cda2aec5298afd05d6452a8a3c71d22610e56142835a831f03c4345851b0c2602bc1a29147031e5e2c8f881eb03ce603ca0d94dd095a01f41ca864d04f220dc16e580f80ba483e1de83c7086947c61a2851b23e2483cb1d8399046a5dd2bc5c0af0c26036406b978ab01b1a0cc05c51d06925622c04c57d0b12601e9598b6ca5c710fc971580588b6131425658039042294ac00c433086e02bc29057ff8cf21c4a008c7570eee0042bfec06101355fee32f86e0aff3131423a508586a6421231ac6c32636114431a5745ae8a217a00bc0170ec6042218cc233021e0c628dac23323695fde0dc857d23ed5fd640b87a2afe70f3c40c57e5a3ee082c2ba5167866a459abc0c5eb2f015e7e2a3979e86e70ec41b9437d8bea0df2927c6cb249d511e05c9446a9ff13eca7f577f8ce65dfa08cc5d502315b0e28a96c2aca70aacb2953cb8bd64f2a42fc31f022e0c6c31e97e510bd5226017948887ff0f3c27783fea59317ac9e581c5259158e6b1c92b2a94f17ac2c093cb294e4cfabf8c5c325055c9e3409726afdf10fc20957ed84ce0a4abf5c5830b022cb2245c031005a122abf4c79d05fd5f9e05791aaafcb17244b457e38ff214dabf0c5fd0c2d5f7e1b5857d264d5f765088583142d5f6e38e931eafb308ac17f57b58d0e5ed2bebc66722e95f562e49148afa713ec5f7436586ca0e1a183d19324520c1aaadc1712ab5427684e90930a663e0a317c62f26055f4622085e30c355f3e2ff8616af9b178c53456f589e213d452f54938ae2218c40394930a5e53a21fec6172dea0ff2183c30709b95f2e2e78414a9df146ca7757c98bd62cb2be3d4a929d20dac25a8474a9d31954a7457c5900e16f2be1c4410a6d5ede30997b6a807184c05781d728055f0625c8536a2cf1fac8ca9166977f142c5df57bf90ba21a43d287f108a2141437d85b709b95ef62ec8276af7713ec98157b988ee515abdbc0af04ed5ed61cf84b2af67023c086813487bb023c1ee841287cb13dc1f2483b8b0620eabd8d62926d55eb611597acaf5f088c141824489db144c1f084ed2e955eb617f929f0db55eae974857aaf53178436d57a78bc60a0c1f58244af4b0e641b457a3806a00cc0c357998b0217acbcc41ed846207b2274c11109d1536e2c494db295148863369288906320c491092d0af4317fc96845bb8d861bcc43185bb10c15e7e2a485a11ab55e762ef828327965e6e96292eaadff1a24b7f5799838a4f2cbcbc809056d5e562fb8968af270a7c11381c5060a5536aa682b6af230cd4a5c578f89ee0632a22c3330c0e08aca22578d85061862bc5d2730bb209e2bc4d18510055e1e34297858c1e1c32923d24710c55e0e0f582da87cf0f941f384e4a9b345348c294d8af0316049e5577f8c0615aabbed3392a2607ca9e0c0e327815dae342976aaef7177c40c5671839a59b4b3845118d161184078851109595de6287969eaeef06bc327577585560082ba1c111230546461949190abdf57bc2e79742aee71a0c3275771ab061dfa274c3e10a2a13a28c1c51123055dbe175866d229541f6b3b907caedb464c3189158aed71c7c3875769822e4622bb3c5132b115d968c294b8aec70cb4bab5761824a063a8a3c345228d5d7e0578272aebb040c28493c509ad59062f696408b7720d491485baaeb70c7c92457598bca47eababc60723f9119694d846509d55d5608b93f2aea717fc2f0936aaea317ac2ab45bd8f42218ca6c45b38b7a16caba7c63b09655d3684e835520c90a4e1068292a33b0c7c08b919ca4f31b243089278ae97144c92857498dae5d1e92a8358ae8b045c89e57438a1e4a0aba0c3490d0a1c32b49c5170686046cb4954c3864e530ab9fc32705fd58ae28b81112c555cf6193830288cb1194b6285daae77393c76881411f3d5ce61a49136a09f14cc8275737830e1c140c4573586965cce28f9588ad1f5a3c1af5731940a1604506572f850258c2b96c079087952d604194b4ae570c7c99c572985d652bab93c6090ae55c96142968cae470c9417594692b0d5c8621f8434ae3f257c4df57118d061844b88571d864a2094411882f23261e2439796deae371994b8cc5f30ac15c5e1429716ac6b0bacb1a57118a3a5c42b8bc6010c355c5627b969eae271844b88c34b0e255c3e193832513615c361ed8412ae171f4c1fc56ad8bde4dec14082232d5a215ab84c0830269046632082a90676486c08c9707a54a485ab82c34525395c0e7d18ab0ae032b7c0f88beaadff182c2b946318b7a18c417f474585e61d1404354b78afa))) (q (ReplayFast.packedGroup 6 0x3f3c3828fcaa553213c96c51878ce24aa22b3c66f0acd097e30091870056097ac12c5d9081d608e82485511fbd0a4e0668269052560862be83892e4d607619a936ab0330ca49b545718bfe19b442b8855109e205c403914d0c321a4c1a78570b023092405f8242b013602429d80c3017a091ac04c0c70182091a9b8d24126e1600e0eb915eafc319b4910941329d14dde3369376afab19b419486f6af8f0ca4a16571d8c0e0cb493556e5a3e649aa11ec5bf04795ae691d80e0a8030e7c9c09401248550b693586f70b7250b2214c5d9085209f2b41c5172e254f6626b863327b11d1605e819f0e89595e2bf8a0eac870ca4b2b55f38a2a2852a0ac5ff24d5476e14195fa84bf08ac14292d923b6097a9f0d82326254e862839304a4b315fcbf05187850a18042ef832525b2215c427885b0f16205c8c2872f23de5054b8b97252d760d5c1ad81fd0176162ca1480fb2741301e28f925096f706749f04b7990b24f6a5bbc031005e5dfa5b6c50313ed2d8e7ce86d3206d2d5e41582810d452d2642b88172bd92bf62f0971d2e492aee2c1857f180d294e33186b6847b08f420049cf888245ea488c3bd074124361f0851309c90f9633e86b881c303841f2981d16f50f960708abb16c611741f284eb15fa04a432e8c6116d90f9655d83e116c5038655d8b6301c213dc98e40e195fa2aec5b1845d2f0e2d5c5bd83e516f22d2407089cf033a2aec5b1890d024204a4b728f86921b0f945ab8b7b16f2199c488890d16da04a4630491186d60f945ab8b7b16f22d245bb844114a617c407089cf033a12d4488853d16da1ff40e295f292232aec5b1845d0d96199c3358911022a485c3278b7d86fe5dd25bcc6670cd62aec5b1845d0d9624448b783db022a4f7c90b837b24b12d5e1f28abb16c65a0c5a4937f230e198c5bc866d0ce22df42878b56a30f2aec5b19683169245bc9bf84f701c2273c0ce845d230e590c3fc982114a55a0e07089cf033a5f1a1f2cabb16c611741f2866916da5ae49c143e5ad062d2407089cf033a0f945bd97c789ea5f1c09081291f1d5f1e55d8b632f171174bc343e587ca2db46308abb16c6202e22e978a87cb2bf4b418b4914a617c407089cf033a2aec5b1845d038a0f9423a84b5239613dc40585572dca5e2e094978787c213aab72c45d229217242758121024e3e3c1fa8d84a39756c494281292fa90f9652981c50a9e5a0c5a485f115762d8c1b58557121a12d41e1880b07ca0e1a486ca53038a2d242f8836b0aae20343cb8abb16c6604414e82b905d62de433f890d109a0f148e5480b90161cb407089cf033a5b9429e5683af0e5a0a8c3cafd070a461c5b65787870a2db455d8b6322de2bf4094963d16f6461e2f392d910ae4adc8c356b989ee03844e7819d15762d8c331866715fa2de45bd82eb0bce52bcac28b7d10aa143c403962b16ad5a0e55d8b6326fe13dc1ed916f01c2273c0ce845d14a64f7c5bd937b10aa21643c9872d2c8619a43318b6d15fa2de40e282eb0571590e23a84b5024e5a0c29e53df8bee58f40998414a61f17b4277862b0c424c3c9814abb95765e1a934c4ef24064f7c37b87f10c565eea55dcabb169213bc07089cf09fa5ae49348b790e2a2dec5bb819d30061104b21526981c2273c55d8b49079e13bc27e9269260618ac227978b0ffa1fec3fc92b70fa6205c403927f0de22dec3338b7714a65f1c22085e305162db41fc97df0c3d5e2e07089cf033a2aec5a484fd09de14ecb72c44116ed49a607089cf24821fdc9348b76ad732ddc55d8b49088213bc07089cf09fa067429d87f924524c6cc0c56438ab614eaa3fd60f023d2aee07089cf09fa067455d84f116f64c4457e8a5328fe2de438a8b7d16ee0cbcb21547f96ee1794a3f54af865e4b4c9f7547f8cae0bac07089cf033a0a2cc0494af06be3e5c5b687b10b72468c3c296e4957703844e7819d15765e1c36496b90cce17dc38a8afd14a62ddc5bc828b0bca602417586571f2e52bc2fd8b6d0a8e0e148d1966107ae51fab5ccabb01c2273c0ce84fd16f6600c42b884f10b24adc3c292410e5a5e2c970853b096a10fc57e865b2d722d5c22d871f0cb6198c23a9187a30e294ab5cc8290b7e294c5bb918705165ae4b35581581ae0a6abc3c0e1139e2df4197819d09fa294c5bb96438bfe0a2cb215259aeea193a55dd31116f62aec5be981516ed2aee9888b7b01c2273c0ce978710960c8c55d925914a5608e9089716b04349fc8cf8afcb03f01dc08f581d8cb62bf28c3c36b070a461c5b6581b8792571ac0cd30d16ad605e73381411ddd605607089cf0bfe5974430927f28b22bf28f8c2eb0cae1a4a8d2c5ff26a5038607091f116ae46943fc9229263660528d2cb77234a60562748b62a34b038422091a523e22d5c27c931b09de1fc429b88672ed62df428f981309722de2c09c6790e2a4942c03c51f250d58ae25c915481c347c45ab8b4901c245345bb976b16fa58aca7b91a4aed713fcb22c675251158ae8d28b492622243e4af871c81c346945a4931110461eac8f88b5701c212e45bc871516fa2ddc2ff890f0afa487c52952e3865a5912487c4b526221c545be8b770bfe4acc5b685df25c614d4487861aa5c7199c4868b7706be243e1458a52921b0b942ddc67f0d7103868d28b49262220f48f88b5701c22df438a8b790ce2) (q (ReplayFast.packedGroup 6 0x15dc01c803310030f84c2b47e98aee00e401987e91202200427d891d139f183c1eb843c90031fa448084f10aee00e401984b5086a0f5c21f843d0a6e183c30587f729ca24723f4c577007200cc21a8577096a10fc3f484f909f6240c48e868308b6574a3f4c4f10ffa5f8a2bbc4b509ee1fa448d8801120a13c42bb8901261e4c1430789cf12394c1625a87e9123620044828577120213dc01b80190036480c989884f24824c144818519092e5eac48e923f01c14c4e2f6927189e21b623fed22924fe4c0c31293128aef13c427b803900660f5c48b85e124e210dc21f85370ffa1fe440b922924fe1b6c31293e30aed49c61eb84f109ee170c307860b08422474070923f10c249fc9c39271121520063f4891b09ee12d428683e10a26240c48e86752d0e245c2f092890bfe219443088170aee170c3058421081e03841c2890b0afe20022bbc917007200dc0198437087e185c2be92b30aee598c485568780a200e40198055120213d44e7844d086d5396a7280e0939f17ec37989cf122d1fa60288039006601543f489050a1a0f84bd2845d089a13ac21b81290b8645223f4c91709ee12d4b4389032f4a240422084ef0fd24c6abd2c0550996240cbd2890b122e177c01c803700660f5c988869d0e2a1aac48e85790bfe5dac07088650afe205cb928617118a10fcb0c5687922e5e9448584f7096a146448e97e12d0d61560d29853833a3c02bd2d7a50cca17cc37086ab23ee613e00d805303995e9602a84cb0a325f6ab49d39325c120062f38659100249fc2a9938706d613c420783db12095a1e2628918acc715fc07055f38c121a04b70521ba4e6613cbf345718bc2194c2b89584a3eb0a14c159716847303c428d833b243608dc11c91f525ee5ed29e3c4ff09f62ef2377c2230ddd456e9e3976922b5574e01a80390965456e8ad93c72ba657cc27f850313dd57ce50c85012ed22f52ae9d3c7023613dcae9950d2a15574e19d93c6a65b4cb404e53c7a2b62e0c27f850316b25d0c4e8537d8d160aac327515ba2b60d249be89d10a0245145ac537d867a456a98cc663280d305e08d96930c8a1934b434c15866a4f1c8ca92a697db0f4426e4bd18cfe21325d8c47d09023bba5bfc35321592ce601c95d295db0f5c1bd97a4942b28544fe850317e9285627d84fd143925e61308bed16722dfc4bc9495176125e659c8b7f04c22fb44bc974514292a6678084a109d5285650a937d17a20c8c130966317d928569be8bd106462a6459c8b7f04c22fb44bc8c17142a5d1460a84f530aa0d045bd8aec982f4df45e88a9916722dfc1a1833f0e3a2bb414a828120d12f4659c8b7f04c22fb498c95f3142a0d0c60b84ff17a157ce98c826117da14045e8d18917a14df659c8b7f04c22fb44bc937d2be62ce45bf826117da614c2898c16abe72ce45bf826117da25e4af984f72e8a598e60a84f50a266152af9cb3916fe09845f6897926fb045cb31531996722dfc1308bed023628542818501182e2f44605c46112192ce61308bed228a302cc318c1716722a62605d31930c6305c5e884ff04c22fb460583352be54c66c318c1717a213fc1308bed26fe2ec49be8c150e2e4c629bed86304c22fb438e937cb0c709845f6890d04c211745f658618a265a7a9d7c6852e95098654c826116fe4ebc60b84fb30c20ca4605586184c22dfc9d78c1716732ce4c2ec86122bb464c600c329297109869d78c1704c2614c18f8c61180217acc2e8aed0c0e088c333826118c2300429f93af182e13ec361979517620f3c8ae8c0ab0bb5cac13053af84c24ebc5bf954d863e45242e59632a75f2a64aa68aed064a0a0459c9587230a1eac1ad819d275d5536130954d180217cc63085470c220be436384cd068e617450a947f02060674193812f1df1553654c8b39044e55343988a1530bb147cb4f554d838a197414f954ca7b31e4c15b479dab0e1e74b2653af92be2852130c26109f613e460b982917a1098654c8b39182a13c49d7884f24821c7cc2e93d930be28545bd8260b0bf147c1a19470a7b3305438f84f116fe0c849ec90d30a3e2852c2ecc1730aa614c1948b7eb0ab305c60591f330a909864258aec84b309842dc8258b0b7089c19998598c0e475abdfc6752f7d585e30182270be2585a9b5c5ef26d54c4e2799312b0ab615436c58578c1e10f2c2ac5ef1531614ec29832d15d9614e19791f91429302e93586f72476181c33a8c0b15da49845e858518f2616f2c27c3bb0741613631386d4b0970f8428992848df719cc37d584983de5092c23c0f12f6902ae1f180ab08795dee29f977ab08b1e741825843811e105293dd27b0609100e06a87ca87f7100c2d783fab08315242a385a6a3af475cc208627288561068fe862123ad60fe2f086d4b07b189c182583b8fe2219c3f9885d2f8d60e62f9871e96fb19a42a386850d92172c11a92450c9e2df4b304237855a08dc18e54a38c0e4a8c92a87ab0c42528a71fce3f1f0a050475e5837a04a4ce414a583589b2135c2db862b0df54e7636f939d0c3145ae22885050cea45aac19c607065a1beac18c6330c561894bd8c3292c5b58a4bd8962d0da9029e22580a6b05f0a2c4c3582d8882178cb8b582b883a0d6a71ece3d1d7605047c153d982064f62b43d6870e2560a638f930ca53f20ac94f92d8a4ab4dec92a92a2b04f) (ReplayFast.packedGroup 6 0x548e69a85331a6151b62a4854b093a0e82967c5ed09ea1b62947c9770b02260a91ad2cf25b134f63b0810a8637581418d4d238c82192c2a4854d05ba20e4a254ca9aa963212609c12d02424bca2b4c6770ad130262e985c53085105e1e58416901b15342a5952281af203406b871d0d5a1abc65485cd0baa15342a58d2300a230246099235052a03341a2827d058e061c08680209813014402c883701b234f4604946c982754f406d8d3d2c5e304a91acca92c7e34f2691cca9101a035c38e86ad05ea0a6c94785470a9215342a59525246a5694a9880211a4615fc4bb528f834a4a3c1458c13982626740ce8c9ea51f33849478c88ac7f348cb178c129a47338464f967306a60d14691562f85163224aaac53119b9549665480d7101a1c7435786ad2a4a34f66a68d3d19b154c62a38549246a58bc47d88c12d0a25daa92c80d01ae1c7435686af1952192431c8c0928da0f0423a546d9a86335469ec28b1825302629795551aa5035e40685470a92035c2d093410d620f246a78d450a5e355206bc80d1952356c60482f518260a2c671963f0536033462080db01ae317c6a28ca108820674adf480d8c82192c2a385490c7220342d098791a7a1adcbd283cb05b60b7c961946ca9c732e4671823f1881537e10892309a7b15242a3880d0b421aacc3c956b0c9218e469e944b0422537a69ec80d0a92151c2d086390d5661e4ab5864901c634f4a6fd22d08e934f6a71880d2de615242a385a10e36171431c8969025e537c417872f10461d943558ca90c82192c10882db064654c4bbf809530d60a2ca92899d1a7a54ec27b815eaa63538c38d85c50c7225a418f834ca9c72034b7985490a8e1684a6f882f0e5e1aac320864b29c6169410882db068a59ccc3554e3aad6190432585490a9a016ca98921730f605fc05494e2b0f7016ca98880d07925bcc2a485470b421c6c2e2863912d204bca6f882f0e5e1aac2e685d530d634f4b39818304f161e62a3854906db01641b65525ade6203432085d50c96151c2a483c90b4a015c108977f05b60b7cbdb80952a4a0c8c071899d2a4206740af98778a463262c35c6410c96336466e85230a6214bc66f8c8906b6335406c81a5064605ac16e54df8a92151c2be956b1952537c2ef987730f25c94c3583c50b4a485cc3d8aeb015a5dfac3dd4df0bbe5c942e985c50bfa538430b8a35087e5dfc0378412a9bf151c2a48a8f29be2ffac3cc5d30b8a15242ef987730d6103c21f86170c3e17f41458a96b0ef177cc3b8a9708820a2c30f58778bbe52ee2fe94bab0d72ebca708a6aafc717f4a7d56f38a92151c406821b256a016414d480d9952190431c880d0d6a5e7c604c54918112036406871caa47260494d528f8a8e1524947857f033a284a947c19d1415304e2a385492de52036609880d251e61aca918c9f2b47032ca92c6410c9606940b69524a51f190431c86b90c961314323854909920d9c609880d30da17342e99877087a5f8c14d820d05be4a3cad1852122de5632bf1cce12a4659cc64f977f2fc60692c3bc0db01b261d6a918c9eb0db17342e984369827190431c86b908de304ac35d86d0529304e2a38ca9151e0a2c32086390d7213145e3956b0ba61714c358c1330e661d42078cd508822ea2c3ac547019e108cac6937f19be13e45f14c13aad60a54c369872901b32a4c378c132ad615242bf8a97051620342a88ca7052a61b4c359873825204cc979480d8bbe152459b865d038a155c656880d0f0e592cb3ec31f01c1304e38d86410a9218e435a8d5b181330242c4857f182530262a385492cfa3022c38c61519c561be2a3854d03a561b6320864b04d609a416d586b8b8a18e44b4871ab0d355c464757e38b9a17541a2953102ce09e2ab3cc9f2ace3222654cb3d2fc607446548547180a2a740e28cb899535f8c0e88547180a32a45c18a9d038a32b4c31c31f0e355f8e6548b832fc61c6c2a38c050a9a2a740e981c5063e32b2bf1cca91706151c60286410c965f8c2be97a505b60ce457892c715394b0e0b481a499532cf49618547180a153454e81d3038a32a465698632fd3089c14f835506a25fa497557e38a8e30142a48c0f0c8218e4bf152c3a58609fc1728547180a2cf454e9867853e197411381c525d64b541595865996a154469452c3a5860b942a38c0503a22cf432e829f153a071465382b30f1e4614a5c835330c704bc6425857838a2a72961c547180a074459e92c315395f8e35a89790b02356abd2c6410a8e152431c85a104221adcbcec3cb0b495dfe2e685d503ce09dab43c5472d0d5c86111979cad0f116c3349406acc70f1c90a4811a47e2044bbf4f539ea6365411f8f70acbf17bcac255bd850a40fa9f1cfcf223614b489853899f9e449c29a911aa633116c98c538788b6199ca0351158a6614c488a423986761a2c15492a5021e597c11c5313898a1aca8b8d77522e1273e22893888af3170cade45778aee00e40198579123a1fa64e787e88af315e42bb87e980a200e40198055089a10d22bcc0552626132c48187e9123615dc01c803700664c4434e86ab122e4acc2bc85ff2ed6242c07088650afe177c40b97210c2d4c4e2bb8039006a4c1622d93128fd315dc01c80350fd22414982846126271a2c25953058fd22414982891d0aee12d4481867509fe4dfc1f09686a60b))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c39f87370e9203f468482c3058e347c66181472b35029601a85cd03ea329462f805d05a6036c0524c739a5a151c2a692c303a6027c2a4875b2a8648cc6a68c732a8e102c91e875b0816326404f80b70a8e152c1e0838707d217342a680612bb61d0c39f87370e9207d46528c5f006e0934010805d0136036c05281412a4a0b0463452c3a58634b2a25d89f18b54b0e04f875b08161524aa192331a9a48f462d809f017a008c2a4875b0782550c91995470a8e152c1c383e90816153401980cf0042017402f81f525854b9606180bd18514b0e63987330e82021c91ecc390a6230ea6a6cd4d1a660edc69c4c7381fa03d46394c5b98b214c462d4cbf806200bc65f4d2f9a5e34d2696d53b013d342607e80fb19d9326601280231849317e0fa92311949028e0629568813f1d6c64c809f2b4611bc09780a301960f048e295650349028e6868d090a5e341204fc0a31932027c2e28639025e048494d812d12d2304c6968d2a8147326405195271825028e3ad8c9918be0f140514c5f9932317c3ad83c50a8e4b0c32086490c96152420f85a50b42108c10886ab095248f416f4c99813e1d6c64c8c46a5871ab4b034c99a58611bc64c52c388de54ca64ccc9b1932148c2118c9c98bf027c62f8ca098ef4b9490b4c5f8eb611bc9618c5f18ee05bcae040a38ba6151c2e2854b01460e1a961cc5f084635546a785231ab148f60b380f29a571524019803718aa317462d8c4b0aca629a051c12d0825027e3ad85470a96027c0518c9507720e1c1f48d2b0816106c64d8c23193a56fc0ac8c6528da61da695c0950b9a174c64b84391a9632642978c9a9923174c2e2841281471d6c2a3854b01460f04205838707d234ac6488c349a57102c06c80951a5634b601c92f29a5700e4c4581a481471d6c04a8d2a813f1d6c69680a3013d34ae0968d2a8147028c2e983890b9a025421b40a38146151c2a583c1070e0fa4648d5bf026e5292051c40b014630a409080b90816308491e8c1f0296565c3a68757192148f604a923c8ea31dec3a840a388160254a358c2100d2351c051804328960272051c40b18760364051824d2a96309c12b8c31258630846a38069183e537c61e951f82e21b4aa6fc4cf090a515aa35c3890b9a174ca5281650879028e20580951842351c03480a328971d343ab8c91183e48f601a92f29a8f03640a8814b18624b0c60f4c9181ba071c2378c3883c7151c2a492b4813f151c2a4854b192e0f04205838718460fa40118061016a021c3a1873f0e92027c12681e329be321c12892b51911078e64f81e308de32620f1c3ab0eee00acb018c8b03a23214101961f18ca0b0c1638c9103c6321a697cd47090231d2696c5d30712173404a843f086d34ae2e985470b8a152c209838700aa304a694c5e70cb248f2693cd5b30e23512205c5470a960f042054cbd8666035a63bcd451ab214a46a74c7198ee32f423e847f18e132f6699848518e5324e35585a09903517c0424c6f877a51b23adc75b3141314e3208649186700d401c84ae8eb71d6c23b8d2b0a92352c24c8d272a8e31bc6198033006e314c65e8d29192603d4c5280b71a5e34b41d5856503fa21ac44487272e0e1d4c64080dd01d534be619805300aa151c2a485a70d5634ba694cc33006e32f402980550eb634ac6948d4b1a4e174c32485c50a9218e4090812f09d625a4c5384c50aca61046964c339866628a67ed6f514d130ce90b805f0eb634ac24c8c6f1a5211dc07a98a519fa320406e945701d61d543a0944b186602f42778086a8971d6c695849918de11dc90b8cfd190201bca1e8c5299fb04a467e475b9a561904325946b01e6547c171875b101a625c290475b9a5662846a58d272a3e32f4a3580f3289615243ad8d2d0aca31bc01980511112314c0a081a51925629e4a484f112e5547ea358d2b006e2034a8f98a18c9218e423a551f9a9600dc07986410b9a174c29098a1041e0b04918870d0d5e56aca8f8436b1431904325863905ba5504382805b04221ad4265546b9a56174c2ea98a1006a51ac0c0921731520202c50cc6f2e0e628464057079a561904325810d02fa5c1ac50d8a1314e62a60998cfcb14f04dc6498d2901ea03746198063017a03a43aa87410ebe021c277810ab14b04e40a08c81313e314a695cd2b1a52149cc51cc93314304bc67e589f806655b2aafc7412abd627610682692461626e11f989980c602fc042417984d605e2c4bc7051a5d62560b381a4b12703dca2d58918a8e15242d0588f84d60a52c46c5d30b8a103c7ac41dd83f60772c45c10d242d622632e865b1519621e8c5923ab10b02dc0618c4caae755cc67458838b0215fc4bc57a5af4a04e409d8c42a4231864908983eaf4b31940a58c46a73f040c27e84f1273d349666497a51a496206c408c949a9b0eac1d48d4cb103321c2b28c9eb0ff356c66485651a7561f610c958eb0f7356c6978551197161ae6548c9eb0af3014c2b8b3c86371754325831ab08705b40d257a5849e338abc4d3cb2f1252e2bbfc3cb04366102b79c2eb2c61581e2a38549043a581ab1fcc2f19fa0fc46825607878a169a63ecc23191208fc6424c638cde581a622cc63188a050463e562f87966102aa5c20d246154f609293f2aa6332b4667823f185d32d666e8cb5047e30eaa92c201040a329a205c40b070d) (ReplayFast.packedGroup 6 0x36c8d796270d6948de01383f1075a4d425a4cb4928b148b632d97aca3cb52e40e2918523c9486e15482e2a3731c342e186e09d1f19749dd46358ce218d2742c52d2829385e2ef832d0c0e48dc906923a9ab70fcc8214d4f853e51126a6c43f2e2d34b61998d2c9a4b19d46924d47896a4552699c67509fe5402696c22b30b1349627f86f29a474a2468fd1f32f5134268c2914d0a060cd4a164cf390ca205cbe74cf1a40e49aa676c5ff0c3133768a6878e99b313ecc1d97ba99a315f4661c5ff243d32f611982a924c207c4344963b22bd3276315928898cf13ec9104c5b87ae105262cc53f2541206e40d931a98af1c544254c4d8bc21b62625c15302963a3a624ce17029e376a623c3f12bb5310e28c84ca98733be49ff8e84986b3d347df85511f5130c603080b519025ff21b9c37300b930a69bf844c984f02bc309834504f209cc2ec81f1243530869a2869897873e8c0f886b105b12b86bcd93ca93d70a6c13947a78f4e52e21b9c4f72d3e00cc01c837323560f841dc8955068a13f4ad74771806e00d4326864305c50ee601b80330bb2173c13e4373807200dc019803509ee184c8d583e12c2a09f41a2930506e6142c284893686e722042828882811302fc11f961d0ee21db43d4874306e6003c044436587720d92134c269053120e6011802b2aa11c4e19783271585102e2f7981c871f11a4238864e83374f3c0704047808e028c096838f192e02ec0cd438f871e61f4691438f808e028c0968c890172066e65b8c46808f027c1b586490c7211d40cd8047018202fc66a80b518ae62740518c9701661904325984305c5066e04f819b008e02fc05a8c4d083e3344633842319be1214ac583f519b9066e059819b071e0f1c01c8d230166589a1d0c03700b90e3e1e38cd91a46069410c85cd0ba6175414c955b2fcd066e02380bf016a028c6238c890846107c05181e3313a620464f8c9518ca027c1b586410c92151c2a48c9d096612145e1955d1951029604f836b3141011e0238c350072307c0518c230086027c1b586490a92152c31c81211876308423a8d4b077a485c61e83a100be133c0a797b8808f307c059809f06d6174c2e28047090a120461e8c39014a307405d8c37078e10542264047813e0d8c60f8047186e02ec60e989f184203740cd8c3d029e0e3a0cdc0bb183a02960518c2301665742023c0a31846027c1b18c1f0086011c0528c1d017230a40f18c3f0242308406e8d4701d61d543dd8d2305ca102c2a88374814b028c611809f06c6307c059989f18420374adc838e8147011c04f80bd016e330c0519535183a078cc4e8c3f184e107c61a83630aca029460f989f1842037409c819b072610ecaa4419b883e30d424284231879029605e80a3016e3074019956d014a028c05e8cc3016e3074c4e8c272a6a078c61f841f186a159404f85470a9255746128551033605fc0cc8a028337308432085cd0baa192c2a3854918620c7409e80e1140606040548713197a2b82051c19b0146027c1b5988c808b06a4022957a8337027c05b8cb719da31541b18cc303c631742a68547288231242a880470166066c01a8839078e01741ba820d0f72312c3e19594907302dc65b8c5a833702dc62a809f1986078c62e85510326190432485470a9215346218cf100aa0f1c62c84af09022f0c2b2819b189627ac41c988b030d33c605b8cc303c6317405b809f198601140598cd9189656542b287c90ef6508a66cc03719b10e3e0218047071d33b666180b3077600e404f836b0c9218e466c946d08e93366b138d2283c70f240f1438f871e03aa664c04301d11de63bc80e899874b94c428cb7806601bc90b4ca78eb63552649c1f5040e080c653475b8a8e1524649409f8eb611bc04f4cb387561ce2653c5470a9a073c6534c9983ea151c2a681cf194905e6066817898e7578c3994c5f840e07fc1028cb703a233c2615c21d24591da62e685d50a92153410781f3238a0b0406d9330881730940e88c2a814b00d490b409f813e1d6c052840b2a750296052875b078a027c0f187692aaa33623b4c09f014a1d6c1e285c50a8e152c1c385d3082631cc62f876898e70f142a385492681317e0c983552a891da63b4835519d91da62a491b91a9d029604f875b0c8219243258d2d0782102c6398035014a1da405980c3017a017460e8c29083e627410c8cc905b51da63ad8d2d08160f0463980a50a96153401a802100be151c1c383e9013e1da402480fd1a12316461c81d1058e107c0438cb3198650843a181a92dcd1da66968c73014a027c3b4944b0a9615343ad80350042017c2a383c1070e0fa4324840b013e190497980cf083e01746a681f51932317c0794c998a8e060468f91cd193233cc0188d330a6234d268fc6410c960b6c0e88c99197e33ce3998741010e30e42958c3c8ed300d43ad840b0c8219243b492f3083e3326ad98c5f884612a23b4d89f02523142052c75b1a5a0f0431c854b0a9a31cc01a802100be20342a3838707d2102c04f81930c82171404a80b730e625a4bd981d301e6029462f804b1a9a106c225805d0ed20b0c16986b9043e0a5438f969f19e633223b4c54d0a8e074c04f95c90ed2083cab94cc9942a35623b4c6410b9a175432582db04fa4b7c10c871729c633246928d5b19721da45174c5f993202dc015923d2bb6)) (q (ReplayFast.packedGroup 6 0x157446d885f118a230cbc888968abb188494488650f0a189c2ae885f288a228446f914b055e51022aec6270c42570c0808117182a246a122c621007200cc21a84f701324a2443288170f0a1944002852103b20f8421b85fb2c325594209808303b6221446d88bf0bca088c14182450c3206e42be857f0aba258a442c6592b8613dc0808117264a189c31088cf182a242a0edc039006610d4002852107c2559420996192f2a4674095834d0ee213aa0ecc881007200cc1f084371116182c444976b10ca4adc430961910ea205cc16887b2aca103c1b581d91126464c8ce832d10e621e4a5c887683b31784aa888850afe19642a94005813200cc01c9565086a13dc8a2800503b621ec441889511b2224c98781d891b3223444184ef08ee014400c8033006a169c44581a508823b7c72d8fbb287a3cc418f811e912b220c43d84ef0cda0764449868d08ee0064019803500a6452418f8873023e21e417b887706520bac9ff8e371d6a50f478d41d9a40648fc37988890bf607620edc005228a026401980392aca10d427b81db124a116caa58951112a13d44a99149063e23944568905066a23260ce93fe912b014400c8033006a22544a995272ad12256336865326e65554220894e90db197c90245a78cbe25a20edc005013200cc01c956508b6552c0ed85a72a4e01440198035034a1c642e7ceeb1cca05047e745a789de13c4a93893287173bac0a58e6484ab04e477541db806600e422d843509ee00d40ed8255079e09842bb954484c3040c9e2921884ab2404081975d278a4e949de41db89de459c48041d98d0e5b82002c45b2a960f5c99281db007200cc21b860b0b9a17ecab2840f06d658648a28099086a13dc002888511162224446928d2951001622d954b08ee00140ec88d9119e488442894a883b3116caa5805500a6169c9e18865256e07644ad94a912dd07669e18861232648a4432881710264adc22d954b006619cc12a894512c2458c0ec42558bbe15fc90e861904a2398a0ecc45b2a96160ca54913312164e1c38b400580aa014c2d38039006e00cc01a894f11aa16d44ae8261066e16048838e63223240547749431074e02ec0ec80f70009094e18f8c6083b700e401983d7086e182cb0c91450132076ca9998a70ce6116c992954b00a2014c02a825509e2253c464926304a6254212ac8db12c625ec4bf8253866e524a0edc033007255941eb866712d2039e0998412813300cc01c9565013245144aa80e709e22614374845b2a961c72073c099228a4a3c30988dd112a00cc01c95652ada26145bd88c081334a3c0198039013224d430988dd112a10d429080e7130a55448b7949511822594080891d06624a7a073c039006610d4290928f0b9e559404c8935081e182c44a805101ce076ca9d81a5033a2a620edc94312ee25f40298055130645b4265858309724492073c0e7251e173c01980392aca026449a840f0c1625dc4be805300aa14bc0ed898322da132c2c1871d2259076e01c8033086a148404c8935251e173ca9d95c281cf4a3c4be861311ba22540288053034a0a640ce82851ecd0266947860b12ee25f430988dd10da225401980392aca110412991451286026427a89850df2095438e4099807200dc0148033006a3b7c80790ff1cb6039407381db03b20e2c1c6809923d9094e947897d0bc6110430589770c2623742fd8033007200dc4aa86c309de0f3c80790ff1cb6159412996c10c2d4a3e06b8895006600e4ab2843509ee10dc1e683d707c224d4290895509de55b44c2928f2416260c378884f2482116c90c94071239482e01c80350cfa1314905528f807200dc00c801b006a18dc31d97ab095e552c25a89770ca2260c33786690ffa259441f928f0d2155b68a4889500a200640198035063e55a608f9854aacb170c2e48436aa77197c2fb953aaab7051c0ab8e8a8127014400c8092aaab00cc01a8edf1cb6050429d555187b64c92aa5c039006a131433e84aeaa9303f407d8694aa8b1a2c25755439ae20fcc76b553baf2a04acb86553580a20692a99c88309e2224aa93c31f229154962978fbca9d3089cc1e86d4a8db0b3c3274431886210ac2ed546baab20692250c4a128dd4f26b4f868503020b8a9dec3350c5618cc9e486f698e7008c63952b9827203aa127c1ff049e5762953c023016a1c9a8c7c45b0cfa4ae202cc05900ae16a2878c2d9277a0b7266bc503033a463ca0a4cd3878e51f25c3c0bd2b950fde1d683b521e10fb633884b929d109562e7845d09ca1084ac0861304aa13d4a3542558b9e117427284210862560430996730e36173cae181170b861b3c8a48295069a04ac0928e2b206a36a47b383f7028e28642e795c3022e04042e685fb0c362094411919304aa2e1c50f8331254e0a745e842558bf6170c8a48295069a04ac6698cd71c5640d46d4825507da48aaa35c8dd15e626c4ba28713052a0d34b399034a62719f43319312a897110498d84f924821fdcbe054418bca5be29ecc29f038a19749ec8854a59319741138ae125920d3cbc45421844e5cfa9ffd4b905d651a2842d0851f4a0d3c7c1508586aa42129fdc3af06e14eee01293faa68b03e40755331846a02b404044db8f4a21743f8885b09b64c162d786d8a5cb08cc13a52dfa48246148d952c3824e04b477b52a180ba589c10d86b4a47b) (q (ReplayFast.packedGroup 6 0x1e2c3d591ef2bf6075c04a82df0c9a12cc1cc835b2eea064c0868188814f02ac27d84f909ee029c12683e317aa2e542f18441079e13bc30086c3050a5c5c411839704460a5466d922a872f0f8c53c40d7ab76018464040a7815613dc27d83e309f213f44fa80d7072e1a2430596e1014e01745ea82850d1207a42ba821b0b36132c38e905f0a464192420c0ef234256ea254c35b257a210206bd6ff0c1650940eb857d07c62f544ba83d7014e10f42198095087e12a406b822b0d9a2d7a06bc43f0afa035c11084a892eb5bfc30598490d125b8492184330792523a254c2850c020974904861c81af10fc06b85db0f9617dc2fa8bd9178e2f5453c86590c0257fa1f1c6890c165b8491c839f279e07bc108842925ee0f8c9c0843d07924852214d3cf247208440f7839f0d12182cb7094010952490cb31843c815713f427d84f909ee25d4344860b2dc210a456a89b124720e7c07881ef01564bdc25944298d12182cb708fa3227207c4930839b13ea0d1461380af085246bc21c497595d62f3c4bb818f14251ca6017872915d90cc632e81c52fd2619c96683532eca1e3a12dc22b0bc2180414286d910ae213c42d878b102e461439795fb04b65c5cb9296bb06620d6c1ab80bb03fa5b1a4b8c09128c525b604a835704b20b940eb82df02fe0b6a4b3c19d06b5255e141968c928f1b0cbf940c980660324ae3492b8bc25014bb548e98c064b42468c6790d6d22d601180250516090244ec32923fa21848c9927f0dae21ae31391988fa319e4b04459faf7a58621fdc025113222bc44e865d053e5e5c2ab42b790d6167c4a383fb12e25d14070802511d222d414f8227056e25d446882b10f2a1e143e848d187f625c417282eb12da19fc32f87150d6a259c98f884b0afa255cb9088d0856f089c14f8023004a300419487a30f421e143c98249056e1884b14459f8b3e0fec4b892052c7a13bc495520591d2167c1fd8971240a188432b865d12da255c98f89670e2a25d427784fb0bfe24ac37992b310ca22d42be8817198548161fd8971004a481415b829f2cf948161fd8971004a1e543c2831f116a038411387d191b2259a2cfc025004e167c07088e9053e1f444ab865d116a3cc6bcb8a908fa30fec4b887d1125631841c28023004e04cc6e547d18b3e0384474829f07f625c40118027079e3cc420087d10f9e1f043c99241240a155c4ab85f3245a195c4b686e90e2a5eec4ba522d804a0ada2abc025004e19742ab52058046009c1e78f3108021f443c9859f01c223a414f8025208b189415b4f318be222d22cfc3fb12e20c7c45a88e907f625c40118027229258f463085dd1256255c1e78401299e2a421fdc96707f6167c27a892a87f7167c49585e10046009c36c88570fa611041fd459f8bc20f5c2cf80e1208a251c45a8023004a089c124877f0f0a461442b8f310202570a2cfd23710ae167c9bd88b48b3f0f5c2f08027013e19644ab85f5197a22d446892050b3e48b291bc3d7004e027c40b92370cb2255c2fa9205197a234291bc785256e0f5c2f08027013e00942ab89570bea32f446888b5245b008c01297aea40b18042f092b30afa5e3445a504592ce17840118025116a089c124878510ae49c2127c025005e54741274dab8be61b8435693269ab736ac6ad905107e241126adc3f51ab536ae6d58da907de36928f6cac5050229728dac0f7110946766e0823f1fdd45b63649772a2c709ecac6513fadca60fa883c3c7227d43fe9808157028e3a4a80ac0f701d1097e192825ea01f17b49f04f318bde53a276fc29f245908f62d8823c96af0c945ab4e638bd6592a72dc4ef289532f636691b495c3089c5704c178196610a60ac54d26f9029e1eb80a68853184c21442458c220912606c3e326612fb619c8cbc95db07dcaec4a99816e58424c2c45717d9260e1a18c1688c7118c57648018a2620024bfc0b52ff925be2df97a686630cc4b6f495d8cae5e624a2c2312cf5247632a94da92171974bc949018cae5ca246cc5e529a9233eb6996bc912b19b4a1b4885804e567a302c3f100121d0c0438007001e48da1b3c5590ada0d9a2aecf9506a241e2205d27f23260a7ca1c85b105fd0cde33a97b0848b0aac1a4823103d64f2413e41db8baa0c720ecc5f7238d02661b597f8800b00cc01c843509ee0264002852107c210dcb0c85d10c1607640ed88d50b6a0cdc3028861232649fc122897b10be245c47894b91171091696c895d2aa24b3c49741db806600e4ab28099086a001429083e12c3210dc2fd81d9048a076c27b923f10ca4adc430927f0816464cae18101022e157448d81292291157619a8301181a0a7c461440b8ce6178498a840b2b86045cc0c890088171784339840f06d65284aa8916f022e22cc205890a83b702641228005007200cc21a852103b20f8421b860b0bf624ec33a976b10c249fc0ed8973262a24b48b78117116e102c07041db813200e40198435000a14841f084370c1624ecbb58865102e5864469982d125a199c0ed42458132001401c8033086a14840ec83e1086e182c2e8961909ee1884313824511a64a24433872d0aba25cca22885f01c1157632c888512b655444964245807200cc21a84f70132001429081d907c210dc2e89619048a188494488670e5a157432d88e3110b110427a95548abb188494488612326) (ReplayFast.packedGroup 6 0x4a3a946c39714a222cc8c0974514f546b61cb8a51235a5d5453d51ad872e2944b95839714a208cc9f98101055246042e891ad0dfa13dc3648a8d249628fc4c99889033a4a34427885924821cb426b85390e3e113c25a8663253d460627884ef151a460453051ad872e29443089506872f46b41cb969f14562a24b1a8a3ea35b0e5c8d689930a3a29bc3388a3f053e195c175962b0f2320fc3c882b4a35b0e5c8d68327033a040c51f82eb103b51a499b4397872e20748d6c51314f520762e88a8b0e2a2a349dc839709e21b64427851f266117464258a2b0ba22a2c9878a51067a207454482950b4246b4543530fa61e2a344258a2b0d0a0c9498a83491326174454592f72e9629ea987c84b14560c9498a8349132617445458653033a46f638587ad261d337e278845d14f51c2e8c9927f19be1b5a2e8ca89109628ac14282950ba20cf4385832120651c2e19e8a510692264c38584f70cbe144c53d8103033a3c548de81250dc917464258a2b262a1a1438685d1109628ac19583251326492c528470b872e1a343858a872d3e28ac54485a1052a46b62c1828520d50ac62748a7b235a13a41588a7aa35b0ca4537868b01e213ec8d69415151146b64318807235a12d42628a8b0cda455451f53018b924be608895c2a353145c8d45141915e264c97c886124fe450436c52f9915e264c27f8675116648fcc198a8715da28aa8a0c6750b5a16bc2f6889d26a62984528949914f5337e27a84f114c229ec8b794950202454452848af865e22bc52887eb147d22be33a84ff065e1bdc4318807115e2a2cb158a3e916358f453048af89fe0cbc33a86f710ce1d9c434872f033a19fc4578a2b25c62a22457c2a906724fcc08083592782056a3f5c67509fe1bdc430919305624cdc53d81012f150ac6194867509fe1bdc43091932452218c2e3879310ca205c45788b108a2337c51f87eb2b0e0a7c4c98a2b2c520bfc11085b9045a2a248a0819f034214cc298861b0c2e121c146835507561ccca3282b0a28319d427f86f710d21cbc1ad827f068a184c8a04cdf905216fc51f8c81853e0bfa4c1c011065e0ca44c9823914a10e5e5458a89072e294466f8a6f0cf24edc51594730e2a2a349dc84c50cc6260c53d84f10db25b2c640498393064dfc4c98a610656067497c4397951251cc38a8a8d072e5a7c515455b8a76156c36c4397915e22c4192839704b64c0453d4cdfa6de29ec5448679276e260c515829513260a14195850119be40bc81d830910994dbea398715151a4ee427886d9109e183c9b7950714a14dbe54494730e2a2a342788679115e22c41cb92df14565c4c4c95331a5be264a98ac24d15120a54ade530189ea4dfc5304ad1866a2b44a0a52f98bc611048fa52f789fa4c0498a8a61079e13bc97b921914a20c7c97c5301a602298498ad63d063e28fc544963514a14c3e1ca8a88a60313f427792f726054be6459831b08a24e1c53752f7833a49043fb853b08822a2294fc64f08ea0dac04f5271a29a22cc938899304720cec53794ff14f61454a85528fa92a2982946d3f30dae13c408b8a7aa4e3140c9e1923f14562fb454352638cbe1c543715237a2aa4e3c99b522d853e4b22915c57f2795485654e844114d548262f184410c3d0fae2ff822705160ca4ac1887f2892208c1f55205802a07828fdc5e3297547be2f891faa34317b4a62931aa3330ebc1ba4d1f9a3e5daa66dc60311392f3614f8c5895db07c45764ae9865247f4568d195266d26f630185ff15d125b6230850d085121f638a930c8f7b5724b9980f28ef303740a5810a8c530a2c1408ac88377151c330864e801b19d4339800d047206ecbad8bcc837f214c27d936e837719cc33a800d04720cec3bc82a90cd61884538937b10ae213c42d878b229a1cbc0dd93f315a2181c92a828124d6064c4b6978e8377043c006c67310fa28444de93f31352181c33a87790c5218843608995001a17bc9bd822324aa0a04b568857109e48ac05e80670f0a1e2c12192bb0dde06fc0dd81e10eee1ef2640c85b0e5e215c40b82852bda52dc1ab487d8ce626f433a89ed111219b443e82a90cd6197c18f92f8937b19d433989ed111219b443e960526311de633a86730ef208e419691f915a11de6339832d1352026e9f981292671003600689bc802313ec42986f724d61fc49f2400d84722c5a005c1f900221d3404d800b001a1de2613c499179705ac0794aed8c1650941cd80af068a5b1413e485389f6219c37b84fb10ce49ac33a862d09f6219ca0a86fb0dd616d43d285b90c0e214c5f682ff110d214e27d88670df650543758aed0b6a181c2dc86750c5a15243d28aef15a60f8c28d89ab10a64e1c4434aed90ce216427d84f127b92bae57f8a5527962dba4bac6330601221e55e926116b11bee30186fa90ff089c2ff828b2ee259aa43eca0f04722f2a259c627307d029e05384b309ee1824a8397392d3e13f427c83e31346272443e89f3302627c44f79635136d21f627e84f909ee5a7c304973907c6268ca8389c910fa21fc1cb89ee896713dc05384fd0c1e541c070895f110e5a7c4d482b7141a0e5c5089813141e58d44de4397864a13c412d410d81e202ae3459804814f02ac05384f909f62f3c27e8a1309ee303c142860104720384192822b01e21a2c4bb8b372b0e58c43d1918505ca)))) (q (q (ReplayFast.packedGroup 6 0x940278f931f1e3e1c3d495b38aa20fbc1bc55af806e083402e41cb8aa2072aad1c5331b71567e7be8d832bba3822ac0cfcd1c3257746c9557b8a663ad2ab9c30b06413d560fa8804874307d41d08f54aadb0a5440283210c220834119834104f955a60659894aac7558c78681571cd9558e0a8814b1d4555569aa87429af356eca148d78aaa33dc471981411d5d552e7b881391d5d43fe6ee8e2f02861c147134ed588fe50f2729d0ff1ca63e940a08ed4a9270fc4ae786050e8616349aa4f5d8056376a7aacf551eb937f6a4987051bf9551607b86048b27164c2c6858717f52a260198a88a0ab02cc6b2803300b9410e82a83b1208507760d481dc9beb378c6fa814702863762a9dc71b0e3e19e4b9954df829e537aa96d52d017a03146d4552d9b0203047b354b79c0e360473f94b71ec55266a4c8e07016a36026b2cd652a7654b2a67d4cf1c2154ee06080bb1ab954b66c680b51c21359605e80c5016e359281ad01906a240d2a8ecf071c36052c749550b816e01840a0809ca9d33dc4a6dd06529ab149c83454cfaab63e6aa62d4c51c5f05040a28e2ea0cf418c2939066a98b3aa42938eaaa07b40841a8903ca0a7414c830852d20a1414e299852720a552ee242958a9bfb312c6fe504fa976413c82c54bb8a6a14c482854b782ae56faa59c53120c952867038e7f02b23db2a4cc0bd016e357aa49cde31bf951d6832861f8a62417a30ec61f0b5a1872908c5e10ca64842a36d0231ee20d4481f54699ee2519683294638a66415aa29c28b050a28a2a25c4f10ab5316e62d844ca5634b6432c92b08c5318a41428a24a8931834b7054399e6a3f0409c8ee2a127424c1aa8fc0a86f47eca18d563263501ee11a807b04ed4496355871ea23b17e4b055119a232149c88e5113a22614cc29a9124a22744642989112a80b05ecc0f54018186031c7df4a938b1215fc549408d847e02329f2c28b01314f8609d95baa7bb02e405f8d5ca7a744ac2988fd2872f0a2c1cb53c98d5e1c7a9e2cef1028239a29e0c14902823bb244bc28b050a225a659c03119654ef63a09474a76f0a2c8f1509f8a4e427a9d8c3c7274b035422653978e3e1c74af59148a71f0364987538181ba514a4c1ce710e8522c64c188b0a6fb0ef424e84caa1eb009c9a850079ba643e479c900180c60d8c3a34e05805e00ac7024ffda0023ff410381f9200d3ff68008ffd03fa4082800c1fb041208148004f5583fa08247aa4f5d9eba07ec7c04e7184125bea610c65305d63084ac24df59ce23be40a08df49bc7378c0a8813d029a376a6f1cc39027604e46f1400b84a2002a6f5c49328d9312e6248c4b027204fc6f54c49a1ea312c62450f59be239ac0ac8f029b9b43d49be8dd307de37329bec3f107e643e287ad0f51b9e0fd488d53738e2a197c09786e4a6df0eb4302519da33a40ca998c4ef27614c561bd8020a61f0f0422652f786d20082947c2270bde613417f5153820649048c2939722a5159e2c1856684c313f427783cf04c14a362f188170fa60fe4bef8616a3af089c8eb52718bde616a317c6c308820f3c30d8825245218bc8ac52198066598a8f2d69f0e3946f61e0947ca35b06b40e651818c7a193423a407d80ee01f413c4001805a57f404e80010e4d45ee06780333035450615483470d0a1ef4171481f864e4864081881e866f0a7c32d833689530c942544f018c1a5a2a73bd16906b203d407e8488989704ec6254dfd9be63bd40a08e6c9bf7184cc004d9bad6a03a266fc0e31e0204e40a08dfa978717143704a8f951e13ec27f8a6c951f2a1427c8a788df31be42e495c2951b02bc0c34a8b96be13e45b54a89819a0172543ce031cfa516c7794a7b8b8615ea537c035006e0b62530c60b0c4929468ca9414947f00dc108805c945745eca0a49e9835e074a4c9c29f23c9260e27d84ff162922c659484f9163920267478809152122be78a8f350c2a3cfa435c86b0a06140427e8bc090d721ac50084f913e921ae27f84fb13d11c2e2208b828da3009c01280231b35189633d85992fc9174673b81411bf90ac62d786250da2135204cc09914f611741588a51022e5e1a04cc2b114a217441918397151e460442987f10faa1c2c5468667063e4524bca91750bba298454497bb079e4c6c220844f14de02641fc470b947e0ac452891810ba20c8c1cb8a8f0022218432d870a856321ac4c9839705622a3a435c397151e22bc5379167228a29ea3f5c50328291bb616c8bc3042216922e8c5d1151a0e5c54786ed14a21fac19484f509e2298453d937f296645ba376c5d1151a21ac27a8cdf09e229843768a7a90d717445468397151e28fcc4486d724e2213a3f5c397151e0ca48a08a6f0fd621848c9927f10d61c2a3f5c397151e260c91d8a7b12da2a1a2e8c8b1063e29441cb8a8f0fd629ec8b385d08fd70e5c54788b1063e29441948a3f0fd6451453748b191620e5c54791490b92172c8cd8a8914a20ac419484411326335c28184ef282a29ec43095c32a5a28fa459c68d0e3917461588992872f17441cb8a51235a28ac94691bd0e2a2a2414a8a8b050a22cc53d92f713260d0c28f9481150e16842c19062916746f41cb8a5111665d128deca3f235a28ac947899306560674546988923794a3e1cb8a51021e147c1cb93d314a14a361cb8a51230229ec9468a8d09ea) (q (ReplayFast.packedGroup 6 0x1abc26486ab0cc61b24234846f0266072c6c78ccb150e41c49d292b320de35c6c34828b0c9e026483b89e90aa23f82665ce9f202e4084665901d005a03d4327853320324e941f492b313d23f641018d709b1f198c35584c90d5e1a7400a846908de04cc0e583551b1d372e4f481d30a9a193a6c7c6630d561324357869d002a11a423781330396363cadb86c90cc6333c814864f274a4acc4f44dc583ea54647fe4d9d875a0ed48234d8f9b8636740ee8fdb1b8603ec81381a11b1e0fa49d290289b8708041048fdc9b3b077406280fb204e3f6c6c783ef2059363e206802d1d4135ce22089dc8397473c7b986c91ec2072c7c580d5089a0fa4959808f1ae64b2c4f492170c9d35ce7c98f87051e3d1c1d880270aa23a0c1bc802d01ee4d3a6b8c1a108192a1e30a90768edf3d7c30a8f8087431854829420d86aa40a20eed6b12061072e30a96b0802b1c5434e86af09921aac331801503ba08340e5876f08de0e845439070874304a466f80db2b5e0e8266fceb32122421c7f18db7211e3c6401680f50762080c05e83f518e51dbe26486af01a61dba106c6c908d24d520e5c1dd002a1c5434e86af09921aac331846908de072c1068a8781b61dbead78295080f0d1c16c43a181b6101a106c6d12c4203ec1068e971fe636747f88ff5005a02f41d882092b321cca106c4110d920e8410695410c9e1dbc0d98037052a0c842fc924324f10e861d0876fa18a080407d8ec3005a43046df90af017a1dba1d0c41102520e823b7c3f508190e8614a83210bf249d49f883410c9649e4213835121c603ec8058dc321b206a405e957c83971aac237962103ba005438a86af0992034c09995af03963fac06995af01a61b2414a86111d863414862911d07d200b410080fb074242bc206c0250aa20ec4a9743a1816e390413582d883bb005438a869d0d5e132435586630d920e84234846f26aa1034ac081dc881b3de406d95af1ee6101e094840c83bb00541d084c903ba3a2c06d95af0ede3a0a0eec46f0d92198c355869d08d24d5436896210e2a132401680f719be5a943b7813503ba3d346be8f511e960ec43078295049a0abc2038e02855f4a9c3a4945c83bb0abc66983e9052a09347c38f930aa20ec41bc87bf0ef607747ab476f8d92198c355869d08d211bc9aa96210e2a13240948a870ede3d3266fc037041a2a2488390551c223eec7d48fb31b1a2e9e39b80610e865682543d6a5055e1dbe06d840c855f0abc7df440d98b6183c2e58295064249d41a0842304f90abe7dd8fa91f6636342088f5b0aa20fd41bc8b0b17422e9c3df82af0bfa1dbcaff961c880f05e421197fe87431abc26480d32b5e04cc7c581cb99a6101c047840d0c1e0a544028053242e1b242ed826305b101be018802f1d35005638a869d0d5e132426286ab0cc61a34234846f002a072c0668a892b5e07d403783a11b1e55ec1d680c501ea1814ad143a1818a03ec1d08d7301f6031421f8ed91d3235c476d95431d7e00bc1da8c73025239ca1d0c0fb018a371429983a102f20d4486b406f826601bc299907480df2a1c07d8a8903ea0334ad780c5005a01bc01383ad0a661104442935106c2577c85c41cb802a1b249aa81cb0ec6337c2998db99fca080c84d4cdf840208242998ff88ec71d8cabd86d1018a10fc01680f51b1e0eb4302804f1b3236e46de87a90aa25abc1bc47638da2031407d8cdf0ec635ce1d686050a6635ca3b1cde51ae23b6c76c802b0ec5337e07d80c519be37161d68d678c0a37126b1c145028605046b187051acd37161a8852d0a6637143828dd099bf00b407d80c519be04a470587370e8611042998dcb2bb63952705c3b52165337e29983a1a1ee372c1d08f2c8ec739c43a195dc87430ed4aa741cb802a1b249aa81271eaa034c1d081cb0a663f920e5d57b004a56bc062802d01ea072c6c783ad2bae1ccc39b87630ed61d342998e37200a426c66f8f1b1532587406e80692e5e04220e5c0f5005a0094ad780c51b1e0eb4399876b0a6640140e5909a9b1f14cc84443a1aada0e84543c5331d8d0e8607d80c5005a01bcaeb87590a663c8472180dd202901be29990b0802b1b249aa9621087e2a1c06683a12b5e0054208806f1efa360c7c08f451eee0fcc2a88ba709e2612c5cb406fac4201bc6bfc0f705d256ea037c6d1087e3ecc6bf844500de35ac3028e869aff35f47a580c10c0901be016843f1f6611146c78735009e1cdc3bd87a90e8635fc7c3812900dd35fe30283ef1afe0de46c9857f284501be6c495cd1df5005606681331ee63a0c07b806f024e10fc7d98e83005a382c7a78f4b1e823bcc01383ef01ba1114a44801526a1382e037843f1f664b0c7c98f571f1e3e1c06e81a90aa20fbca4187b906f12a1e3649355150e474c7059581840208247a85355aaba084cbbb81cc9c173d74b1091d31f560ba47054f5d805a3d728e9c43f1f663df46c18f812b3e3d147bb83f30e8615449aa4fab8da210fc6b28fb3009e1cdc3d487432b02363c8e995b30c0a35f26c7cd8f0c0a3eaaad9d5b323a73624aee8e0e9c171b4421f8d651f6656ec705802d23a5382e21f84111efa360c7c08f451c163dda8e9c0f723a556ee21f84111d1a35ac7488e7d1d0e382e1f9855116152a1e09380d32c4a55b41d095af1d063dcc702843f1f6603dc70580bb150e) (ReplayFast.packedGroup 6 0x31f404c4ba7974e3d7a6d6c0070e3d369e334800708de3696c1c8560945b0a2c1428a21145a28c4511866f246d36266c48a070b06280a6ccc3bd261536461eb843697f709e491843f7874e0fda2c8c58b0b2216145fd479f9b7208041048ff8803f1e7c2af801f2ac9362e28f956084df37d41374d898b12595a6c0c4ef09ea27fa6a0cd3f0a4e35026bec5cb304935e62d095810b263e026bbc0f501f63aca6b8c68521e1310eaab8c42987330e46b88423000e1c7c2378d711ac63d626b8c00718721c7c099963d27621c7c8a485c90e02310c1de84369adf58f438f4d6dad3e0a526b5c14d1ded30e661c80070e3e199c09997949ac717dc93e4c399eb230e21b0c361027204fc770421f843e405a61cd20f187135860a48dd89abf0a14c174d5d83660082610c98d13c627944da85e5184131a622d97b498cb16a42d082172e3130e60038c390266132c34193969873001c38f93a50e0630e2106c20d210e35c480c4c39826630c68a485c908710de66f3955b1d9d0d8679981451ce901be016806e84df30e46f18df102ae39aa0e5c26f05290426736813f1d5502366f386151bd901066309124802b43fc71781491d55003e630871e800f198c35584c509921abc34e8715002a072c2378007021206ac020800f06aa02341b083b121360d4c8418705213d0d8695983e90d920d841bc8eb918d2021474a846913d2193a1bcc02d01ea4eda1b0c0271ade36f401680f5081a4d444428d9906c235746da408da5660fa48458db31d6230c407a802d18e63c5c094906e801f4acc1f481090d92003c7bb8c8b1b063e04234864f010a27a47a2408587621544aaa808c801f4acc1f481090d92021400783b11d22364c7e6828b069e5ac401e8321237e0c2c9c08f04801f003c6328d6b08d2193c1bc87b70e8602344f48e7c86f33a441bc83710aa20d841b18e7d1d1235768e695de801300247058cca801f009c01680f7110a4d44004873306c2003c3a187bb010e0de46c98d8b0aa2577c8e68d7c810b0fa47438faf010a30c62c593e4810b03dc01693b71b11010635586af002a11bc00381ab0396042404280408357081c0ff82051b8a3fa2042c6af0d5602146ae83ad076206acac680cf06aa36f475c8c311c7506ae1aa9090803f073400f81ab2bbd35766ae83551d6135766ae958d019e0d546d98e35186305040eec28b050a30c2042c1dd1abe3584ac680cf1ac60d546ef802b010a3ad40ca94549ac70d546b74d6186aa3ae430a8eb29abf009c01680f51abe56340678d61199602141aa8e369ac303d401687370e9a358c1aa8285014235826afc0f5005a357c665860506aa423a6afc3551b6e18546de41dd83ba357c7588edb01f6185476b958d019e379401580849abf00b407a8d5d2b1a033c04283551c6935761aa9087043f185484541dd86aa36ca020c1cb08de001c08480150d5e1aac8e781dd00823ecc7da83b1083e106c7488d931c323f440ac94551f99010635586af039611bc0038109002a473c0ee869d0cc61b2410f876f18ca3a4430a8e8b2b1a015c0678ddb00c211a43278e8d07ea56843a187b706f2153c2a880411cf91dbe8e78d5d01ee1dbc7bc958d1efa033c70494551c72055c3828f749abb00b43028ccb1f76563406780851c29332e01387370e860fd4ad0800f26a1087e0ee80271b06364c6b58615005a03dc6c687372b1a1d340678d5d2b2e35dc0948d8483bb36247438faf1eee00b407b86151f5256340678e0f00c202147da841b1f5a5a6404e93bd0e95021603080230e6e0abc3a182830109042605980c3018e02e405f8d5d1b1235ac6c6958d07d2108c20f8d912976362a003c46f0396005434e86af0d56198c2348ccb2566087c6c0841125660fa438a86630d922a1c6bc80071abe0ec4756810902520772084cdad026a3c4c08483209abf3694752902702520c84787810985f2018c06e8139170e513c08440078d9235e407d8dd1004e00244428743000e4d440078d5f010e04a46d04007805a001c0438d6c9abf003c0438da70072107c6af4dd19d4a00b47208129204d35e67b28e7f1ede322401680f7081a193c4f48f42843f104436480472932193c90c842508465ffc4f482cd043d332e23781cb002a1abc26486ab199635e46c0cd9f1ebe405c74f9021203a008c01680f50762566470187329af3132400a81cb199611a4237869d0d5e1aac3318a871b3a563402880cf174e03ec6af81291af2374420d9027076236b48318e31278251526bcc0fb1af235b47548ea51bba008cacc802b0e6535e607d802d204e009c39387330e923684acc950b1c59357e30787150d9204d49798dfd0c9e35e46af8dd10836363cbff4d799ada3aa475294551bb9357e0168d81004e1c9c39987491af238b4acc8d5e9b0300b46d28f0f1c52565c3a492a6974f36047b28e7f1ede3dac7ae8e07004603dc1d88ba69b3b356c70880fb1b3a36a46b38129204e009c00493510e86003c0438da09b53367401680071ada3a9c75694931d4936766ce90429acf03ec6ad8e41004e00249a88743001e359c0438da89acf03ec6b34e419b4a31cc7874e119b023d9473f8fb32a8a3d9a701c2031c05382e3a194849c0737147ec4dd19ba2411c1d2904a9ba30ec41d590409b1f0c241904ccb81661134a964a879b8a370a0e5c0150d3a))) (q (ReplayFast.packedGroup 6 0x2e8215ec6970c421a620d6c1ad069e0d547d041ada0760d447b640418a7e15045ff401f835a074a003c007003e1abcaab946b301a132a00fc01f098a30444af800700821c1438181a50e3e03640658c308083007c2628c11057a01043b142bd800e16444af8c11003e131415e81a50da61c7c02b80cb0f791d8e2c996a0857b27a4b934085ab4a047a00fc00712be1d8c0d280d10196036405980570da61a742648663057a30442c8846f003e04840ea808518ca18547658e471e46624c83b4c659e163684712902d291a3a8261cc61104ed30d692184368ec71d8c0034c11825e001a5fdc33d27f92a1e1458285144127a624a94808f7b45242538d70810b36fc8628feb215e430481480bf010916464af957f0b211d8e4af93988dff5fac2c48b2a82a73c9c87081531c9516464af8591098a03ca2c8c00712be4df40d280d9019610d2007c2850951001e003800f0d5e164424c85abaaae132a2c8c00f000e1b2415f8685058644dc2e6838e8743555c07884ca86c300849228368857b1aac9b3400f800e003c37e87050f7906be6b39070801f003c00386c906c20af40d7820b2d4a11c423483a1292106be1e586ab042e16ac334949108b606ba1b0c00f000e1b24a40847108d211bc1d0836101e50e86262849f0e3e16446e54361801e52041d0846f04161a1494a8360811353cc044903487431aac3b14361a65227a416d408986aa0d4c83d400f800e003c5438bfb01120f2c2389491093a3694b09408997f6001c007937d150e588437f87030e3e0d84a4884c308e21b24169969f1bd60a542e285d3013e45249ef8133291e30dc6608d3f19aa32c46a183f501110d8621f949108e21b24b4f8deb052a35fc1d0836097f75724003895f01e52a1e007800707860af45434abb8bc21794be64a2d8bc253c4a2c446d957630445fe42bd86d6027c23686c90dfe37aca48400f8d3a56242629491000f001c00782bd042a0bda15ec00f057a082c16c476387964a4a2c8d3270796319215ec46f001e001c23884690dfe1b246e581af8dfe1b242a3864f035e1c7c156c5f32cc1087e15e864f0baa2fea00ac19d1b11003e003800f18860052106cd6d18d1003e00a8007043e003c6b78cde801f087c00a87010dfa1c1461c80070d9211c4234846f026a36646ad800f0b2630d438f91490b8a17242e5864f06d20834019817b00ee008415681b3145a09d413d934a841b5c9c0d586fd0d921d8c10643f78b220fdc88083a521e5359e1a890a49acb050c0a08e4a9ab730e400a86fd08e211a4237821f026a356c0038d990e0a3e9c6b2800f0b265c9c6bc984b0a32132c02a8d7500ee5014215951325ed003e10f8007001d35967d48fbb1b1a3de47458d7b1ef208047a64d5b8d9224340238d650c9e00cc03b842f280a0ab421592f699bf14648b1421f802a001c38f86670dbe11bc2b08593043e1464ad5476fa07a0d4c1aa90828b270f2c6cc9612843f30e400380150e3e1b7c23784111ab6199c2b0876f1ada14640948d9909965c9c1d181ab0b2618146b6821e8b27337c1aa8d9c843f164c1aa821e9ab700540038c358a322e9a516c51d0a1e047a00ac015186902161fa8084802b001c61c80150d9212d419195572ab24584ad691c52d3e0cf4b528d5b026a35dc0808a2d199d356e00380151872356c3648d669aef11c423482c49acf56b48b095592aae4f2426586670dbe116c1628db52ace0d841d08d409ab71b241b58467078611b404f82c5150f572426541ab8b4206aa2c9c6051ada359c6d341ab8356164c54390208c0b364c6bb421f843e0eb43028dbd0c2a356c6d48dd1081a18146cb4da7a02e18146cf4a8783562a1a6c9c0f501f63a7c30a8eb89acf35b46d48d669aff15242d095669af703dc004c3f5001135d67ae91d31afe3eaa6b6c0c32a5931a6a9680c7017e363200ac015186b183c89b476f9f66364c6ba86151f52363474580bf0edd007600e811e974f09ec8c684ca86c336dc88c40159b4e30e400386c90dfe36b41b080150b4231a49b343618cce0c7c8a481350b8a11a4188864e802b36b433386ff1b4e30e400386c9096a11a42378dc306c204a4b1e91490b8a193c61a8cd32b1a02cc067834902020c8cb4f82cd1ffa2e9c51680151b12419a5d3c323145a2e9a61ac6ff08d236b43338361025258f40808dc3187211bc1918da7000e12d46b69713052a30d45169052986b0a5461a4d6d9b5a0d8409491490b92472c381811f00ee10e21b0c46f1b5a369c61c81350dbe35b41b097371af6033c6da4d7b882230d48298db90c2a36da61acd931aea185461a93e49aeb473ca968e111ebd0d860038c391b4e1bfc6d6866708d211bc09a86df1ada370c8e583230d9212d41b095ab1b6a11dcae980b3019e4bcc327969f059a3ff46e28d75189628b46fe4d759b12419c6bd8ddf1aea3ba476d94551bd9377ea1e83551c7535ee6bd8f371bfe51547974dc598922e9c6c494531e0a3f3426791be9b875a9416691ba86c330e42378411000e369c6b68ddf1b8a0d842228dc30c2a378e6f18139027e3bb26f1ce79028a3cea6e1cf091b8636726e2cd891b89377e6c98d892d36185477e8fbd1bb7053c7454d939f663dbc7d78d931d2250043b74dd98c2a0d826e2d0531b6e36e61aa8cde9b6f14b4299912e9b6b0f1c62d4db3b0d6) (q (ReplayFast.packedGroup 6 0x41a487d910b018627a26dfd11f226a41a26dece672b7e3752566cacd1cc936d6bc5852093bf0cb41948ab2835b06b480f908106a63dfa2c8c59113bd36a68ff920d19d909d62e185cb04e9369e105936905b536867e88f6d0c2a3ef26cecef51e0a185477e4d99850a0a2c5134d8bac7a3d626bcd2272b8535de585857f161906ce01b81b318d1357601c8075073635726adc0d92b19331ea4b861a98cb177c2f28098816302c47838e93029e3f4a5d2cd892266375c87e94551cd104fe067934a816302c409c813f1ddd2a4e09992f093bf331c5d2470984264b2c88347079b8636342998da08c470f2c94545f9829205146f745d99d263f4c0ac8e1a8b272a4c04c4397a1464bfc83543119bc6319213dc5e12c0260fa0ddd4c5294104266ad9498816339ec0a28f3c811f0424b4d401d803a001ca39401d811e049c00e8d9d0d92001c0478679003a11bc23884690992104465887290c9e0484094870d062205f4289811f003235dc91e92f0803b00748b1808f000e11c4234851f0a2609ec6cc81bb00ee50141cb80b08377144c28f860f0d921a64ab284371af2176408f81290c461c1c0dd439782524e6a0ddc6c90e12362a00ec679011e001c364847108d20074c4f864f0c1e144c38683112809007623484710d92001c047867903760e5c2c9801d02fa1c242fc85131b1661e4ac68698837704a4372401d872e1b2433c84690376023c2c983110a8e1664384817d0992277ca3e85130039277e0478121072e001c09486b125e10e5e0039479011e001c33c84710d6a1b24237846913be54142c9870902fa04a437285f90a260e5c6c5c64f062251fa6bed1ad0bb535c6204947e999f4f147ea4c39a65236225d3c3f51b5d0e5e667987b072d007600e947f122255922c9c007019319e4bc2409187ae5862047c08f2b56001c064851f1ae202440d280f3011e2e9c6b68593170e001c0648d71011e2e9c28f8d6d0b26370c04881a51b1a4c4461c83210a66431a61cc0c90a3e35c40478ba70122069400393f91b4d26a62fe86011351023e28f80c9000e19e4bc284c90cc635c4048808f0c1e1b240d28c390836108c099846901e635f4622947b0c9e06d4187884b047535f698886630cf245bc3648d1921a251ec32781b52a6631a261ccd71000e30e44258d8a9873032428f86790cc635c40488007034a5e1426483d70c1e1b2434c843701e600e49508d8108de11a46be864f1b4e0b3461c4da79abe51a26b8c0c91ae23676ad58d9788de10426b8c0c90a3e001c98886c90cf2198cbc2846f08d21044658864f089606946c78134988b5e946224d5b81864f725d0cef11d5e185477147298b865f2a05cc1a90e51002e05c800a835702e46ad417182e239d46fb81571e4d05c60b88d971bcd05c60a8814b1d9d03260d581710a3e03cc064936722c6001c9298513000e2e9c265cdc3170e276a0b8c0c909964d845d0827b000e16ac0d2816b02e235c2064c513000e06ac06490d0959b56fc6e940c99b7a132433181ab000e494c56681350cf2001c064884b1b39032607993a513b636045c380c925e12b360d580071b7a19e4bc2951f159935ce49984ef12a52b36003925313b657040d280d901a203cc2378d73109637346d38285159a13c45634d9d81a647ac02992a08dcb197c3724d739cba3cd40a58ee287170e2c79c49df93be06ea5c3cd8d115e04e4a1c8d9d0c2a3bc24efd621042a4da23b7c9e30b06277a0d5c1ab000e51e2302d00722110aee6c98dcd170d06ae00382bb22c64d9c4578d7308e21b846cc8da92aca3d646c980f3263e132c9b083a3174236d4234827b08de1b240d282f71b1a0834302801503561dbc383864f059a01bc6e68c728edf1dbc6c64da99ae611c40038dbf0dc1364e6d78dd70c2a373a6b8c84b1ae135ce0038d92882f015426542bb800e51e433c80070d9235cc211958d00ae198c234860f08365e146d497fb263e171432782bb059a105c95f4da98cf2001cbc284690cc6563402886c930e636a26b9cd7308de36f40798007025e04cca1c9057051637344c64d7388d211bc3318dbd01e619e400386c9025e04cc6e68dd11b8a1ba498f831f0b8a193c14e85331b1a15f46b98d81085e3e9c6ca8f071f6240047db4d73936a35cc4c692c9138d37466e18fcf08861ac484e90651ba63ce477582052a9d371609784690cc614cc0038ca10cf21b243278679000e363cbc24dc3a236419430a91329b7f170cba04dbd800e601a6c0d51d1b0238040a08e7a9b73608c8354db7850a57ea6dac5490a8e5e746934dadaa3a0d5471e4d81827604e46f749db9b02279427889da9b53363c3274629a8a613bc3144da79c6636bc757948d1e29369606692a084ab0954c134da1a126415a6ced54b1e29095612a8f389b2f05347254d93a7ea0c826c6d1c11ee135fe0a181471bc1235e2fe80e080ff235c03f84389af713c48d04d7980ee1a64b074d759d1a055c70a4d6d87ae4c926b3c3d70bee104a6adc0f70015337e8178f61028a3a8266ac5c50ba6103a658c5c50ba61052634d223262a0d82632ce911fa2053c7824c319bc637640844c11adfa233c1a9907e821304240a281391e212e8602d84ca93d303ec44247bd84362a223b1c9e30b122772381c19f11091a666a5986c835f06bc7c54697ae7203ca2c8c5890b06) (ReplayFast.packedGroup 6 0x256a0c6d7f10dc100560378295098a458400a826b052606340378295002a02bc36984c51bbe10f20c6c49905b100560c884c51bbe199c37085c90b8600540c6420dabb6517c4bf41b7806636920c8c06f041a064424b84950986099c01980cd08562a24ad78213052a099405683210d9a09b418681b706de0d82136c033046e11bc1b0426783221254106806f002a04a414a961907720c8411b924283230834ae4871b00de0644231420d80de06443698015096a11dc13384f70932125c24a85190a1a1c6c14a826b04da024426286232ae6360410689db0ede11b4220860484cf01bc0c886d3002a11dc262871f052a184c1358267086a10e491c849d093617242eb8623064255cc1088309041a0dbc61c419180de0e5c0c84197888216420c8c51b002a378c24e8425032e04940c84425884a01ba231c6d3087b00546e744259bee0a52136c26d04ce15ea16dc5e124263132134c5e124d9098e341870e802b01bc1e3947d07ae00542fb82632b92199c98384c50e39098e36382950397098c13685da802b0b6ca52806f078e0054ae4871b039651f406d82690846394c26295af2472127a134c06f078e51f416d94a5002a572438d81cb07ae036c21e8033083e10946f882690ec6188c95984632b2656bc384863f0c8a45fc2e58295036e02b401047638cfa25ba134c6872472545c134443dab921c6c1eb806f1ca610f4262849f8c464acc24f443d873e182c21e42db80de00540e5851b05b60e5e057829485b75d840c8420d9de23f546d08f3e802b0054003871a82933a040a48ee70282398200ac06f078e51f48a280db2fda48e40e583e908ee0b6ca5284c50c464accc478763092a127c667801519460e5c383830b04191d8e108849f826611bc5d242db825e01bc1e3851b28fa0fa4c478137031204ac5668dbd0a4e36520e5c06f078e51f41eb8499093a0b6c36385f7052a072c8d542db80de0f1c3b180db2b5e00d4b13849d0932127c249947d07ae0a548d582db06420aa46ec884285b718f416d4763893a126403783c728fa0f5c14a826b235518162f093090db117e69c686d88577558c15d45d9819e56322e8c363074a0e4a2bcc7c30725132e6258c490ba205146b0446dafba286a1cbc0b1084654720eec0dd1bb9065e956843480df37840ee85490a8e01bc69384c50b4101be0ee809f06d6378403783c7098a065c0988cb12c19065e4f4809f0a8e15246718d5519425e7c10380a31b1211b4293819709ea356444284951a7508462ec85f9302d08362108d7083bb13140ee937d093e124c6f0806f041a0e5c108968706410e5e363931f0cce1ba4a8d8a7b0b41083626281dd26fa1264106806f1bc2370c6df83972b8210d21cbc5271b19083626281dd1bc212649be820d092611c46ed420da622199c2bc958c83bb04bc1cb81dd098a1d8c26581331a5615f46f0806f0252083425a846f1b9a3084a1c80b1092a371422185330c09132e09981dd072e1d8c6f08ba100de11dc6c98129099613346c680f5115e2e1c03194568ec70e5c0ee84c51bc24c7c1088de100de04cc98f81291b1a370c5c3846f0a6637343b19120872f07740998d9683bb13146f0806f078e52946fe93a52b1a451402b94ab019e0bdc0ee8cf5072e084402c931f0cd21a1c4ed864f1b1e394a1cbc1dd228a4f3c1cb8e0f13b655440948dac9c1f4c7c2c981d5002a3d4a6fec47108b637f46edd40706413686a1e8e688af31b8406785789b3b36746d086151bb5335e1978cd69c1703049b74e038bfe44fa6f9c64d22bd2df61188b7c9bdb3914b4b4c4b8202312a6f2c5e7256136ae32f8daa92af17944ab43eb8bc60faa6eec0f5257137560fb94229ba70cb4a5146998d3237925fdc68517f534ae35895ac98e729bc93b43fd8bc60ff25e1c6012d4d2946332939c92df0f1c91e47298a36611a389c5b712dd1b4605e8c7288cb00e469543f78d9611921d0c6872f5502863a680a082ab40fc78a815520d10aee7138ddd029a37ca076c33501d905260a281491bd107767e78eeb26c607720c6d565092a10e20c5c32b0e2503b6528830080df13140c68133025e04a417b83a12b5a55640fa8215041e08e422d8ddf08de11c436896210e5208346c68d27115e104415d874117860b140c5849501da01bc1fb8dcd0e66164407a8ef097871b1c19047299bda0c82383cfb72b163ec20eecdd320ca0774732418d826604bc0788129031a1ca42378de10e0e2f0c6e7d3e31b9e14942938fc0978708346e69183092a3714ba694631b9a0a2c67e4707825e06346f084c5263e1c1c108d3cd0b42084491c49e98c722f0a394cd97031b04a41e3818d2c1a5634067851b01e206220c6c46f0e5204a46fe84c50e3e37d41f4918308ee04bc0c6841f2432146c05781f513d23754824958b2099063607881291bfa11c42378cb1098a1c7c097818d19ea06246c784909bfb13146ef93109bef0cfc1904df58a3a4a0a219c365086506360c38499031937c631b974e9bdb0f1c22685f718b537ae0be8de682eb05d46f3d08528d937962e985cd0871378e28d84349bc313146efc0070e39376636693b4807b361c01e91e29baf361c11f8f489bab59cc27d94528ef301a43bc4dd1a6860c826e7cfd30a66447a6e2cf831ee23a4c7db8fb1040a46d26cace1b2b7e36524f4cfd32142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x563cc3e821b0d71051e0a38f9d028e3bfc0a88e129b8b381c1a78e089b4b36948304dc3878a28fa6dfd07d2cee3e741aa90369b7b00bc0158e208dcf1b9c38d42e18032006c11d82e096ff2dfc81947798ef2540cacb4147828e3ca409d8e4c828f04f40a38df89aeb49149ca80208c47188c6ba973a800357f400087270e9a000ca134dada24e3bac2409108951715bc5454da5a0b614c47b64da1841646b4b1d4d97a0c241642958f6a9b2b190c23a4d3ba13244bc347912282b734ec0ad4cdb99b643b26c9c5f72e1933ce827941d1ece14bc7b4469b8d4a1a6c3274c4999e6505216cc1f105b12e1e6248b870a5e14c47cd4d8d8afa5062032c06700ca20626c2d1131f7e3f342978fc69a7734ec29585231f3d34ee87285271f3926f64de926a98932e1c86e85331f392e1e87290df0a6a3e7a13bc5cb04ed2a26336949b0d2501be052806e880319d4c2e86f682ef6114731406f951201bc0bb8401170d2e965d28c4898970d94a0d4ad188a206fa2eec65f29d910068a485cb23d105de94c806f951201bc6258c61229258f42ee817708022dac5af8b7516a2296c5c1931b09de0f3c14584410fde1f4c3c2881707f25f4490485510b72090a200c40115a229345ac8b4316aa2bdc14584ef038a40b496d8fec95a3100456884ef079e4d4c2ff86030c0e03845768abc95a32d1c5258b4b15ea5dacb42886501c21e14576964d156510065b28b53168a293c2ff976b088248348f74177951245242ee86672c7a01bc6258c610802361469d817709de2f1c53c8b1d06623e3a0bbc4011b0a13e42288d3b09de2b448648f8f0a6a47248608083083642e42408ec702ee04d269dcba914d62ed469d8b129b0b2a145f88be3165234ee1458331038a364a200c3291a76361427d88530fe21f546c684ef079e4c0c26c844f020211d41b597090801363652e8b8f1716593c5834d85977a2e241f58a6c9a770ca433a84ff0dee21a43978861232648a443185c710ca205c3c28d3b08a24c6c6c28bcd11c228e4587822710560a2c43f88d9198639dc1ad81c10b161b425e6c6c5179936166c28b0a9a770ca433a84ff0dee21848c98d3b1b1a365459183eb1479365629f83290cea13fc37b88612326218c3c98865102e4adc362829f180219742ab883505fe29fc455845308aa16e4116822f297a5f44390858b0b1a0a3c39382e90569363658f8d859802026269dcb0930ba297a657c5ff1061312e980914897432e84625406f80de2e1e2908ad1970e34ea3e5c45119b1056e7d090e70a6243aa037ca8918c2056c0378bd516be27d45e38a79064e593c58e436d86da1f2a037c6e70b923184929845d19c6199c942871d02024db427b836b024e01bc4e489ef1b1a0ca4a0a406f98c20cbc5688b5916aa2bdc526806f28292b46197819d18c21b1c5688d091b0a1eac33f835b1b9608fc7a34ad194e62b4451d415b8dce17dc2e48c610d8e494c22e8ce30cce4a1438e810126da13dc1b28caf02b6275c50589c5121626720adc19d1f1a3654193815a9b2b2dd45828a5b170607141458d939e8e4b6c7b0415b9b261e943b3815b09023e226c9d33710562922657c36b0cea364c0ce832f195e3e326c9cd8d25121bdc6c7c32913a136364328861256e464c6b889b3139a2a444c54d71865220ac99b89888dcf1b9c2d3871c995f19d41b286f710ce1d9c0ae815b012a1204ab28f99261e0d34657913906d93586a17962a99eb196c7014a7b94f64342651cca327112b365668cf49ab3464c93f928e9a7743247c7852b219d312e8648f8f0a6a4302624cc491a7614ac296910e98933f0c7e585291f752e966258c48970f2e945c34ba1974214c429990be9a77445c29a912299eb3f3c893852b2261338e22e8db509cd336e87485311f49333ea3785ba995f0b142dd4ca3a22a3f242978fc0992b198c9ca4c578a6614bcb3b8f9c98933124a928fc4959b2b349e94c4b8a46149c2928fb8989314c4299911095132a2438d90d0987314d484a4c218cb25402608d31b0fe2214a5d2c5230a4e3e325d0cf8d0a5e3e2a5c3cf910a62432a566c5230a4e3f22544c71b14f743342988f94881b027c2068885195d27a619692d32ec5233e4678c111ef9264e04f83f507de30da464c327119122be41987a090a30d1416c484390c620ce3c9980e8edf19b4194829f2f8a45523b1d4b9232a4fba384c2a90e120b72387c4231b011c26aac9557238a486a351cedd1de2159474e463f8bde089c93d46238c46050c0a08e4e8c473b440a38de88c0b43e4ac591088baf027c1d883a51a71131e0f382d8832f140c0cb449f90ba57d221ac033007210d224ec1ef0041126e3398cda892f06741978fa088c70f3cb0b443d8d465082215c32f033a3424937436189e20d82212c329065a267a207cdd71ec50ac636c82b10dad0e5e3608673106648fa1b0d831065213ec008983b10c2135493f9304861b0c94bec430998024654008429390c20042136c5eb1325065e27d89fa80df21445484015802a1714037819704da0a4c6ef86e88527315c14a426d802a065c2e284c504cf1c743744197802a174c2e28267013e0dac207806f032e1314c1441978a8e152438d8d4504da065cbcf426d8c8218e4263826b836e1a62133c06f002a0f1c06d809f06d617140998c5a84cb562c64a4191b0fe) (ReplayFast.packedGroup 6 0x152c0c88c9f192e5dfcc3c83cb0b9a28fc1d683ef191256740fa8217190e322c642802f0042017c0e88c2318fa332c04582ed14cd07460998c8e832306442998d428323028c015809f0a8e1524bbf98790796173451f959d03ea07442998d41198233ac61b8d4b005e03ec0c841d1826655c20c8c703199501c6052802b013e009c1b58c9b014617546a983b103220fa466a8cb1078e56ac06a807108ee017464181f503a231d401680f5265607720e8c477013e31bcac58d34832302942ec8cd3032204cc6864191814a17546a9819103a254820c8c09f06d661940c845d9813e02942ea8d53076215342a58d3f0042017c6a88d4b1a6a0d8c3a38c3b196e61b22eac02b0a8e1524bbf83cb2b3a54822e6c02b2c5d16462c08be08993314c0158e95007200dc01a85491aa6331469a8d2f1d35119601585470a9224c4496858112510c6e01585490a8e16445d19883175508660158e95007200dc01a86410c92151c2a495d3082e31c449f893912761604ab798808407479414a41e3805662420b6cc910056027c1b585470a9258fc0f18d150b222e8a015c09f06d6174c32485c5005605b410185a704321054a9a95e91a1a09ae6b984f109ea249210cc12d005505b6015816d0baa04840968c77294905b601582190da6027c1b58cd504060c6c2e6854d0a963434609812d02de05b401089932ffe02a44ef8cf88433203410180a5043209ac355986f0b8a1b9c04f836b19aa151c6868d0503c6001c1f78ba284d7027c1b58cd50b8a169c015826b025a35544c9919d19f9086605286b10d5e00ac0e8812d197d080e097802a8323151c65a809880570644ab5802a83c7027c65685511a2900ae05281e3013e0dac0158cd3036f302490b402b83c6557401580a5036e1aac0c8809f0432323c6748d151a0a080c61780fb1c1508660528cb70d3106460f180a50c8218e435786b10432074423283c701b61da44b78b39013e0dac2a3854930f60642232c0a50d5e3512135c6410a8e152431c8e9f0d69078e05281b700561abcc3441b79a3200ae04f836b197215242a580a5098a24442ec85d30056334c64981b70e2a37ec14a41b7814a1764015955d0a92152c262891118aa04cc35786ab19a6175c0db89931a4d06de094809f193634fc677879f1876320c07d83f10da100ae2ec80a52aba15242a584c5122219042e286392ff609ac1e381e301b625bc0db85d72b5e00d40948ca5008e311494d84650056328407a8c7a84d7176405286410c7213241354703813e0e941d68d30881b028c0cf840c8bb30294381809f06d632e42ec8e9d30e532e60998cb0992704a494d47039d2e322404f836b0a92152c05284c51222151c2a68cb90d5e5484c3a81331326324c38181d31b651c0e04f87032a45349e38d801d176624bc278880d173532e674b809f06d6335432085470c721ad46938d5503a204cc4c98cb917453a5e05286ab1a8b355465085331a8932fe04f836b0a8e3a5a65cc09f258232e262acc55313a32fa015c02b013e009c393874900025042644c0a3192e031c644421f8582087a62ac031005631526a8cd511a7e14b464d4e9f842e5e722cfc6130b3d3a7602a805108993a6e2b2893a9d330edcb0f4e97b0f6538c04c4e9580aa014cc204e8d830603ca4efc9df159e0c945a84e8b8a624232744cd5f2db935ae5028997294e283209ece89027a35ac7414e6fa1a2433429790c6827b050c09e8e6e9d133e1475e81391e3d3a1e00a801c9d0319b4a6886949cff55dcb384e7d83fa32ca35ec67d0cbe1af272ac52f0a663dea23ac4af06ca11d2101c20904063f820ffc1ff040a07e47eb4529a86614a472a4e7b850a60aa73ac217039914a629585291f152a1e54396da9ce702ac38f4e6da19612047644c57aaa625e2044c8cf18ae02226bed4cd042e17d46be424f83f2093a735c51f2a7651c208dc11b2ded39a60e285eb0491399e33682eb053e0ca4a6c946694df014c17b8a6e903713e4220881a9ccb0cb471a914f2ead3976041969c908719744214e55a18614d47c84e53b042461a24fc333093e5f62726c6c10c0e088c9174d6da56653ac6b6411b823644ea725c43f2d39391e23e84851d8939162bf91fa9c874fcc5694e41aaae471271eca2915b22aa456d890115ad38ee196975723aa4aea71cc6630d71127634496ff00ea0e6c24e4dfd855237f2121c2810446090a71ac32d254538c6331924529d938be9938b749c5b17941418223048d38a6113822b145d0e5e2a083969c27532c30d8083079a5fba2cdd7f52e2d07a633d859b03d136de11583251b6d2bb6344944915d937f689c8dfd27d1136ec18832909b645448ec8e129c4b181c44e4e21a272038270cc66d2ead385685d90b708fe3b02709c9752d65376e2fa8dda9c23150c229883484b70c9412d4e0f8c165a22704c7f110b24f9a703c45f2729376e1c28dda9bfb038ca044ddb8cd2598208cc33b055204646ed867f254937e68668ecd08fe434a6ecc6411bb137de96c86d50bde02626f8c583242137a621f861c9bc319ec33094c68a2f145cad84ddf865254a49354da5a6f220aa2cec3850b39192e1928ede83b7376c32581da855f00ac15741e983d201d26cbcd970a4636926eec13b2b7d376e33194ed05524e1418e4dd98c72192c324929e9baf295c25c8a4c9b9f)) (q (ReplayFast.packedGroup 6 0x2762490c5ef0cb6140cb2492d7158a2fb45c644e79246043c9f9924b158a44f4196801117110c66375892309e22e2422e8117227a139c9258db486132c1c491830906322e545c78a5d051623445a1831f2e8a5d6cb95891f90d6148414a902e91a317fc14585e50652089cac1944d10461eceb5185330c350c662588ac506322d0c52e829f12be27640ce8327284246143d588d086132c1c1848b910f662e542588ac506322d0c52e88c912be276218cc31f06320d0449489d88f671bac3d9917716851ece5c88e670ede0ca4295876314b90c263d989d9061213a45c443098f662764bad8b43123e2e54194830914b9247e38a98068f67248c48f8b43063e5d145c48a5d171e13f4496819d109a1eac3d9914d0e5a004429c853b172a12d421f871526e64bd248fc327053e2974a108b8f230a1eac42648d1ad462e3a2ddc7eb229e2132258c24d11a219e42dd8b9304be2c1c5c7828528b2216c39784b113b20cac4b345bba6e616ea468c8d1123e257c4ec833d1251247e468831f0e3e4f5a468cb91171e2d0cb1a8b068b77093438a98070b7627645a1832b033a1e6619e8fa48b770be412f8ac5171e197c14285bb172a1c5400e893911a116ee3468921123e16ec2f28a5c8b770c941428601045651341ad81a106ae03ec37a88232e4a186c10484430a5a1ce40db8799053e0bca12fcb43158a0c9448f8b930b762e2c8f692d910b61cbc1ad819d04be2e3a2ddcb93158a2d0c2dd8b9123da5bcc58345bb958a47b449285bb12730b94b188b06924b15f45c795ed104a12ce8c9927f09660c322ddc6610b7624e44928b94927300745c749298c1e2c1c49c8b43053e24a433c892d2ffe1c3438a8b93273e144c5c44939971e24b452e828b306d24a64968137033a24a2496c32706562d0c99c8ac492533e145c88b0705d651ac83649258c0e0ccc0238a5c922348fc2da484d833a5a8a40dc67d0cc6203622d83668f3f34743828d488ed319e438a97848eb7371470647478ea225fa381c7031b460d546c347039b3e36c41a98d828ddb0c8c8cd469b8cea4b442828451248d1a6658583eb1661193eb7180e08c930bac740440991b206e45284109a6f60a2c92b403d82123814207803c880b102420283708c8f26c41428a188c872b3c5898ba92c9a29aa320d4532db1066e2be8583033518e62f185f1153918be42589868bbb38547238e6c84232b741428bee827f04fc1084001800235f22edc0011c610b8600082e08bb3000434d45d78002543a2eac0010bb9072e00081ca80f7000403d44a180021282218c0010861174e0008cbc8b9b000463945c5800251ba2c8c00122d90e3e000838e8af30004ad4456780022f422a8c00122e1153600093868a970004a3f45498002583a2a3c00124f11326000924e84e30004138449f800250ea039c00100e50b1600082c4892f0004a8d449180024f42232c00129d90dbe000836e882f0004a03440d800221321efc00107bd0fc6000849086e300042ed43678002193a18dc00126310c4600094f8843308645ec850717ed0bb64f9850513fd09964fc8bed1349087e2b380e0843314245df41e39f4603820eec3110996503c0478c311b3907460008cce839f0004ada41cd89de206a0dbc607093d06463038e3a82db12d46cb40d78a06125a05cc0b501ad029622f8c948057180401540a38c8637ca04fc20f043d024e1e586ec8117178c3174071877e0d9a02fc6451ab9011e2f791d680570c948ee4029804a02e2000c6390b8a174c04f836b000200ac014812f024204b44b4929b082a09aa015c02b0002029404f836b0b8a03641e3812d18b500ae01580010a8e1534097812d03a605b2015c001014a00a404f812d00560fd43ad8c408057027c1b585d30b8a00ac0528001025a1054097863912d220342e682172efe00a4a988cfc805302946538d530002027c1b585d30b8a04b420a8c3b1ab60c6c1f88d3e800300ac04f836b0a8e15242a6805f00a600dc01c8e950002620464f895b039e32a2000c05f00563a5401c80370052014c2a68001008e0fa464c81cd0819011e023805f0056151c0008219006600d404f864708ca13bc1fa8dd9082e4b2c0388c1f183a30940a091450a3615444fb40718126017a023c05f005613240388477082d000602f802b1d2a00d463c803318ba050407a80370072175c023802919320002038c02b1d2a00e42eb8035008e00dc014809f004e31d46628d351aa603d40fe83630aca15e4393405f813e0dac0db805f191e027c03880a300be308c1fa802b014a022cad5847730e6107c132405f8146022c406807100be027c2e286390a4e07441fa8191187a25a4211987283a301c429380a30116203405285c50c7207444b481353116627c688957f13b631440a08c6c83a300acad58477013e61cc211841f2b1634da051c02b014a01c402f808b2b5611dc40685c50c7204cc4b481910146149c64741918056151c2a484f509de2fcc2c88be88147027cac58d011a963442045c07100be022c4c9831a811701c40998c8f0a66341202fc071014a00ac04f854d0a96022cad581e3193e028c010805f032230fc1fa80870e861edc0e885271aae334c6a5849919c2175caa38c5f1995074604f804b01ea0dc463c836318de34e20c8c1331a29022e05280710056027c2a385490a9a) (q (ReplayFast.packedGroup 6 0x18683583b50762415ca9590488027408c47f8f71042a3f7c012805700b64714801802f043a41ac6d7801300c203bc834817d030a3c547198155076a0eac82b841b2099055605e81f50e4e1d249f040ef91fe51da030cf7101ea0b0c757401391fe3dc46d780bd042a3f7c02b805b238a400c0d4821d20d607d409b903f00c238cc0778eaf030205cc8348f1500c614ac82f817b08de4124492873f0eba4194009815482f70ed41d59057083e4132077c13703ea015c02d91c5043a08547ef9003035223fc7b88daf207e018471980bd20d603d4494905f2af21d64077942b08fe3c540bd9068925303d46d780bd043a41ac02b805b238a400c10a81f51fbe0094017846f20920ec439c87330eb21daca15961d1e2a04a48ce49259b5e018c05e95a120c9018605e900300c2566c3a687772915055678a906902aa133c08548ff825e40ca470c25720060b1c6f348af879228fa453c20919650fce1f99451010d229667280fd01f603d482f90231d5e03cc16582bf08e2124c1b3461f8436064c4528daf07ea4124237861e914b086c10e8a929147088c1418bc290bf0ca442f8b91014219d427f8bb70dee21848c9927f251e299a42fc8a310be21848c98b111802299a451c4fb0a062e74ba189e290bf0ca4935923b0c0e2eb49308aca8d7b614c311831301090e56195839487cb13141f245938516164a31ec991245a27da241d54905e20d6223cc48308f23b9223dd10308f63b72131c64d0c7a1b2438a8263058a1af22c8c45b0cce1642373d64d25aa3a3a229c3eb08a51b468c28103064e25d48a942fd85fa1372314c5e5051610263c288170811179e2fe8df080ef0a2c2f38a6b12be0a2c1428a250bce29ac308827f2d3e212c3148a4b04664bbc8a093f300ee07acb1986c9114e10c436f85db0e3d18a6145898d14720c9c14585e714d60a14512834710961a14314933702065d9c52f46298516179c535885d230a216c3d5945914d21c548be8a668bcf0a2c2ff85e704be18a45258a39053e1b9c4c6916714be118442f810115d2377c33984f70da1217e8b3918914bd1b9e14585e704be229c142818f14491b462148a628c530a2c1428a252e56179c12f828b050a28945348abb1472196c11c8bed131a4b5c53145e788ee0a2cbb5886124fe028453494591471127618f871d236108beb7f803909390286050831f249222942f9825f014219d411786e723fe21943c28629131a27744da964d0bcd18a6451825f045e229437580a10da2217c29085cb09fe0c7c0ce96472e560a5431481211ed9228e12f822f1146229405085cb063e32bc0809646914b549c05048a381421b4412f822f0dce217c33a91ff10ca205c18f825310da2e5c2e18a5f29c22e6433d93a326722b1a42fc85f0b9621b2368d29701410e3637597d6845f0284373825f0cea24bcba28b9b0a0a1bdc4328785161e094c5d18a652c9a5cac56440a181421b9c12f8675045e2c3c8ff8865102e0e34117825f0dce2c3c33a91ff10d21cbc430919310ca205c3c288e11472114e2ff85e5044e21fc145882b11b20d5c30d835b04020ed407d86d0871b330c51c422f8dce097c33a8d4f11fe0e348ff822f10c24574512438d8cea299460084ff26f108be12f8675115e249414f94d910461eac2de85c72c521bac2ff91ff15d221848c994b91902229445182210b7e08b411784ff08a639dc4948a5f22ce4d4c082898d0c261894531892d0a5e1224243838d1b3524b62ff8c490c3615f413f91f704165eda494c5f30991114e45188a50202097c22a845308a21c9452f87612b62042c09b8db4924b2e8c04c985d23fd22be14f825f0cea16f45e68451115e29944928a5e915f197414f88af1801249612f8675053e16f45e6845108a61154b1487c10aae1bac2ff91ff2c9e2ba443088a50202464cad88c81045a08bc6da8725026e34f247fc67511fa19d45338c0110ba21a437b84f70a0a4c745ce48fd853e16f43c986ef8cae4e2a050c6e704be028455986070cea13fcc19886510d21e143c5872f11fa06745258b4b0dde56fc71640a18dce097c33a80a1138e142c0ce86f710d21cbc47eca4b2d462d2a050c6e704be19d427f86f710d21cbc4328817026e093447e88ff068a2d2c2ff8a4b0bca0a2c66196a319e2186c0d0819f0a6639c405780a11c9d1b9e375825f06520cb419785e713be271c373892515da03843018a4b0cea13fc3798865102e4c7c5a394e1169524961948b4b06521bac4ef8a4b065e271c191976b0bfe17941458865102e487c2be8fa301c253845a38a511247368410582132ebd24862be858303c51b9e194832f065a179c37391b1168e1b945258af5169a24045a546e786520cb419785e70dd6277c191825f169631845a386eb2ed617fc2ef86e710ca172c40b929d1496538407045e7863e4924b9589a08963194c33697528633140c19a8d090816213c4309196861313c48d9425f86122e4c18c8b9504be179c4ec810f124212c456249218a3e49d22f3c19d160e196c19e892914ba139c562832b24a9139e09493f284bf097c4af89d9068e0c844944319960e0c245c9865b06322d0c12f8361053e0ca45c4962d081619cc336882510c22e345c895f71f462e2c2be8b8f0bce5f3c3f5843f2d86276218cc30917262c1c52e919f109e453418c892109ce) (ReplayFast.packedGroup 6 0x27041a1810f062e1914b99408b955e0a0c1318b250446180427e808b162235bc1ccc37916020c7c38f437984c62c941cc925d081e2d041bc832712be27021bcc379167e0e641318b252c7a103c5a08a4512f23a1c2168b350d02109c3008aaf2e6a270427e884d0da21eaa213c28b0bca089c217861b104a464c3188426885f179411385250a5e14cc3cf96a3084e1eb2216c28b0bca089c2a085fd084e1eb441287b2884f1b0c8c9915909a20c0a207c6eb0e390fc63d1886528590ea627d87ef10ca327426a43998732243c4e0439984c62c944bc832725be1eac4268a4485ab040c27e91b705a90de6367871e85ab46cc3f88b7884c7098cc25871884c725e4271871d04c62c441ed91490252570a131c26323522702131c5e3088223dcba28b01033a0c9c52291f52d462abc3d691930c22138c47b882b02020fdcb4f84df2f0d07fe2ff85e50516089cac1887f1046384a075c2d501d507de197832716a1054ea678d6506f1035e0fb845b0d8e00f405586670b8a206c2a682cf05a2463c26281d1077e15f41c4920b0d1a462423b81ff01ae272c4dc8329283227e46f0863c81af035c281832f2bc255a4ac881a5294a439c80690811b7a371c059815301fe07ec01183b30fcd07fe0fb845b0d8e00f405586671036153413182cf231e13140e883bf231228045b5832726b2056c5e4812f03fd07de34581f686db094c5b241f7a31200f40fb854d073207dc4bc86c70a9a116c3338367053a46241b68b2913722be4336832f0a061bdc4309193284228f21b6c54d23120ea41b68a00875346240fb89fb05d6140c0ce94ae873325e44fd8b6516465ba41c3c19d2e450db654288c916d50c3ebeb91490d0616442e19593059e44da0ffd63d18c20e1a0fbc03d0cce063438e97d726221b8498f80150b8617249ac8c4b0865063622d86670d8e1a0c0c68007095a073cae441b5840a082430c4147a326508209dced30296394205cc44119ad01ce0398c0c811326cc4e980e11316273417594a6807b0ea401e86df0be617dc33383f10d8e04bc345845b06ce0e8423484a11bce01e68ef8ca2807b116c2a6851923120ea41f886670dc21c7490586c70cfa04bc40d8133036a12bc60a9243092e48e40e88e75039e128427b808900f200f4040407980f210c2044c66726b20f1422d86c7095e30540e78c69061e0dfc1b692b5011100f66068079052a02e40a3818b027659cc32081ff137a21a439788cf033a0d6427780ff007902e66df88cf0a621d6c0fb84250e06103c05c41f78c8e26c44e284a913ad06d6216841b07321294217842706e207dc0da826f004230345c38295084a59cc67943f18a32199c26283f10e3a1b821f8c5190752131424a84c308e21b1c33383f1002a25e414e8499096a153423b85f70be61b7c23a84530e1e26fc50c876f13a1114eab28f5908de114c6e694390c0a14cc38344718cce570438e93110dc25834ab243a98a320ea42384475a4724d749e743a98cce0ea2238c66726b211c4b1e8135271e199c9ac8471026a58f4630836512d217242e195c1086d11c6b1e8c6106ca199c4b48d8b2a565592234c2cf074104ee7b18e2702763c32229ca0d137e265c4ae8a04875313148ba43a188b611d2187cc330aa107de18781b5069a303401041ed857e12b20d4c2230c51061e33688fc830b131400e41838bfe0ca4229921e82ff1a2c94e81f10c1a07b411a83a082f718dc6ca4175826e54d20b2c165025e39220b2ce490072396401b8e23006a37bc2518e1b01ea05d40d08133025235a470081650246008cc2787591c3e07dc39c4175833a386a0b9d2fb002505961d283a91cae11bc72f416380a20154226800482ab0a6400940ef876603fc39a4061805e4cea009c01300c1034606881a48027004c78a94b320be064c672812916fe4bc42388469058903ae167838e8027004c06280b720ae03bc7194013a966417c080846f209241940ce80130a4e518c0759069078e56ac6da8155003a4d0c9d28ba713c10556a59905f020241940aa8e33033a004c293906901d603cc6da8eaf003a1de42788a1681d7419429390692966417c237904902aa38cc0348013114a067423b8499092a3abc82680dd01d6515c1b183a50eaa13bc9994155a8ca03be21194da8027004c82f88ff29663dc2009c8ff1ee251940778e3300264862077c8ff1ee203bc78a815502fa536a0aac0ef1e2a23fc7b8812916fd03be47f8f7101de3abc07a80b728b503be07781550202025447f903f11c2061a0aac8ff1ee22a6409b874d0eae048c75781550646379c47f8f7119ca15e4a3a4155826e23fc7b88a990e9a1d5c0918eaf207e03be0c180ef20d1048e07a942a802723fca7488ff00263dc420d94648027004c030c8ff1ee1004e0918daf017a008c030801301f63c5482681f5026e41940aa8e331bba50a43a694610c3e41aa0aac1231b5e018478a8063002603ec82681551d5e537c1a89069030a40fa0aac01303260b940aa41238026064c1728a9280c3004c82681731d5e03dc0308eaf026e048c0b181651b5e38cc8348485108105ce00982e511fe05d20aac17f1bcd018600982e528ee37ac834401391fe3dc4a329023042a0874009952b1b724124030906b00ae016c8e29003089a0fa40aa904d06c64d5caca415591fe3dc4832841b29a9)))) (q (q (ReplayFast.packedGroup 6 0xc8c19689eb10e9002e13780910dd6014401c8037006600d40298055037e220c08b830b069a44e41b9888920263b9c73091051f96159407a800b225e5a04830430b807200d48758ed121b612148a28880837f09bc080809100a2014c02a84cd010a06fc18584fb21d506fe0488039037e13ec568862b274e2204905830f112509be0808091007200d4b3a8111021e0c8c1378577120a12ac568890284df04440809675064609bc42e886901220f7c91d8949085a50544a7442d806e13fc91c893687bf13ec42e88690f4a1fc4c1a426facea0c8c1378091000a13ec170c037006600d402990131dce39847e580f50016563c830426f905622b2048c0051d3a09bc04884a5003625f447d88c11bb612b214cce9d00090246137871d012109be26180910d9200140288039003200cc01a805300aa11341ef83e91002183c382851f023e09ac0d2826f10ea0a64170888b10f20a141928f0d296e368c6ee8e2684d700dc01980532b1e09ca048c26b01210a6e395931a84d757cc364800500a2014c02a826b0c1e4c34226931112e625ec4a0801d0002258c2d2857f09bd09ae986826b053657cc49d80390066014c02a8801126e16a423a84f122650a6e135842d04be4a1c28f84f505362202216c6630cf209acaf986c900a6015449e860f0002007499a426b800a00e4019826b100200d477580392212121421f84810a6e1fe49148477085a56ac0c2803302ca257c4a7888b029654e2135c477000a13c413595ab030a4a1c289894e84d7001401c803504d63b747728531176210dc749426b89e21b3c2388485090244acaf986c9007200dc02980550c1e144c1358949202200042d24471800a00e401a91030a4614c4885934d086f147ca52442d807200d46d6429b8066001401a94a50b9d024621b897c800b024421680050066014401c803700a60a6c009859f112d10de0288053053623041458012886b014401b803300a60a6c009827308e20c8c67a4005800a25ec01c8033086d001621a85150a36001228ac43512fa24f40028515129e13c41b089cf122e25e408cc10f023110b604885170a8e10b44454547a8e614642a380510a3e06922a3c01d1945145e0288137034a130c00c8033006a10d4289811f1b01137e01c8037006a443480884810d45130e342833d077110deab286e8885b147c21a4153a47e1bdc33a893a8123024436781530e350ee615492a482a700e40198801086a1c04382809100a2257c0d283b9129e13c40a943b980a206943678039006600d4216843704d60ee4311887710f621d432d8441201d10b601c80331b21054e01980350c46222a048c0910d1a1c7421a868d0e0a29ba048c43509be054c216897912fa13dc261894f012224bc01980392aca25f4002886d1bc6245c3e5893c812300cc01c9565012221b447888d5122e13b614f81b6885b10d40a98517085a1c72271c8232fa110b601c80330cbe5594216854709d910b621a84c3006600e4ab2865f00a2014c25289550bfa18a46f189430c3e24d4271979501220c8c43686050532230444b842d20a1187ea18861e8c53130c90585208c3f178c01c803700665f44b8b827f0b3e2372276c43509ee014401c80370066014c2ff829b0b3e225c7158fff09da5f44411914d2ed648fca0a825711a648e4463460580a2014c14d857711420a2c2cdc12f19e5145e21a81530e3a110428b80330072559438e865f0a8f5e54099969c89c7197c2718517926a13b690580a089c700cc01c95652f2a0014b4e813102565e8a0a9c03900661c14380871512f2054c2208d911261054e0a9851f1119137e21a897b0e361c1438084df02a6257c449415380a200cc01a8137034a054a26fc039006611046c889328987145400244adad0a2592252c039006e25dc251c60b2759125e3059424892b560c4118cc288eb24f42c1893e88e3226c14588f088d348e4290415580a2014c126828502a9114e6e7816c886719e438a93be886319e438a93ec885f0a54b398012884f001c0b6c16d20b2416c2938f68881f3204179400187ae00021efc03300721fa2000d2b30002468a1ccc4b70e4d0de633c93cf003a1ae218bc5e308820a5e2cd95868507140ca06408b8116046c59f84e30dd1046e08d8b0105062c9414b89c1062e04041a1984b16810d0e2819190862f046c5808283164a0c5c5a08d09109e45bc9678b10862f0a0c592808b09d90a5e1418b2502220c5c8d38b1127ce213c8a69185052e145c5a0429782360a5c580431785062c9427a8342852f0c5cbe34283852e270408d8b0105062d0436788f311ea13c44bc825b155e0d2c735429782362c041418b4102060a5c368884f27b613c48db42978116141c9868b1a85070a0c55786cf02362c04045832922ce27041a2832121590a0e08d8b0124e22912131d3a109e6382208dc08b09c623dc08d8aaf052e2d04388939b165e0f7c2a3831f0d062c9459f8b1b07ae35ec588411b84c62d04303832d22ee2cfc14189c102362c94278801110c249fc4108a448237046c430927f259e0d0e8d38b10862f13fc8c48b1a823723dc93584f702350a0e5a0819d1ba62912131c08b04c6617c4e04263811606741958799026e022c4bc82850da6004a045ca4512f21c741cc83791602138c47b808b0a8e0d04a89924281170e641bc8b010116) (q (ReplayFast.packedGroup 6 0x19e4603899f157a612c55b8ab509f21104277829a8987198c0e780aa89830c8c33c9767156e0c8c55e8769158213c419082952d9a288a259d0370a6240e2257c4f707c621aa212c18b084912b640b83a889571bfc04544a5864e0d62251c44109fa499c3ef933087ff178c2ff935309f611041ff449b9f461ab416c43ff90a628aca058c490fe21f5407e83b70982068426c83ff2abe1f9224bc32f1b1d12564d589bf2b0e2742242d3c717e213e45ea447b81422ed21aec19522d20d7223cd16128d63da20a3c327033a10d408487ad0c4e051a210c5ff0929070e32a866d06520a7c1758e670ede534c6a794d9084203f43d5883d03860d5c8f880c30b1e496a23ac4ef079e1104946447181e25afa205c19d064e0d6420587ac88d31c54372425b8bc20c9412d828509661eb4412835b086f14ccb8b4435864e2132216c7150fa1108614f832930a24b3220cc4ff230e504c91f43f78c4e1884a6443e78cb634ca1efcd0925510ee614a8012872f195c336936a871b06e446c4373850a004a002c00518690c6600285da862700142ce41db800a076a187c0051ae901be002806e861700146bc42e1800a59a214cc00518d109be0028c2a84d700148834269800a606a0dfc0052b8d06960028b7c831f00142a84189800a063a0bec0052e890596002922482c70014bba4155800a0f9a0a9c00507ed05260029654812300144c04085800a46ba02ec00525b90156002883680a700149224021800a0082028c00500b9011ea9c84d9079e097a01cc4bb033e14e201bc5ff198d00ce27f86eb2ed6244200cc5df24b1002e2fb81fe800b00e40028019294a00dc00580910dd6011c0198035807a36d2019c0910016001401980350996220c43b887309f648fc170886109de464c43d8c012c7a0c7c43c4047899a024437580d71b6a054a01cc005003252940b28037001602443758033006a22242658039099a035c6da403981221bac00dc03d0a41006601b81650032006c048975b01c200e44758345053e06dc469401b8122029c27f89492e8624ea00cc0372eb6002c0198035008e5e8c0c483450d8e001402880190036015422685f707ae108411d8370808f02440c9803906460d140239886807300dcbad800b000a0524a864037806e024400586eb000a1c6c4bd808502aa224c46d834504d500de029800b0cfe058c01b88df02fa4fcc0df88c310ee2dec44d40378cb6014c33f816502c60694048800b0dd600e401a8037037e15dc13483230ee24a94a8684af053a13dc48183970e3611e423d42698cb619ccba98916837f0cec1dc40378122014c33f800502ca058c0d28673001652940df8091006e00d443c82a927e60b7c43a82e5229621ca0dfc09100161bac01980350e3636020d2c00b012203849f983b911a60cec45b8889033a374a0b1c165001602440b181bf034a0cdc1b0893b230625220d2c091001605940df829f0cb606920dfc17d093623aa0b1c0910016001421f816310ee05f419488eb0c060a0a0b1c65b053e058c0d2c6732f61059601c8037092d058e18c888880a7024400586eb000a014c38c82f7010a29bc19181bf02c621dc0d2888c82c7024401b803510a2058c045817d118619b47124163806605940488039006a0cdc20587ad107e21840b1893f06c2479c4a841bf94de0c8c002800b01221bac38c808500a60bdc01b8035037e214419d88c511be24643038e190cb619b4175864910c249fc4f4853127ed06fe048887710f2223419c88752ede21ca0d2c65b053e19b4b16417d89e213d4472916f11c5058e33682eb27de455478e8ebb1daa0d62042c033006a04dca528d8080170014042816300163a7404881758dd64592005c091001615dc002843f00a200e401b805300aa197c22689172f2a17fcac788a1024a0a2c2f2816d0c3613dc2108823284a53920b1c085000a014402a816310da17dc2264163810a0c7c1c68090810b024400586eb000a014401c80370066014c02a844d0e360f5cac78013008e09cc30991ab25da13dc189891b086a245a023c89711720a0446a400b81220ca408086eb007200dc005808510ba21a414c85f726221c7491d84a312d607fc45b400b812204040058163065200e401b834309e205f402385fb0c0605d49d68949022222220bac0910202002c27a83430dd600cc38c81752b7e05920bec873022222b20bad643065217bc113882b0f4621743c2885b049256140dc885f234625820b1c8bf11a225ea0a9c00500a201546144085a66e20ac44d400b810a043c088800b09ee0404048815302c624148c8895282c713dc0b1891b04d2245a0b1c32909b62b4428d894082a7002c042810f02fa00140a4c42108323a7436380050032006c2fb837104d608ea042c149001613dc08080910dd6014401b805300aa054c042888308d2222491f88610ffe48a444984d9063e199c1e7979510f5054e27b81010122045c43c832902a6217443494151115054e41588728293014409b81a5026e002c04886eb007200cc01a8149022e188c191834d227213dc0488005087e067429d87f70a1a45340a94149826e002c028805300aa02140298051026e00d401980550d7a1b3404886eb000a108420c85cf06e2058c2fb871a8017002c0ba8035006605220bac175001704840488051006e00cc029826f0016) (ReplayFast.packedGroup 6 0x3ae0248c8d016714c468540458f521efc0178c6b005a00ec2a083bd167207d402780c7199a56bc1098cbb008a32aa038c541075a0ec41d28d031a2633fc06c88af238632ec6ea8caa80931ee4013802f18d600b42a28543025a04846168c7f00c60374390404386aa339a01fc39119fd00be01f8cfb005e0b2c15f8c1b093d00fe01782c319ee012465d803f1a0e15142a185410a7e0ebc03881fd03f2344c66683750f7e1ee43bd87c303ca095c62787bd077e33fc1c9847d08ee343c0c080f2805f00fc6838ce70a8a15040248cbb03f607843be87f50086344c3ba8741183601c467d83c508d611cc0e78cf706a23234090812d18fe30b4011802f0436085c666989b195500be2a28541009232ec0fd81e10ef600bc01f8d0700a2499405980ef1a0501c62a28541009232ec0f087750f7600fc68385430a7e4662024c03f1a0e306c2a185410a7e0b1c16882d719ce127c67d83af06ea1efc3dc87cd0f86010c68980490ab20d9c22d80711a1633fc1c9847d1a1e2f2c025c5311919012601f8d07058e339c29f854305a20b5c60d849f19f60ebc1ba87bf0f9a010c68982d319ee32ac100804906a23232024c03b025a342c61680091c1602cc4578d028087150429f868f04120edc2cb403f983615142a185410a7e00fc0218c8d1a16174c096846f197630b467d81e107ea1dd43dd8376807f00fc6738c1b03f6174c65d4043807e339c60d835101d633da01fcc1b0af100ee60d803b191a03f407d80f51a0e339c2bc8c6a8077010c02485450a8200ec68380f901fe31ac6738121057e0b1c1658c7f197607843ba8741183604b46858c2d00c6568424f8cfa8077012c6358043007e00ec2a28543024204b46858c7f185a037403187210e7e56842378cfa82d304b46164161824231fa025c043009215142a0804b026e05840b4816718fe33dc62780690bb632ec0f087512b35176e60d85d385a20b5c1c7447183c232ea025c04b0092306c2a1854101e6521c8e8847719fe0e4c3e4877b08e232ec168838e88e315142a081e0843f087cb2f439d8e2a4dcc2348e87194509f6174819f06b102a630681f1227211c413e839d0152058a2e7c61306e116ee19785ba8b5317f4a6b43f380c603041f945a5a72220a2251c4ef0945167e32b832905d622522cecaed1339163e3d584348aef1c6c217455187a20f4c3904547aabe1cca28fc90117e1145e2208b1287ff0f3c1ff447588ea0ea228ac4fb088200da286c65f063e5e5226fc3d70ba5136e27d8b6c88f35a7c28c884b08f2136c26f84f70a3e144c5ac89d116ca12e497e44df92f21c545c044dbb096136c42584df0e2a2d9c28c8b5b039a067428f89d289bf11e45b484df0a322d7226fc479039a06744af89d489b7612c26d8af91cb6146457b44db89b61a34220884b0dfa13dc28c8dd7149a19c472d8429149e5a0c4c544db85d6195c14589212412209c3c988070d2618b43774479ae2a13d423c895f2d3e144c28c8b5913922d4c26cc44124ce1ff43fc447992be13d42f6984b1af62d944e58441033a14042ad411b8cb6194c08d4429833a45549c9853c836706cc55a81d10ce210a456184ff154a455c41e914d25122af2214c4252352288c4cf81b3156a140421281d109722af414a828b003a144c82d442583a206cc55a84b90d1a2a941758a23084a257c55e8295133e0a2c00e819d08f2406a212c1d1156e06cc55a84f9154a455c41f922924fe0ac4560931b15660e7e2fb88b30dd10ac627882b0843f47cc9bb41b3843e2b040d98ac314462af414581d107160a545528901157217cc8a4812f0252109c28e803c84ab1a34bed41b3957a06cc0e8825510ca48846338503156e13a44cf4255843e2b04333845b03a2160c23b92b71026205c41d94bd2b162acca54963d1572005499741b383a22af410f8ac10d8e11dc07096cf0d0e25b4305839f247215f455b8c6710ca205ca5e845b0cce2acc1b385f707ae07640d987290a9600f4b96421f957a17840e8865308b6451455b84f10db6215c42a884f1026201c8a68c671586146410f842911ad087e34185190852087a0e8cabd03a2109455a82552e862ada12acabf04aa2b0c27d84d9084a2ad40e88a23052a0a2c28d906089b32afc2128ab50cfa074412a8ac32e862adc27d84f109de2b0455986c70cbe5e5422d881b098a288c14a8aa5025e0a748c0828b2c6e0dac55c8dcb038a210c4048f4306a25052212cabf04aa2b0c55e85ff2ed621944308817245249fc2128ab726362acc26c8ac10bc253746b68ab889b32afc12a8ac3157a17fc32f979514465d64261c43f098304cc6b3442589d207421c5c28b0771074655f899f04aa2b0c0e88ab5084a095456186750a161bdc434872f157a213451141d1933e07440ce850d156e09541a68ac3084a0e2c01e829514462af414581211ec50e2e56084f10e3643b20e8c255069a2b0c212899f03a21b2c6908509156d074612a8ac3084a198c22d84c5231e02ac214838903a2363407042558d920954ae485190537116c26142558c1e612c55b84c10d922ad455e82550e2a2b044af899f033a073455980012a2a0424511425585362acc33c8c07133e183c386984b156e2ad427c80f326222b0427884d9109e4904a9c810104aa305c1c544d9b0962adc560860f0d9253740008ab88537))) (q (ReplayFast.packedGroup 6 0x5e62fb80d282e73cac79386151e1905be54894b51cd105ae309805882d319e400e933c82cf0cbc3f54161865e00420afc1012321053e89c81f12cb65794203414b85d65a3c8ab4145863a04ac18a41438cc6175c33f85d90d71050617b91612d55016e02d9139046208d4974413988b6105a096c3cf09de1104b8583a8806b00d4ad8407b846a01ec138827882470aacbc140ff8c9a07b207ec5c304ed00261d8800881f312ac62b40f78cc60d9a07aca1909fe27ba075c21905da287a06cca39161e494c18f8af50716212c58984210afa160c7d18b0c81ab035406c85090a1629b206cca850a0e29e206ac99d132214144c740d387ae173a066c36b019710fc93e40c38afe36a2060c5eb184102dec088087049102d625c969322ad02ce33a845126e2213c36c85ad0b5e4d4a054c0e3012a057a051c3db0625027e6e1826f05bd024e14a8172810b0c84012407383960a52034c4ef07fd018e197828280b70d1405440598a9201ca02bc6c703b1015619c8dfc80970b2404f40498d62024a022c9bf13a2265cc338a04807f116c051402789f645144e54025807e015401f805b218e0364adc804b1d9a03740138045004a42d2022c05b218e012c766846f219a4d140e380b31bf1009601f812d1b82018c868802700963b3406e805b218e0364022873f0eba042c26790d3009243341e3802501d1012602d90c700963b340e380b2808b012c7668cc92b41009e01f87550e821d7c01390cd08de42d4868812d1b82018c02295a0804f1d543af802700923922022c04b1d9a037403180450216133c869404980963b3406e805b218e00fc0968dc100c6434408584cf0091009e01f8027016a015a013c06900963b3407c87590e9e1d5406e803f00b6431c06c802d2aea093405b9033010a4354abc8fef042601441e083bb216a42f4013836300b239f439185632012069c0f940b780963b3407c874f007e016c86380d9288e402445790d5076e081c41c805680b7434401f80b71c92016c792804b1d9a523402b40b7816e012c766805b1e4a037421f803f21a203040b7812d08de370485a841100c6573c39f875d0186042c266925313b5030e01f804b1d9a053460b90ac818343440258ecd00b63c9406e803f21a6053c267812d07e6370205bc43f1cdd016e090803e80ab0484792403f80b63e5402a90cd08de42d48688533218e00fc1d280b2807f015486680c31f2a434429990c701aa0f1c02881f508de42d4013805b007e012c76680f5005a1cdc027874d0f5202dc1f480c0816f3e5402d803f0186012c7668f59024e3924acb8f24807f031405b803e81873e5486880c30a624332061c05b08de42d47ca90d10a66431c6e083f508463924aed87430f6e0306aea80b3883642f202dc0b31f29012e02d8f95009602ce869852721a101c6146828b0a8d016e02d90cd0096434c29190d080b7434402d80f10096434c29294a5218d016e079813702ce392423790b521a204b4a2a8dc08097012c613804b1cde05aca524057825a3702025cf9500ae012c866405780ae346c74690ad0af2157202bc49914f501567ca804b8a624342012c0f700a241e410a80248093108c8694045818202d401fd0c708463922012cfef041e402410e90d500b60154009802503ea04840968f251b82467405f98990e861db4b0e90b508e600fc766846f1d32433201fcd1b007d010e2fa8669070a544495983d7082a49f406a83c900a100fe23585c48077150429f83ab007620542ca403b8a8615041d58390805f00fc67d846f1a0e342c0258057185a05840218045007600bc635802d0a8a150c06e80630e461d549a2814f0296012202bcd0b0a6204b46464043807600bc0218c6a808b00fc67d8023185a04b4646846f0166341a021c47f0902343c20d8cfe807700ec6468d030a66342a01dc03f19f6010c68383c31a06048463f812d185a008c0318045189e032c01d8050808b00bc63580dd029601c201dc5430a8a00bc635812118fe03740968c2d004600b403187230eea340c060803f19f6010c68383c30076015c0fa8733008a0ed468940438086340a038c0bb005e31ac01685450a864cb2021c52f1a1500fe0218d070a7e150c01f919880b3071c21d80fe809b0824a9b4043807e150c29f80431a260ec41ba4043807e150c29f83750a8a14fc02683ad074a340c67f8085199a010c646807101b21dd48e1876b1956072411f8168808700bc635804302820514024cc4f0846343a021c085199a0124627917b008501260428ccd079600bc6358049037e28fc67381ab197501262a2854101aa30b40248cbb04a21d1c0ef40498ada01643558d16807f00bc63587bf0f721dec3a48049191a00fc1d1804d075a0ec46818d13008a033c06a8c4f2a1630b2022c5450a8228fc238403f809232343dc87530f52009c0178c6b018600fc07e80d2807f009c3d480eb1a0e00bc635802d0076013c0fa803f199a08141038ce71a261ac417b403f805e31ac016803b0f52009c02781f501d6341c3dc87c30a8615041358d03008a313c0668b39007d034e0918c7e808b03ac68387b70e861ee43e18027027233fc02280d3188e30b209cc5430a820e42061c02f18d600b401d81390282050c63f8c4f19ee05e466680c3009e08140fc8ce7058232ea07fc4810ba103f605e81271859) (q (ReplayFast.packedGroup 6 0x85e72a8c391ef908567bc8e8b211d053e00d8051052a09fc17586570d1a319403d814f120207b4501414f98ca01ec34681ed132901ee337821680a3006c044801b00960bac32b868d0d0a0144b4f83470c22048c10a821d00f6053c1278d6a80f7199c36385f3055a0dfc03d8020849f0a3c1458685068e048cb4f868d029e16840e98593132a425c8418fe90fb612fc25e824e843b1a141a381232d3e199c175868d000e55fc4cb84c705b22834a53821d14090856342834702465cacb4f8667042a001cabf8045098e0b6410ec5f32ce1085610e901c80a33a2480e8051203e085410ed01b0a5e4064a5285311ebd0856382957f0429014629385251ebe529480c404b80360bac346946b22c20224025969f1d12109c0b689ab0b5658c42a689d08097006c346916101125564aab82eb0e021c14134972b009609bc02891c504e9014634695572ab2458404487010e0a012c333946b18860144346821d2aee3e8c6c285932e6109be8b0866728d633cc00382f7008a17ccabb404b8cce1b1c21184a72cde09cc02c8053009509a68b080890e0a1b1c33384a128d65564aab8e89042a33cc20d844d2f2a010c18f9651008a31949af89a91b123e5c831853120b9085634280070e1226ac4e8972f132d02264258e890025006e07f801a804f51ac839401b81121a34134899d13ae009cb9189b122f204bc137825104e2006c10a871d15990856346967f1a560bdc7d18215142647dca538a0a84e304a48bc426f811209a40139179025e1a34b3f871d1f0506be52d82eb0f26201c0d79155057a0dac316857d1d1e38ba0c3c103030d09a601382eb011209a413788c9030e040c542426f8d1a0224bed8a5b16ea24045c141af94b61a343e08a912fb62dd20c3c3271039022617580890a06009ca5740898d1a45dc3468027030e399cbb7866d03665f6c34689cd01125b8ca564187804e399c4c580ff8d1a45da013c68d033a03fc01391771315009e0c3802706521dbc29581ae81ff061c3368027033a0bac34686c703f2199cbeb831f04d2272c27d826f22ae45548f889c9096a14c42be845b0d160d9c094801b01fe34ea137c83d229a319c4e842698d1a095ebeb8251825200d20fcc3292981061e346819d2fb6061a013c19d004e26741458a18830f2674505833122ee275a013c353033a0bac32b868d030e13ec29584ff0ede3a042ff81f9038605f401341f9893a2742013c0271391061e336835305d6195c9f788630f26201c8f8857d030e47dc0dc82b8830f19b41a993ef10c6201c8aa84b522ae219495b819d0d1a199cbeb8187063e27344c589c926b62a420d7c2eb0cda06ba0e1c1c304a24a5caa6825717c5070e0e181f90f3a48b41348adb0afa3e8cc418be684d3070c0fc922d0afa1e7448085811c7a3e8c5f241f983860be45ef826105d65cbc56b81f929724ffc3d0880722ae2eecb888be30ede14ac3b141f98652257c5f141c381322a040fc8a85115622a40e185890b3d07e617c81f912be2642067cb0f16962e8c1368a6481030f2435082692682033cb2980810042014c5e4804b0af509ae194832d084909864fb81d983b22c7a128c25116cd095e5fa851f1509094657c8b6116ca24045274249852a1904009423f884a086e14a837284332cdc5768ab0842f160c2d4421387d6002c05042038652080a107c3290f4d082657d800b0d31080e19789b28403179420441fd8e2a2ca20fcc1d915020bac1938137033a0e1c733835914522a143d78807267e29f40f6c14f2d3d076604c8b61064e52e48c287ab086a2f720d7d2070ded05fe0a08a1b035e28740ec811b1a3e27c40bf84f703d905fe0d78a1d0282286c0ec85e10db6213c8a68857102e347c4f885ff247e5c74a0a8a0f135a0c8c0bf41ed942a0796230938283b313c427a89fd13c64dfc8b7949509ee04048c889d2835f050438f947314361784045860f0a2627f4278884b27aa26b432589d2828307944f1808b03b207f44e98317135a212c04581e513c607f44e98317135a07644cc828b035e3a1c0f6859b294a05b4a9f84230a2605044fe84ef119d07b60d786df0dba0764743808b03ca278c0fe89d3062e26b48ef91610da62e9437e953f03da048cb11966d23ee4a2c89c95e505b106be04581e513c607f44e98317135a07644cc828b088207e481491610da60d1c0d741f99332022c0fe89d3051607944f18441294a07e41988c61140d07f60ec8999051607944f18441063e05f44fe84ef205a0a548ef916106821b4c0d741d9933207944f18a1d0e3a0fac0ec802483f33e2c8ef8f6083cb2664988871d03ca080c145808b2c7a3a1c0b68193063e274c007969f1359079633381f90116266414593112a7e1c7437e87010bee1b1cbca8e87063e274c0fe89ad03f607920fec325096612a20fdc37d00f607cc0b184a12aee4fa4b3382e283f30a54988953f0e3a1bf438085f70d8e45840f6866503eb0df40f9c1230b9a08d401041ed9332022c14a81e5940e5a140a78a0e83bf0c9cb2741d9863e274a0aac64d055605520e5c23f14c9072623c81b2838f04044df95b102062c8a0dfd37b14fd06ae36084ef079e09844df89bb131217fc1d482272ef5069e27783cf0bfe11d20c0c51b0079034e11086c70302299c52b85f701a6168a0c0c2210d8e089c1118b4d03a2) (ReplayFast.packedGroup 6 0x2fb4080811704c22ddcb4a87330e6a1e6c179945917c2142426e898508b21c8a130cbfd28b22caa0e5c6210ce64fcc5f6811717fa2f6c2848e0282f3002c111822704420a2c2f285ff063e06cc0bc97591046453410a976b006e2d540e580150a2105e6363844102f22d1a10ac6730cea038402d8b5480171bac18f80990b762734005824e841b08342868b74841b0be414f805d015e469c50540afa842029e95e843480bb0a2c2f285f7042e197c363804317c619fc02e856303d2471c0538215015e10fc1ee927d1ace078c098880506ce119c67940af852e1874b718ae680bb085c2f2828b044e2f8c14f86c507d201045ff85fd04c210fc2258449052e186c02e8ae7104a20b48c9878122b21cb4a108c81060a59ac26884d30a76282c1068351015e38da130c3d7044e0a7c14585e50bee359c04182470efe4614a10958714162b9c0c49273228637ea10ac8251046464c3689587042a282a128c67f0bee1b1c1eb861304a207cc1b8897100b9027e28d809e8403089c14595870c0208043d142518cfe112c309805d03e507ee32f81fb1ba21b8a0fdd31f03f508ee2fe95f909c507ee0fd82170476004c1458281180a2b8c1948c0110ba21a491d85b503b22bb450241d98652459c28181d90dee451433a8bc4847707ec14f827f04760c9c0ce843c847707ec13f867f052a085c32f823b180a28140fc82e526921ad457692b4847707ec10b824f04762344bfd8ba90b9213bc97c8be2849f27741f58a0a84770a5411d844117520624050423ba3be446a0fdc21704761794145838b263e2d1c5ba84410b7617fc30d89cd10464534bb581fa84774c7c5b74217842e53dc11d821d16961c54127421d8e2a0872127c1c908f20a041dc423b8e2a497a10bc71505f2085c6e89262843b212c1c54217844e0be438a86790cbe4c7c8dc832319021e943f881e717461c5443e895f275e2f1498d826083cf1c541ce828b23be004a0d1c1a7263e58e4050409f8cfe03c40c484c52ce60a54a0b816d0346027c02e83e480a3071495b8785279651042be805083c70aac0b1823b073644e209cc65f0271017e02f8572834b0a7c19a8300807b04a401e41558be609442d3414f8bc604b207fc3490c225a7c12281a52ce255dc0f39347098d006e00d895f0cae055433682eb01fe0a7c19494d90f1e0ad207fc1550cda053c00d86c703c603fc52784fb0cce08744319763247e085c0d9421d85d6195c3468793100e45546eb817b053a0ad20f1c1552ede19b400d975b0366078c0d794ac83c7006c0a781552eb65dbc0d981cb05d6195c0f18a890c06085e57680e083c7006c0a781552eb65dbc0d981cb0afa3e8c070923f10c6201c8ab81e303122d4a0f1c01b2eb605541758fa301c2053c0e5923f10c6201c8ab886124521e4c32b81e303f706245aa41e38cce1b1c8fb92b303720acc319829d2f7605ec0a541cb831215ba0d7c57d0b02078a0aac68d2fb605520bdc68b10190556175814f0d1a1b1c0e1866722ee0e7c0aa8633053a0a7c0fd836716a2116c5458b5f260612e40d787ec82ab085c29f868d073e45dc0a781c305d6006c32b815516a2296c31a86e7294e072a0aac2170a7e0e7c346814f0386006c32b821d02aa29ac31a8a7908b61ca20aac21d042e14fc346839f029e070c175801b02f60cc491681c50bd63a3c4048155044e15f43ca87851cd2093c12f805b0c85093e4a383f50bf615d41058f4f1fca068c720421d842e087454b89010b69087617586570f224cfa10bc68d073e45dc0a781c305d6006c32b809916ea2ea4b978ae7042a010431a8189178d08565768ae682f719ac1758e8f10121e5c1b588491a8e05ea0fdc29f0d12296c5ba94a701c1072e0d980e100b62d7a0aac6c30cae19c42288d60829f006c088868d0e3a1be20a5c0a116a101467d181b2804f124c0e7401b8036009c028807b8a320632022cd631495009e0a5868d00360114028801d05d6067403d84b9063e009c7c6414b808a1a3402882eb033a01ec8ab88490e5e129400d801d0972140433884290882039421f86c7149617dcb4e860f24fa0dac48e80990cca4c7c6308131072a052c1ac8fc5036609fc19186fd03f501ee03d817d008a067417580510036195c0a78a4d053e0c9c1c38359144e1ec43d787ad102e201c8c996d105fe29c411085b10b720d1c94e414f80f6011402888c912022d544058c6080f701140ce82eb00a2006c32b814f0396232414585e502aa01ec34080e0839729b40c38a4c82ab067432b88c90516179448080e516a601ec5aa87b10f5e1eb427e80e1102e201c91486092fca15f48f886190c3a0af431585b70a5e13520a7d54d00350396145835e81a31824bf240b5868e07ca028c0450d1a0394028814f09fa02d422d801b0b22067417586670d8e1464ae482c521323dfc27795e1302a4da4a5280d1203e3f9c6b381cb1b75039605a801b0b22143c0aa40b58036612c00d954d008a1a34028814f09fa067452a8b59122a244c25c8671016a455c0a5842909de20f414482870f8e4a44a1a80e5074e1f5a0a7c36d038501460ce82eb1192061c53f404b86f64f7a022c04b00360bac333805104fe0a54369814f0d0a212c1a3972b043a048c0228217055a376c8de8214829f014400d86d300960bac0a78c611d0e085c10a804323bd))))) (q (q (q (ReplayFast.packedGroup 6 0xd34009871d0092003481281a914c22194b5c4049949a262c27f819d25c5011602486eb008901260be801b0092296c52b87150a264c8a024c28b0c264514274817d00360f84048821d00a2275c3d8819d109a039419182e50cfe048c024805918c2074c5ba81c52bce1b4c7a340498cfe197c98f86b70d6a03cc0244059803605f42748091043a45144eb83e10c26014433f87b1109a0c8c0ce80e505ca048c0a4865f0d8e1b7c1b8815300b213841b381e301c25a140aa8b748123612c5c24051902e4adc0be821d02560384312805116e90116309914509d20f8402285e5051605f400d85bb0282272432f84ff0cea00dc21f8441014217dcbca811d1b250116309914509d205f400d8a5713160cbc02280e1012215fc0aa8098812319fca0c838901221032022c01b1f4615f40b28a57149a189427f976b0132319462488650cba10fc22092b729ce01120b2c28b0bca330c6d488230cea45340b389c8825705f452d828b245617f45ba97592fa217cc630843f02965c3408ec12b02a50246326890d22720f8427582ab01220da41b584e509ee0454080914502fa04244328861102e464c08e933714aa038414c837f0142391404c411d8c9a24341f084e509ee13ac062810910c2464c43292b7020213a40be8a91266e04740aa8b6e823b193448683e109d6031427481550099042637d94150b6903ee10189c5064e2c12062c1292fad030e38e93068177159c155830a813b19cc061406b8cbe022a030c00b063e018404381b315da01aa043c28b293e17942ff822710fe10841f5944d2996593c033858d06ae1d141ad406b8b760a2c2f28fa30afa10846d4867524c22722030c31f0b76002c14585e5065206cc57689b31f4615f467694b12795003600586eb049a0e2c006871b00c20c7c043824d07161bac38e867b0b76385c19685e501f6505427d809d23ea5a8c22084450f62205c035858d198502761c586eb0e3a0a5414581930dd6505427b852702da40e4262834d09d215ba043c24d07161bac38e867b04460cb42ff9583289a208c71a975901f63a12030c24d07161bac38d86df0016385c196808701c20fac0304087849a0e2c375986280c3002c210964f03fe35da006c00d00c101ae11185ff0d821e2cbbd880f23b601ac04e874d0e961ddc90283d4801b002c0438cc30b1616342ff9759049a0e2c375871d0446385c196828b0d82031415b800d10ca218c4308869023a1e143c5977b0b8e464c397964d101e476cb7880bb00d6060c07085d5089e04240de81e1162e1dcc3bb84ff0cea1c9c3a6835d01390426126838b0dd61c7432f87132f2a0282006c223065a17fc8ff94150212003208ec5ff1c2e0cb4145886510c221a43c2878b23261cbcb7881830a9a0382062c087198615f49e780c4821351342968e34818b09341c586eb0e3a19fc0438cc30afa002c14a8223065a0a2c06280fb23fe18b433a8e0f0c1647349d195e70f460bfc57b40fb865a1794432860b11450316126838b0dd61c7433f832d0bca031443288a30b86169a062c087198615f4126838b0dd61c740058295065a0a2ca0a84f71c1e5bfc0f491cd049607bcaf388b102ca047401040878dd6002c70b832d0bfe20944118781229a560cb2691ff282a19d427b800d07c622c40be8af6801b03840b3800c80c31bac12681788017013400586eb0e360092026c00b051617942ff86eb009a0ca4113887f0842560c1f5944d29960d6c1ab8823004a019c05e80fb2eb21c7432f80232f2a021c4938982809b002c026972b02fa492414a84db00160a2c375902f0a9a1482026c04d051617fc2dd97d1139a208c40b914d2ed62d54ba18b61079e13bc1d4404d80161bac012871d0cbe5e540508b47047216ec4ee400b832a013414585e50bfe0644005887f0842560c1f5944d2996008c2be882306ae0d6c0338fa32eb206d406280fb010e0ed43a18e7128c201844ac852d1021002e084800b03220d1418f8195009a0a2c2f285ff15f6062410a801b16aa47fc5b884ff10ca19fc0fd8cf1006e1e1436f82e5087e1104b358123168e020c17041918212002c18f8137032a013414585e50dd60e2c36e871d04121a340e58907121206cc0fc8b550cea5dac27f914b1b5239940c8803710ca218c17482e70342110ca9b85350f16171c393856523b657f424641f980160c7c1c586dd0dd61c7410481cb0366065414585ff2e862d8427d971d19e22194172881719a20f920e5c28b084207e410981998afa0b941f241098dd605e419081090466492c2dd8a08832b0424197832d032a0c8450491f915c906561968329009a0a2c2f2800b063e2bec0d9801b042a2dc40fd86df03122d54bb584ff10ca00dc3c2843f088259ac72e8b46821316ec36786eb021205e638d838a8213042436785ff06424fcc5f68117001a45cc4fb41098d9e0c84087924d06764fcc11b838b06321c7a026c1790642088c11081950212492c02689a6832b05e4110924b009a2822084c221249601344dd9459109e4fcc5f6914d022e003426d9288809b05e4190832f02f2089411482230b7e0a2c2f285ff03962b94a8a8aab11962334084839704f653eca5f92d7032a066402641cb8bfe0cbc0e591fd10ca205c2f2828b10d21cbc1ab81b506b606640ca8da92eb20ed43c288b510c249fc914881327e6) (q (ReplayFast.packedGroup 6 0x5384030402d802e01b405b9167005a17fc3018607137e2ccc5768aac816f1bac04c8209165900b6194867509fe1bdc4309193245211442d986c110c62194409881722ce04ac41a81350606054cbb684d107a2041c15282a70b8e21a43978e77005a4c0c433872d0f0a4adc05b818307f6154439187b90f8a1d540749291091e12dc9fd95f1072102de1e88451005a23b452185510e46602439f8755016e03a40e083992521054e63297c9148504d62df82fc82570ca433a862707ee0c3417f96290132290c4c48a2104425c14520921d28060272036c06d02170024591406d88ee00241098a3c802f19d427f86c10012005c17c829f06520fc4a6c85bd0dee58a440b87ab10c2464c1808c01190202641fd85b900da08b432e8c591c22114422a88ab0e461c943b08a7f0216067421584a5051e0a341748733023b110c2c58616802f13fc00b80a5063e45242e5811d08a24c0c3f886ed10a5047618f86eb08ee0024b9586410239029633a84ff0012029452785f116ca11041458036814b13fc0048451079e4c0c27791a50fe24d4c429860304d6018e0708aed092d005e23b80a102ea11dc050812b08a2006c33a84ff0d82197c9a1850d0292197429f8017014a04d433f80630fc2219439e848900665d8c37b829d01c6074419193e880c7052452a85f700361b1c95b878515d659342be81d11f4600cc421829d06ce0f5c0b5861300c60dc209ac5f7003613fc63285ff2f421a6c4328389256e205c09a80e102a644e40e84153886e4b8a09ac65d01cf006406695f0814b11440a4801b0cea13fc36084b50a5e14c40528d2510ca218c95b88170f26316414e80e718ca4b8c00c86170c9e0742073c65d0d8e29545758143038a15f4a4e82e50571029632f85f70dd61b1c2ff86030c0e16d40e880a50cfe015c0b5816306ce018e1188052802f11dc050812b08a214340a485f70b4e006c33a84ff0dd64dc440180170bfe180c3038aeb0b6a5b8c0e8401789fe19d42288135005a4dc440186c11a4a4d4c41888630b5e0f341e883d301ce018c2ab8c590546005a0a4c099009a2dba073c5f7087e039a09ac7dd0b8e48a443188290b6e3492095c5f70012070c28685a7149e2d845b2800d2d0a018603080e0824f0c7c43685cb023b00248f49339123d00c60808a8c805b00c4016848e802f0a8400b40fd93e2006c4db40fb970e54fc5d240f580160262072c1110175031631382a7230e1a5407488a70eb102f657b801b16b50246582801b170901ce14a8cf280df2f5c00d8b1c80bf1b1c0398347150e416c3828012809f06bc57d4049909628ba01ac6790e2a197c1368216803f05044bc4009b096007c274817d001228dc4d98b050b762bfa00fc01f309613a48a2800914762624524850b006a03140808a430ace0a74076401fb096007a022d69f1559007e274817d228a002400f8213044e03ec4e2884d0f5a464c048973c803f13a412b8009167a002427489bf0a0613a433f8009228a26fc1938227163219d437b886123260bfc14e840c80130114274817d228a02f4024800913a2286407a89ef132e125c2004009817a01242748155017a01248a2817d09d201140278327003e002454e8a730a0619d437b8861006a464c08081a4801357840ea8193064e0a7c11382ff0f4621748c292b70f0a21a43d580fd094a0d6c0e297890f3a2a4473482e705d20a241d882af0012570470e404f8cbe29545c1891512262d648ad8b6f092e067433a86f710ca219c434867f256e1cb43978aeb15220d641ad857d040e0ec417282e905121ae402784b50fb214e429e83ef088d007e05e8049228a05f402283e1053e0c9c00f847b0bee017c11382ff0f46217495b878510d205bc07e405f817a197cbca85f7009201141f0806f0c2604a40a9401f864e02f4024914502fa13a4022801f01ca017c093803481cb0c9c14f834d1c520bfc3d1885d256e1e1443480fd00de0cc45488e6907ea3e7a037ca9d145e140c276405f81ca184c26486df00bd007e193829f0442007c17f87a310ba4adc3c2886901fa01bc54e8a730a064faa07ec1d9180901be1988a911cd207141fa8f4e80bf039405e8049228a0114363806f026a1a74355838f0202045498e805f266e13dc2da885d10d21bec54e890b1809039605e86e5025202f402484e9006902f60228051803625e2022d84b09d245140228051017a2674113801b02820a7c01a8155020205dc505405189d245140228051017a0a7c00d8327033a02bc5508a790a0200d408083010f4a46143b387ab0ace05741ad809504fe039407e82cd094d03964059148817b0a7c2ff821301ca140c05e40e5853e263c27f80911bbd0146022914509d205f4c25805104260394215898f130e13fc27640e5853e36646af84ff017b03b4048c1010069016638e801280a30a54b39834d2e1e409402894c10bca52e411382e90f4646143c2878b0f56091c1ad80bd032603cc0948ea323c23c34a2d91db136101464ce8a35033a12a2024c715275d01168a284e902fa006c022829503660a14024801300a2296c38a8a5680a305f42749145008a012400d85e5012205f40d98285052a004c028871513ae0d340c5902480a305f40d98285052a004c38a89d7069a062c0ce8f6323ea04c421f84411b26052a024c1b30c020a1414a86eb065a) (ReplayFast.packedGroup 6 0x477c3fb926712be0222018c031033a005c02f80619626073459e405f88ee022c030871508d24c6c277805f063e1fcc5218aff10ba018e11387308063005c01884ef162601860458a3903ce2c3a018c01700c24c6c92087f70061018623b8061162500c623b803100c3022c38a971f00bf00748934031802e13e458997c3167900be0118003005e12e4338801708a213e402f931b09de1fb43f992410b8e201c42e87f7286a12249ba92e10072038c0c981a100c20c7cb8f8a4911f22c144e28227018a0bfc1868305064600c455840618d1a5c7cbeb405f961e00be25c868d002e13e423b8e5b00ee2c4c06c801d005e0c8c382905b052a477c1a586d301f500be03b895f136a06745b1832706562bd4b958aa680571b442c740238086000c00b80231662018c59684b90ce21a3404c85f709f211dc363828b003a00ac41385c7100e50d41c4802f01f2168434882bd225a44a482e865105ca1c04a9f86fd052a381c0f9402f8d1a5c9c9af96790792166cb1e402b81320a2c632868d0bee5a5459583d712be26ec0ce805f03da2aac1958b62804717dc1f48003002e008c632802b0ce212e41f6891d108a20f41b588170f8e50d41d28363005e0e443e287bb2ba900be0658018805717dc00186c700d6022c03197950a1a2c14017857d0afe2cdc33d84c300ea182c02b81d7036215cc1cd802b2e2e2ac40b580208057208c3c4802b2e0500be00180631492022c2868b05044e0a2c03597950bee11dc363867f00da10fc017806107ba189c6b3927d015e04c41bd9233138a058c576836f00e501b60018a490a1a2c14113828b0bee0fa400b84f90c3a209441187810f121b441eb966b138a020cadf8413082a36dc224837b15620d1412840618bee0024363843f07ba0f5c6b3927d1bf604c41bd829502c60dbc679402f949217dc21f8d6724fa020c1b58247258a154a011c0030046018c59e40238006005c59e8a4309f212e432a86710d1a17dc4af89bf033a008c07c8691108a211c95b872d2d6e033429e402392be26fc0ce88ef11da12e433883e908a213e4011878b005e2a1c556832b00c21a548c382ef05e215f4b9396a50712075ca1a82590b8e025c3fd93a90a7901860ce87b5109100be34681ec804712e433887e1108a394c24340178012005c01185f7005e2c7c51e8b2900c62c8c145806080c701aca7a808a80c319c425c83ed0b122474422836b102e37a493e402f8012070c28693430e2a2fc45428be316d65a143ce922d00c62faa011c0170012008c01781c30e2a2fc45428b9f17c63194b428beb0cf6018441388250f821e049e5964d00c715f47d18ade80c32fac220828b24125c5c2be970100e9013e3c2881725d616e4be8402f804600240fe801700122c7c51e8b0901162c8c14583ed0b12211440b920880470024011802d90960922011c01700122ca40048be3173e2a140e28bf108820a2c00991df25b63fda00bc5f3002e008c016802f0dd20a7c33285f30012013c38a8a81173a25e418b80af15b627f457680fe809f0a7c33285f300121b1c5428b9f17e20c5c0578adf140200ee1a2803782d6248c2b0965906fe0082017c2f90cca153c0049795260e00bc5428bf500ba2fc2017c66506fa0a7c2f980090d8e1c545408979015e08044fe8adb06961844342824515da39fc0f9402d8046002498f81fd0115008e2f986e90972006c00b86650be600240118a3d1652089c591828b0d0a4acc2be802d0f62211421a82bd13720b941a48385234654446d3402d8f0a205cb35861d0106392a011c01b002e00244598b0916461a14011857d0b06034459040238012006c51e8b23044e008c40391870c4e02bc4af89b880470a2c3c1882711b25fdc9044017802e094c00d800915f1005e00b80090046094c5b3402384a600245b58b450e2a11e412440178cca0024983825316ce1c545b540038006005c23b82530086029405040178006005c23b867509fe0ca437b88612452114498180430141005e001867509fe0ca437b88612326005c0368c0100122a0453f8865102e11dc2f98043014252f42be91f7041632042dc97d1051e19943e985bf08820ff445588a9266e21a43978d4f14523c0453e858504fa01c200bc0030dd60952001c02d002e13fc04584b900065f8407a4003802e00b404584ff097219d494b802f0012042c22880230006121c98183890fe200ec429402f8c4e195404c8afb0652089ca2186f68007005c0169297011619d427f80090046000c0ce937722ce218c51b8afb100e39948c381af0849008e3e387e3107a214c01791868007114425c867509fe0024a1a848909160e2401d86f710a6219443188690e5a4adc3c288070e5e461c34a848300460bbc01b853d018e000a01dc32904d600bc20c8e20806f462c37b402f8652013c13540038756221400180e90eb21ce49dd88992ea2239a001c0032751008e17882ef07561b040d0835106aa1bdc43180230eb203a406f803b1069008e39c93bb0046090444c402d802e19d427f8477001200b418f850d0142054c01b8a43164600bc1e78e4d2e562ab201bc67509fe0024bb5844110c200dc914828b263628f2016c0170cea13fc004802d00c25dacbb186f7247e018c212406190c248a443288170cbe13fc23b8009146e2be457d845126060284bca8aff001a))) (q (ReplayFast.packedGroup 6 0x2dac5c185e5051601045ba963716a200bc53083cf09de03841fc85fd0faa20b4be8402b800600ac01a887d00f615344bc801b15fd00d601a87152622497c0f38b58806b553405e402b800600ac01a895f0012011407e80a7044e1cc4a10829f162901164bc801b163100d628c80030056257c01a801b031a26fc0e3819d16ae011201ac591053a25e4057806c80571c5423497fb0b864c840158df5007900ae33386790e2a46e4191931103ce00d458c401f879e08ea008c2270652336400886332885002e0058003003e1bac8bb80090e3a25e4988931f0036036458c8b2315fe13bc27d81ab0a36451a00fc6eb0012007c58c8bbd090a00ac5ac831f2eb61434290847b09de433a015c6eb041e13b48b385b515a62bb44f7401f8cce1bac00486c71036131414e935906d6007c18f802b070a29842da8049041e0ca45918463161d01265b28aff169613ec91f8cdd09de17c41e784fb0d821504301923f10ca21843e98819245208f4822930280570c7c33384c526b20dac363881b053a00ac57f81490083071432e8f30805704cc33384c526b20dac363881b053a116c375822706520bfc3d1885d256e21a491d85b5005617dc02582ab031e0b8402081b724d617ec2028235155a2a445714041801213dc08684ae8057199c26293590cfa0e841b2918f01e200f200fc667098a4d64363881b053a19f422d86eb18c25e548a483a11b960d942e1918f09ee04e400f822706520bfc42e886902120b442bd401f80122d9457f8149169607142778fec8017002c001802b0cce0a2c2f286eb00121b1c2dd80410036007c02489cb1392116c33e881b098a30548c0836b025a271c2fb963d061e00f4097845307b901261298139001a5cac4d14041936626dc01bc13922ed002e001975b0bfe0024005802b15f22bdc1458037079e5f4427784ac806f5d6c3758af5262200c438e402b80560ca4043804c8057089c2ff958308421dfc2be802a801717fc01b82272b060ca4210964f0efe15f4015800a806f5d6c00d86eb0cce00dcbeb871d16b60054988931f0d1600ee07883a0806f1bac004803116a600dc0d1800d15da06ca01bc00916a60a2c2f280e10ce65a1428a81490086097a018c51b021900ae1c691f680470a2c113823a803313f40154017a2ee0242001c0230006005c018803700824c6c31c87ef102e006404c8c0508820a2cbac9717241217f4573857d1f462ffa00cc003002e010498d92410fee1fbc40b80310c7213bc1f4802309f200ec54e921500325c5c933805f152d00ee00b86c3263611443f78785006e5934024803b2e562bc2024c28b009d010600180230062006c0209165177101060018023006200dc23b865f00824c1c5d48a6b08f6497cb42814b00922eba020c003004600c401b847700822ea4535847b05165a145d78049024e2d42024c79d245a5b8c56740418cbe000c0118031006e005c22886c30d8e17dc286979500763194024865d0082296cb4280e10cf601840d98fa302d6015c35581e300a6050a030c50d14b6197cbca964d0f0e13044178d4c80a71b1c0b5894500a5012610680988083008c0018031006e005c36184510a1a197cbca803b18ca010402485f70d8e015c110806100d659ca025c3d90095018633d85f70d8e015c30580610f46018c51a806b9f4605ac11886ab03c6014c0a14063864a2f0a030d5870e62017e2ce8a348093000c00b8023006200dc32f97950d861144286803b053e017c1064041853e1144361804100922a5c5ff805f9cc620cc3c140498bee19dcb54873b104e200c024968504190126073809880772a745c18c05053e1e74113922d0a7e1974578857d1f46303c33b96a90e761e0c3d0878f25d652e41a78e8e806f010c01b804908ee11ec01d825316a100ee6308a6b053e02bc4f386650be61b1c100803b159d012600d86650092153c98391b114d60c7c0fd404981862ee201bc5f304ce005c1e784ef0c724c6c3f78049153a1fcc42e86650be61b1c1298b832b0e018ca5c8af114320c8c01b40498f0a1f4c220928d07f216e42fd85fd06d6189454b838d2e3500c602f8715263e000c00b802300be1c5492f847700620184035931b0fde1fb43f992b70f0a1e4c42e86790e2a01c42be92bf05ca01cc0248a5480e719740e2964d259a0722038d3cb15d60126ac3804880d7000c00b84770046017c030931b24821fdc01887ef102e17a4277871509f20874220971724ce257c31740618cbe1c54983867924a646e418f8323019e007403b839d1b9e004a02fc003002e008c03580710c1e257caa6801b12f205040ce8477003a1b1c06980610bee017c52b86671c0e003c0c38a3105ca1a1405a405f803625e40a0819d00e6017c5b84073803625e4145814100125a140ef92eb01c21e140f687b1072a1092038c023003625e40018071002d01ae00d897900d601c60e6819d00db257c00f406b803625e4129801b0d8e183c4af8141000201865338b4d00bf0a7c0574031842e0262017c70b16a1008e0178023000600c425a805f00d61b1c0458061167a11a438a9373086610c4374931f194654142e185c90b96477c201812901010186045801703ce0a2c2f280611626145c0ce931b138a1fbc40b97d12e2e17f410c405f802e13e40458a4914721c549b9931b09de290c65192410882) (q (ReplayFast.packedGroup 6 0x13c497087f9245249fc2d2404798162d140238c0b168a257c4e3805309e25724191819d00a6194c57a82eb2e9103ae0758b4a808f2d340238b4a81d703ac4af89c681d7014c57a945910b61cbc0238b4501da15f433c819d072a06ccbbc801d0cc603aa023c1850cc6014c07a84f10cf22bd432d9459109e216442d92410e5a1cbc4af89c7033a13f41ca926703665a7c28c825f008e20a42db808d0d7215f4a7d8a4a811b10fc17286ad01e60d641af8151029a185404695c11d2103d633c8053030a257cbc289c70646067452982e515ea5d1ca2c40ed969261840d940eb80561aca034cb29150a01a4074c029001501a603480e910ae205c3c285ef0cb6026c56f964d04862f8c0dc8bf101d6255c330857d08ca157c08c8467293a280417296d681d701a45f88a8505162fd405c85e707162fb45f540e9a33e01a2073c0c30771037e23c8b4a81b305c415d861501b2037c6ff814d0119037e0ab81511cf1036615d81710c2a04ec0b94003800603aa06bc0030aed034e001821081a3000c73940cf800611b2066c00313b5032e00197d2818b000c75b40c380064bea05fc003112102f6001888e8173000c38f40b780061c5a05ac00315b9029e00189f2814b000c4d740a180062a7a04fc0031435025e0018b5c8127000c5814091800627fa045c00316d102260018b3a810f000c50f408580062752041c003142102060018a1680f7000c579407980062f4a03bc003180501d60018aee80e7000c60c407180062a8a037c003117901b600188ba80d7000c5c0406980062fda031c00317dd0186001832080bf000c4e1405d80062c9a02dc003148d01660018bb280af000c4f2405380062d3a028c0031465013e0018a82809b000c53b404b8006266a024c00314b101160018a948083000c54d403d8006282201dc00316e500de1038035817e4aaa017c529083e1772015d84b0053000c38d401fa152429429790a680370aa419c82dc802f196c1968e028017000c042400980061c6c04940038006002400589790036290a001c01710fa000a004c00300f6005a001c003001629cc001800b005e000c0058017003a007c4c7819d001229b438a84330ed2212c172833d047e061c51d401f802e000c005975b149a29cc00f8a750e2a10b49a18a2704be0c5c51d401f8006002c01540178016000c0048017003e29b401a868d0cbe29cc0149795014213bc05c8069131e0ca4bad8a4c8053000c00f800b063e293400b8329147600d453985ff001229b42e08861232632042d88221151e0a7c6ef8105020e0fc440b8813256e1a34034825f10c6459c4c784ed144e1b041a2929d14e219cc01b80990cba31642bf921d08ae00a42aa40378cfe0e146ed8dab024500d6001800b003e00be53a802b803628ea00fc00b002e007c01584fb005e00d40459167133213b40c48a30806b1b1c00d866d0cce05ec14e9167288a00ec4c4402f803e002c01b8a57003628da015c01f00160024540801b1479007e00b800b001200ac00f975b149e28f400580090652146c017923b07c629f2017c00b001221848c99587031228a2015c017003e002c015865f098a143427d80090d8e206c9ac829d06d60e1404c802f146e295432e8c65007a00d4401914d282a0624135403d80121e543c792b7229a57c4a0a80e100b609aa017c6c710360a7427d8329036e00bc1f892b70d8e206c14e81b70132197c262935906d63194a0a88630f2600d401dc189144100d632e82b50332154a015c4fb001600ac51c8139149613b40c48a24805713ec005975b0056290c52a84ed005f0624517402b8cfa197c0d384c50075007e00b800b00121b1c00f80d71322206c09c81010a060a7452780ed14fd007e33e865f002e1b1c27d801f2f2a131401e812f08b6206c0558ba5039e0afc6e781ac803f002c32f868d002e131409c935906d6007c4c6814f132d007e197916714aa01a452540178016000c53c8a4900362a8409c8a5b002e08ac51a81891492006c5508a9d0272296c0048a85133a040c0ce84a309fa29acb1e812f025200f478140178cce292400d8aa1098a4d641b5813914b61b1c0048a85002e29acb1e812f003e267401e83270536056a00fca4900362a8409c8a5b098a0024542866726b20dac00b8a6b0702012200bca9d0d8618e41e784ef08820c5c25183f9146a26743e795f900b62a5a005c003001600ac00b802f003e5f5c01a828b002a1c7402c812f262201e201acb3d002e00bc028801f88b6199c00486c7098a206c9ac829d06d6007c59e8bf100823014b1b8383176a0f3c277881f0092286200fc28b0cce1314363881b053a19f422d82270d8a0024057801f1652271401a85f72c7a04bc09481330302114cb4e40358516179458983cf047653bc59b401f8d8e206c14e80af0516179433384c526b20dac11386c5008200d40228667098a4d641c1800914c2007c0248a00803f01244f3801f1425012633384c5013e4d62022c67d098a00ec127403585f2002402e963c805f005c0048bc100de2c745ea802f2c7a010c106879d245a5a1456a857d1f462f3a017cbd505160a7c05789f50bca089c362825f079e0c5c11d8ad515da2f3a00bc009002e2f045af9177063e14345ea825f051613bc2209200802f005c004845b0cce1b1c262881b26b20a741b58139160a) (ReplayFast.packedGroup 6 0x1ac02c80630196039404083270206067477c812f1e3d03960728041098a116c020851d01e25a42072c08900d60104039802906520094262812f19b5032e065808100ea01dc020851b21560494262815a80eb0224035804106520c94039971100e9032e044806b064e067409481211f09022602980cb02020224040819d00e600a41978025024a4eca065c0530225022611c804080f34fcc073407780b201dc065807280ef0164031895f09fa020202cd1450083039402c80630082044404040418082140403c4059808201e42828507021201ca020c11500d603940808079023a018c08680730d92257c3078081064e022499b87a50fe254241e780590a9617d4020890b00ed043608e8063022a01ac072810100f20ca4bdf810c823b01e4c2580730cea045403580e50222020419381011b4a010208ac0e5022a045c0314115822a02040298073065e01e428384cd0052148487783390011045608780e581ca018c08a80730d0a047405c974a823b039405d806281cb0454039895f022a01cc040811d0172048c08180e500d5048e040819d00f213e4228811500e6014c0358089064e0a7c18387ad06b6048c0308f1e82470d1c061411d822a01cc42580e6822b1bac0748113a7e60022086c82b008104264af8080820f0aa420640f388ee600c2b440c5a82a4fbc4bc40bd832e2fc427e8a18805700acc0f40878046021a009c0b900250196025976f00bd008e0798023018a019440b8081014a1804be880570bea02f43c2804b12ae15f4b0d81b9288103ce01180650f0a029401e804b2c9a017a05ec0230172039a032c7a3004602940298065010902de14d80b880cb561c02f4023ad3e146442580b900a6021404080b700ae1104b4f84f7068e178c05e80bf014e041c0cf85130122033422883cf263647243f792410fa61fdc1fc8537075e008c041803781e6126a011d31b0fde205c1e786c50bc615042fe8023286e019401b97d0820f020405380b700ae5a7c0e685130121008e36285e3004502de029808500be184404086c90002012c01e828b2d0a2b84b718082815b03d414940a993462fb44f64099805a612c04c80b70152045c00540a9ab6246246da4099805a612c01480ac80d317b427a85f8805b00b406a819d00d213c427e80fb01ea1fe443092e10a7612d40b08029004a10fc52d842f2a7a328a034c0d5005a01a404c886124fe29fca2c8a3c8133059c53f408d90b621a48cb402d8152035401684fd09e2067407d80ab0e5e03d43fc882525c214ec02984b51bae0ecc526889f0cf2198c2288263007200c452a85e1189a048c42b884f256e490402184d509ae02642db83d10cb2045408990f5011a5b242a940ab8fe6216c15840a9805a0354085810d09fa13c40ce80fb14aa17840848c4d289600c4427843f0eca183c28c95c907ae041c05583230151043618d810b80a602e400540d5823a26643298997307e2154403810d131a042c4c780d5133a1b241f680990c1e000208ec10d131a047496c8043013104764cb80d5133a00b442792410216263c278882907a216dc2df810d131a010c04c865909f2216439680392a724ee4307885b0e5e215c40b878b256e198c438886f02260454091811d21ea1c9caf88de50e9226542be942906f25a2417280f303ae049c30a835704ba0c8c24d8986824f03544ce802d2482042c4c784f1105216dc13d81f11abd048e0d084450a75045632c828d0b1a50fa089c01d0cb2198c33c978514a61acc19182e50afa48d430b8553051a0a3c1d690f4821b042c4c780d5133a35ec016410b932e03544ce860f0a3203544ce887110de5a7ca83898704b6262a06ac0d5024e2634085810d132213cc08a8123132a19cc44e96871315042e375811302162642089c4fb0225049e06a9145132213ec0218112824703549e7857d0b32265c2b88998822b17fc4cb411381aa4ee408986070c06261c930899482270354ad38113133103560868991131e1bac06a84f10165044e086899106c20c6c4c5410d8dd6042e4ce8029132e042c27b84ff03ca263a085c5ff0bc2569c4cc80ad8cfe11743318491001500b6c25800480430c94b20400592be001400fc0b90059001651e865b0216216c397884f230a215c4098991033a1a143648a7f005a0e545148611068e5a7c3318185000a0c440a18a4f00c20a741938f8505fe5784c0a822104f2108c00f40058c9a18ec53f817b007e117c53681d703e207ac0108a7d046a02b433b85fd04f215ac6e783890009042ec1f8a7e821313f427884d8820f146421c4105892e2e0a07fc32b036503f640988172daa5a540eb827f25c903ee27882d481f308ac19986070de903d6914927f056103ae5b2829f1645014e02980b927ad039619e81da81631aa42504053867a076c029810f063603ca029cbfb27ae1ab419e868505ea076c15482e3022608bc094977c808f04fc0584031969603ac07a80e5168a011c018825e808f011c5a8867500a62bd432d85ff0bc21414a8040f5938e011c5a8805315ea196c28181f71c0503ae029804716a22d34336865301ea03ac5a240f581ea13a44e340f5969a014c329804716a20f84281922110c6201c8a295c304be04548c3857d0b0608bc07040eb89f613c4691404780a6257c4e3804704be03ac5a68653097203b4c258b4481db)))) (q (q (ReplayFast.packedGroup 6 0x205c8c9872f09be060c042400d804600240438091014e008c006801100ae000c01f808500d2001201fc00527e6040465740118cc6012c00680a70122021c00883cf182202149a98323065a1194301803f014a07c4041400d819a0034021803c801b01cc04280210a9e021c053809100ea020c5f680a5001a001203ac8e910ca205ca70800480e7029c04386750046000c19486f700d721848c9805f010e30040104069810e17fc05386752f4211449a9937110c616bc4118d6d00be2f3401e4063aed2002a009c23900a601a4031801280d3014c03d806300a60022031c053000a17842ff8029071628841f38a2680b30014061828b013101563828137205e3a8466f81592b89010627889b88073177c04e401189de0042019c24d0435008606a804a803f028c95740058066008400f8137000a010401c83230656015432d8059170606cc34280df2d3e020402184f710b213c40ce8b6f0e5a14e429d84b5087e295403081c517423fb4af095051b4d016600f8137065600cc010805315e201d499c8125003e0014020802909e24c5a02ac02100a900e601980210072015657f8053167900e60198021000a010401c8b83005213c403540398082196c040885b0e5e21643968033003e001401c847700aa13f40ce92e106b20d6c29d82e905ce0bac06383b300a6244c48a87e680ab010427880048073014c020865b003e0014489891516b213c427e80f5033a03b413187ad0ff20d641ad853b096e12ec17380c70fad00ce00f800501f60102010c01f000a1424020832f24d2007c010832f000a142402091670062010c5b792d91a52213c070914d27864a0444340218066218493f8041000a007c28492030072010496c805500b2181c00f80050a1204dc266802080ab010400f80050a1204dc2668bed00aa180c010c02100590166564804315c501565d5804317f100e631080808067007c002850900824f0c1979281018a0c6c04d8ad28027046414a96730025008602085ef2a02030432d80ca803f007c010980d0042007c11c80e88043007c00284cd004213dc05e86c900c65722010c041000a13c400f80ab10ba008419180ad14320cf41a384948043010400280f510c2001402095c914320d8491f971d13a228345f689aa803f007c4f7802113a2010400284cd1af627840218059137d008600f89ef0082001427884f900a602cc50c401f92be00142668485008213c400f8bd506c202b45ac832d021e390a00fc005008235ec00284cd090a0104278801f0cb202cc5da80431809007e0148005008213c48b58bb500861b5c42792412a72007c5c180d730ae0cfc4918ffa803f0104002916b0dae215401484510d7e10bc1a28aed21da16d417d96a8800b001400f97430d160084af7850f0d9602dcac44021804200e40198069170601040148055081501a6020832f00520674281808d0e5e0d6402ac2e505d64b9c4bc403380822cf457f80331a120f7c42780bb019500e618d80b912f20be48ad8021008203940444021808226fc0108a1900aa0c6cb438979140a318c01c40558082196c4e88497053e58b4339803992da2832010c041137e143cb4f805326fe26ac4e8802113c100ce2818b3c803f0014345803316ca00e400f980b17e100e64fd800500662d940208b2301d6196c01c884f230a508453f403380820c6cb43897901722f745918c6317ca2fb4124401f820a213c07c818915b100160398bbd020a215442785c7100e4534591915712f2198c0028b6508ca113c0298bf1090a19d4019976300aa2b62002c073003e01040808b230cb60a7c034863f000901a60208bf1090a464201cc1bf0081007e03980f100a62d94082810924fe01cc082884f230a1eb43fc807313f606745de85010082252c4a6832706b20d6c01c8b9b00862f7403b810d003e03bc034401f8d1a007a086c07300820a240164077896e01dc29e40ef85d22c8a034c20500d21cd203bc3ad076a3792034c2050f1a1e6c207822704560a4201cc2050bda13d4034855b00724dd41d980c701de1e6c03b410992be03c65f88029090a0414427914d230a5f1c0788b64820b010496c92cf17ba010c5cd40f1a7e60922039c45d00e65e1c08084e913de010408b8b590686612c5ea407389d2612c0788073170604246028b3d00824b64427918514320c9c082933682132864193804100862ed42f68b3d0cb60a7c9b281058202338a039c04100e6274419b89be80e70104285928110c249fc96c80bb00e645bc021810123222dba05dc0410bda1bc436a89790cb602ec0af8afe80e7010424b8b4b1ab201ca078c11719c5039610f807281972c3c0218b2c8113045c9f9842e8103010436a8df700864eaa03bc205081e089c115925a80eb04149f98af080e70264020406b885e0ce4876405980824ee432d807500e634b4035805880eb1b540204073909e4614920804100e64f645ee8c050612257c5024073909e4614920804114fe2a74184895f132d01ae42780410cb6342403593d914fe265ca7f818914e501ae0208bdd140a53fc0c48bc480b328bc9ec8ae2808301d4020805900e61b2428c8063816e4c3202cc05900c60224035808100ea0d2403a8345001101d607280cb00ee010405c80750a3643ba072c04101ca572403940e580b2018c044806b0103459c04040cb8112) (q (ReplayFast.packedGroup 5 0x56241608185293900f638282dc807352740a1402f8bfe19fc19c8bed055203cc6618044800f001c014402180460084a5240238046000c010c021005d008e01081370046011a017c33b0015008e19c800a804302e4357800501a20084014895f00a60d1c00194a500c236640178dec802f38fc6bf8016804300a44af94a50006014c05c869f2b1200840dd802b011d008606d8347283d005ea7e8e82802b19e40c28a52801b002c273838a800700140068053005200340298003013610ba001c00d00a61b3400185e10bfe0054154881b004660fc699884f136e453400b856710d5005e00180170041008e0018015001a1b34154881b0cb626dc2b380411255008691f96450151005600185e10bfe05fcad3800d09620cb42b88583023602e427d8d3304ca018c054400d8006178400689b30cb600844eb80290bfe34cc01289c9002a008c4e9819b0ae1008e0018025262615f40978a2d087e328a010c00d004606ccb4f8021001a008c0e48031001602e400189b328b2213c92088570f0a196c14585130a32272c4e484f1105216fc2db88d925d653ec0dc96ed1399008e00580b9000600344d9945910ae205c3c285e116921804142857d2fa200c40108243038a06e4b7589cc801b0084006801f85f203a2006c00505f2002c05c81850cf2198c1458061003e40b48158523205e1c14bb3800c803f373c3698ba0801b000c27880cd1372010ca2c93d913ed000e043800d013e19b4001802300725d8c0528bed0106012c02f82eb294e007a011c05f00460294043800d00d2027a011c05f009601ac0428bed0106219495b8003001a027cbc0801fad0e00f2001c087000617fc0024003814e007c02b8087001a027c3368023007e040400186f310c248a4bc5931b0121007e01f8101014e021c006809f0cda008c00f803d00061bcc431880707da001200fc3e9007e04040538087001a027c3368023003e000c959838501221bcc290857d10c612e42e388070d364a4415e80dd202a1d5438e87bb2baa43ea01fc03f00ca021c0428861232635c2032c03f00ca0014432804b0106205c006809f019e17944ab80a50672184c07e4065810e2fb4052800d00ca027a034d76f009500fe043800d013e19b40348085007e48fc37980830c0e2fb40524069807e021c00697d5013d00fe05384ff010d000e27b95b10005003600682f900730184012802300510036006808480235d54004400d8cfe041c002800d010e004402b804b07d600fa008c087001a0044194803e8023012c0068011007100fe18d80848073008c0044011851602fc0439261010600e491d803d10ca218443485f50f0a) (ReplayFast.packedGroup 4 0x612c029829f015e013c001832702061b44a6187ab0f4a0d6c3b3827f02ba025425380610a963c7a000c003033a572430780c93096014c33c86c9003a022c0498097039a00c40008049006e0384b42803b0bea07d2000c003033a00040d9401d80060674029801d036657b420e8394803b5724064984b00a600b4145803701c217f4bf182db0cb613c457c400b8006612c2be8323068e014c0ce800b003a06cc73d95ec803b000c00ac1470059002e001819d30960d1c005801d0032016c00780508017000c0ce984b0afa0d1c00580150e0a014c30786c9011606cc0498001016e025a000c1cd0062000401d92c70091007606980b509520172005c0530d5a002a00bc05300c2008428c801d0cf2008c00b96ef007a1aea00bc0230042612c029860f05ea009c382800300566054b328016805700ac01c807d023d00e6001813d294a570406c402b80060164812832701fd009e010851902d1008e01086c900460b0c05880c88047008428c801d0cf238e2010c6790d925624928969f0042010416180231c721a9c01340238c1e1a5a010c0531d0e00fc33c92512b12183c364802105860b3c01c40218006010c01082f5004601fc09784ca8047000c0158c1700460772021d6ef05bd0106001829500b2015201fc6792b120b3436480f70cf2))) (q (ReplayFast.packedGroup 3 0xa400480790672049466d400b80021bac005400d801a000200ac00f00020264006c6eb00520032009c0010dd603a2000c00f000203a40078053002600a400680988027014c0148071001b0034012400f801e257c00a801323f2257c0744013802606ca00ac0290065003e4af801e801700a4012400182160014001984b002e15f400580c90d5a1a940008015001e006402e8afd1551006600c80fb00b5003e193819d053e003c0578a29273e014200ac0030afa002c06486ad0d4a0004c2580150afa002c06486ad0d4a0004c258003003a017400c805a803b002c36480c90d5a1a94001857d0002067430797ff09ee) (q (ReplayFast.packedGroup 2 0x13c00484c5009a002c00380e6801712d40008675001e000c2ff965d10c6171c284929101c61144434872f065e39dc430922910ca205c409867f00260aa400a800d00da01bc1198bed06724fcc017801b008a0514080858505ca1abc2c38dc909ba33c403380348013002c00a8013001e000c000832f0dd6) (ReplayFast.packedGroup 1 0x2800d002a004c007800300020cbc02d80070172028407382eb0cae2fb444a85830089001e00a801300021bac008800d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37778 : (runProg 6 (evenMask 217) (s37778,get4 s37778 0) p37778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h74 h78 h86 h91 h96 h103 h106 h110 h112 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s37778 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7576,(R u1 Z4 1)⟩,⟨(R u4 Z984 4),Z5035,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1949,(R Z5857 u120 120),Z1949,Z1949⟩,⟨(R u53 Z2810 53),(R Z6931 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z225,Z4088,Z7702,Z225⟩,⟨(R u32 Z1184 32),(R Z5169 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2198,Z6262,Z2198,Z2198⟩,⟨(R u121 Z3036 121),Z7191,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,Z4376,Z7821,Z599⟩,⟨(R Z1470 u30 30),(R Z5337 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 Z2408 48),(R Z6542 u30 30),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3245,(R Z7303 u110 110),Z3245,Z3245⟩⟩,⟨⟨Z749,Z4727,Z749,Z749⟩,⟨(R u106 Z1749 106),(R Z5582 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2668,Z6781,Z2668,Z2668⟩,⟨Z3528,Z7442,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3823,Z7641,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1023,(R (R Z5057 u86 86) u90 90),Z1023,Z1023⟩,⟨(R u103 Z2011 103),Z5966,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z2914 57),Z6968,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z306 u39 39),(R Z4136 u86 86),(R Z7731 u64 64),(R Z306 u39 39)⟩,⟨(R u57 Z1244 57),(R Z5191 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2228,(R Z6346 u64 64),Z2228,Z2228⟩,⟨Z3087,(R Z7228 u30 30),Z3087,Z3087⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4479,(R Z7842 u64 64),(R u78 (R u74 Z679 74) 78)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5392 u90 90),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R Z2450 u112 112),Z6592,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3317,(R (R Z7358 u30 30) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4925,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1815,Z5693,Z1815,Z1815⟩,⟨(R Z2713 u120 120),(R Z6819 u30 30),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3593,Z7458,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3860,Z7660,(R u4 Z151 4)⟩,⟨(R Z1097 u30 30),(R (R Z5083 u86 86) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u48 Z2044 48),(R Z6026 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2936 121),(R Z6995 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4188 u86 86),(R (R Z7755 u30 30) u110 110),(R u4 Z347 4)⟩,⟨(R u91 Z1372 91),Z5233,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2266 u42 42),Z6426,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7250 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z710,Z4616,Z710,Z710⟩,⟨Z1594,(R Z5416 u90 90),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6662,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3373,Z7398,Z3373,Z3373⟩⟩,⟨⟨Z877,(R Z4949 u90 90),Z877,Z877⟩,⟨(R u68 Z1857 68),Z5795,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3641,(R Z7478 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3882,(R Z7682 u110 110),(R u1 Z176 1)⟩,⟨Z1154,(R Z5132 u86 86),Z1154,Z1154⟩,⟨(R u121 Z2121 121),(R Z6100 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2974 121),(R Z7031 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4267 u90 90),Z7784,(R u1 Z404 1)⟩,⟨(R u91 Z1392 91),Z5298,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2334,Z6486,Z2334,Z2334⟩,⟨(R Z3205 u110 110),Z7280,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z732,Z4684,Z732,Z732⟩,⟨Z1659,Z5560,Z1659,Z1659⟩,⟨Z2611,Z6720,Z2611,Z2611⟩,⟨Z3445,(R Z7424 u30 30),Z3445,Z3445⟩⟩,⟨⟨(R Z941 u27 27),(R Z4998 u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5826,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2755 53),(R Z6907 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3721,(R Z7512 u30 30),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R (R Z7596 u30 30) u64 64),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),Z5045,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1962,Z5861,Z1962,Z1962⟩,⟨(R u117 Z2843 117),Z6935,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z251,Z4104,(R Z7708 u110 110),Z251⟩,⟨(R u32 Z1196 32),(R (R Z5179 u86 86) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2212,Z6302,Z2212,Z2212⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7195,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4399,(R (R Z7829 u64 64) u110 110),(R Z620 u14 14)⟩,⟨Z1474,(R Z5355 u90 90),Z1474,Z1474⟩,⟨Z2417,(R Z6550 u30 30),Z2417,Z2417⟩,⟨Z3257,Z7332,Z3257,Z3257⟩⟩,⟨⟨Z753,(R (R Z4905 u86 86) u90 90),Z753,Z753⟩,⟨Z1765,Z5672,Z1765,Z1765⟩,⟨Z2677,Z6785,Z2677,Z2677⟩,⟨Z3536,(R Z7446 u30 30),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7646 u30 30),Z88⟩,⟨(R u53 Z1033 53),(R Z5065 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u103 Z2016 103),Z5982,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2920 57),Z6974,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z321,(R Z4157 u86 86),(R (R Z7737 u30 30) u110 110),Z321⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5200 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2236,Z6358,Z2236,Z2236⟩,⟨Z3091,(R Z7234 u110 110),Z3091,Z3091⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z4492,Z7846,(R u78 (R u74 Z684 74) 78)⟩,⟨(R u32 Z1557 32),(R Z5396 u90 90),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u48 Z2459 48),(R Z6614 u110 110),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3325,Z7365,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z814 1),Z4932,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),Z5697,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2717 u120 120),Z6823,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3613,Z7462,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3864,(R Z7666 u64 64),(R u4 Z155 4)⟩,⟨(R Z1101 u30 30),(R (R Z5087 u86 86) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u103 Z2057 103),Z6046,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2942 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4224,(R (R Z7759 u30 30) u110 110),(R u68 Z361 68)⟩,⟨(R u91 Z1376 91),(R Z5254 u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2282 106),(R Z6446 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7254 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z714,Z4632,Z714,Z714⟩,⟨(R u91 Z1598 91),Z5527,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6677,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,Z7402,Z3382,Z3382⟩⟩,⟨⟨Z887,Z4970,Z887,Z887⟩,⟨(R u68 Z1863 68),(R Z5807 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z6855 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3649,(R Z7482 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3886,(R Z7686 u64 64),(R u1 Z186 1)⟩,⟨Z1161,(R Z5136 u86 86),Z1161,Z1161⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6190,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7036 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4293 u90 90),(R Z7790 u64 64),(R Z514 u27 27)⟩,⟨(R u32 Z1406 32),(R Z5303 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2345 u110 110),(R Z6494 u30 30),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3209 u110 110),(R Z7288 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z737,(R Z4695 u120 120),Z737,Z737⟩,⟨Z1706,Z5564,Z1706,Z1706⟩,⟨Z2635,(R Z6730 u64 64),Z2635,Z2635⟩,⟨Z3488,Z7429,Z3488,Z3488⟩⟩,⟨⟨(R u91 Z952 91),Z5021,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1924,Z5830,Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R Z6913 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3733,Z7520,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R Z7626 u64 64),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),Z5049,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1972 u110 110),Z5866,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2847 117),Z6940,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4115,Z7721,(R u78 Z269 78)⟩,⟨Z1205,(R (R Z5183 u86 86) u120 120),Z1205,Z1205⟩,⟨Z2216,Z6314,Z2216,Z2216⟩,⟨(R Z3073 u64 64),Z7200,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4404,Z7834,(R u78 Z629 78)⟩,⟨Z1485,(R Z5360 u90 90),Z1485,Z1485⟩,⟨Z2440,(R Z6558 u30 30),Z2440,Z2440⟩,⟨Z3261,Z7340,Z3261,Z3261⟩⟩,⟨⟨Z757,(R Z4913 u86 86),Z757,Z757⟩,⟨(R Z1788 u39 39),Z5677,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2683,Z6790,Z2683,Z2683⟩,⟨Z3564,(R Z7450 u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3833,(R Z7650 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5070 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2023 103),Z5994,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2927 57),Z6980,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z328,(R Z4167 u86 86),(R (R Z7744 u30 30) u110 110),Z328⟩,⟨(R (R Z1309 u10 10) u30 30),(R Z5207 u90 90),(R (R Z1309 u10 10) u30 30),(R (R Z1309 u10 10) u30 30)⟩,⟨Z2240,Z6378,Z2240,Z2240⟩,⟨Z3098,Z7240,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z692 78),Z4504,(R (R Z7850 u64 64) u110 110),(R u78 Z692 78)⟩,⟨Z1567,(R Z5407 u90 90),Z1567,Z1567⟩,⟨(R u48 Z2467 48),Z6630,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3341,(R Z7384 u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z849 65),Z4936,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),(R Z5702 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z6830,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3617,(R Z7467 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R Z7674 u110 110),(R u68 Z160 68)⟩,⟨Z1135,(R Z5109 u86 86),Z1135,Z1135⟩,⟨(R u57 Z2095 57),(R Z6062 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,Z7007,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z371 68),Z4233,(R (R (R Z7765 u30 30) u64 64) u110 110),(R u68 Z371 68)⟩,⟨(R u91 Z1381 91),Z5280,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2304,Z6466,Z2304,Z2304⟩,⟨Z3175,(R Z7261 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z719,Z4640,Z719,Z719⟩,⟨(R u32 Z1612 32),Z5531,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2576,(R Z6690 u110 110),Z2576,Z2576⟩,⟨Z3388,Z7409,Z3388,Z3388⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z4975 u120 120),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u53 Z1888 53),(R Z5811 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2745 117),(R Z6878 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3674,Z7486,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4051 u86 86),(R Z7691 u30 30),(R u65 Z206 65)⟩,⟨Z1174,(R Z5160 u86 86),Z1174,Z1174⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6206,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u57 Z3002 57),Z7179,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4300 u90 90) u120 120),Z7801,(R u91 Z538 91)⟩,⟨(R u32 Z1413 32),(R Z5309 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u48 Z2351 48),Z6526,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3231,(R Z7292 u64 64),Z3231,Z3231⟩⟩,⟨⟨Z741,Z4701,Z741,Z741⟩,⟨(R Z1734 u42 42),Z5574,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,Z6756,Z2659,Z2659⟩,⟨Z3496,(R Z7433 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u91 Z961 91),Z5026,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1937,(R Z5834 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6917,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3739,Z7540,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,Z7637,(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z5053 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2005 103),(R Z5871 u120 120),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R Z2881 u64 64),Z6944,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z295,(R (R Z4125 u86 86) u90 90),(R Z7727 u110 110),Z295⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5187 u86 86) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2222,Z6330,Z2222,Z2222⟩,⟨(R Z3078 u64 64),Z7219,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z639,Z4412,(R Z7838 u110 110),Z639⟩,⟨Z1497,(R (R Z5386 u90 90) u120 120),Z1497,Z1497⟩,⟨(R u103 Z2444 103),(R (R Z6566 u30 30) u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7347,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4918 u86 86),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u103 Z1802 103),Z5682,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2694,Z6795,Z2694,Z2694⟩,⟨Z3585,Z7454,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3840,(R Z7656 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5076 u86 86) u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2027 103),Z6010,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u121 Z2932 121),Z6989,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4176 u86 86) u120 120),(R (R Z7750 u30 30) u110 110),(R u4 Z340 4)⟩,⟨(R (R Z1314 u10 10) u30 30),Z5229,(R (R Z1314 u10 10) u30 30),(R (R Z1314 u10 10) u30 30)⟩,⟨(R u48 Z2248 48),(R Z6398 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3102,Z7246,Z3102,Z3102⟩⟩,⟨⟨Z706,Z4600,Z706,Z706⟩,⟨(R u91 Z1590 91),(R (R Z5412 u90 90) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6646,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3355,(R (R Z7394 u64 64) u110 110),Z3355,Z3355⟩⟩,⟨⟨Z864,(R Z4944 u90 90),Z864,Z864⟩,⟨(R u68 Z1848 68),Z5706,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R Z6835 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3632,Z7474,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R Z7678 u110 110),(R u68 Z170 68)⟩,⟨Z1150,(R Z5113 u86 86),Z1150,Z1150⟩,⟨(R u57 Z2102 57),Z6082,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),(R Z7021 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4244,Z7776,(R u68 Z378 68)⟩,⟨(R u91 Z1388 91),(R Z5288 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2319,Z6474,Z2319,Z2319⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7268 u110 110),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z723,Z4675,Z723,Z723⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5555 u120 120),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2601,(R Z6706 u64 64),Z2601,Z2601⟩,⟨Z3427,Z7414,Z3427,Z3427⟩⟩,⟨⟨Z924,Z4993,Z924,Z924⟩,⟨(R u117 Z1903 117),Z5816,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),Z6901,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3696,Z7501,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4068,(R (R Z7696 u30 30) u64 64),(R u65 Z213 65)⟩,⟨Z1179,(R Z5164 u86 86),Z1179,Z1179⟩,⟨Z2191,Z6226,Z2191,Z2191⟩,⟨(R u121 Z3026 121),Z7186,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4309 u90 90),(R (R Z7814 u64 64) u110 110),(R u4 Z555 4)⟩,⟨Z1447,(R Z5332 u90 90),Z1447,Z1447⟩,⟨(R u48 Z2402 48),(R Z6534 u30 30),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3235 u64 64),Z7298,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z745,(R Z4712 u120 120),Z745,Z745⟩,⟨(R Z1738 u42 42),Z5578,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2663,Z6767,Z2663,Z2663⟩,⟨Z3503,Z7438,Z3503,Z3503⟩⟩,⟨⟨(R u4 Z976 4),Z5031,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1945,(R Z5853 u120 120),Z1945,Z1945⟩,⟨(R (R Z2805 u86 86) u120 120),Z6927,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3759,(R Z7562 u110 110),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R Z7577 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z986 4),Z5042,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1950,(R Z5858 u120 120),Z1950,Z1950⟩,⟨(R u53 Z2817 53),Z6932,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,Z4092,Z7703,Z228⟩,⟨Z1186,(R Z5170 u86 86),Z1186,Z1186⟩,⟨Z2204,(R Z6278 u110 110),Z2204,Z2204⟩,⟨(R u121 Z3037 121),(R Z7192 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z615,Z4388,(R Z7826 u64 64),Z615⟩,⟨(R Z1471 u30 30),(R Z5338 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2411 48),(R Z6545 u30 30),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3246,Z7304,Z3246,Z3246⟩⟩,⟨⟨Z750,Z4728,Z750,Z750⟩,⟨(R u106 Z1752 106),(R Z5583 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2671,Z6782,Z2671,Z2671⟩,⟨Z3530,(R Z7443 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,(R Z7642 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5059 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2012 103),Z5970,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2916 57),(R Z6970 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z307 u39 39),(R Z4141 u86 86),(R Z7732 u64 64),(R Z307 u39 39)⟩,⟨(R u57 Z1245 57),(R Z5192 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2230,(R Z6348 u64 64),Z2230,Z2230⟩,⟨Z3088,Z7229,Z3088,Z3088⟩⟩,⟨⟨(R u78 Z680 78),Z4480,(R Z7843 u110 110),(R u78 Z680 78)⟩,⟨Z1553,(R (R Z5393 u90 90) u120 120),Z1553,Z1553⟩,⟨(R u48 Z2455 48),Z6594,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3319,(R Z7360 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z786 78),Z4928,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1818,(R Z5694 u120 120),Z1818,Z1818⟩,⟨(R Z2714 u120 120),Z6820,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3594,Z7459,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3861,Z7661,(R u4 Z152 4)⟩,⟨(R Z1098 u30 30),(R (R (R Z5084 u86 86) u90 90) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u48 Z2047 48),Z6034,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2937 121),(R (R Z6997 u30 30) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4192 u90 90),(R Z7756 u30 30),(R u4 Z351 4)⟩,⟨(R u91 Z1373 91),Z5234,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2270 106),Z6430,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7251 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z711,Z4620,Z711,Z711⟩,⟨Z1595,Z5523,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6666,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3375,Z7399,Z3375,Z3375⟩⟩,⟨⟨Z879,(R Z4950 u90 90),Z879,Z879⟩,⟨(R u68 Z1859 68),Z5802,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z6850,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3642,(R Z7479 u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3883,(R Z7683 u110 110),(R u1 Z180 1)⟩,⟨Z1157,(R Z5133 u86 86),Z1157,Z1157⟩,⟨(R u121 Z2123 121),Z6170,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7032 u110 110),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z493,(R Z4268 u90 90),Z7785,Z493⟩,⟨(R u91 Z1393 91),(R Z5299 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,(R Z6490 u64 64),Z2336,Z2336⟩,⟨Z3206,(R Z7282 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z733,Z4688,Z733,Z733⟩,⟨(R u1 Z1663 1),Z5561,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6722,Z2613,Z2613⟩,⟨Z3446,Z7425,Z3446,Z3446⟩⟩,⟨⟨(R Z942 u27 27),Z4999,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5827,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2756 53),Z6908,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3722,Z7516,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,Z7599,(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z5046,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,(R Z5863 u120 120),Z1963,Z1963⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6936 u30 30),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4108 u120 120),Z7710,(R Z253 u14 14)⟩,⟨(R u32 Z1197 32),(R Z5180 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2213,Z6306,Z2213,Z2213⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7196,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4400,(R Z7831 u64 64),(R Z621 u14 14)⟩,⟨Z1476,(R Z5357 u90 90),Z1476,Z1476⟩,⟨Z2420,(R (R Z6553 u30 30) u110 110),Z2420,Z2420⟩,⟨Z3258,(R Z7333 u30 30),Z3258,Z3258⟩⟩,⟨⟨Z754,(R Z4907 u86 86),Z754,Z754⟩,⟨Z1773,Z5674,Z1773,Z1773⟩,⟨Z2678,Z6786,Z2678,Z2678⟩,⟨Z3540,(R Z7447 u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,(R Z7647 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5067 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2018 103),Z5986,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2921 57),Z6976,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4159 u86 86),(R Z7738 u30 30),(R u103 Z322 103)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5202 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2237,(R Z6361 u30 30),Z2237,Z2237⟩,⟨Z3095,Z7235,Z3095,Z3095⟩⟩,⟨⟨(R u78 Z686 78),Z4493,(R Z7847 u64 64),(R u78 Z686 78)⟩,⟨(R u32 Z1561 32),(R Z5403 u90 90),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u48 Z2461 48),Z6618,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3331,Z7368,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R Z4933 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),(R Z5698 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2718 u120 120),(R Z6825 u110 110),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3614,(R Z7464 u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,Z7671,(R u4 Z156 4)⟩,⟨(R Z1102 u30 30),(R Z5103 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u103 Z2060 103),Z6050,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2943 121),Z7003,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4229,(R Z7760 u30 30),(R u68 Z365 68)⟩,⟨(R u91 Z1377 91),Z5255,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6450,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7255 u30 30),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z716,(R Z4633 u120 120),Z716,Z716⟩,⟨Z1599,(R Z5528 u120 120),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6678,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,Z7403,Z3384,Z3384⟩⟩,⟨⟨Z888,Z4971,Z888,Z888⟩,⟨(R u68 Z1864 68),Z5808,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R Z6859 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3651,(R Z7483 u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3954,(R Z7687 u64 64),(R u1 Z188 1)⟩,⟨Z1163,(R Z5137 u86 86),Z1163,Z1163⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6193 u30 30),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z2999,Z7173,Z2999,Z2999⟩⟩,⟨⟨Z515,(R Z4296 u90 90),(R Z7791 u110 110),Z515⟩,⟨(R u32 Z1407 32),Z5306,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2346 u110 110),Z6510,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3211,(R (R Z7289 u64 64) u110 110),Z3211,Z3211⟩⟩,⟨⟨Z738,(R Z4696 u120 120),Z738,Z738⟩,⟨Z1712,Z5565,Z1712,Z1712⟩,⟨Z2639,Z6749,Z2639,Z2639⟩,⟨Z3489,(R Z7430 u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u91 Z954 91),Z5023,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1928,Z5831,Z1928,Z1928⟩,⟨(R u53 Z2760 53),Z6914,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3735,(R Z7525 u30 30),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R Z7627 u110 110),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),Z5050,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1974 u110 110),Z5867,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6941,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R Z277 u66 66) u86 86),Z4116,(R Z7722 u64 64),(R (R Z277 u66 66) u86 86)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5184 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2219,Z6318,Z2219,Z2219⟩,⟨(R Z3074 u64 64),(R Z7201 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4405 u120 120),Z7835,(R u78 Z633 78)⟩,⟨Z1487,(R Z5362 u90 90),Z1487,Z1487⟩,⟨(R u103 Z2441 103),(R Z6561 u30 30),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3263,Z7341,Z3263,Z3263⟩⟩,⟨⟨Z758,(R Z4915 u86 86),Z758,Z758⟩,⟨Z1789,Z5678,Z1789,Z1789⟩,⟨Z2684,Z6791,Z2684,Z2684⟩,⟨Z3566,(R Z7451 u30 30),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3835,(R (R Z7651 u30 30) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5071 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2024 103),Z5998,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2928 57),(R Z6981 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,(R Z4168 u86 86),(R Z7746 u30 30),Z334⟩,⟨(R Z1310 u30 30),Z5223,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2241,Z6382,Z2241,Z2241⟩,⟨Z3099,Z7242,Z3099,Z3099⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z4508,(R (R Z7851 u64 64) u110 110),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1568,(R (R Z5408 u90 90) u120 120),Z1568,Z1568⟩,⟨(R u48 Z2469 48),Z6634,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3351,Z7385,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),(R Z4938 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),(R Z5703 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z6831,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3618,Z7468,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,Z7675,(R u68 Z162 68)⟩,⟨Z1141,(R Z5110 u86 86),Z1141,Z1141⟩,⟨(R u57 Z2097 57),Z6070,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),(R Z7008 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4236,(R (R Z7767 u30 30) u64 64),(R u68 Z372 68)⟩,⟨(R u91 Z1384 91),(R Z5281 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2310,Z6469,Z2310,Z2310⟩,⟨(R Z3179 u64 64),Z7263,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z720,Z4644,Z720,Z720⟩,⟨(R u32 Z1614 32),Z5551,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2581,(R Z6694 u110 110),Z2581,Z2581⟩,⟨Z3422,(R Z7410 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),Z4976,(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨(R u53 Z1891 53),(R Z5812 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3675,(R Z7487 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4052 u86 86),(R Z7692 u30 30),(R u65 Z207 65)⟩,⟨Z1176,(R (R Z5161 u86 86) u120 120),Z1176,Z1176⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6214,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u57 Z3010 57),Z7180,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z541 u73 73) u76 76),(R Z4301 u90 90),Z7806,(R (R Z541 u73 73) u76 76)⟩,⟨(R Z1418 u27 27),Z5312,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2356,(R Z6530 u64 64),Z2356,Z2356⟩,⟨(R Z3232 u64 64),Z7293,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z742,Z4704,Z742,Z742⟩,⟨Z1735,Z5575,Z1735,Z1735⟩,⟨Z2660,(R Z6760 u110 110),Z2660,Z2660⟩,⟨Z3498,(R Z7434 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z966,Z5027,Z966,Z966⟩,⟨Z1939,Z5835,Z1939,Z1939⟩,⟨(R u117 Z2784 117),Z6920,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3741,(R Z7553 u110 110),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3801,Z7638,(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),Z5054,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2008 103),(R Z5914 u30 30),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2883 u64 64),(R Z6945 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z302,(R (R Z4128 u86 86) u90 90),(R Z7728 u110 110),Z302⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5188 u86 86) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2223,(R Z6334 u110 110),Z2223,Z2223⟩,⟨Z3083,Z7220,Z3083,Z3083⟩⟩,⟨⟨Z641,Z4416,(R (R Z7839 u64 64) u110 110),Z641⟩,⟨Z1498,(R Z5387 u90 90),Z1498,Z1498⟩,⟨(R u103 Z2445 103),(R (R Z6568 u30 30) u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7349 u110 110),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u48 Z767 48),(R Z4919 u86 86),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u103 Z1803 103),(R Z5683 u120 120),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2701,Z6798,Z2701,Z2701⟩,⟨Z3586,Z7455,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3854,Z7657,(R u4 Z145 4)⟩,⟨(R Z1070 u86 86),(R (R Z5079 u86 86) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u103 Z2028 103),(R Z6014 u110 110),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2933 121),Z6990,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4181 u86 86),(R Z7751 u30 30),(R u4 Z341 4)⟩,⟨(R u91 Z1368 91),Z5230,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u48 Z2249 48),(R Z6409 u30 30),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3103,(R Z7247 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z707,Z4604,Z707,Z707⟩,⟨(R u91 Z1591 91),(R (R Z5413 u90 90) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6650 u64 64),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3357,Z7395,Z3357,Z3357⟩⟩,⟨⟨Z869,(R Z4946 u90 90),Z869,Z869⟩,⟨(R u68 Z1851 68),Z5790,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),Z6836,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3633,(R Z7475 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,Z7679,(R u68 Z173 68)⟩,⟨Z1151,(R Z5114 u86 86),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6086 u110 110),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),(R Z7023 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4248,(R Z7778 u110 110),(R u68 Z379 68)⟩,⟨(R u91 Z1389 91),Z5289,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2320,(R Z6477 u110 110),Z2320,Z2320⟩,⟨(R Z3183 u30 30),Z7270,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z728,Z4676,Z728,Z728⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5556,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2607,(R Z6710 u64 64),Z2607,Z2607⟩,⟨Z3430,Z7417,Z3430,Z3430⟩⟩,⟨⟨Z930,Z4994,Z930,Z930⟩,⟨(R u117 Z1905 117),Z5823,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),Z6902,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3716,(R Z7502 u30 30),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4076,Z7699,(R u65 Z214 65)⟩,⟨Z1180,(R Z5166 u86 86),Z1180,Z1180⟩,⟨Z2193,(R Z6230 u64 64),Z2193,Z2193⟩,⟨(R u121 Z3027 121),(R Z7187 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4312 u90 90),(R Z7816 u64 64),(R u4 Z563 4)⟩,⟨Z1459,(R Z5334 u90 90),Z1459,Z1459⟩,⟨(R u48 Z2404 48),(R Z6537 u30 30),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3237,Z7299,Z3237,Z3237⟩⟩,⟨⟨Z746,(R Z4716 u120 120),Z746,Z746⟩,⟨(R u106 Z1743 106),Z5579,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2665,Z6777,Z2665,Z2665⟩,⟨Z3505,Z7439,Z3505,Z3505⟩⟩,⟨⟨(R u4 Z978 4),(R Z5032 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1946,Z5854,Z1946,Z1946⟩,⟨Z2806,(R Z6928 u110 110),Z2806,Z2806⟩,⟨Z3760,(R (R Z7563 u64 64) u110 110),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R Z7584 u110 110),(R u1 Z7 1)⟩,⟨(R u4 Z987 4),(R Z5043 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1951,(R Z5859 u120 120),Z1951,Z1951⟩,⟨(R u53 Z2819 53),Z6933,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4100,(R Z7704 u64 64),(R Z249 u14 14)⟩,⟨(R u32 Z1191 32),(R Z5171 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2207,Z6294,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7193,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,Z4392,(R Z7827 u110 110),Z618⟩,⟨(R Z1472 u30 30),(R Z5339 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2413,(R Z6546 u30 30),Z2413,Z2413⟩,⟨Z3247,Z7305,Z3247,Z3247⟩⟩,⟨⟨Z751,Z4732,Z751,Z751⟩,⟨(R u106 Z1755 106),Z5585,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2672,(R Z6783 u30 30),Z2672,Z2672⟩,⟨Z3531,(R Z7444 u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,(R Z7643 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5061 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u103 Z2013 103),Z5974,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z2917 57),(R Z6972 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z310,(R Z4143 u86 86),(R Z7735 u30 30),Z310⟩,⟨(R u57 Z1253 57),(R Z5194 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2233,Z6350,Z2233,Z2233⟩,⟨Z3089,Z7230,Z3089,Z3089⟩⟩,⟨⟨(R u78 Z681 78),Z4484,(R Z7844 u110 110),(R u78 Z681 78)⟩,⟨(R u32 Z1555 32),(R Z5394 u90 90),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u48 Z2456 48),(R Z6598 u64 64),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3321,(R (R Z7361 u30 30) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z4929,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u4 Z1822 4),Z5695,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2715 u120 120),Z6821,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3595,(R Z7460 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3862,(R Z7663 u110 110),(R u4 Z153 4)⟩,⟨Z1099,(R (R Z5085 u86 86) u90 90),Z1099,Z1099⟩,⟨(R u48 Z2050 48),Z6038,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2938 121),(R Z6998 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4200,(R Z7757 u30 30),(R u4 Z352 4)⟩,⟨(R u91 Z1374 91),Z5249,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2271 106),(R Z6434 u110 110),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7252 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z712,Z4628,Z712,Z712⟩,⟨(R u91 Z1596 91),Z5524,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6670 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3378,Z7400,Z3378,Z3378⟩⟩,⟨⟨Z882,(R Z4951 u90 90),Z882,Z882⟩,⟨(R u68 Z1860 68),(R Z5803 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R Z6852 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3644,Z7480,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3884,(R (R Z7684 u64 64) u110 110),(R u1 Z181 1)⟩,⟨Z1158,(R (R Z5134 u86 86) u120 120),Z1158,Z1158⟩,⟨(R u121 Z2126 121),Z6174,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2977 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z500,(R Z4284 u90 90),(R Z7787 u110 110),Z500⟩,⟨Z1394,Z5301,Z1394,Z1394⟩,⟨(R Z2342 u110 110),(R Z6492 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3207 u110 110),(R Z7286 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z735,Z4692,Z735,Z735⟩,⟨(R u65 Z1689 65),(R Z5562 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6725,Z2623,Z2623⟩,⟨Z3460,Z7426,Z3460,Z3460⟩⟩,⟨⟨(R Z943 u27 27),Z5000,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1914 117),(R Z5828 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2757 53),Z6909,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3726,(R Z7518 u110 110),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,Z7602,(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R Z5047 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,(R Z5864 u120 120),Z1966,Z1966⟩,⟨(R u117 Z2845 117),Z6937,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4112,Z7718,(R Z254 u14 14)⟩,⟨(R u32 Z1200 32),(R Z5181 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2214,(R Z6309 u30 30),Z2214,Z2214⟩,⟨Z3052,(R Z7198 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z627 78),Z4401,(R Z7832 u64 64),(R u78 Z627 78)⟩,⟨Z1479,(R Z5358 u90 90),Z1479,Z1479⟩,⟨(R u103 Z2438 103),(R (R Z6554 u30 30) u110 110),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3259,Z7334,Z3259,Z3259⟩⟩,⟨⟨Z755,(R Z4909 u86 86),Z755,Z755⟩,⟨Z1779,Z5675,Z1779,Z1779⟩,⟨Z2679,Z6787,Z2679,Z2679⟩,⟨Z3550,(R Z7448 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3831,(R (R Z7648 u30 30) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5068 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2020 103),(R Z5989 u30 30),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u57 Z2922 57),(R Z6978 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4160 u86 86),(R (R Z7740 u30 30) u64 64),(R u103 Z323 103)⟩,⟨(R u121 Z1279 121),(R (R Z5204 u90 90) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,(R Z6362 u30 30),Z2238,Z2238⟩,⟨Z3096,Z7236,Z3096,Z3096⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z4496,(R Z7848 u64 64),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u32 Z1562 32),(R (R Z5404 u90 90) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u48 Z2463 48),Z6622,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3337,(R Z7373 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z843 65),Z4934,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),Z5699,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6827,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3615,Z7465,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R Z7672 u64 64),(R u4 Z157 4)⟩,⟨Z1129,(R Z5106 u86 86),Z1129,Z1129⟩,⟨(R (R Z2082 u112 112) u120 120),Z6054,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2944 121),Z7004,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4231,(R (R Z7762 u30 30) u64 64),(R u68 Z366 68)⟩,⟨(R u91 Z1378 91),Z5256,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2295,(R Z6453 u30 30),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7256 u30 30) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z717,(R Z4635 u120 120),Z717,Z717⟩,⟨(R Z1603 u96 96),Z5529,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6682,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,Z7405,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),Z4973,(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨Z1871,Z5809,Z1871,Z1871⟩,⟨(R u117 Z2742 117),(R Z6862 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3663,(R Z7484 u110 110),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3970,(R Z7688 u30 30),(R u1 Z192 1)⟩,⟨Z1164,(R Z5157 u86 86),Z1164,Z1164⟩,⟨(R u106 Z2176 106),(R Z6194 u30 30),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3000 57),Z7176,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4297 u90 90) u120 120),(R (R Z7793 u64 64) u110 110),(R Z517 u27 27)⟩,⟨Z1410,(R Z5307 u120 120),Z1410,Z1410⟩,⟨Z2347,Z6514,Z2347,Z2347⟩,⟨Z3229,Z7290,Z3229,Z3229⟩⟩,⟨⟨Z739,Z4697,Z739,Z739⟩,⟨Z1715,Z5572,Z1715,Z1715⟩,⟨Z2649,Z6752,Z2649,Z2649⟩,⟨Z3491,Z7431,Z3491,Z3491⟩⟩,⟨⟨Z956,Z5024,Z956,Z956⟩,⟨Z1933,(R Z5832 u120 120),Z1933,Z1933⟩,⟨(R u53 Z2761 53),Z6915,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3737,(R (R Z7527 u30 30) u110 110),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3793,(R Z7628 u110 110),(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),(R Z5051 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1975 u110 110),(R Z5869 u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2878,(R Z6942 u110 110),Z2878,Z2878⟩⟩,⟨⟨Z281,Z4120,(R Z7723 u110 110),Z281⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5185 u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2220,Z6322,Z2220,Z2220⟩,⟨(R Z3075 u64 64),Z7204,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4407 u120 120),(R Z7836 u64 64),(R u78 Z634 78)⟩,⟨Z1495,(R Z5382 u90 90),Z1495,Z1495⟩,⟨(R u103 Z2442 103),(R Z6562 u30 30),(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3291,(R Z7342 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u32 Z764 32),(R Z4916 u86 86),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u103 Z1796 103),Z5679,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2689,(R Z6792 u64 64),Z2689,Z2689⟩,⟨Z3568,(R (R Z7452 u30 30) u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3837,Z7654,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5072 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2025 103),Z6002,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2929 57),Z6984,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4169 u86 86),(R (R Z7747 u30 30) u64 64),(R u4 Z335 4)⟩,⟨(R (R Z1311 u10 10) u30 30),Z5226,(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨Z2242,(R Z6386 u110 110),Z2242,Z2242⟩,⟨Z3100,(R Z7244 u110 110),Z3100,Z3100⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4512,(R Z7852 u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨Z1569,(R Z5409 u90 90),Z1569,Z1569⟩,⟨(R u48 Z2472 48),(R Z6638 u110 110),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3352,(R Z7387 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z854 65),(R Z4940 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),(R Z5704 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2727 53),Z6832,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3619,Z7472,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3876,Z7676,(R u68 Z163 68)⟩,⟨Z1143,(R (R Z5111 u86 86) u120 120),Z1143,Z1143⟩,⟨(R u57 Z2099 57),Z6074,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2948 57),(R Z7012 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4240 u120 120),(R (R Z7768 u30 30) u64 64),(R u68 Z373 68)⟩,⟨(R u91 Z1386 91),Z5284,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2316,Z6470,Z2316,Z2316⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7264 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z721,Z4648,Z721,Z721⟩,⟨(R u32 Z1623 32),Z5553,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2582,(R (R Z6698 u64 64) u110 110),Z2582,Z2582⟩,⟨Z3424,Z7412,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),Z4977,(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨(R Z1893 u39 39),(R Z5813 u120 120),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u117 Z2748 117),(R Z6882 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3677,(R Z7488 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4056,(R (R Z7693 u30 30) u110 110),(R u65 Z208 65)⟩,⟨Z1177,(R Z5162 u86 86),Z1177,Z1177⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6218 u110 110),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z3011 57),Z7182,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4303 u90 90),(R Z7807 u64 64),(R u4 Z551 4)⟩,⟨(R u91 Z1429 91),(R Z5328 u90 90),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u48 Z2362 48),(R Z6532 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3233 u64 64),Z7295,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z743,Z4705,Z743,Z743⟩,⟨(R Z1736 u42 42),Z5576,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,Z6762,Z2661,Z2661⟩,⟨Z3500,Z7435,Z3500,Z3500⟩⟩,⟨⟨Z970,Z5028,Z970,Z970⟩,⟨Z1942,Z5836,Z1942,Z1942⟩,⟨(R u117 Z2785 117),Z6923,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3756,Z7555,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3803,(R Z7639 u110 110),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z5055,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2009 103),Z5954,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2884 u64 64),(R Z6955 u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z303 u39 39),(R Z4133 u86 86),(R (R Z7729 u64 64) u110 110),(R Z303 u39 39)⟩,⟨Z1235,(R (R Z5189 u86 86) u120 120),Z1235,Z1235⟩,⟨Z2224,Z6338,Z2224,Z2224⟩,⟨Z3084,(R Z7226 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z645,Z4420,Z7840,Z645⟩,⟨Z1499,(R Z5389 u90 90),Z1499,Z1499⟩,⟨Z2446,Z6581,Z2446,Z2446⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7352 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R Z4920 u86 86),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1805,Z5684,Z1805,Z1805⟩,⟨Z2706,Z6800,Z2706,Z2706⟩,⟨Z3589,Z7456,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3858,Z7658,(R u4 Z147 4)⟩,⟨Z1082,(R (R Z5080 u86 86) u90 90),Z1082,Z1082⟩,⟨(R u103 Z2029 103),Z6018,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2934 121),(R Z6991 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4183 u86 86),(R (R Z7753 u30 30) u64 64),(R u4 Z345 4)⟩,⟨(R u91 Z1369 91),(R Z5231 u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u48 Z2259 48),Z6418,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3104,(R Z7248 u30 30),Z3104,Z3104⟩⟩,⟨⟨Z708,(R Z4608 u120 120),Z708,Z708⟩,⟨(R u91 Z1592 91),(R (R Z5414 u90 90) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6654,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3359,(R Z7396 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z871,(R Z4947 u90 90),Z871,Z871⟩,⟨(R u68 Z1853 68),(R Z5792 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),Z6837,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3635,Z7476,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3880,Z7680,(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1152,(R Z5129 u86 86),Z1152,Z1152⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6094,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2955 57),(R Z7026 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4252,Z7782,(R u1 Z398 1)⟩,⟨(R u91 Z1390 91),Z5290,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2321,(R Z6478 u110 110),Z2321,Z2321⟩,⟨Z3197,(R Z7277 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z729,(R Z4680 u120 120),Z729,Z729⟩,⟨(R (R u32 Z1631 32) u64 64),Z5557,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2608,Z6716,Z2608,Z2608⟩,⟨Z3441,Z7421,Z3441,Z3441⟩⟩,⟨⟨(R Z938 u27 27),Z4996,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1907 117),(R Z5824 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,Z6905,Z2753,Z2753⟩,⟨Z3718,Z7510,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4085,Z7700,(R u65 Z218 65)⟩,⟨Z1181,(R Z5167 u86 86),Z1181,Z1181⟩,⟨Z2194,Z6234,Z2194,Z2194⟩,⟨(R u121 Z3028 121),Z7188,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4373,(R Z7817 u64 64),(R u4 Z564 4)⟩,⟨Z1464,(R Z5335 u90 90),Z1464,Z1464⟩,⟨(R u48 Z2405 48),(R Z6538 u30 30),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3243,Z7301,Z3243,Z3243⟩⟩,⟨⟨Z747,(R Z4720 u120 120),Z747,Z747⟩,⟨Z1744,Z5580,Z1744,Z1744⟩,⟨Z2666,Z6779,Z2666,Z2666⟩,⟨Z3506,(R Z7440 u110 110),Z3506,Z3506⟩⟩,⟨⟨(R u4 Z980 4),Z5033,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1947,Z5855,Z1947,Z1947⟩,⟨(R u53 Z2807 53),Z6929,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3761,Z7567,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3778,Z7586,(R u1 Z8 1)⟩,⟨(R u4 Z989 4),Z5044,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,Z5860,Z1954,Z1954⟩,⟨(R u53 Z2821 53),Z6934,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4103,Z7706,(R Z250 u14 14)⟩,⟨(R u32 Z1193 32),(R Z5178 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2210,Z6298,Z2210,Z2210⟩,⟨(R u121 Z3039 121),Z7194,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z619,Z4397,(R Z7828 u110 110),Z619⟩,⟨Z1473,(R Z5354 u90 90),Z1473,Z1473⟩,⟨Z2414,(R Z6549 u30 30),Z2414,Z2414⟩,⟨Z3256,(R Z7306 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z752,(R Z4904 u86 86),Z752,Z752⟩,⟨(R Z1761 u66 66),Z5586,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2673,Z6784,Z2673,Z2673⟩,⟨Z3534,(R Z7445 u30 30),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,(R Z7644 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5064 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2014 103),Z5978,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z2918 57),Z6973,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4144 u86 86),(R Z7736 u30 30),(R u103 Z316 103)⟩,⟨(R u57 Z1254 57),(R Z5196 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2235,Z6354,Z2235,Z2235⟩,⟨Z3090,Z7232,Z3090,Z3090⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z4491,(R (R Z7845 u64 64) u110 110),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u32 Z1556 32),(R Z5395 u90 90),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u48 Z2458 48),Z6602,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3323,Z7364,Z3323,Z3323⟩⟩,⟨⟨Z811,Z4931,Z811,Z811⟩,⟨(R u4 Z1825 4),Z5696,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2716,Z6822,Z2716,Z2716⟩,⟨Z3596,Z7461,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3863,Z7665,(R u4 Z154 4)⟩,⟨(R Z1100 u30 30),(R (R Z5086 u86 86) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2053 u39 39),Z6042,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2939 121),(R Z6999 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4220,(R (R Z7758 u30 30) u64 64),(R u4 Z353 4)⟩,⟨(R u91 Z1375 91),Z5250,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2276,Z6442,Z2276,Z2276⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7253 u30 30) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z713,Z4629,Z713,Z713⟩,⟨(R u91 Z1597 91),Z5526,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6674 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,(R Z7401 u30 30),Z3380,Z3380⟩⟩,⟨⟨Z885,Z4967,Z885,Z885⟩,⟨(R u68 Z1862 68),Z5806,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),Z6853,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3647,Z7481,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3885,Z7685,(R u1 Z182 1)⟩,⟨Z1160,(R Z5135 u86 86),Z1160,Z1160⟩,⟨(R u106 Z2164 106),Z6186,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7035 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z506,(R Z4289 u90 90),Z7788,Z506⟩,⟨(R u32 Z1405 32),Z5302,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2344 u110 110),(R Z6493 u30 30),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3208 u110 110),(R Z7287 u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z736,(R Z4693 u120 120),Z736,Z736⟩,⟨(R u65 Z1700 65),Z5563,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6728,Z2634,Z2634⟩,⟨Z3465,Z7428,Z3465,Z3465⟩⟩,⟨⟨(R u91 Z948 91),Z5001,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1917 117),Z5829,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),Z6911,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3729,Z7519,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R Z7619 u110 110),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z5048,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u110 110),(R Z5865 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6938,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4113,(R Z7719 u110 110),(R u78 Z263 78)⟩,⟨(R u32 Z1202 32),(R Z5182 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2215,(R Z6310 u30 30),Z2215,Z2215⟩,⟨Z3072,Z7199,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z628 78),Z4403,(R Z7833 u110 110),(R u78 Z628 78)⟩,⟨Z1484,(R (R Z5359 u90 90) u120 120),Z1484,Z1484⟩,⟨Z2439,(R Z6557 u30 30),Z2439,Z2439⟩,⟨Z3260,Z7335,Z3260,Z3260⟩⟩,⟨⟨Z756,(R Z4912 u86 86),Z756,Z756⟩,⟨(R Z1787 u39 39),(R Z5676 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2680,(R Z6789 u110 110),Z2680,Z2680⟩,⟨Z3563,(R (R Z7449 u30 30) u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3832,(R Z7649 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5069 u86 86) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2021 103),(R Z5990 u30 30),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2926 57),Z6979,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u103 Z327 103),(R Z4165 u86 86),(R Z7742 u30 30),(R u103 Z327 103)⟩,⟨Z1303,(R Z5205 u90 90),Z1303,Z1303⟩,⟨Z2239,Z6374,Z2239,Z2239⟩,⟨Z3097,(R Z7237 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R Z4500 u120 120),(R Z7849 u110 110),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u32 Z1563 32),(R Z5405 u90 90),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u48 Z2465 48),(R Z6626 u64 64),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3339,Z7375,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z845 65),Z4935,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),Z5701,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R Z6828 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3616,Z7466,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,Z7673,(R u4 Z158 4)⟩,⟨Z1134,(R Z5107 u86 86),Z1134,Z1134⟩,⟨Z2083,(R Z6061 u30 30),Z2083,Z2083⟩,⟨(R u121 Z2945 121),(R Z7005 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4232,(R (R Z7763 u30 30) u110 110),(R u68 Z367 68)⟩,⟨(R u91 Z1379 91),Z5257,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2299,(R Z6454 u30 30),Z2299,Z2299⟩,⟨Z3158,Z7259,Z3158,Z3158⟩⟩,⟨⟨Z718,(R Z4636 u120 120),Z718,Z718⟩,⟨(R u32 Z1611 32),Z5530,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2560,(R Z6686 u64 64),Z2560,Z2560⟩,⟨Z3386,(R Z7407 u110 110),Z3386,Z3386⟩⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z4974,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R u53 Z1879 53),Z5810,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),(R Z6873 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3671,(R (R Z7485 u64 64) u110 110),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4049 u86 86),(R Z7689 u30 30),(R u65 Z202 65)⟩,⟨Z1165,(R Z5159 u86 86),Z1165,Z1165⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6202,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 Z3001 57),(R Z7178 u30 30),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4299 u90 90) u120 120),(R Z7795 u64 64),(R Z518 u27 27)⟩,⟨(R u32 Z1412 32),(R Z5308 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u48 Z2350 48),(R Z6518 u110 110),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3230,(R Z7291 u64 64),Z3230,Z3230⟩⟩,⟨⟨Z740,Z4700,Z740,Z740⟩,⟨Z1724,(R Z5573 u120 120),Z1724,Z1724⟩,⟨Z2658,Z6753,Z2658,Z2658⟩,⟨Z3495,Z7432,Z3495,Z3495⟩⟩,⟨⟨(R u91 Z958 91),(R Z5025 u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1935,(R Z5833 u120 120),Z1935,Z1935⟩,⟨(R u53 Z2762 53),(R Z6916 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3738,(R (R Z7530 u30 30) u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,Z7635,(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R Z5052 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1976 u110 110),(R Z5870 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2880 u64 64),Z6943,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z289,(R Z4124 u86 86),Z7725,Z289⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5186 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2221,Z6326,Z2221,Z2221⟩,⟨(R Z3077 u64 64),Z7209,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4408 u120 120),(R Z7837 u110 110),(R u78 Z635 78)⟩,⟨Z1496,(R Z5385 u90 90),Z1496,Z1496⟩,⟨Z2443,(R (R Z6565 u30 30) u64 64),Z2443,Z2443⟩,⟨(R (R Z3311 u112 112) u120 120),Z7345,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u48 Z765 48),(R (R Z4917 u86 86) u120 120),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u103 Z1797 103),Z5681,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2690,Z6794,Z2690,Z2690⟩,⟨Z3570,Z7453,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3839,Z7655,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5074 u86 86) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2026 103),Z6006,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u121 Z2930 121),(R Z6988 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4172 u86 86),(R Z7749 u30 30),(R u4 Z339 4)⟩,⟨(R (R Z1313 u10 10) u30 30),Z5227,(R (R Z1313 u10 10) u30 30),(R (R Z1313 u10 10) u30 30)⟩,⟨(R u48 Z2247 48),Z6394,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,Z7245,Z3101,Z3101⟩⟩,⟨⟨Z705,Z4592,Z705,Z705⟩,⟨Z1573,(R Z5411 u90 90),Z1573,Z1573⟩,⟨(R (R u48 Z2475 48) u64 64),Z6642,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3353,(R Z7393 u110 110),Z3353,Z3353⟩⟩,⟨⟨Z859,(R Z4943 u90 90),Z859,Z859⟩,⟨(R u4 Z1838 4),Z5705,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z6833,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3620,(R Z7473 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R Z7677 u64 64),(R u68 Z169 68)⟩,⟨Z1146,(R Z5112 u86 86),Z1146,Z1146⟩,⟨(R u57 Z2100 57),Z6078,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2950 57),(R Z7015 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4243,(R Z7772 u110 110),(R u68 Z377 68)⟩,⟨(R u91 Z1387 91),Z5286,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2318,Z6471,Z2318,Z2318⟩,⟨(R (R Z3181 u30 30) u64 64),Z7266,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z722,Z4673,Z722,Z722⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5554,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2585,Z6702,Z2585,Z2585⟩,⟨Z3425,(R Z7413 u30 30),Z3425,Z3425⟩⟩,⟨⟨Z917,Z4978,Z917,Z917⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5815,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2749 117),(R Z6883 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3691,Z7490,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4060 u90 90),(R Z7695 u30 30),(R u65 Z212 65)⟩,⟨Z1178,(R Z5163 u86 86),Z1178,Z1178⟩,⟨Z2189,Z6222,Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z7185,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4304 u90 90),(R Z7813 u110 110),(R u4 Z554 4)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5331 u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2401,(R Z6533 u30 30),Z2401,Z2401⟩,⟨(R Z3234 u64 64),(R Z7297 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z744,Z4708,Z744,Z744⟩,⟨(R Z1737 u42 42),(R Z5577 u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2662,Z6764,Z2662,Z2662⟩,⟨Z3501,Z7436,Z3501,Z3501⟩⟩,⟨⟨(R u4 Z973 4),Z5030,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1944,Z5837,Z1944,Z1944⟩,⟨(R u117 Z2787 117),Z6926,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3758,(R Z7556 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3806,Z7640,(R u65 Z33 65)⟩,⟨Z1018,Z5056,Z1018,Z1018⟩,⟨(R u103 Z2010 103),Z5962,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2885 u64 64),(R Z6958 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4135 u86 86),Z7730,(R Z304 u39 39)⟩,⟨(R u57 Z1242 57),(R Z5190 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2225,Z6342,Z2225,Z2225⟩,⟨Z3085,Z7227,Z3085,Z3085⟩⟩,⟨⟨(R Z651 u73 73),Z4477,(R Z7841 u64 64),(R Z651 u73 73)⟩,⟨(R u78 Z1536 78),(R Z5391 u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u103 Z2447 103),Z6582,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7353 u30 30),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4923,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u103 Z1808 103),Z5686,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2707,Z6818,Z2707,Z2707⟩,⟨Z3591,(R Z7457 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3859,(R Z7659 u64 64),(R u4 Z149 4)⟩,⟨Z1088,(R (R Z5082 u86 86) u90 90),Z1088,Z1088⟩,⟨Z2030,Z6022,Z2030,Z2030⟩,⟨(R u121 Z2935 121),(R Z6992 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4184 u86 86),(R Z7754 u30 30),(R u4 Z346 4)⟩,⟨(R u91 Z1370 91),Z5232,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u48 Z2261 48),Z6422,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7249 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z709,Z4612,Z709,Z709⟩,⟨Z1593,(R Z5415 u90 90),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6658 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3372,(R Z7397 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z875,(R (R Z4948 u90 90) u120 120),Z875,Z875⟩,⟨(R u68 Z1854 68),Z5794,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z6842 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3639,Z7477,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z175,Z3881,(R Z7681 u64 64),Z175⟩,⟨Z1153,(R Z5130 u86 86),Z1153,Z1153⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6098 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2973 121),(R Z7030 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4260 u90 90),(R Z7783 u110 110),(R u1 Z401 1)⟩,⟨(R u91 Z1391 91),Z5291,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2332,Z6482,Z2332,Z2332⟩,⟨Z3199,(R Z7279 u110 110),Z3199,Z3199⟩⟩,⟨⟨Z730,Z4683,Z730,Z730⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5558,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2610,Z6719,Z2610,Z2610⟩,⟨Z3443,Z7423,Z3443,Z3443⟩⟩,⟨⟨Z940,Z4997,Z940,Z940⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5825,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2754 53),Z6906,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3719,(R Z7511 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4087,(R Z7701 u110 110),(R u65 Z219 65)⟩,⟨Z1182,(R (R Z5168 u86 86) u120 120),Z1182,Z1182⟩,⟨Z2196,(R Z6253 u30 30),Z2196,Z2196⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7190,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4375,(R Z7819 u110 110),(R u4 Z566 4)⟩,⟨(R Z1469 u30 30),(R (R Z5336 u90 90) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2407 48),(R Z6541 u30 30),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3244,Z7302,Z3244,Z3244⟩⟩,⟨⟨Z748,Z4724,Z748,Z748⟩,⟨(R u106 Z1746 106),(R Z5581 u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2667,Z6780,Z2667,Z2667⟩,⟨Z3527,Z7441,Z3527,Z3527⟩⟩,⟨⟨(R u4 Z982 4),Z5034,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1948,Z5856,Z1948,Z1948⟩,⟨(R u53 Z2808 53),Z6930,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3762,Z7572,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37778 ok37778)
