import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s36798 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277117) (lf 114361960628286) (lf 90117)) (node (lf 88858040197222780681601030) (lf 139654620708871) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 8855401037858544992332) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 5903633720499123699724) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 8855473077860397006892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 8855473108646722584676) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 104463134605326) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 1116988374160179246) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 1008905279020384308) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1044959918186889238) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007219) (lf 990900779739562006) (lf 2007219) (lf 2007219))) (node (node (lf 4228128795) (lf 981902375571374166) (lf 4228128795) (lf 4228128795)) (node (lf 140200551866543) (lf 1026938369496236086) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195735) (lf 16845766704) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227907) (lf 855774093315112996) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3260753) (lf 122058944790596) (lf 1597575)) (node (lf 7046832169) (lf 8855247897879028072492) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 1144039663368699980) (lf 14698504331) (lf 14698504331)) (node (lf 108807751456828358694338600) (lf 104463000387596) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887797105876965343236) (lf 3424633) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 918829986595913774) (lf 97318524477583) (lf 97318524477583)) (node (lf 16175079633) (lf 1022408384273760268) (lf 16175079633) (lf 16175079633)) (node (lf 15906480301) (lf 7231862348601457147924) (lf 15906480301) (lf 15906480301))) (node (node (lf 83573018345606) (lf 139650056749063) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638307680279) (lf 8265060178308352278580) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769431) (lf 1022408385615937568) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 87971265249306) (lf 2023543) (lf 2023543))) (node (node (lf 6375858199) (lf 139652339130454) (lf 6375858199) (lf 6375858199)) (node (lf 6778593349) (lf 1080989262411497526) (lf 6778593349) (lf 6778593349)) (node (lf 1585320401457315920) (lf 1022435875420307518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293453) (lf 990899681301659686) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3277145) (lf 999920078051590232) (lf 1613957)) (node (lf 3154468875) (lf 8412553061706957799468) (lf 3154468875) (lf 3154468875)) (node (lf 130306960662733) (lf 9150593984532266614870) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803241) (lf 8191029986742780477454) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 783720902088310828) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 7896125293534955274286) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698602707) (lf 1022425976594284558) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 7231817313704694988822) (lf 1974385) (lf 1974385))) (node (node (lf 14563877013) (lf 136348502523958) (lf 14563877013) (lf 14563877013)) (node (lf 136351522816152) (lf 8855446060660679245876) (lf 136351522816152) (lf 136351522816152)) (node (lf 1008925627905540248) (lf 15235022880) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66528440295513) (lf 122056126218266) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2885984291) (lf 1117015860944044037) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 8043744288718243676218) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1013431976714698912) (lf 16845946950) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227941) (lf 990906279042613296) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1106053) (lf 3375461) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 9150548925446248644652) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040730823) (lf 8855473103149164445786) (lf 16040730823) (lf 16040730823)) (node (lf 13355938164704931299370) (lf 7969714093854136991758) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11879587985) (lf 95666571755566) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 8855446057362144362542) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 15234924564) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919587504) (lf 7305658333195195957270) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832378011) (lf 1035930177937129530) (lf 14832378011) (lf 14832378011)) (node (lf 1126004372998013082) (lf 1008908577555300406) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245001371) (lf 1022421580158320678) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056411) (lf 7231979448788838760480) (lf 2056411) (lf 2056411))) (node (node (lf 125905692565667) (lf 139653278654564) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 9150593969139103825978) (lf 7047028807) (lf 7047028807)) (node (lf 130307766132901) (lf 1802339) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309873) (lf 12751192124) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 1044956072580546622) (lf 548875)) (node (lf 127005338427555) (lf 8264925065921484406828) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 8412697194487219961932) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243941) (lf 87970325725196) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 1144046258291081260) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418129) (lf 1144046262049177700) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194605) (lf 114358739402766) (lf 7584194605) (lf 7584194605))) (node (node (lf 3556974613) (lf 837768495663366196) (lf 3556974613) (lf 3556974613)) (node (lf 33538661834773) (lf 1116991671687888948) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976533143) (lf 1022405086678351898) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 990910675344359446) (lf 2023603) (lf 2023603))) (node (node (lf 6375612439) (lf 1026938371845161046) (lf 6375612439) (lf 6375612439)) (node (lf 12819243169) (lf 139652338729014) (lf 12819243169) (lf 12819243169)) (node (lf 140202833862871) (lf 124807857881148) (lf 140202833862871) (lf 140202833862871)) (node (lf 3547567) (lf 104464611000356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3424597) (lf 114362497499206) (lf 1335443)) (node (lf 15637749927) (lf 918828887084285996) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386436) (lf 9150666036628746534988) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136904835916005) (lf 999920072951316492) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13758472331) (lf 3187075) (lf 13758472331) (lf 13758472331)) (node (lf 105015105904783) (lf 1026916379263418414) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178579145) (lf 1022425976460066828) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 9932603412) (lf 7584210991) (lf 7584210991))) (node (node (lf 1677910037) (lf 112159246352438) (lf 1677910037) (lf 1677910037)) (node (lf 11437260579116744491030) (lf 8043744285419708792884) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901657) (lf 1022421579755667488) (lf 8120901657) (lf 8120901657)) (node (lf 7986798679) (lf 855768595756974106) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 1035947770123173978) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 139653412601910) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212113) (lf 15235268670) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195157) (lf 114360350015526) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3391835) (lf 1044957174105440350) (lf 319495)) (node (lf 11611234443) (lf 1144016571476688940) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 9150611998930776129622) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150634525732254580904) (lf 6493947546356924235790) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214731789) (lf 963864884028997639) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 9150503890549486485550) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569875) (lf 16845488142) (lf 14698569875) (lf 14698569875)) (node (lf 62129722499121) (lf 8191048005539336503318) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269787) (lf 17046757430) (lf 1269787) (lf 1269787)) (node (lf 33539064487963) (lf 8855464075059188760628) (lf 33539064487963) (lf 33539064487963)) (node (lf 1117015867454455960) (lf 124805576097828) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1693419988264484952) (lf 91270202834976) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 11476983971) (lf 139653010202720) (lf 11476983971) (lf 11476983971)) (node (lf 14430052551) (lf 8855401027962940342330) (lf 14430052551) (lf 14430052551)) (node (lf 843875) (lf 1044959922079203408) (lf 843875) (lf 843875)) (node (lf 3309863) (lf 8191327243009885143088) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3506533) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 8855419034664868462636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040730767) (lf 1144046261378089050) (lf 16040730767) (lf 16040730767)) (node (lf 1941707) (lf 90169483231246) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 963865986695086126) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 8855464071760653877294) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1022407285433204758) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085497268139327664) (lf 990888685111476246) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10805747853) (lf 1116994971229945914) (lf 10805747853) (lf 10805747853)) (node (lf 4094124085) (lf 1116994970222805046) (lf 4094124085) (lf 4094124085)) (node (lf 9224362949183415074970) (lf 124809335062566) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3113020) (lf 8560145022098342395936) (lf 3113020) (lf 3113020))) (node (node (lf 125906229502117) (lf 1117019160485757030) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352521) (lf 9150611983537613340730) (lf 5973352521) (lf 5973352521)) (node (lf 8707908163813707907236) (lf 15235530846) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359031) (lf 972891874627551292) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 990900782826569796) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 9150368781461153497132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679563) (lf 8412724216084984234060) (lf 1679563) (lf 1679563)) (node (lf 62129454243881) (lf 7674638245168773726220) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403045515) (lf 3424627) (lf 10403045515) (lf 10403045515)) (node (lf 25841409253391) (lf 7896017207143898185774) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078722576) (lf 1144050660229972070) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 893005) (lf 122055320911886) (lf 893005) (lf 893005))) (node (node (lf 12147957909) (lf 1026919680013271092) (lf 12147957909) (lf 12147957909)) (node (lf 1387141674136125460) (lf 8043618184630142189620) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 8191327264458147414166) (lf 1022421579353014298) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859795) (lf 122055857782806) (lf 1859795) (lf 1859795))) (node (node (lf 1812127759) (lf 1080981567373705302) (lf 1812127759) (lf 1812127759)) (node (lf 4765294659) (lf 1117012562409111606) (lf 4765294659) (lf 4765294659)) (node (lf 17114587355) (lf 15235514428) (lf 17114587355) (lf 17114587355)) (node (lf 3227913) (lf 96768163708966) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3408215) (lf 14765572166) (lf 1089541)) (node (lf 1450153) (lf 1026915279751790636) (lf 1450153) (lf 1450153)) (node (lf 12249124497688531337228) (lf 8412697199984778100822) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136904835915977) (lf 81373390077966) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 7527109347266800336942) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 1044959917515800588) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974511) (lf 118757188632596) (lf 1974511) (lf 1974511))) (node (node (lf 5972893717) (lf 123154362794038) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730988573316399126) (lf 8855401024664405458996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 1022431475360464928) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114800375) (lf 8191210137324945391642) (lf 17114800375) (lf 17114800375))) (node (node (lf 1319065) (lf 139652607549530) (lf 1319065) (lf 1319065)) (node (lf 8412634141899923931268) (lf 7896125300132025040954) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025113761) (lf 1044959921273897028) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326231) (lf 855780690384879664) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3539291) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 8412634126500250615852) (lf 12550758539) (lf 12550758539)) (node (lf 8117504253868195217548) (lf 1144046261109653590) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893003) (lf 7969687072256372719630) (lf 893003) (lf 893003))) (node (node (lf 5436088337) (lf 1035922481221517356) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 8855401021365870575662) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973254165) (lf 1022413882368851988) (lf 5973254165) (lf 5973254165)) (node (lf 13577312605488510795824) (lf 720658407778156566) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698111123) (lf 963872583764852794) (lf 14698111123) (lf 14698111123)) (node (lf 11584825526706189451290) (lf 9150620987438333214772) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1558297154224209946) (lf 1022435873675477028) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 16712130793) (lf 8191147090228696973344) (lf 16712130793) (lf 16712130793))) (node (node (lf 55528894275619) (lf 1080989263820882020) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 8412697184591615311930) (lf 15503777987) (lf 15503777987)) (node (lf 1859779) (lf 124809335472216) (lf 1859779) (lf 1859779)) (node (lf 3522861) (lf 122057602613296) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646725) (lf 3457383) (lf 1646725) (lf 1646725)) (node (lf 95119232770189) (lf 8486511174787770613804) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040648847) (lf 9150612004428334268512) (lf 16040648847) (lf 16040648847)) (node (lf 1958091) (lf 855761998687207438) (lf 1958091) (lf 1958091))) (node (node (lf 10134659219) (lf 1008901983103090734) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 1144040760867078190) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 1022425977131155478) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 811091) (lf 7674701301061115166742) (lf 811091) (lf 811091))) (node (node (lf 87971266199692) (lf 981896874993221639) (lf 87971266199692) (lf 87971266199692)) (node (lf 1564735) (lf 1008918473160097846) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 124806381404208) (lf 14832853197) (lf 14832853197)) (node (lf 140204310257855) (lf 118757993938976) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412526040113556504708) (lf 139653412872294) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 1144040761672384570) (lf 14027399367) (lf 14027399367)) (node (lf 61029808136231) (lf 5903597691702104670220) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522871) (lf 14496235580) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 114362363281476) (lf 1597573)) (node (lf 3288670247) (lf 7896017206044386557996) (lf 3288670247) (lf 3288670247)) (node (lf 1663171) (lf 1144037464345411660) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 9395732492) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 8855247898978539700270) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948557) (lf 1022399588180606988) (lf 16174948557) (lf 16174948557)) (node (lf 16175177933) (lf 82473304375316) (lf 16175177933) (lf 16175177933))) (node (node (lf 5838675991) (lf 1080962875676033076) (lf 5838675991) (lf 5838675991)) (node (lf 16443154597) (lf 9150422829054728552500) (lf 16443154597) (lf 16443154597)) (node (lf 9076798001593970114710) (lf 1130525562596212762) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 7231844337501482516506) (lf 16712114405) (lf 16712114405))) (node (node (lf 6375563279) (lf 1117010364392734806) (lf 6375563279) (lf 6375563279)) (node (lf 14161584323) (lf 1080987063388209206) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1859644) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178765) (lf 7969849215037097885734) (lf 3178765) (lf 3178765)))) (node (node (node (lf 565253) (lf 3539287) (lf 999920077514719312) (lf 565253)) (node (lf 3154485291) (lf 7527109346167288709164) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 1144034166481567830) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789388457) (lf 7010438366023221690382) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 8412553062806469427246) (lf 1450033) (lf 1450033)) (node (lf 712787) (lf 1022401787338113038) (lf 712787) (lf 712787)) (node (lf 16040911023) (lf 5903651740395191353366) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253527) (lf 126452897726518) (lf 1253527) (lf 1253527)) (node (lf 16711590057) (lf 9150566944242804670516) (lf 16711590057) (lf 16711590057)) (node (lf 136903762043033) (lf 1022439171941974048) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783959) (lf 114359544709146) (lf 17114783959) (lf 17114783959))) (node (node (lf 1843361) (lf 1035951068523839584) (lf 1843361) (lf 1843361)) (node (lf 1630279) (lf 8486421110491804434490) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 1022435875957178438) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244321) (lf 104465416306736) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3440993) (lf 598033) (lf 598033)) (node (lf 24741897609229) (lf 8265105209906579554348) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 9150593986731289870426) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909355) (lf 84671925010446) (lf 909355) (lf 909355))) (node (node (lf 11879456911) (lf 139649520541740) (lf 11879456911) (lf 11879456911)) (node (lf 11879686313) (lf 8855419035764380090414) (lf 11879686313) (lf 11879686313)) (node (lf 186922882859028) (lf 1022431474555158548) (lf 186922882859028) (lf 186922882859028)) (node (lf 132507057856721) (lf 990879889018322966) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120409073868939) (lf 1008908580172857402) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911211163) (lf 1144050656874528820) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350219) (lf 15235055652) (lf 122610379350219) (lf 122610379350219)) (node (lf 16712114393) (lf 972865486348320800) (lf 16712114393) (lf 16712114393))) (node (node (lf 88255274414891845003001860) (lf 1117018060974129252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 1144034164602519610) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 15235481688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 972881979022753852) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384601) (lf 3359083) (lf 1384601) (lf 1384601)) (node (lf 792728653582860428) (lf 8486529189186280128556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071971074081079438) (lf 1144040764222521440) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056395) (lf 7969849201842958352398) (lf 2056395) (lf 2056395))) (node (node (lf 10403111059) (lf 1080959577006932014) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 837768490630168628) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 120956346195990) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023669) (lf 8560145016600784257046) (lf 2023669) (lf 2023669))) (node (node (lf 120956615032972) (lf 139651668025420) (lf 120956615032972) (lf 120956615032972)) (node (lf 4228309039) (lf 1117004865827602486) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034775) (lf 124809335144496) (lf 53332690034775) (lf 53332690034775)) (node (lf 1148555360443547838) (lf 127554087092256) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 56628003282983) (lf 139654083772423) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564270277) (lf 8043744298613848326220) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 78074720927756) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 15570108476) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 990910678028714046) (lf 90119)) (node (lf 88859811084653856798556166) (lf 139654620831864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 9150548943038434689100) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076843046387410583718) (lf 82472767504396) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693858444) (lf 9150620983040286703660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843418185) (lf 9150621013826612281444) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194661) (lf 107761669537806) (lf 7584194661) (lf 7584194661))) (node (node (lf 7748434236364146507923) (lf 139649654759470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837768498751226002) (lf 1026919677798301748) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 10067140630) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056439) (lf 108861718052886) (lf 2056439) (lf 2056439))) (node (node (lf 6375612443) (lf 1008923973201428566) (lf 6375612443) (lf 6375612443)) (node (lf 139650796044462) (lf 1035945568885194806) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101321435) (lf 104460248924220) (lf 15101321435) (lf 15101321435)) (node (lf 3260675) (lf 120957285400612) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3342673) (lf 127556503011396) (lf 1204363)) (node (lf 11342766245) (lf 9150395803058917769260) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 8855473095452583051340) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 108861046964236) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015240155279) (lf 963865983540707374) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101206673) (lf 1022413881831981068) (lf 15101206673) (lf 15101206673)) (node (lf 1080994217999302828) (lf 990882087907393556) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 963853893275631750) (lf 139650057429044) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 30239992635415) (lf 8855355988668131672116) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967257) (lf 1022413883174158368) (lf 8120967257) (lf 8120967257)) (node (lf 8121147495) (lf 91269800181786) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375858191) (lf 1008926172224684122) (lf 6375858191) (lf 6375858191)) (node (lf 6778626117) (lf 1117018059967332406) (lf 6778626117) (lf 6778626117)) (node (lf 1585320401457315872) (lf 120959030550590) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326221) (lf 107763280150566) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3293529) (lf 14765719640) (lf 1105927)) (node (lf 11745468587) (lf 8486340038001930223660) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 1144037465016500310) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579048063176) (lf 8559964868217642598414) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140973581) (lf 810742499852582956) (lf 1140973581) (lf 1140973581)) (node (lf 62125695672337) (lf 8043699246124900122670) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134467) (lf 1022431474152505358) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913489) (lf 7674539171474529533974) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1319065) (lf 17046093829) (lf 1319065) (lf 1319065)) (node (lf 1531963) (lf 9150593965840568942644) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 16845635616) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1693419988264484952) (lf 127553684439066) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 11208532131) (lf 1117015861816655968) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 8265105217603160948794) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976446263456) (lf 1022435876628267088) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260709) (lf 8191291214212866113584) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3391845) (lf 1187975) (lf 1187975)) (node (lf 33538124849165) (lf 1144031964639707180) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027382927) (lf 9150621008329054142554) (lf 14027382927) (lf 14027382927)) (node (lf 1958125) (lf 990879888481452046) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 837765197128482862) (lf 14027071633) (lf 14027071633)) (node (lf 16174686377) (lf 9150593962542034059310) (lf 16174686377) (lf 16174686377)) (node (lf 65427317923927) (lf 16845537300) (lf 65427317923927) (lf 65427317923927)) (node (lf 8892402629997261095088) (lf 7969741119849947774998) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094669) (lf 1080966174076698682) (lf 10403094669) (lf 10403094669)) (node (lf 1126002723126591642) (lf 1026922976333217846) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675210) (lf 1022425978204897318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056379) (lf 7969849211738563002400) (lf 2056379) (lf 2056379))) (node (node (lf 125906229436579) (lf 1080990363332509798) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 1144037463137452090) (lf 5436416069) (lf 5436416069)) (node (lf 128108474179749) (lf 1859804) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375413) (lf 120959432949820) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 14765506622) (lf 286739)) (node (lf 783718705347707014) (lf 8412499018511429255212) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5167996939) (lf 8486484170782192386124) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755045) (lf 90169349013516) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 1144050656337657900) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716473473078755400) (lf 1144050660095754340) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 893029) (lf 118756785979406) (lf 893029) (lf 893029))) (node (node (lf 10182836929063844724740) (lf 963869285229969460) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 139650056765492) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068439) (lf 1130491477735243802) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056419) (lf 118757322850326) (lf 2056419) (lf 2056419))) (node (node (lf 4228128783) (lf 1035945570965700694) (lf 4228128783) (lf 4228128783)) (node (lf 1450145) (lf 1008926169741606966) (lf 1450145) (lf 1450145)) (node (lf 17114603743) (lf 124808529051708) (lf 17114603743) (lf 17114603743)) (node (lf 3383707) (lf 990910676283883556) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3473749) (lf 8560262136579375169606) (lf 1597587)) (node (lf 11879653541) (lf 963864884029079596) (lf 11879653541) (lf 11879653541)) (node (lf 12248998395249496195084) (lf 1144046260438564940) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136905372803303) (lf 14765096972) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11611021453) (lf 3219847) (lf 11611021453) (lf 11611021453)) (node (lf 105015105872015) (lf 1080959575597170734) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353741) (lf 1022431474018287628) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449927727) (lf 104463537258516) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797335) (lf 117656670355510) (lf 2214797335) (lf 2214797335)) (node (lf 11437512784544503578662) (lf 8265105214304626065460) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 1130507970812559392) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798647) (lf 10335256602) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509830169) (lf 1080983766262743130) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311491) (lf 1117024657037197366) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212065) (lf 16845881406) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227925) (lf 118758396592166) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3440987) (lf 14899970142) (lf 581639)) (node (lf 11745452195) (lf 7896125292435443646508) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 1144039664039788630) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579047833768) (lf 7010456380421731205134) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288473613) (lf 1008900883457245228) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 1144026467215704110) (lf 11879702701) (lf 11879702701)) (node (lf 981902380672499858) (lf 1022399588717477908) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129454063665) (lf 8559982887014198624278) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6107127819) (lf 918836587491065914) (lf 6107127819) (lf 6107127819)) (node (lf 11584834534455804051498) (lf 9150611980239078457396) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1794139) (lf 1022424878559035428) (lf 1794139) (lf 1794139)) (node (lf 1693419988264484952) (lf 7674638256163890004000) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013854883) (lf 139653010219104) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 9150548933142830039098) (lf 15503794375) (lf 15503794375)) (node (lf 811075) (lf 15235416144) (lf 811075) (lf 811075)) (node (lf 3375405) (lf 118759067680816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187973) (lf 3359079) (lf 1187973) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 9150566939844758159404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13624729743) (lf 1144050659424665690) (lf 13624729743) (lf 13624729743)) (node (lf 1941675) (lf 91268994875406) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 963865986829303854) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 9150611976940543574062) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1022408384944848918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 96767089967126) (lf 974947) (lf 974947))) (node (node (lf 14832378005) (lf 139650460065850) (lf 14832378005) (lf 14832378005)) (node (lf 4094124077) (lf 139650459451446) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956382669815962) (lf 1044959919260631078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 25502253116) (lf 104464342564896) (lf 25502253116) (lf 25502253116))) (node (node (lf 6641602578041397330052) (lf 139653412601861) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 1144039662160740410) (lf 7047094345) (lf 7047094345)) (node (lf 9003056068993060733092) (lf 16846143582) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408183) (lf 999913472794427452) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 8560181070686570725444) (lf 1138821)) (node (lf 1035923583015338118) (lf 1144009974406823980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 8486511192379956658252) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 96766418878476) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 3473779) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 8043591159733843034158) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461164236816) (lf 1144050660901060720) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 892973) (lf 127552879132686) (lf 892973) (lf 892973))) (node (node (lf 810731505810817156) (lf 1026919680147488820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170917) (lf 8264979113515059462196) (lf 12148170917) (lf 12148170917)) (node (lf 9076798002144061571222) (lf 1130507970409906202) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859763) (lf 127553416003606) (lf 1859763) (lf 1859763))) (node (node (lf 4228079639) (lf 1117010363385823237) (lf 4228079639) (lf 4228079639)) (node (lf 97322144410151951708749891) (lf 139652607197238) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 17114587351) (lf 124809468690492) (lf 17114587351) (lf 17114587351)) (node (lf 3260681) (lf 855775192826740774) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3424599) (lf 122059079008326) (lf 106501)) (node (lf 15637815465) (lf 1080958476085542956) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301387) (lf 8486484176279750525014) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835915945) (lf 5682272792713718054926) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 7896044228741662457902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353681) (lf 15234859020) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194287) (lf 999920073488187412) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972959257) (lf 125353251864630) (lf 5972959257) (lf 5972959257)) (node (lf 1482921) (lf 9150548929844295155764) (lf 1482921) (lf 1482921)) (node (lf 136904298930391) (lf 1022435873407041568) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130791) (lf 8560145018799807512602) (lf 16712130791) (lf 16712130791))) (node (node (lf 15100813465) (lf 139652607565914) (lf 15100813465) (lf 15100813465)) (node (lf 1026930679425286276) (lf 8043699252721969889338) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961617) (lf 15235317828) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359007) (lf 120958090706992) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 8855355984270085161004) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 1144050659156230230) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892971) (lf 990876589946519566) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 1080958477495304236) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 9150548926545760272430) (lf 11879702673) (lf 11879702673)) (node (lf 186922882973764) (lf 124804502355988) (lf 186922882973764) (lf 186922882973764)) (node (lf 13577312604388730732592) (lf 7010483406417541988374) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627467) (lf 963872580610506759) (lf 12550627467) (lf 12550627467)) (node (lf 11584834533905444192282) (lf 1144040761269731380) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558295504352788506) (lf 124809335046180) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 16712130777) (lf 96767761055776) (lf 16712130777) (lf 16712130777))) (node (node (lf 55528894308389) (lf 1080989262411497479) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 8486484160886587736122) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 1022439175700070488) (lf 1859747) (lf 1859747)) (node (lf 3359023) (lf 127555160834096) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253521) (lf 3506535) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 8855446056262632734764) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845455) (lf 1144039664710877280) (lf 16040845455) (lf 16040845455)) (node (lf 1958059) (lf 120955809005582) (lf 1958059) (lf 1958059))) (node (node (lf 10403094675) (lf 1026916381478387758) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 9150666020136072118318) (lf 3691405331) (lf 3691405331)) (node (lf 122610110882003) (lf 1022431474689376278) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 7969849206241004863510) (lf 811059) (lf 811059))) (node (node (lf 990879889287708812) (lf 1008918475777507404) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 34638576148527) (lf 1026932871938015286) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 1022424879364341808) (lf 15101305037) (lf 15101305037)) (node (lf 140203773386943) (lf 999920074293493792) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526040113757855876) (lf 1117024657909678192) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270279) (lf 9150666026733141884986) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 6124958620587021942796) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 122060555403324) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 118760409858116) (lf 1138823)) (node (lf 7046766631) (lf 8043591158634331406380) (lf 7046766631) (lf 7046766631)) (node (lf 1794251) (lf 8486529206778466173004) (lf 1794251) (lf 1794251)) (node (lf 66527500738601) (lf 7231979437793722482700) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7453250302387237781643) (lf 3309943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 9150395804158429397038) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432081) (lf 1022401787203895308) (lf 14027432081) (lf 14027432081)) (node (lf 16175177901) (lf 84672327663636) (lf 16175177901) (lf 16175177901))) (node (node (lf 5838659603) (lf 1116991672560844852) (lf 5838659603) (lf 5838659603)) (node (lf 16443154581) (lf 1144016572013559860) (lf 16443154581) (lf 16443154581)) (node (lf 1777753) (lf 1044959918455324698) (lf 1777753) (lf 1777753)) (node (lf 16712114357) (lf 7969714100451206758426) (lf 16712114357) (lf 16712114357))) (node (node (lf 6375858203) (lf 139652338728965) (lf 6375858203) (lf 6375858203)) (node (lf 14161633475) (lf 1117015860944044086) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 2056252) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 990896382766727206) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3178841) (lf 14765654096) (lf 1155205)) (node (lf 3959791659) (lf 7896044227642150830124) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 8412724221582542372950) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835899593) (lf 7231799294908138962958) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745239183) (lf 3383707) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688749) (lf 8855274920576303972398) (lf 62125695688749) (lf 62125695688749)) (node (lf 745555) (lf 1022405085873045518) (lf 745555) (lf 745555)) (node (lf 2089199) (lf 6493947550754970746902) (lf 2089199) (lf 2089199))) (node (node (lf 14563877015) (lf 131950321729590) (lf 14563877015) (lf 14563877015)) (node (lf 16711590041) (lf 1144034164199866420) (lf 16711590041) (lf 16711590041)) (node (lf 136904298930377) (lf 1130525562998865952) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781975) (lf 118757591285786) (lf 16577781975) (lf 16577781975))) (node (node (lf 15100813465) (lf 1035951068658057312) (lf 15100813465) (lf 15100813465)) (node (lf 56630687899719) (lf 8855355991966666555450) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976714764496) (lf 1022439174492110918) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277089) (lf 107763951239216) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335897) (lf 3473761) (lf 335897) (lf 335897)) (node (lf 33538124898317) (lf 8412679162496524402732) (lf 33538124898317) (lf 33538124898317)) (node (lf 14966989003) (lf 1144037465284935770) (lf 14966989003) (lf 14966989003)) (node (lf 811083) (lf 6493974567954688507918) (lf 811083) (lf 811083))) (node (node (lf 14026940559) (lf 139649520558124) (lf 14026940559) (lf 14026940559)) (node (lf 132503030833321) (lf 9150566940944269787182) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 1022435872601735188) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 8191075027137100775446) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 981886983751221386) (lf 1026922978548154426) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 102816351084699) (lf 918836583665713206) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350171) (lf 16845668388) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712016089) (lf 120957016965152) (lf 16712016089) (lf 16712016089))) (node (node (lf 88255274414894044026257412) (lf 139653278367749) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 8412724206189379584058) (lf 4899528773) (lf 4899528773)) (node (lf 13134568226422340206660) (lf 16846094424) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522863) (lf 120959030247484) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646745) (lf 3391851) (lf 1646745) (lf 1646745)) (node (lf 1062946280693907620) (lf 8855464070661142249516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1071978771065159822) (lf 9150666047623862812768) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056363) (lf 990896381156114446) (lf 2056363) (lf 2056363))) (node (node (lf 12013723795) (lf 1080959575597105159) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 918833285130797108) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 124809334931478) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056437) (lf 104463671476246) (lf 2056437) (lf 2056437))) (node (node (lf 120957017686156) (lf 139651667558407) (lf 120957017686156) (lf 120957017686156)) (node (lf 12819325103) (lf 139651667558454) (lf 12819325103) (lf 12819325103)) (node (lf 6510338139) (lf 1022439173015715888) (lf 6510338139) (lf 6510338139)) (node (lf 1148555359906676926) (lf 747687702123823140) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 56628540153895) (lf 139654083960944) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012101) (lf 8265105227498765598796) (lf 15638012101) (lf 15638012101)) (node (lf 135805189808295) (lf 666609714691473420) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506491) (lf 7969876249829001691198) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155659) (lf 3547567) (lf 118760007204926) (lf 155659)) (node (lf 88859811120682653817520134) (lf 6862972516317008347180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1144031966787190860) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 6493974566855176880140) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 3408241) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 1144040760732860460) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1144040764490956900) (lf 62128917192781) (lf 62128917192781)) (node (lf 925805) (lf 108861181181966) (lf 925805) (lf 925805))) (node (node (lf 1220629) (lf 139649654775854) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1035926877187260468) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 15234940950) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023651) (lf 990906277297782806) (lf 2023651) (lf 2023651))) (node (node (lf 2214780943) (lf 1008923973335646294) (lf 2214780943) (lf 2214780943)) (node (lf 1564849) (lf 1080981565829988406) (lf 1564849) (lf 1564849)) (node (lf 140202833862875) (lf 124807320944700) (lf 140202833862875) (lf 140202833862875)) (node (lf 3416479) (lf 11006345252) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3375445) (lf 990906280519008326) (lf 1335435)) (node (lf 11879653543) (lf 1144013272941756460) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 9150621000632472748108) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205353373736) (lf 114358605185036) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887797121270329483268) (lf 3473785) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403519221903) (lf 981880382318624814) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948497) (lf 124803965485068) (lf 16174948497) (lf 16174948497)) (node (lf 1957999) (lf 7010510426915794632724) (lf 1957999) (lf 1957999))) (node (node (lf 117657945956486) (lf 102263507337270) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638307581975) (lf 9150503893848021368884) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288921) (lf 87967574491168) (lf 6510288921) (lf 6510288921)) (node (lf 8121147479) (lf 7010555466210603302938) (lf 8121147479) (lf 8121147479))) (node (node (lf 10551816850932691550222) (lf 1008926172358901850) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 97926681079912863791333380) (lf 139653278367798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457250336) (lf 1130525565012131902) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162383) (lf 108862791794726) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122887) (lf 3342681) (lf 122060286967896) (lf 122887)) (node (lf 11611234467) (lf 8855274919476792344620) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 8486529212276024311894) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063144) (lf 82472901722126) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214731791) (lf 94566925910060) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 8265060175009817395246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 124809334865934) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 7969687076654419230742) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563942553) (lf 17046741046) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399027) (lf 1144037462734798900) (lf 34638710399027) (lf 34638710399027)) (node (lf 1117012018962432152) (lf 1022408385884373028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 206716307161192) (lf 90170691190816) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11476967587) (lf 1117015860944044039) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504451858438) (lf 8412679170193105797178) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1013430876934635680) (lf 124809335406672) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309861) (lf 114361021104176) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253511) (lf 3424613) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 8265123224305089069100) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845521) (lf 1144040763819868250) (lf 16040845521) (lf 16040845521)) (node (lf 1941731) (lf 8191075022739054264334) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 837765197262700590) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 1144037462332145710) (lf 16174686353) (lf 16174686353)) (node (lf 52232775720983) (lf 1022401787874983958) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085498367919390896) (lf 91269531746326) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14832328853) (lf 1080966174210916410) (lf 14832328853) (lf 14832328853)) (node (lf 9224227823600260169882) (lf 1035930175722176566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 1022431475763118118) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3113068) (lf 990896382364074016) (lf 3113068) (lf 3113068))) (node (node (lf 99517413531813) (lf 1080990363466727526) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286981) (lf 8486529196882861523002) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229124) (lf 2056412) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 13153894460) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 122058542137406) (lf 548883)) (node (lf 8486285992611741450374) (lf 8486285994806401679404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107521091) (lf 9150566957436944203852) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642343) (lf 747674507984289804) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3359091) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 810743594062610478) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632368042000) (lf 9150666050922397696102) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7315693645) (lf 999920073085534222) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268876947) (lf 981883683739484212) (lf 10268876947) (lf 10268876947)) (node (lf 33538661720085) (lf 7527109350565335220276) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 1022408385213284378) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056403) (lf 999920073622405142) (lf 2056403) (lf 2056403))) (node (node (lf 6375612431) (lf 1035945571099918422) (lf 6375612431) (lf 6375612431)) (node (lf 12752126112) (lf 1026940568519524406) (lf 12752126112) (lf 12752126112)) (node (lf 14967070935) (lf 124809065988156) (lf 14967070935) (lf 14967070935)) (node (lf 3178761) (lf 118758262374436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3490133) (lf 118760544075846) (lf 1597603)) (node (lf 1384613) (lf 981879282806997036) (lf 1384613) (lf 1384613)) (node (lf 12249124497688531386380) (lf 1144050658485141580) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404873) (lf 122055186694156) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758505101) (lf 3375485) (lf 13758505101) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 1116988373153005614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 124809334849548) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 107762072190996) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893719) (lf 119855693643830) (lf 5972893719) (lf 5972893719)) (node (lf 11437512784544503578646) (lf 8412679166894570913844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 1022424878290599968) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986667575) (lf 7674701303260138422298) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830161) (lf 1080983766396960858) (lf 6509830161) (lf 6509830161)) (node (lf 125907840344261) (lf 139654083772470) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179345) (lf 1022431477776384068) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277077) (lf 14765309990) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3473755) (lf 15571058792) (lf 1171591)) (node (lf 12550791339) (lf 8043699245025388494892) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 9150621006130030886998) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052578913616040) (lf 7231817309306648477710) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435957261) (lf 1008900883591462956) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 8043744282121173909550) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973368901) (lf 1022405086275698708) (lf 5973368901) (lf 5973368901)) (node (lf 13577312605488510992464) (lf 84672461881366) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6107389979) (lf 918836583665713159) (lf 6107389979) (lf 6107389979)) (node (lf 11584834534455804051482) (lf 1144039661758087220) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1558297154224275530) (lf 1130511269615927332) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 206716307046488) (lf 7969786161343779700768) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 8338730055520019054755) (lf 1035953267547095140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 1144031965579231290) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876195) (lf 16846028880) (lf 1876195) (lf 1876195)) (node (lf 3440941) (lf 999920075367235632) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253509) (lf 3408231) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 1144034163662995500) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966939791) (lf 8486529217773582450784) (lf 14966939791) (lf 14966939791)) (node (lf 1958115) (lf 7010555459613533536270) (lf 1958115) (lf 1958115))) (node (node (lf 1812111379) (lf 981880385204600878) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1144039661355434030) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1022413882503069718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 855766396733718550) (lf 974931) (lf 974931))) (node (node (lf 14832377997) (lf 139650460082234) (lf 14832377997) (lf 14832377997)) (node (lf 4094074925) (lf 963882476215304246) (lf 4094074925) (lf 4094074925)) (node (lf 123709890977997) (lf 15235072038) (lf 123709890977997) (lf 123709890977997)) (node (lf 25502253116) (lf 107762877497376) (lf 25502253116) (lf 25502253116))) (node (node (lf 8412490009117514285188) (lf 139653412855910) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 8855473085556978401338) (lf 7047159881) (lf 7047159881)) (node (lf 9003074083391570215076) (lf 15571116136) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424567) (lf 13959299132) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 108864805060676) (lf 1204357)) (node (lf 1384489) (lf 810742494550982700) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 8855446073854818779212) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227529) (lf 855760899175579660) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624270987) (lf 3506547) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 8264952088618760306734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432137) (lf 1022395190134030348) (lf 14027432137) (lf 14027432137)) (node (lf 7315497005) (lf 5903633724897170210836) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 1035926879268028468) (lf 1237015) (lf 1237015)) (node (lf 12148170901) (lf 8412553066105004310580) (lf 12148170901) (lf 12148170901)) (node (lf 9076770979996205891734) (lf 1022431474957811738) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1728691) (lf 720660606801412122) (lf 1728691) (lf 1728691))) (node (node (lf 6375563287) (lf 1117010364258517078) (lf 6375563287) (lf 6375563287)) (node (lf 13356277955) (lf 1026943867054456886) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 127558583386172) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293449) (lf 882796790993616934) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3473751) (lf 127556637229126) (lf 172037)) (node (lf 1908905) (lf 1116987273641377836) (lf 1908905) (lf 1908905)) (node (lf 114912724082829) (lf 8855419057754612645974) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 5903633721598635327502) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3154255887) (lf 3473789) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715618958) (lf 8043618181331607306286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609772716176) (lf 16845471756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718439) (lf 14765162516) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 125353386082358) (lf 10268893333) (lf 10268893333)) (node (lf 1482905) (lf 1144031965176578100) (lf 1482905) (lf 1482905)) (node (lf 123709622509721) (lf 120957017284640) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130775) (lf 104463939911706) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319057) (lf 1026943867054456839) (lf 1319057) (lf 1319057)) (node (lf 1026932878448541828) (lf 8265060181606887161914) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961569) (lf 16845930564) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522847) (lf 11811651632) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204817) (lf 3375457) (lf 204817) (lf 204817)) (node (lf 1417261) (lf 1144026467081486380) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 8412724223781565628506) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909411) (lf 8191048001141289992206) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 1080958477629521964) (lf 9731956877) (lf 9731956877)) (node (lf 16174686383) (lf 1144031964773924910) (lf 16174686383) (lf 16174686383)) (node (lf 186922882973716) (lf 1022421578950361108) (lf 186922882973716) (lf 186922882973716)) (node (lf 132507192074449) (lf 7231844335302459260950) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698111115) (lf 981886982274367546) (lf 14698111115) (lf 14698111115)) (node (lf 105015911276715) (lf 9150666023434607001652) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287405265141786) (lf 1022439172210409508) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136905641238745) (lf 855771894291857440) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 55528894341157) (lf 1080989263955099748) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 8855419042361449857082) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 1044959922616074328) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 882809985133166652) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384593) (lf 3539303) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 9150593961442522431532) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065159878) (lf 8855473106447699329120) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1859787) (lf 9529950222) (lf 1859787) (lf 1859787))) (node (node (lf 12013707411) (lf 1035923580867362862) (lf 12013707411) (lf 12013707411)) (node (lf 3959840803) (lf 1144046258425298990) (lf 3959840803) (lf 3959840803)) (node (lf 119311441748167) (lf 972859989528608790) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 990896381692985366) (lf 679987) (lf 679987))) (node (node (lf 120957017735316) (lf 1035940073541779532) (lf 120957017735316) (lf 120957017735316)) (node (lf 4228341815) (lf 1035940071326974006) (lf 4228341815) (lf 4228341815)) (node (lf 123160135155916) (lf 1022431476434206768) (lf 123160135155916) (lf 123160135155916)) (node (lf 1148555360443678942) (lf 14765260832) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368103) (lf 1117024658043895920) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 1144046259230605370) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 6493893502061884063756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 1802300) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 999920076709412932) (lf 1204359)) (node (lf 3288670245) (lf 8264952087519248678956) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 8855464088253328293964) (lf 1663115) (lf 1663115)) (node (lf 66528037642313) (lf 7969849200743446724620) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 1144013273075974190) (lf 105015240155307) (lf 105015240155307)) (node (lf 15101206729) (lf 1022405085738827788) (lf 15101206729) (lf 15101206729)) (node (lf 15906676941) (lf 7969714097152671875092) (lf 15906676941) (lf 15906676941))) (node (node (lf 5838921751) (lf 139650056749061) (lf 5838921751) (lf 5838921751)) (node (lf 1098977826827436180) (lf 7896125296833490157620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288983) (lf 15234973722) (lf 6510288983) (lf 6510288983)) (node (lf 16443547829) (lf 990879889286758426) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228046863) (lf 139652339114070) (lf 4228046863) (lf 4228046863)) (node (lf 8338874188302428700867) (lf 139653009899574) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 1022431477373730878) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244301) (lf 8191210143922015158310) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3211609) (lf 122059750096976) (lf 1220741)) (node (lf 3154468899) (lf 8043618180232095678508) (lf 3154468899) (lf 3154468899)) (node (lf 130306155323589) (lf 8486511197877514797142) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899561) (lf 7674521152677973508110) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745222795) (lf 17046757381) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688745) (lf 9150422825756193669166) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 1022408384407977998) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 693636810013884438) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780629) (lf 131950455947318) (lf 10805780629) (lf 10805780629)) (node (lf 2039977) (lf 8412724202890844700724) (lf 2039977) (lf 2039977)) (node (lf 136904298930329) (lf 1044959918857977888) (lf 136904298930329) (lf 136904298930329)) (node (lf 1144050661371723990) (lf 999920073890840602) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 15100813457) (lf 1080987064797626464) (lf 15100813457) (lf 15100813457)) (node (lf 56630687883331) (lf 9150503897146556252218) (lf 56630687883331) (lf 56630687883331)) (node (lf 8302034753247350751392) (lf 1044959921408114758) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178789) (lf 108863462883376) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598057) (lf 3490145) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 8486466138791496826924) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415695) (lf 9150612001129799385178) (lf 14027415695) (lf 14027415695)) (node (lf 811051) (lf 7010483402019495477262) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 810743599364210734) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 1144034163797213230) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721043) (lf 124809334915092) (lf 52232775721043) (lf 52232775721043)) (node (lf 132506789224625) (lf 8560009908611962896406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805797013) (lf 1026922978682372154) (lf 10805797013) (lf 10805797013)) (node (lf 1126004372998078634) (lf 963872580610506806) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 121510733439131) (lf 1022413883576811558) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521933528) (lf 999887084515196960) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414894044227608580) (lf 139653278638180) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416071) (lf 8486511182484352008250) (lf 5436416071) (lf 5436416071)) (node (lf 13134568226422340206628) (lf 124809469722718) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211569) (lf 999903577189630012) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646761) (lf 3457387) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065127054) (lf 1144046261780742240) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1663147) (lf 8191210130727875624974) (lf 1663147) (lf 1663147))) (node (node (lf 14161207443) (lf 1080959577141149742) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 963869282075590708) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 999881587292880918) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007267) (lf 990899680227917846) (lf 2007267) (lf 2007267))) (node (node (lf 2214813719) (lf 139651668041804) (lf 2214813719) (lf 2214813719)) (node (lf 17114325179) (lf 981902372551442486) (lf 17114325179) (lf 17114325179)) (node (lf 6510338135) (lf 1044959919931719728) (lf 6510338135) (lf 6510338135)) (node (lf 9408965512754617893054) (lf 91270471270436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 56628003266595) (lf 139654620708869) (lf 56628003266595) (lf 56628003266595)) (node (lf 14564335817) (lf 8412679180088710447180) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 7010429357724455305228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 107764890763326) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286731) (lf 3490115) (lf 999920076306759742) (lf 286731)) (node (lf 127005338443943) (lf 7895990184446622285868) (lf 127005338443943) (lf 127005338443943)) (node (lf 5167996995) (lf 8265123241897275113548) (lf 5167996995) (lf 5167996995)) (node (lf 1908841) (lf 7674566187574735667212) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3441009) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349415) (lf 9150666019036560490540) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750395921) (lf 9150666049822886068324) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194637) (lf 990906276760911886) (lf 7584194637) (lf 7584194637))) (node (node (lf 3556941843) (lf 98964972421172) (lf 3556941843) (lf 3556941843)) (node (lf 33538661834789) (lf 1080962874132054068) (lf 33538661834789) (lf 33538661834789)) (node (lf 118211661586583) (lf 16845553686) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 114359276273686) (lf 2023635) (lf 2023635))) (node (node (lf 4228128791) (lf 1026938369496236039) (lf 4228128791) (lf 4228128791)) (node (lf 1564833) (lf 1117010363385823286) (lf 1564833) (lf 1564833)) (node (lf 15101321431) (lf 124807723647036) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 990896382632509476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3391829) (lf 8560226107782356140102) (lf 1597579)) (node (lf 1384615) (lf 837764092583657516) (lf 1384615) (lf 1384615)) (node (lf 44535388872717) (lf 1144040762880344140) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404901) (lf 118756651761676) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11610988683) (lf 3506553) (lf 11610988683) (lf 11610988683)) (node (lf 96218744414351) (lf 1008901980485500974) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556937) (lf 1130511268005314572) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 96766955749396) (lf 7584211047) (lf 7584211047))) (node (node (lf 117657878806662) (lf 112159112134710) (lf 117657878806662) (lf 117657878806662)) (node (lf 65424633159703) (lf 1144026467618357300) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 124805307662368) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 96767358402586) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960982613441822734) (lf 1035947769988956250) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 112713432342723) (lf 1080990361923141686) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212121) (lf 12751495230) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178773) (lf 990906278371524646) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 3359067) (lf 127557845188696) (lf 188423)) (node (lf 12550774955) (lf 9150422824656682041388) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629957) (lf 8855464093750886432854) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855486620552901755048) (lf 5903651735997144842254) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288473615) (lf 837764097616855084) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 8855355985369596788782) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698569923) (lf 15234875406) (lf 14698569923) (lf 14698569923)) (node (lf 62129856716849) (lf 990876590483390486) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1777817) (lf 17046093831) (lf 1777817) (lf 1777817)) (node (lf 34638710399003) (lf 8486529193584326639668) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187843141784) (lf 1022413883442593828) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 206716307161176) (lf 7010510433512864399392) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013838499) (lf 1117015861950873696) (lf 12013838499) (lf 12013838499)) (node (lf 13490512067) (lf 8486466146488078221370) (lf 13490512067) (lf 13490512067)) (node (lf 827491) (lf 1022439175163199568) (lf 827491) (lf 827491)) (node (lf 3162407) (lf 990910677089189936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384583) (lf 3457381) (lf 1384583) (lf 1384583)) (node (lf 90673421184014633310388236) (lf 8412697176895033917484) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966988943) (lf 9150666044325327929434) (lf 14966988943) (lf 14966988943)) (node (lf 2056429) (lf 87970459942926) (lf 2056429) (lf 2056429))) (node (node (lf 7674638256168252850316) (lf 918829990555516974) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8855234388183685070992) (lf 8486529190285791756334) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106488855) (lf 1022405086409916438) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367650955440) (lf 7010555464011580047382) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14832328845) (lf 1116994971095728186) (lf 14832328845) (lf 14832328845)) (node (lf 33539064504365) (lf 1080966172666970166) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029609626) (lf 1022435873809694758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 25502253116) (lf 8191210140623480274976) (lf 25502253116) (lf 25502253116))) (node (node (lf 125905692598437) (lf 1117019160351539302) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028805) (lf 8855464078357723643962) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229092) (lf 1044959923018727518) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 13288128572) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 127556100358206) (lf 548899)) (node (lf 1035920284480454790) (lf 8855220876281263800364) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107521035) (lf 1144034165810479180) (lf 6107521035) (lf 6107521035)) (node (lf 62129454243913) (lf 7010510422517748121612) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624254603) (lf 3391859) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 6862999539014284247086) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716465226405969936) (lf 1144046262183395430) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7315693613) (lf 14765113358) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147925139) (lf 1008905281503756340) (lf 12147925139) (lf 12147925139)) (node (lf 1387141674136125476) (lf 7896044232040197341236) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 9076798002144061571270) (lf 1022413882771505178) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056371) (lf 14765178902) (lf 2056371) (lf 2056371))) (node (node (lf 6375858209) (lf 1080981567239487574) (lf 6375858209) (lf 6375858209)) (node (lf 1597507) (lf 1080983764853276726) (lf 1597507) (lf 1597507)) (node (lf 140202699612375) (lf 14764761148) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 999920074561929252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 999920076843630662) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1008900880973873196) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 8265123247394833252438) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789404841) (lf 127552744914956) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758734477) (lf 3391869) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715651750) (lf 139649654112302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 1022439170599796748) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 114359142055956) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214797333) (lf 123154228576310) (lf 2214797333) (lf 2214797333)) (node (lf 11437512784544503480342) (lf 8486466143189543338036) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103972048137830297584074776) (lf 1022425977802244128) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13798705064517816729654) (lf 7969849208440028119066) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 1297089471455625232) (lf 1117012563281772634) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 918844288368394372) (lf 139654620708918) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179297) (lf 124809335308356) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326229) (lf 127554489745446) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3490139) (lf 127558247841886) (lf 1237127)) (node (lf 12550758563) (lf 8265060173910305767468) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132676) (lf 9150666042126304673878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893027) (lf 7674539167076483022862) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 1026915281966759980) (lf 3288604689) (lf 3288604689)) (node (lf 11879702697) (lf 8265105211006091182126) (lf 11879702697) (lf 11879702697)) (node (lf 5973368853) (lf 1022408384810631188) (lf 5973368853) (lf 5973368853)) (node (lf 13577312605488510992432) (lf 6051252714582900473878) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550627475) (lf 963872580610506757) (lf 12550627475) (lf 12550627475)) (node (lf 11584834534455803985946) (lf 8855473082258443518004) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1558297154224275482) (lf 1022431475628900388) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 136905775456473) (lf 990888685782564896) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 14430036163) (lf 8265123232001670463546) (lf 14430036163) (lf 14430036163)) (node (lf 1892579) (lf 120960775381080) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 14765391920) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384581) (lf 3424615) (lf 1384581) (lf 1384581)) (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966907023) (lf 8855464099248444571744) (lf 14966907023) (lf 14966907023)) (node (lf 2056431) (lf 96766553096206) (lf 2056431) (lf 2056431))) (node (node (lf 3422773267) (lf 981880385338818606) (lf 3422773267) (lf 3422773267)) (node (lf 3557187619) (lf 8855473078959908634670) (lf 3557187619) (lf 3557187619)) (node (lf 103367511405016791359471638) (lf 82470016352278) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974899) (lf 10066821142) (lf 974899) (lf 974899))) (node (node (lf 14832279693) (lf 963882479503720524) (lf 14832279693) (lf 14832279693)) (node (lf 1423171021246464044) (lf 981896874993221686) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101305051) (lf 16845684774) (lf 15101305051) (lf 15101305051)) (node (lf 25502253116) (lf 114359947362336) (lf 25502253116) (lf 25502253116))) (node (node (lf 8412526037914533249156) (lf 139653412601863) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 9150620990736868098106) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 16846225512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473719) (lf 999917870841004092) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 8560226106682844512324) (lf 1335429)) (node (lf 2751782949) (lf 6862999537914772619308) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 9150593979034708475980) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227497) (lf 882782497342455820) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476885643) (lf 3539315) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 8486313017503677579310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206733) (lf 1022398488668962828) (lf 15101206733) (lf 15101206733)) (node (lf 16175177957) (lf 7969669061156398088212) (lf 16175177957) (lf 16175177957))) (node (node (lf 3691192343) (lf 1080962875541815348) (lf 3691192343) (lf 3691192343)) (node (lf 12148056213) (lf 8855274923874838855732) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002144061472918) (lf 124809334964250) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056518695862450) (lf 7010483408616565243930) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228079631) (lf 1117010363385823239) (lf 4228079631) (lf 4228079631)) (node (lf 13624713411) (lf 1035951066443415606) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 811068) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 11140562982) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3490135) (lf 118761215164496) (lf 303109)) (node (lf 1400875) (lf 139649519894572) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 9150566962934502342742) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 6493929531958414721038) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3154239499) (lf 3506557) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 8264979110216524578862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1022399588314824718) (lf 1728595) (lf 1728595)) (node (lf 1958119) (lf 122055723565076) (lf 1958119) (lf 1958119))) (node (node (lf 10805780631) (lf 126452763508790) (lf 10805780631) (lf 10805780631)) (node (lf 2039989) (lf 8265123228703135580212) (lf 2039989) (lf 2039989)) (node (lf 136903762043081) (lf 124809335013408) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783975) (lf 107762474844186) (lf 17114783975) (lf 17114783975))) (node (node (lf 15100813457) (lf 1026943869403299936) (lf 15100813457) (lf 15100813457)) (node (lf 1026932878649892996) (lf 8412634134196832010298) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890896033) (lf 1022431477910601798) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211553) (lf 990896383437815856) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335889) (lf 3408225) (lf 335889) (lf 335889)) (node (lf 26941055131661) (lf 8043744281021662281772) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 8855446081551400173658) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909387) (lf 8559982882616152113166) (lf 909387) (lf 909387))) (node (node (lf 10805715087) (lf 1116987274514333740) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849681) (lf 8265123225404600696878) (lf 132503030849681) (lf 132503030849681)) (node (lf 186922480205844) (lf 1130511268542185492) (lf 186922480205844) (lf 186922480205844)) (node (lf 132507191877809) (lf 7969714098252183502870) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698373275) (lf 1008908580038639674) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276699) (lf 1144046258827952180) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350227) (lf 1044959919126413348) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712114409) (lf 936836688792485920) (lf 16712114409) (lf 16712114409))) (node (node (lf 88253503491431971867082756) (lf 1117018060839911524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 9150566947541339553850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930430971973) (lf 14496325720) (lf 59930430971973) (lf 59930430971973)) (node (lf 3440943) (lf 936853181466918972) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646737) (lf 3309929) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 1144037462197927980) (lf 130303739076749) (lf 130303739076749)) (node (lf 999913480043151502) (lf 9150621011627589025888) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1859755) (lf 7674701296663068655630) (lf 1859755) (lf 1859755))) (node (node (lf 14161191059) (lf 1080959575597105157) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 1144050656471875630) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748119) (lf 1022435872735952918) (lf 119311441748119) (lf 119311441748119)) (node (lf 1666396739890462770) (lf 8191210135125922136086) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120957017735308) (lf 139651667558405) (lf 120957017735308) (lf 120957017735308)) (node (lf 4228341807) (lf 1080976068271767606) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 1022435874480783408) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678910) (lf 122056528871456) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 30239321546787) (lf 139654083944560) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399365) (lf 1144050657277182010) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 7010402336126691033100) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 14898937916) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 14765555780) (lf 1335431)) (node (lf 7046766629) (lf 8412526040109193527340) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 9150611993433217990732) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642281) (lf 990896381021896716) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887652990688889487364) (lf 3408249) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524510351) (lf 837765192095285294) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948553) (lf 1022407284762116108) (lf 16174948553) (lf 16174948553)) (node (lf 15906676909) (lf 87970862596116) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546404981246148614) (lf 139650057412660) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307680295) (lf 8043699249423435006004) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901719) (lf 1022407286104293408) (lf 8120901719) (lf 8120901719)) (node (lf 136355885383860) (lf 8191075029336124031002) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 6375530511) (lf 139652338728967) (lf 6375530511) (lf 6375530511)) (node (lf 1613893) (lf 1035953265466703926) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 972881979761164350) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 104464745218086) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3227993) (lf 127557308317776) (lf 1351813)) (node (lf 3959808043) (lf 8264979109117012951084) (lf 3959808043) (lf 3959808043)) (node (lf 114912724033677) (lf 8855446079352376918102) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 990874390923231246) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 783705509597364358) (lf 17046740999) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688721) (lf 1144016571610906670) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107586579) (lf 1022413881966198798) (lf 6107586579) (lf 6107586579)) (node (lf 1958063) (lf 7010456384819777716246) (lf 1958063) (lf 1958063))) (node (node (lf 1253525) (lf 136348368306230) (lf 1253525) (lf 1253525)) (node (lf 2039961) (lf 8486511179185817124916) (lf 2039961) (lf 2039961)) (node (lf 1117015867454570696) (lf 10738229280) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2039929) (lf 14765211674) (lf 2039929) (lf 2039929))) (node (node (lf 2617548835) (lf 1080987064931844192) (lf 2617548835) (lf 2617548835)) (node (lf 12027664485213765386246) (lf 1144026468021010490) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1013431976714764448) (lf 15235334214) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195173) (lf 7969930285327948841008) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 8855401020266358947884) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966988999) (lf 1144039664308224090) (lf 14966988999) (lf 14966988999)) (node (lf 614443) (lf 7231844330904412749838) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 95666437537838) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 8412724199592309817390) (lf 16174686381) (lf 16174686381)) (node (lf 48934106587207) (lf 1044959918052671508) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367919587536) (lf 87970996813846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805797005) (lf 1035930177802911802) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998078618) (lf 981886979388424246) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066907) (lf 124805710315558) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089211) (lf 10737909792) (lf 2089211) (lf 2089211))) (node (node (lf 99517413499043) (lf 139653278367751) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286983) (lf 8855446063959214129210) (lf 5973286983) (lf 5973286983)) (node (lf 13134568224772871192612) (lf 127558584336488) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3260721) (lf 1044939574134423612) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7379454317793767374980) (lf 3539307) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693907596) (lf 1144039661221216300) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071978770662473870) (lf 1144050659827318880) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224444023323630321834) (lf 8560145012202737745934) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013756563) (lf 1116988374025961518) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 981883680853508148) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1022439171270885398) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007251) (lf 107762206408726) (lf 2007251) (lf 2007251))) (node (node (lf 2214813711) (lf 981902375437156438) (lf 2214813711) (lf 2214813711)) (node (lf 17114325167) (lf 1008923970718318646) (lf 17114325167) (lf 17114325167)) (node (lf 6376087639) (lf 15235153968) (lf 6376087639) (lf 6376087639)) (node (lf 3162371) (lf 96768029491236) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 139654620815480) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 8486466156383682871372) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 7231790286609372577804) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244349) (lf 108864402407486) (lf 3244349) (lf 3244349)))))))
set_option maxRecDepth 524288 in
private def p36798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224437b5197913220fa3d2c8a90f49465641f88990f7142fe8b487f8906b1ca427588350be537be33c866f1ab535be455879a81c3038403f4d5b809a014c23c470b9226287c33786e10dbe1c2c01f80411bde356c2ec8db4962b0dac1b488c28e1703943818231232e1d7c385866f00fe42fc02985ff13e237bc6b785ef1b81244e50f870b0cde1bec19f89130c6a1b8436f85e50bce08c4072804100fe007c118833705be07aa489ca1f0cde244c11886410dc1287e381866f0df618fc36f895d87fa1d72489c95d0ec6366c172891292bb0cfc33d866f0ec61b946cd891301be09fc19b895d232a2c524aec369143d244e19b89132136256c1b48910922725741b48912a333038c03f4a1f922624441b5807f22fe287c055827ea32f1c0c37d81470eb946561b68a40a32712642ba51919146114c414918f873e134a8c6c4a50dc91efe3df878ea3171fd43f55187a30e1e428c4c83f230f226440f47c191321f028c2c9dd13c201fa8c1c0db00fd46060a3807ea2ff0b94171807ea2fb08ec1b5834ea2f70b348bcc6b3056545de8a685690cfe1324263824922eb0914017517386020bfc20b50ff8ebe1af487f517185e2053483f854f0ffb1ff44028850a2df1d7c39b86b50eed45263969148908f211c58c8b590cd6199c331837d226344c43bb4833914620ca8b2c1470462456e072807ea1eb20143fe4847a1ea15dc8b28a230d422c945ac915b115a22ec4238591167210240a68550a2db0b2c15750f596b24594511869f1696171c34d8b550cce198c3bd8775224a0dc4390873716662d4458486a705e20dfc54d811d03fe0cc487a916b8fde45a64458870a2cb1a041b590a506d61fcc8b251678a3a41128b2c23b1612458e17883750695458642b85a2a2bf4234456515d85e219a4333866320c20d2c0a483710ad61c1c3be515b8d021d928acc4bd0af215328abc14d22ab15ec2a851539162215a8a8c1572241453e0ab9068a29b19d43888568a297106c33f5149823a0cc28a3c6bf0cfd451624285a4a28712ec2a75141893211e289fc411089d44f61fd807ea27707fc14c51398902181c36f51378ec6414c1b1905505fe0c0487c47938f26017a829c7630cfa093c1289052a26b12f427651338d321b7a898c70906b944be0a18340a25b1acc372487d90fa1982895c6af0ee944a634d841b2215449e08e8f10a24b1ce43ba50f78ec61c5417f830121ee15aa891c7630aca1c541b247858f0a22ba890c763049a0dec1b0511f849a19fa88ec40920b9446e3b1824d07021af41ae87090ef9445e3509116a233091c88bc0af04fd43a68748846a22b22ec423508b8ec60564210908b22271d8c128815906c54446357877aa21f1ac4862485d823a3bda3c3c78710b9443632887648a8703e4093453f8a3a13b228bc53f00f6150a288c5170e0e1442885c6b10cfd442620e8419005d441e1ea873b0c0a11fc23a82ab01b602fa2fbc5c90bed44162e786b707aa1cec3025103882243b2880c6910edd43fe1c08776a1fb08a411185e690f3173c2e9820c8f171e2c43c866090f7198414a887b11621f5287dc5cd0e02417c85682290bcd213e3c3884e909322c442450f9884243de20f802e882f105c209802ea1eb18242fa50f38ba2174c017481991162062878c6cf21df22bc45888848fa71a2487186cf0fa622ec44150ed8d424312875c4bd023a13c2874c78b21cf22b43b250e58396084a3edc5cd0d3e43123c4c7890fb521be3eb88a310dd438e11c82bb05294386339866f06b9418e8318660906b21c44458834a1bf1984426888b10f943760578280a1b70bc41a550d9847e0bc41a950d7908e22ec45650d591161f62869c20b0d72083a868c0f102251e4e4408792a19f00fc11181c303dd03de260856481eb03dc07a8716a19b0be41ae50cb8e121c5428744fb89e613ec38b50c9807a04fc03f50bb8bf20fd485d50c7a18a19fc3b0815aa18b1d8c123867ea1871adc860c4110cfd42ee02890baa17f0144113807ea17b105433f50bb841e00b41eb50b986f6292285bc05307ea01fa85acf790d963dba859c5cf0ebe1cdc38b50b182d20c723dfc8ab0f7d00260288008a15b088c85650af870e3e7a856c0510386083a004c20f002e01fa001c051044a0842000c0090006000402f83bf0f1a203e454880ea1571d7c398909c894f129c03f50a98aa2429e42390a58f16428e456876ca1431fcc3fd878b0f0e22b44278551213f19443b6509d8d7a0dfc3bb509b867a0cfc03f509987fe01fa84bd0950eda22b43c587f3111a0d2c32e86f6a12b193c32986f70696424e44888a30fed42460398540a11f1cd429b850ea11b22ec3f9508b8e2a15aa828d0510ad541a63b19068a0df171c347906ea1130be418e50878a3a1682842c5cd0bc9420e3b084150ad142061fc875ca0ff05341a9476b8ed641f6329834aa0f70eac01750798ec213042c6841b0ac541de3b084c10b1a106c2b550758d2641ce1b687668feb22c43fa507185da0d2a837c1d50bbd41b63298766a0d71d8c1ae5069848e0d82833c7650ca24172832c14d047e153c37a8352a0c722c443d506185e20d4282fc2ff041d417625d854ca0b70e541f78719076541660a6834ea0af1a4c3b250558ad21c541b150538ad2414626384c9005d191611f823b1421190e321807d0c89) (ReplayFast.packedGroup 6 0x1dd23bec75f0ef90846028821083db00fc0f6505f80a2417a2b3c7610acd15963b0856486cb1d8c1b2456b8ec215aa2b1c7610ac515a63b08568839b174c0e6439d8ba20e72302c5cf0c09048e0278122824f013c0934125809e049205fc04d017d02c601d80b0822700f40894121809e04822f3c5cd0bcd17ae2e685ea8c07173c30146018b9e18022ffc5cf0bfd17f62e785fc83d700fc0f541f3807e07ca0f7c03f03dd07c601f81f0876301041d843af80820eba1dac04107690ece02083b2876f01041db435f8ec60d7a1b0c76306c10d8e3b183628bd317342f445ed8b9a17b278cc03f1e311c2e34b870aa29b1d848a6487980a221e282dc04120b547c61b885770b1616445cc8b8f23e228cc11c91f306fa2d9a8f9c36b23dd47c634086a116ee10243b290d722b147be0a690a120b1382e130825d1c1547b65d58b850a8e2e642908fca8eff1dfc00851eb823a2b4204ac17f1cdd024e05f8093012a19fa8f4c05f02161ea43c74f239e463d240bf8e6aa3cf3ebc3658fa8a3cb3a4c0bf8f42a3c707fc3068faea3c319dc128824f0e2e477e26184c5005d47567af8fed0b3e3fc28e9c17b02ea022c05851d18dfa1c143ae51cd809a014415851cb8e3218d43ae50818d1e0754132504980a614421aec5d30cee07bc13e42e185c20d72811ce81051a3e7a7c7d0491f1e176480e4fa39f46408a2f2c719210217928cfc027083a467a8dcd1af0b8946de1f983f9073946be29d91aea36714e428a518d8d62104423d4f1980ce007c0f74e5f9cbe3b540c88f1892233c7476c81911cc51f2e35884990dc90d76358918c80c3038403780610f961c3c315835d12220cdc8ea4911866e1f2c85580410e1624444ee870f0c0e42ac2e38693123e07542ee915390ca228c7bec8b30ed924463e591b9215623621aec2d50d6609341bd82af20be0d723e5c3370f9522be46288c106e6231a438c5c90d561cac8f047d991a2231446088c70b921aac39581ff047e46ca3e5c0e10f96473c48f80e10f96473c020870b13ba03847be91d50f961f648e7890301c2473c438837712d521c601f87f383aa3e223ecc03b007e1f648f147e3a2a622ba3eccf7d23a20ddc8ef47cb81c23df48ea80410e16018400b806f06e21f8c10591c70f9623744888909122a171c11f82f10fb20d2a3e5c06100de005c0708f7d23aa1f8c10591c706e2010438591d30f9623cc4ad89cd047241c42e487d983fe1cac35587f911161f6443886b1052a47342fa47cb81c23df48ea87e323a60bac1b887cb2396238a3e5c0e11efa47543f191d303aa005c349806100de082c1b88239236e41c43f988bb0d621f2a8dbc1d5238e00fc8db895ea3c746f446051e183fe17d28efc03b007e46f446351d5807600fc8de8b1512120db446347e39efa4754483837100821c2c492893311be0bb483881d50fe622ec3f1830ea39708ec8e5834aa3ab00ec01f91d3237a230a8e9c37123a33df401d803f237a010438588c1118e233c83891cb8d1642927bed1cb00c201bc00b820b238e00fc01d91d100821c2c8ea91cf1efa474c46c836d123d474e030806f002e082c8e988d8a3bb21bc14a51d3807e240c48f89dd23a627b28ecc1ff1f253df601f803b23a224cc48388df118a1a2c0ea823906da477413288df00c201bc00b820b007e47641458f7ca3bb1f4440291db917241d28ecc03f1f114756030806f002e082c8e3803f00764744020870b06fa4752851c68b2145475e3458766a3ab01840378017041600fc481891f13ba251446c89ed06da474e0ea81ff1ef5471e2e791c6a3a30b7c123827ca39f1cc46a647cb8b8e21843e585dd04ca473630382b90dc11f9e3f387cf91161f3a8e5c03d007e1c6c84451c98d62128423e5071847e41c28e3c62b0e66287a8e2c6b109421b928e1c62b0d5a1b827eacfdf0bb23f528e0c55b02b5429685287f2a02b13d438b4fa39f4617bc80a51bf847e0dcc1a551bd85be0a0a8ddc03d007e4222433c30f10ce222c3f351b9807600fc166824304f946de0ff8f7ca36b09943e6c86511461f328d9c5f5217e0d2a8d3c6730dc9468e86a87f8a127424c37b51878b0e170a6f7c5d91bd9370610b8d6a9b6b017c8d380a49a9b1abc3bb4ce38d62128436f4cd78d621b8250fc6ad0bfd244e39a85330eb91c3e35982d50dc11c2e2e687190c6a1792070c0e1007600fc38589130cf6287c36e827d09321d7c4bc86070e1d329e4458866943f038401d80410e16181c48986790cde1b9422982df0ebe25e4387c68b007a00ec01f80410b8e1c3c37d83a30bb6329c66b8d4d10ca228c459876d04c60c3418e88c28f2322643c8805e9157124441fd18700bd038650f870b0c8219bc8d186e5122637bc31586c10eb603823dfc05f0f7e075a3cdc865114622ca070cdcd01c2350c068873f1bb60fa4099859f0922207c40e8899115620fc3cd852f09b637041eb83951b6a00e41d184d119c63794864816f01b232d466480830141370633c866f1b82139c683813900fe036423c51b1827201fa8cad1950a5d46be29e807e81c3050c070488f9162223c37b47a991561ea28d6c369147d46ae5128369149146a602f809f234f35bc3c751a58f7206ba8d1c4a10ec212642ba8de4a34304ec090519f87ae11fa8cec4b300fd1fb645187eca33715d40bd48919146)) (q (ReplayFast.packedGroup 6 0x2e148718bab243e175439483d921d22ddc24583ad103e408440283a5077a103493352238afe488a912c1b90b85483e8988b99244a483c5d5922124b22e12910d1312441483e89890e2a3ff0fcc1fa875ca263486c5d691ff170a483c5d58b990aee47b403e807b00ee24ec3af86bb0b222e3c92a90e907fe190c85b840116ee1734898869d08224a360498478a4a320bc44e520f974e2e649078b850e5247b403b925117594a2e3b292878f0a20c22f2c63b0bc949e60dc85c4a4631a741d69084a43b213c40351f9874647e290ac091017d47b65d6921d174e49e45d58723242a47b49438b850afe2e3c828841b0e0e158c28f874724624a263c2889ea50f47b490b521da4f248548f69221170a48740a18139028e3ddc78890450b8606142738e9108c640ca942c1470a894a0e289928181f249fe09c8120a4fb128c2e15215a3da2e64912927917562eb490b8b85242a14840a39044a4f7051c2a45279a3da438a93bc51f0e8d47b690d91eca4eb06f484d526f846a191a8f6d1ed175948de3058744a467091c1b151ed8b2249bc9398593170a2e645d58521174e495403c8231044e151c8f6904724663eac816923708de2aac1468e8aa4e708d4325526fa4de16445c7526f8b262e1439886bb0eee12f45d3872924dd49c628e9161a49e4582937c371066e0df45838b6706d20bb484b526d8a46493c935c89f0e8d49a615982b50496083a933c4bd0a3e417427592659066212a931c7e10f1d0b1e3c787e1058d49863058db58d1a36d28fcd1f92239497e349876ca4bb15cc2e2525b849a41aa92cc52124af145c8225255970a2e645d585210a2e48cc8238b8f097a14845d38729244a493c8988831042213ac1dc902ca4a715c422752518d761cc43bb90ab155616445c7851d097a1aec3af922523e243a45bb8411249e20c442b913509d6421c2d183b9090205f423c80bf0126024468e524f90921e14833524d8746492e28e92498972134a918c56d2461491e24b841108e949163988774a4870b4c167807ea48310248ac523f8d7a449291ec37f24771af43bd52398b222eb291bc547170a2e645d59131971e14846ec8ddb0d7e48948748b7708221a74898867ea46b053479d523397562e9c5d086430c16411a898d1311fe148c69158b76a263090c1269131146548be2b89042a45b176c269882d10d148ae3488764a4531ce484e52278836480a912c5770afa488e5d692171709488690b8baca43f2eac5d38ba10c86182c827521d970a2eac2a2851f208943a634890e92419486e2c58baca433212488e52178d76449290acb9917562e142a385212089484e29185a0a4231e1c2d0520f8b262eb2906c4bd241710242a652098ada158a903c731240b1aec2c58774a40715bc2b152019cce061c72251ff975a47f639c859320a147ee16e82d900fd47e62698829109547de1b4876d22be41c28f9c02b024146f607c8120a367148c3a1519f88121542164c78f0fc20b228bbc5110a1e131409051718b0213042b1513186d62d9a883c5210e8543ee11f8352a1c72eb486ec73120a122ee05a88ba88ef19c423b502d9f5617bc81650d9872a0f5a832c8911096153a82ac57720a31aec3ba4db58746176a45dc77f0f0522be28f87428fb322bc3ec48b18d6e441a454c0331b69228e3b0917691430ddc832489b847647ca049c04d01250d762e6835c9133006c8cf48358b9220d244bc37522e11f4e15d87d2912b1d8482845e58b9a1792449c75f226122363b1905491171a6c8de48898e6a46ca440c05121f521fe35490e290d71a8486e486386e643622edc5c70bb5042e01a810a8be717242f941db806e076a0ecc03703b1075e01b81d6874b00e41d240a38066028a04fc033013d028601980a0814b00cc052411f808e047a05cc0450171080e0248202840b01241024201809208020eec03703b90f0602583c08787012c1e143bf80960efa1e2c04b078917d62e485f4904f22c4413485f9162218a3cac8bb0f2920be45d886a904322ec41747e991761fa23d9c8bb0f65004644080109017220440547c391021f0a3cfc8810f3d1f7e44087de90132204410478191321e02402c89910111eae44c87aa8fe320143f847d1900a1f423dac8050f690e4e42f8392906f217c41b482d90be20b240dc85f103521f6445887c90cb222c4444853914622823f2c8a30fc920a64518828901b228c432480390062032422c8031089208e4018822902b200c40a472f90a61cba43bc85310ed1f8642987e08f93214c3e447c590a61f123bfc8a90efd1f1e45487c68e5f226c39746f7912e1bda403c8950ded1e5e44986f68f2b223437b466190fe19821c9c8070725017e3cb805e8f1f1e5402f478d8f1e017a3c1c78d00bd00463c180108f031e0400851f587461a34217809d0502073c2ef45dd8b8e17722efc5c70bbd0b8634d82e0a36f17448db51a1809e46828e7c75f239d35363af8d4c943f173c50f518d893246323e5c6990f9544663509118a2f7090c8bd51118ebe4442895c75f225544963af9124a1cb014487250d380a2434a87ec5cd21f9434601e90d08a87013c2a140f78ec203da866c763219942ee11490baa13b1d7c84e420b80a2082a106c0510419083e028820e8427014410943d780a60f5a3bcc75f0ef11dde3af87768ef71d7c3bd47758ebe) (q (ReplayFast.packedGroup 6 0x212c419931f2532314408e872d09e222441dc85c719124a5e38c92968faf485c19b8b57075a0bac63e8575266a1f5c628533589760474396851d226a20c4424888f2653196c2a652e78c0e21c290bc839075a4cd486e91f1247a4cbc90b92e726514cd641c933386fa43863bc877b0e124382998c7310ef14c56044802ea56f1af495b52e789764b9c5e48bf30a3e4c5488e857317754cbe395872719194cb687a88b90ec94ca628b84bb25ce2f7c8b38bc8a62b212c428883321ea4b8498a53278e66181241cd31b18d24c6c99393291071499e38c9266a6570dec97b532998a215cc8748c2aa64f161c41c532586f64c8e165838ca6431c9c649531f96ae323c98ec2eb260d4c6e2c58838a633047498bc51f09d94bae17892eaa62b2f245689313829a218a986c51f09a54c2634890a6a607193c3b6507385f20d8a41cc83920e631a2977c1e90bcd1f5e1d693090fad41ce41c8c7d10720eb4839930a94a71a4c5295073a61a20e42ca83ad0aea1f5e25d87d717ea0dd444d8897151208dc11f80af0d424bbc57a47d789760cdc9818b5720ba153c175865f0ca2195c32d814906be44843808af520e60de43eb8c8ea61b20e42ca930d0ae94c4639d85fea61f1cac0ff887122d745ac195530d98fa0eb4984930ba5c6324a984c73506e20eb425d9309029205345fa837b066e4c0c57a8b5720ba0bac32f86510cae196c3eb8c8f0d6e0f5483985fd0c0a1c043198363049e082a3ebc72b03fe4c1c37b87d70fe24c1614c8191066141ce20885cf0d6e4c14876880d151222cc839530989760dc41d6854f26060e0c5fa889b112e2a2411b80af0d424bba981c84d194e212c39a8411066e2d5c1759307191e173c35b83d5260a43b42fe871926054c1e2e4872b11214c1639a84110b9e1adc1ea90ed0bfa4a5c981ca890c0e3224980c69325ff07542ee52fd85f20d7a97dc25106c14be630385fea5ef093486652f584760dac8b152e7829a0bc497352f3815e1a84978c24325df0b2c13f52ed82fa06047794f99824e150c07d835e98c31e54456483990723e6463052e985e24522630d16f18c2315c1d692df18ce148c9748ad9213a1ce428b900506ea4b145ea52e9850a0de40ff90051f3e08448f5c07d00f21522832c1ff1f3d3e6641c916f075a3e6496d814d05e2419484e872125d1419657784bb0b921cac8324f998aea20e48b783ad1f3247ac5ef8bed15761cac84e90ab0e722fcc5e4852325cb04749278831226947ae1d692c515c21aec3bb87090e721cc41af851723d62b442a1851d1e153e661d68379050a45bc96f92e517be31d463d81ff0b261aec28b8c3f1126147c12782131f314b96142916f25ca164c20886bb0eee224c384866b048e0d7c0b38161071a08c417380770936036423c90d908a54b7e398909f8d761dda41cc3ad213e20e42ba4a69a43e13b241cc37d17aa0bc41bf8ad918ae1dcc3b8837125da05242c98c35023a1cb425c851d212e13b41b58831107229a4413888f0fe24b7c2e4833108be31840fa8604a5db218c3fb88330b2630d429fc11d0e5a12e429f52eb85d62c5a970c11d2269427e1be837f075a4b8484f92e505e2053496d8af30e4e4ba625d92e7912e153c32e921ca5cb2fcc971c72724d94b865ef8ae125b708fc96bc4bb112d427e1be8371075a4b5c96d814d0b262f2408e872d0a3a44d441888490f0a427c82e52dba1424b4c96d52d786fe0df41d692d7029a12ec2c98bc9023a1cb428e913510622124413905d09aa196c4478309066e2c5a96fc6a1015e13542698105073e05c4229838925bb19f413f52d7875a4b6c2c984bb0a9e225c425823f106647ac96b8ad0a5b712ec2a7884b1066164c5e492d9823a4b5e396851d22694b5608e872d22694b4e178834ca5a342841a652cf82760492966c37906ea2aea965c23f112d4b261138210a58f1be438090e10eed4b1635e824d11254b0e86b8550a58307a443548a78f0e229a95fc07309694af620d8562a5770df41af52b9826e048295bc37f0ef94ad60f4869f0bd9422e84590f706bd4ace0398548a5630df455552afa456435c88e52ad882a2dda955c157254d4aa6123906aa54f10542b88568a54b0be438b52a390a61d1a41fc83f091d4a860a49120a53f1e143b2529d8d161d92555c24721990eb61d68aab23e22eb2904c41524114a5e3999296a5331ccc29983d5067e45da91cc3d508e9486e1cc83aea3e31cdc35a8774a3230dec92d4aaba4362aaa5bbc6a1015e1152555d23917320eb45c78bad09761adc2bb873722de164c5c2851d249e2aac418889f17561c945b3d2990e852aae2bb84bb0b262e1428e8371249e42ac874885715562ddc84391f108220df42408b67029a226c2a78a33109602bc8c8529b8c0e1d7294cc4eb0c0e0ee42fe52978c5249662fe86030cc61ae487e925904154a5635c85fca527071c0f5529182ae44da947c82d116d499e39986290eba146c19e84eb077217f4301866321a649660e185e6a4ab0bb4911c3690ece457c1a65221903220aa90fc837100d483e25e851f23f1480e35a873707e647b620085fca2631ad439b86050bfa08a432650e382fa3bea75bc22904150eb6898920f075a106c5d690510e0e480a5d3d1bd0a21122e2688eb6875b44c45c7922323da483c24e8b8f0b2e44c45d3903d2442) (ReplayFast.packedGroup 6 0xec216dc2db046a1b82a35c03d28d551ce1fb80df087e12d2a38c5cd0b9e01a40338646a753037c9d45263a4c60b12a37d0cf055d51b631f86de92bb1c1437e83ff12b947fe38286fd23fd36ee11681ee99ff36ec6e984e719fd51ae079808b21e551a62e685cf00f601e4323546782aa054401752ef8e3a4bba283c0470a0e3912a31c6630cd60acaa2ec69f21094f0e1fa8648936b0fcc2a245078a0e012c74289b528ba3a0c82d945f0e3a4f0aa2ed4631c62012c742945d0a0251962688e8aa8c7141ca30c31b21a1517e1ca83b2936b012c742945d0a023a2c2848e910a0e012473583cd07ea0fc41f790ad1d263a247418e690b3217642688e311d1e43440b5871d0b8626d2a2ed45d00f60492a2ed45d1d16049c283802b01e238c4a3093c30e3a0ecca2f53c380924f0c735546180963a1482d945f89a23a0aa2ec04b1d0a141c09d83f30eb215122fdd3cf0241143620d847a8a0f0124735804b1d0a332466385fb0a0e143438b93cf0396517410780790241517602583d51d0951663db87a9021517ee0248e6b00963a14a2c85fb198e3324a2dd3cf024d51660248e6b0272048c0149457844e083aa2ac5f90bf61d72868c13521a1514e0e181ea89d712f4275545183de433c11785fea89f0bfc127906a9d6f181475b85fca89b17b41179084a8971a741d585eca8931a84140415982b24beaa11c7312845511e06e80e508a551160ab8571226d510e06b9214a1ef1c5487b54418cfa093c1288894a87f0df4888543d8b8606f484d863f28770e2c373543987464fd2a1bc2df0dc150d620a8562a86708b40f954318e764782a17c02903dd50b62919160a8574c2490646e9a2fe1b9e37486630dcd50a634c84ab0dbd509e38a85570abe414c1b25425a1ae154aa11c37d0eed50863928521283f1d949448742a83b0bac3968794a8370f549a9940d0a3218148d082290052082aa0cc58f0ef9221e44386cca82f04e40925415905e22b2a09c8b510ca1b32a08c07302414cc61be9330a1ef15ac21090f6a81f1304287540d87aa1cec287540b8abe44da8d2c7912349502634f827ea80f184c3a250c38b9e430aa02d0210916411207bc58101ed500e2c092088fbb032c162809f1ade1f72267d3db0e850c463f2885311220c442678746a8031d14443c853110d4ffe39d85fca7fb14d42e153fb8d5e44929fcc58b23e1486e90d83af072a143a9fbcca710994fd62ed842927e7206c43453f18b0a1dd29f7c3fb076d4fb61758794a7d7053408e8ecca7d308ec1a553e78386082a9f2c497227d4f8e0f4869f04f54f8642f8884a7bf184c2ee93db0e894f7630985daa7b7217c44f52c1848e4b029ecc3690ecd4f5e2f7904ca5df1a7c97751e18ec647829eac87103fe1fc643a87f106614f4e320806100fd4f4625a80db08fd4f3e07e80fb0e2d4f3620886bf26854f2e01492b888b311643348450a793113421c867e801b00341d253c785fe093c1b142038bde080a9e2c81f09194f0e09c8227068143061d983af0d3a4302100c7c704020a1405f53c18cd619f422a53bf87fe12d436ac6d90daa19fa9dec31702254e863ad93a127771a5c32453b98b661b923d8c71d0bd911f640a87b088ef11dc23e53b78d6a1df29dac59f20894ece40187a2a763192c9d7c0790a8d4eb607284b4a75701cc2a3502da05a411a9d4c44309694ab62b892aca74f198c3388454a74b148c28e8a60a6871a849a153a3828a151a827c6cb209d4e863ad864aa1e31a14878539f823a4dec785539d8cd219f413d539b886a111433f5399826a03c40905397882211523cbd1690f2d4e1606a9384a72b178c1d9539381fe1c5a9c8c1c703dd1f162d98540800b042c002809e8f431f143d0538f8f821e7404f538d88760eba9c5c0fd024d4e261ca90d90c520eca05cc08301714e1e11581eea1e343c43b25379a2124de289ec04122794e1604480b09fdf10442b98b769fd3130428944eb8e4a14842bc84ea9eb33fbc7f4859d1eb14e0e3cd85da9d4300d401c80371d413f1e1f48dc89f8315c42ca46258f1e21dc3124f4f9e9e3f1c2cf8fc0a7034a243b4537f820600ba86cc3ef21b14dbe0df81d6a63709cc0f6528b8972223a3ebc7d7263615c46158691075a15bc2c6928b26dd13c61dc84f0a6fb12e426a537b826e04929bcc6b70cfd4dde0c88e5ca6eb1f94188531b8b224c6a9b9c7870b454dc610f8792a6df31f429f8c50a6d70df49b5536d89724c629b5c35f06c21c243398776a6d314742d153678d1a4cea9b2c79f0f594d8e1268364a6c31024217535f82920d8a962c38125894d7628e8523189d4d6e07c8122a6b30bac1965357823a0cb29aac23f20b14a6e28d929aa6a71adc39d83d50bf94d46200864ca69f0bac448534d86d241c29a5c14d22854d263918890a68f0ddc11f907ea26b05f489a5345848609fa9a1c2430cfd4d060a68350a67f07541874a538d22294a99ec68b0d2629ea99dc3a30bbd4ce60f4831ca3c30be48f090cca66f1aec3bd485d83fe452241cd1090cfd1bde3f886f68faf1f5c41c8c69075a0df488d8ad906f21aec3be8739186a3e6442e5217a3c20d8a3ebc7d7242e15cc9578c2aa63f125c20892398d6e48e2985c69d25331c7484247d7a42e1f5c1d6930b18f91f5e90b833716ae0eb4175883909761f5c2b98c2b223a)))) (q (q (ReplayFast.packedGroup 6 0x564e3b39163a2be458aac8c69b048e09ea8eec1ff23ba4fa2ac7c2350c9956363058870ab17090c34d867e9fdf125c7f755898ade4a42ac3c6132ad1443e34d841b221d500e2609402a70f1a84a24938704fd561620490a8ab070e3415c9401a8021b3aa5ec6830c1252f49f4558186da55fe11c82bb20ea55ee84087d18fa222e28cec4b1233945ae39581ff22d64fa6304887086cf0bb41b393e8aad31c9c3a2555d846655a29e9c63f27a54de62e79378a42f1d8c90b48b18b9e22c204cc67901311e8610b87a0862b04fc18a53198e5a4c629d8c40127614f5639593d4a817155ca05536d8e5a4db2938c57924e11f4e35487d2aaa71ad4abd54b387ee554a9d5c23127550f061f383c0a743085ca5942db8d360b6a101c21b04054e2620093a0a46f0fec9c447d78aee1f5a2e5c723246d0e4e2e58392a9cb08bcaae54e3828a538a18dc22d063504d609a94e4aa0b08d4a8245f9845217e29b7c21726dd0d76332835ca7bb1a0c9ee54b58cca52d29dec13f277902e606180b8a63708ac98d4a538d0a294a99ec6852679535606a94d4a7cf088c9f34507808a141aa2fc3ef28bd55f61fc8876a76f1cdc9db52b58e3a4ad2070c66701c155ee39b8eb681334e4c04c815aaa8f0bf4aa35173882e45cc0a78362a6874d0c21b827ca2eb02bc2e684151146115c33f815102aa0eac8ba5579a1ea22e43b455778e6244aa918c6372461512e38e81e910d6512c1248245005e0bf4087831caaeb10542b88566aae710042a4518184624602ab8c6b90c0155be1d88027016155b644787eb065555ae1fe8544aad345fc32555678d7e4852ab2c73b0c05558e023812d0f214a660f5929903d94ece38c85e680bb017402b80a527660e92ab0c66908f5557e35f8478aabb178c0f7555b8d361b8aaacc0d92429555e339867d08fd5556331867304f5554e02080df087e01fc01083b0aaa31f7c3dd554f8e6a1462a8dc0df2a35553604c80970cfd552e07282330dba0b9aaa4c0e30969551e17d802eaa8b037c0bd55438d62104434c867eaa831a442048428a3170bc4198918b069554fe39c8d4ca54b1d8c952553da4664314a9dc153029e43caa9cc69908224634a9bc2a52a6b036404955338a461d1c37684d2aa6343bc368552f8ebe1af43ba87050cfd4eae1168278856b01dc9d542ad856a19cc156552d8d520a5a3c5c5c90d4e1e2aa94c1372a52048c264856288a3114422a869d28bd54ae45a8ca70bbd54a609b80fd26b615a2a93c4c10b1e158a8bcc2d522f1549634293d88137092404d55238e0e1bfc3ae55218f262104297551f875e53dc1cb8474aa3b03448d2551b887e02c2a8cc43f075d18863c78620aa2f536c1eb539382024e4aa89c0832a25545639a8548aa27030c05055118d3a179a138c2710cfd543e1f9807eaa1b1d4c3ac80f4aa17205402f54f3810a53caa84c79d0142541e21183ae850716d40a2854884f309e4335828288fb203c1df411f823e11f41e154598b3e51640d75505828e1d6c1a05503841e434c2fe45f98bf2083aa80c391077d53fe1fd83b2a9fb0fd41eb54fb83d651740f754f9828e1d6c2008544a333007400a83f7233146568ca81aea9ef0e541f783aea9eb0fe42a054f3819a109c05054f1810a0282a77c7390b261de2a76c3dd077d53ae11a807ea9d318d434b86e0a9cf1edc0d754e581e2048aa71c3fd0b72151aa70c015003a01faa6fc013003601fa18cc31906261c5a002cd6f00090c6e18981ee862b044c18a831b0e2d537686c94db8d6e17fa047c4970a2d0236046808f0cfd4e561fd9394a8a7088ca2943c1872217bc1e054d982764d6aa6bc45d08d219faa6ac6bf295d534e1cc83b4a9a31a5c67154cf88d611c433f42a5853e0a9433f47c981be10d404780b08f43028c3d0936e840b1f2410254cd876600ac08954cb805a00a41d9807b0225532601681ee81fb141407e8122a98f03e48d0509180ee4242a62c41b0ad1530e1068025017d530611a822d0bcd4e361fb938ca97f139c68054bd8bba217e42f886ca97737542cd8de6a973024487954b58cee52d2a5bc0c5198552d614094a704fd528e66681311a65372621380cd014936c61fe85489847173c61183a3185230963048c249847184c30583a318452d2e2e685cf168f2d1c5a5860d169136b66d68db107c637226e0d4a31b82355aa59c30d26dd336e099812f19b552c606a94af811202faa56c03f00760a02a55c0c92953021404f54a78b9a174c9c354a582821522a49d49316a1528e10f821b1a89528601c80371a9536b61f583e71b591efe0df87bea93f03240688caa800b1ea4002549d88920ed2a4dc66d0cea11d2a4cc317292135ae6e4859f1ba932f60248045197935766ae8d7d043235aa6aec22104363572a3dc3f328f5374e6e98d331a7216646984dd39ba6370c2cd8dc69ba7167c2ce8dd2a92f051c1f98548a92b1b7493754938c122d52a48c5cd0ba636eaa47d48f18da184c63a548f8c1618346374d2d8bb234b2a46c0cf0591522e38287110a2a117c28954899a6e521e6e2859f1ba1521632f8552a90717342e9822f03dd48b634683a3245952066d984d11bb151fe2bc947d897a153a43bc5cd0ba20eca1aec06b00ea037c072835c8f1f21dc3c7547b8b9e174427c83d6a8f337646e5859f1a8151de21d947587ee) (q (ReplayFast.packedGroup 6 0x3cea838d57920e1447e359911e9fcb3fc47f284d11d51562e359958aadb30fe42a456d787ea1442a9cd5390f955b5634c804100765b02b69d54d02b55b463af86bd223d5b3e0ab92fcad9b1ce42c78778ad973dc474581851e155b262c8905086230c4445951258b1e4492b63c6270dc54e5e2b893970b22582c8c653978d3212649cb56c585f20e02b13c8ad222a22cc41488b5103212ecaf183a30292589c9b056c39cf63bd40c28f6483c71c7439c81e2ad831264b5fc41108a55af616696bb8486445ab5cc49908222ddab5bc2f9048e54f443581df22e55ad61fb83b6ad67027413c56b18eca4a743488c10ad5f0534af1510d897621243c2910d0aa50c8e1918890ad5b0e7c95a43d387a63adab55d61108ad5aa60e7827887030e0492d53ed8e4e4fb2b53c6b50bf9177630986830e9a229444f8ca7104e177426a81cf020a0c72b52c3f9076d5a8e2bb93b6ad43219442d569f89f6145ab4ec041007e17b20f1c5cd03c55a6e08281a902e1078e95282f90986485cb01815303c6477ab4cc6870d9e463e30393528ddb20a4429874d0e8e181c376918f210947e625d91f8ad2f1324953569589724c5ab48d69111655a4e09f8112ad23214c93b5629ac5222d29a4c5c926915a3e28f968d915e59b6b3684d2ac5f07a43d8962f26715a2e41485c71b6a0e8c448874109a55a2631392eead0f53dc84256858c0e0ae43715683a1ae4a72b40d0f92cff19d438b566585e25992b3ec3ed2a4143e617d90f8ac7b15bcb1e567b8d6e17f2b3cc4b92c4159de20d8566accb12e4b325675839e4cea7f4c7351fd1138e2718890ace700ec01e8172ace31c64ad8566f8d7e11ea9abc72d26ad59b6303839f210959ae53f8609150959a639985fcac770e8cb1d56398b7a05d428d9638accf4bbc62e56658e5a425ab31c51f200559863a184cd27b9597e02880530c09597630688ae834b04740d2565ba89630a2b2cd65711661da2b2bc72705d60c42b2ac1570959594e0ff887e852f060c0bf854d0cbe0a5ab28d5e3030644722fac6a70c1a1c8c2fa564f8e72503ab26c6b50e6e585a07bc56f02ae03dab25c48901921b4432b842cac931a74842564781da042ab22c0350072135a40fc81f100a0e92b21c60d0e461d12b20c69d0bd158862e49620ac7f0524b1ec41b0b06159aaeec6872bba36d2b1dc4d726c2041404e81708d870e8c2e384090d0e329c40c887d1b6a1b0c21448838f16220ab1cc10509a948c638e9230ac6f02bc9e09116a7e74fcc9b0563589a620b44035633805a0eacad8530d89724c328a5c6bf229558c61d193dcac5f0e7c08284d6ac5b1afc23a48af8e4a22bab15c07b00f21932b14c7cf04d14f7e34481d50c264f7c2ee86ef10cd4f869ee93e10d99589e26b809d020a05e2b12c7f70aa6196c448562389760534b0d95e2ab5f17fcad78604ac431ca44485617a56a585ca25824529ee3adab0ad0d510ca0a5436792f983ea4be2a56c573015e5854a5646f38b921c8cad941cd85f60732375c4bb0d5208fc34395e321be1bac379961aac3f1ad439b85feac3b03cc089561b9096214444890f50cba0d4ab0cc3f9075d585ea258396ac2b06cc08895f0a1bf102486f54ad8d4219cc9d39449295a079425356138b161de20e6c24503995846334867d050157b620895eca687090c1cb86a10486173495a81e926850e5e2e6869f256a0e5cb02445188ea11641f78450ab6b56d40ad560f807e00ec13c560d82b603cc0bd560b815a02a405f560983ea17fab01c7b12c06179ab03c3992c054c5e3929316ac0b4ad4977960387f60ebab00c497272d57fe015815aabfb4e4c0ad53398e3a4ce285ec69921794d3e393934eabf753dc2f455f98e76287aafbc0dd0161437e86f95e2abeb058c14055f382c60c5c13c55f18ae602bc0bd55ef83fe56daaf6c49708f557aea2090f706c557a6303907b8e3a41ea225c7070ad510de21b844b0cfd4d8e1c09362abcf1fac19655e58b921cac0ff956ca43b0e8c90e95e38976578a9efc68327bd578e2048552abc31fa444e55df8d06184c9ee95dda7c21b3aaedc79510c148769fb85de864f12ec2e383a3064d0e5e1cb867e9f43198c77ec671089d0c9e2048efd1f42154c19383232439576635486ceabaf18a4aeac7330bfd574e0bd80dd23a541ee34e908520f6179a330c1990cc21e2414b55d18e3218a494b85e70bd60fbc1ca869d075d49de39292768c430fac31055cf8282044aae6c6132b890f4e02983d3005d572e03e8544a3db15144da91ecab93437c2a9482f905e220aae3c6bf055d4a3633986770cfa4a328f9c07b23e557163068c84ab8712ec2a955c1a9ee42141fa944c87370e6c2655123a24619f42b355bfa19656f68d08518ab77192c2f3544da89a192c84255b9ab6201f41fd81eb0bcd56de39186a70c1a17d49288744ab6b009c26555b38976223a83dc1e320f556c62f6944d03d556be1fa864cab5b0b7cad5c69b0dc956a611f82f103fe1fbe195829521aa1fbaad3cca710ca177412e86ceab4b181c367523f8b1248faad1c6b3059a1a6c370827b0c0e56860e7959f8d16177287cc71505fa43e42b5559dab36519c2b2856709921084017559b898e107c2b15599882a02bcacbc6a108ad4b0e20492c3253907360ef81cc895b0be491944a7895a129aacac10f02e9) (ReplayFast.packedGroup 6 0x30ba403d6870c0117ce3069418868b214c3a24321900e0c842f98d9f26522e2c1a28b990d0a1d9445988ad10a64454bac8b970c1a22bca778b7e868b44448b7953f172e2dfc2bb8b8b09760ddc0a68aa70a9e0b5442587cb2cf22dc41a2942aa653201c1ba8320a62f22cc4568891222a4ca22f9d3172e460dd45bf87252c9e17cab91cb9d262e310c1b98ae52d225b36b8a922b14ee4bcc60c5317ad9a367e1ba8b9c8643201c5b0872717c65c8c5e784bb2e5a1abc8888d9f2a7e15dc1908bc3262e147c41888211092227488e8749176a181c24c9132ae5b5d6c5f1572396c25b345e184b92c9e2f7cb9193b70aee4c6485fc821113a49da3b5c7f50f0a1daa4dcc863217e21c2403c9b92ece26e440396cd17c549a6156822924d15c8e3428bc317ba183494fc8af253e227ab8cc39f24915a8e2b896b8937326e440350978d2e5cda4dcc9b90e7e425c28b90050a3e310a84bc9b9212e5a8c80497190e4e31f463c86850d4e1834b9a9582ae334f7453b97352e715a8e5ce89b9a12e26e26d3c591247926e66d389b92c9f16448884da78e7e5b346d3534982924a9a804c4c10b1a5d4c83b49b9ae324f749a4872729de26e480485712c9e304c61e922b09723182b27d4070d0a18343b288b32833214cab453e384864f8aa03cc15187e48ac25c96211165402639f85171fb6400c1b4851f187e30f459586850c1a1a9c3b290f1201222d415c864322d24f8c4388243159d4d2653986850eca22d44599169280e29c49db85770b1e4d22a03c60d2cf221c452c941914114d2639f85172e8e296284bc2f1212e5b345ce509982c2402a84bc2f10e7e369e28b972d16fd17ce5cc86850eca22d4459916910a617cc5cb93b70d6a1cdc2c7972316fd17ce30686a7115e17cc3a18b7f0772146c2c7964e900f501c9a48807179e2f8c6cfc72722de2f7437988312d4612eca9f9111178615dc98c49b98e7e145c2e48d9f0a3e30f2403cda726921c9ca0393dd100e26e425d909706d227245a2976514ed26e662d8807a80e4f746d393490e4e426425d88071122213c45990670aee44444dc9760a1334d244d289a314ca5d7c34d82df2e721abc37086e5036206d416d9098a693501c5b08b8b097624c4497900b27ba15d45178fe106d22c04a258b95253a22cc9a48b9722de2e72a03d40705e25da4bae8be2aed3501c17897672a7e5d8abb3c73f0a2e5cb45e15407aece2d841768b01126224bc377900b1fc215d41b58349145e3cd4886944b02c2227c5ca9739280e2e62a42d48506a55d9e5e782f117155d9644889cb11664a749158c7328963062bb1c2f117c55d8625d909706d22d043428765116622b49a491152eb22cfab51c4bb17be1a143b288b3115a22449a491150cb62f74b51854c937312ec9ee97610d0a1d9445988ad11224d2488a85c71b465d642ba8c6d14e226e44dd944aaec312ec5399761116622b49a491152eb231d2bb0c9bd137e4a749158c6f28963052bafd75d0e4e2f3c62b86852ebe2cdc1b493d92dc7360cb71575f98ae1a143b288b32ebe224425c94ef185d59863099660aebf368cbaf8574a7bb08ec1b5971522be0d2a267c613099e4f72bafc9a3134a171c6c18c5506d6512c532575d85e25d6e5ef86850eca22cc429927729de2f0abacc4bb276e15dc0a6854eaeaf0c041af5755a4ca153aba9c73b07aa5034ba8d4c70a3121be4378298ae9f07fc2fa574d86ea0bc425d814d2c36155432f865b212641faba5d0752e934fb4456574785e2147c25c872706ea4c646cf921eac370dd4178814d2c355d1616a87caae870b7c3e557418b9e190c6f647cd8d060aec97f87cd21015a3e25c968ead1b1e54412889d2d1944b616a912caceb1a34b3a565d98765974636573f9122212c2a6573d8d1a4cec6da81cf0c0e555437055df87460aecaef573ba11a2182907cadf158a483c56757378c4e1b828bec36b22fa497a82cc14d20b21fec87a884f11725cdab9cc2df07195cde3b686512b85433e34f90ceae6b41e40b09076ae6715c483c401180221eeab98c67304fd50d62b89434ae5f1a5c842572d8a3e4012b95c3ab07395ca60aa84210ad55c9e34d827eae4b19cc88b5713a552310c53b869306be1d940a4971311595c8e2bb8b66ae43144ca4b851896cf1c9428f84b91066214c5b3571f96565c14567571d96822b84b8dc37720e15c662c893b6ae2f15c4acc571586d6497ab89c57f222a450a838c36920e15c4661f90e918295c3e86b9142ae1b05345e1570b8aee1de2b84d08d268156ee0ba817b0116056aadcc1eb2b7256eab83cbcf15ae2cdcb82c37723ed4d560ad8170a67b4cf43b2440b86ee4d52203c15724650bd6205840705e9568e12195a28bbb2fec6088c150a3e1772b81c0db24295c062c793faadff1ce438b56fd8476564a8bed15f22f95bee4e589c9005d5be65bf96f7ad2248aab7ac4c10b1e15aab79c15720ed5bc601f803d0639506635e9418addf16443bc54198e725062b76c14920ed5bae1ea873b0d6e3adab74c3d51d6d5b9e384877cadcb22dc91556e3acae22cab17c73b242d21ee2e486ab03fe21ea9afc4bb116622b4448911505d24d7caf142f78d3e58ba17ac2f705ea1dfc3de81d6adc34fbc1db83f70dbd5b7e75a904309a2407ab6ec1ff0bed5b6e35884990dc555e67b88f0b02fa))) (q (ReplayFast.packedGroup 6 0x2cfc17892f514b212e428f8dd70f292cfe93b8bc2967b1cfc28b8ff52086147c52c836b17852a5620a96bd2a4e0e0a538cbe3062229da466cbdd062229c2191c95906222332190cbb5149e0c4617893dc82230444188832129de2dfc28f872506460f4e95188b28647415c9158765145e2dc4342971307590c460888b9c83c72cfc5a0974f15290446188832102224aa4384877906420c4408892a90e121c4c6a6832307a615dc174872729de1aec5cb91030aea078cb88931715af1a143b24a5380ca044a1e9c11125e60c84088824706221af416591cd2c1e0c8c9548301289e53bc88483d30fb65ac22eec5770ef90f4e5cb88b310a60c4439383210702446c1748577262e49dc61741e38e7e145cb318ad682230c840888b3d06c219cc188835f0e121df42bb82e907a6078c3938a530eca177425d93168bbb1774088c32106220c8c1e9857503c6044488d91210aee05245298765116622b488a9143166e29946c7836d0de2595a1e9c1e302220c8439f8c1307a62cf434e944f06c20d7c33982510e021c2418095b8967b05240f181110622177425d910d10da2cf46c186850eca22cc45691152286570c2bb865b276e4d3cba78b3e9b072d04539974b06da0de46c14b3d89762a5450490752e9622b432d91152b8517761918111166e299456b907506da0de4b7143d398260c8c0f1811106420c4439383d306c20d7c33982e90e124f0c3be857709764c5c99e43d382920c442ee8577276e4cf445a88b3115a45a4429911507a612ecae1865b269e2a5459f958d16790f4e1e98c5698270c8c0f181110642513c188873f0702446c89087010e120c042bb814902a65d1c2eed75d267a22cc4568853222a450c1e9d58718a90c8e190831102ae0d7c38496ee83c70444190944f06221c9c39f943f0d5e54fc9b5916f258a4b1c2bb88930a2e05240ab82130cd619f4b708b970a86304cad890d903c615d419141e38f961264aac847882230c8418882f9219a5b3c97e866b02925d6cb788da302220f4c2ee8a530eca22b488a91432bc625cc0f1857f17f5177619083112d9e15d4995873f134a2b5c0f185172cc50f4e08883212d9e4bf40a4975b1b460be4b78814f219a0944188932b0e4e1774a69910d0faa21b444f83d324ee1d144c295e887a70be4b7890cd04a219cca27873907a6478497395fb137e0de443f54d386424cac478910d20f6227c30388af29de2b3a2eed6f1134a299462b8ad720f60aec35483278c0e43c2088c3212d9e4bf40a4975b1b46053ca27976102ca058c08881212eca0c8418881492eb6433433982f92656577c25d910d2d3e21b4193972d0bb90c9e19082f92de2433412886770ce64caca2783110e720f4c95291e10426534c19389b6abbf315caef8ad6aecb0c84a2781492eb65d8408290cd0cfa19dc33583112782115c1fb839f07660e6495287392ec95d9e11890c8aecb2e5c99e928f09ad5d86844975f866607b2b4fd75f0aee15fc3be8739159d4f0e62b976115ad368e19082f92de24bf40a490cd0cee5b3c188932b289e1c9c3b1873f287e54fc8b785772d3e2e5c2a1821318264f0c2ba96e10647598c2a7884b06f2368c77a83231f355b861908311287e15dca9f8ad7159e493c418936ca78719cc33587cb093248c417293df241f014c9464c1386420c44a1f953f172e15dc8b786730cd61d8c39f93c30aea5b8490796630a9e2134425916910660c9c98c8c3a864f0c9cac68c12acc730bc1bc9662a41f483c56b53c38ce619ac3e5849905c60b9436f93c325195d6e19090cd0ce64cac18886f90e3a35343be85772eb65d7aaefc6a914ca3154aef8c06aeb75d74bad97618d52299462a82bb0c2643c2bafd75b15ad5d7662b975bae1e4cf2bacc60726a6310aba9c07305cd56e6b4e96332b715d26a7b975124355c4e16f91189b1f0db483a8d8f2e914f7e19a833322fe01fc25786e486234f7c18884bb0a960c84b898b452ea615d460c922b116637849a74a1f8e76287aba9c727062212ec19093df2e262d141758c6118e6513c57297530292054c0a7910d2df6227c1bc83ab20163ff43a3816509a23aaaba9c69d289e41a41b0835f04a21c0418096332df531862e38c6125395c4ea2784bb0ec62aac17c90cd25fa29dcb89866b0ce619dc33e82510292053c82b96fb115a44542a78577079e11d4aab80db01254f7e1888321224205249ef973798325cb691590d72bc54f7e19091910e121c04890814f02a6513c9958b450e7e4bccb96974714ee31f4639836d27bd56e6b9b95b8ae8f4bcc34e96332b725a7435c9737acbe00bab96c32123221c4ca27824d05aa1acc8e6824d0ec61a64b6a9173223d5bb61e7839cabf726ec0ff88f0ab731a74b4e95b92c66019c0174311abf6316c190944f2d9e055c834836106be448433586730e021c2438a95b1255653dc75b82e9064241a43938b4514ee31e483a836d0b920c42afdcc5b0642055c83b96ec943f189c35686971d6e57ec50f48078d2e189c40355fba7ce57ea9bad37511654b9e4668a7125ce41eab91c7852d195bb662d83212d9e055c8348c73168a29dc62185c709725d2ab46d22b1641564616f9590ad0f147cb4653e385964f8ab27d08529ee4962a85d6ed10c553b604e842ca653542ca7642db845a555416d4d9f8fda0caa5cbc4bb0972) (q (ReplayFast.packedGroup 6 0x563442f9260911b1ac4a9c41e3911a078c088837b06fa1c9c5728a1f18fa1a143b288b5116645a441988532e9e30ec63c8c4326a6304e3038744943f223408881e306fa0dec572854b0e4e0dc460993c718aa15d460c8691245622d445988ad2c4e4354419911518e630ecaf1911d1886066450f8c790b9207fc355935f046e0a6262ac1e30222304c9e3837d06f62b941b897130d3229dc11c9057116a22cc86a916910661ac424c8c3b1886304463c81ff0d5621c4b42829498771c9c28f857f25c1304e1be89c9139605241ac8153029e43ccb9b87632a85304639d96e8911b2234608811103c60dec1be8c1915ca31f491588b5116645a4429974f18f255a493b9758982304440f1837d18b6078c088837d02ae4aac9e387150992131c88996fa911b04440f1837d111a316c0f18157278e04441bd837d0e4e0dc461d8c7318322b9491588b30fda20cc4298c130222078c1be8c109877078c0ab811106fa306494e88b5194e49846da936718f2181c0e786ad18762d140ea959114ed30ee839866b070a1b82446c1111876078c088837d06f6223261dc3890f95304e5a282eb065649dc0ff8c43143e31e2608c9c91396055c83994410aee4db483b8c42911b316c34c876302ae10542b896d5111a05dc89b8499015a483a529c01d14a52e5e3578b3e967b0bc40a6961b2c4a521256fc2df222e19cc59f4a958afe483493292e08897164420d844b2d9129ce07d812694cb1a6c3704a098d320b7c59f91e10dc12696852834a93470dacb7e49578d5a425a0f1c73f14ca145c4d184bb167a2a54178811112ae0dfc3af81e30e4e0dc44d28c61187628242ba8adf0d0a1d9445988ad112244548468dcf290a147cb864a0986e20e145044a65a3fa255a504c0af222e09e411b81e92e3a1a14996907e934b0bc49ee8a7314121a14996934693472cf454a82f10222255c1bf81e30e4e0dc462b93dd0d0a2994b8389a30eca47f460888b3185e4ad4414851f2e31268e088837127ba29944d289a328962b8462a4b3d83c604444ab8a950e4e0dfc8fe8c6f172e1cfc28b86af05e21d7c6308c3b0b9a363c2ba9043167a147c16f8c129b1f5d342bb9538987730ec6c1c57f2e9931be39f85171b0630ba59fc69b05be1b84ad683ff27bd2a560f18957179e1c9c8fe8bc30a3e15fc9724a3fa49e20c24abc11106e2078cbb18b3f0e4e2f8c1c192f318b6588c60c48cd8746133a277d08d2a150e5e0fa832a86431be4b6441e3952a1d8439381110e7e0c8451f837f12ae0bc4466839715be1a146088c752e3e147c25c82f10e4e04441b88c6d023a5a3445a88b322d21fb4419885303c645242778c6f115d31d69779605256a0fec01683952aa649ca608c72715c204441b88c11187648ac25c851f023a22cc3f6883310a6452427788af2cba31be0fa83b90c0e1cdc3014adf937a26fc61f84b9280e5c746308c752c9a31ba1cbc4c10e72163cb9483970d0a2b7c60a8c6d2d1a22d48b4900903c531b61b493d92b2622cc32e9656982b13049779605256a0fec00c8021005a107cba4889495bf2b7c60a8c11245622d48b4974f201231b260ac2f10e4e2b86342876518c222d44598ca710a6598256fcac515be2566915879b2c610e5e3b08ae1182a48acb8e88b5115a329c40c908d10c60524b7a8669080a19f433891f5072e31ba466c11106fe2334342873f082a15c4a93851702220dfc4ac8d8f2e3d256639f84150ae2549c28b9599073e01045bb848102220dfc6c78985159e512c3548c3b0c264f82466c73f082a15c4a9385172b320104350872702222b844df8c3f0972147c08e88cd2aea1dcc4514957822228fc1bf8321152a1d84393837112b2255c55b8bdf21262ed491588b51166329c8b487ed10a658c4ba78bdb17ba1ad439b961716260bacab492f90655424e39f84150ae2549c28b8bc31b1f147c08e8d8e94e35c948ba4a3f86422a543b081110706090c9798be318fa3064b6688b5194e58c463983238b9a1a7c8a5432182220dc439f83230a2e0c8417893dd1b062962466c2f10292150c4318cf521250c860888371152a29c41bf873f0a2e28fc5e18ab717be147c08e82bb0d52363c190922b21e222d4303860d21aa233443f90f98d6a1cdcb044d8f9e16232e09385432d2d0c8e088837106462a542608b3f06fe163ca1a8321245622d44568ca722d242346c792f51196282453988632e9e58c40a488cd14de43e49a68a1ca1f343e438e90b29b1f48ac45a886522d204441b88a3f156e2f7c15d86a92e9e5a644664b3f82220dc45384a95952a044439f8b3f0d360b7c6c7851722060dfc35786e10c0e478460984b90a3e22bc6eb889f113a4fb4b9151e185be15c405791172b32222c886c24529c9440e088837118862d145f183692cc9363eb808b3f05be1a6c54a81110706090cb5e827b039e363c17896cd168a22cc1b48da38fca0c3a6c7c69b176a48ac38788b30c0e50625a0c71d2d0d2a563b081110e7e2cfc16f8a950a2e5a8c5a0837f0d5e304c6c1c51f023a505c7854c138d361b843038acf17f648ac45a8ca722d25cf44388c3b212e30f254ac761152a5c045a0c2df0d362f8c1c18c192d9a1acc1219343116a09ec6398ca72ce92a562b88a94967f1c9c08883710e7e29c41bf86af224a145c9cb8321245622cc4568853211a) (ReplayFast.packedGroup 6 0x268c6368c4b14c62cd49f192ef15aa0e0c30386a922912a662b7872705e25a3254bc56f1bc12a061ba8352919706e4b51856f0f921c9c17888cb150212e4628899d13421a1457089a318da312c531944b16692a0639382f118c2283445988ad1122423432e8d3519f20bc41ba817d06a5288641488532d1d283e38e8b3a941b1d943b490570d0a0da4b3a48d5897612e461c47c9a1961f24b8088d492334a2494e48d5a1964024b7d81e30a464e043e490cb0e4e0bc446a868515c21d944598853236618342c78739256e1304b94943506ea1a143b288ad211a163c39c82f127ba542c5068a97182a2b9a46ad6fb03c60dd417893dd21961f242c784c1286a148c9c08739256e23545918b4f1532246448b8a21245650544568b49211a1a7c35d966091ab0bc49ee90cb0f92163c26094352e521ce495b87610e4e1cfc5078ac7150207fc3558c810b9a31d438e88d511a61c5c2fd83cf2a8d320611f82f1183a48ac45a88b3115a43543f6908d26092a065408c7519012b1e39393da941f1cfc5778ac7141e498463a8ae89413445c3398a088f931f24b8692f903c6148cb3152f9ae0e432c1a18581037215bc2df851b0a6a5c7416f92f9265948c60c48f0e8f935c1c865873f2e1a1f240f1852307520cd4b8885712462152482143a9ab720ea23e4c6970e3a13042c09403037215bc1d485c10ac6566c3e493432c055c3686584cf2e19598eb31971d85e24e04512837527b9598e291971d2e0e1a5c86582f105be583c53895fb245622b41ba966294e3583c3b0857114e15c769c08922ae235c44b8cc69313455c46b8386970e3a148c52a922b0ddb1bb445943a9ac0a00841d455b985be07a4b5843a98d2e1c74b4e82df2c0a4ad497783a90c7256e2b86c1e30e4e5b1cb8390cb05e25c34610897d12f21a2c94e8375134622b452a9663a11a598aafdd381164d4f6eafd929ca4c3182c93093db23654a263059288a56701dc959570786ea5c3486596fb03c65c1c291872705e22b849c093dd2d0a22cc42991b30c0e18348048c85150a4bbc5a9570dae66432ab83c72705e20d0c1ba93dd15125c1cafd9684ae0f15c4979838320155bee26790caadf307849ce56e9915a423443148878d4e183444356e390ae16828afd15f237d5b8635386ccadab0dcc54e51398a4622cc45b88530f0e46cc89c85a090df07fc437958ca60b4c144315289a51246caa0ad29d282a5632b66c8b10cd217b2b5ec72724a31834ba7925123655ac60578278a19747f4b5847898f120a622fdc75f0e721c5c28c90cb027617ea443c88723655ac6b5881e30a465a7c4d989b10e4e0bc49c08b3b2d9a0dd49ee8a6d28965af2b66cc0f2d8f57ec91553818e4e0da49c08746ad7b5ac40f185232d3e1c9c62f83d325395ac6b51969f03720bc41a1837527ba29b416f973907065af497c8c0f066a1a446368b3aad5b1c9cb4c56a9885212042e156a3ad3e31a4342872705e22b843b28c5f116622b4429908d25ea31b4536960916755a7e393880389765a623d7c8030f5e042ab4cc375167959d6b3a8c88a37f0bc48df5697a11a0d42b46cde111215a163b2922b0d0a30aab3ac9fb13ee2d5ca258a88acdb1e5444f88252cda46ca9fdc58927f5043e0878102acc71a6c3589661883613042c690772e5205240a8835321e608dc86351038292440aa20c73b28815786af0832aacbb058cb085657848a082ab26c395076115563fa88490aa958f63588478ac73121434386d0ac6b09843ee563188ca19fab13c6ad2d8d57eeafd88b2ab730cd4adc55fb90a657ea41cc6b11071589620d856aa2971d848a543238ec20c8aa60d4c10681588e25085c2ac3706e4ad056178812455ab04cc1325dd57ee2918746abd312142d045558aaa197c83f45bb836615bc20d85830d621284b9a8475136a16eaaefc5451dfb1a64255840107f23bf4a1455b980fe0d0405581e904f14e2625085c3238a1b9c3349388900f1ab44035389a47208d49c455a189425062accc3352339560e121827aaaeb14842d054ed87da1e42a69c62729a14f0e25593c2a90b19f415854198ade5062a20c3d50a3150662c185c0a68f4d1c0a385bea81311b433f54078cd219c437053ff80ea01cc1a053e18ce63ada9efc1b907194f0e34c912ca68f16fcab585c0a6870c5c0bd532d83724c7e1c1838ca5f3090cb07869b0d6644b4387827b239a08bc8ce52e781e6573a90cc2df24314b963568600a4ef0e0cb9c52198d364712907c6ad28511e5e2e4879710e10f36316873b0d5a0f342fe51f58b8e0e8cb1a51e18b0e4c7a8a4c6852b05440eb1c8177090253b25cbc67b05652e2e9b68c4a954f091ca04492f82ae58f2267c56f20f104460f1811106e2440c1bf837d154e2d8411f84cf1716053482c836906d62c04517892f16e21a4437584092bc62e6442686af05be56b434d8ca710321204b9e84292d5a2e52497c931125e2e5c057944b17322e54354929d0c2644de45a90f1194e0ae4b54959e899f078c88184cf16e247f4b7c44cf882a078c088910306fa2d84498892f0e7e15c4a93851716fe147c3928ff106d20dac5808a2f172e512cacc8b99172a0e7c267510383c62e7284bcc3b0afe486441847d38c1a07fc3e950938572568413d4d8f847e2692637c6b927fd315639d964e943f1adc9e38c1090bf))))) (q (q (q (ReplayFast.packedGroup 6 0x22b43d995cb17e2160c22586bb0ef605242868371016606945b2566188ea59661f983d6ab9706a4a0c4be5a45622dc3c388b310522f74acf8bc7097215f4843851d09a612141d18bed17ca1ac4ae5869717de1c9489c53698afa4da2b25c785245558ce16f97268e8b0b1c1108744ac4f1a5c31a94e9239617948b286deabfb1f8c2d2554daa9a57f2b0dc11d16c958261308e2aac0b03e4b01c09102b553ae1ff94eaabf747f45e355e99d22061478855df83720ea2ae5c39f07461c2c5f255c18eca4a7482b868517ca290c5f682df222e19cca7455b985d6223aacfd1fd17e156661ff926eab07165423a550b8d6e1be437d85ff21860a6e11281c90536082aa14c3d52b814a7e342929e8f7f085c3df53f3824a048439a93ce9f773f2c75384d11f754f6e7b68f7109a23a7a9c0c30106c94c6627f8476a60b36d41d193f2a5ff12ec26952f98746317a95ec51b09a25aa2944c499089d368e83a836d03aa368c45952798afe43a2899c4990d6244ca8a3c24d228d49aeacf879b253949a61f283e92a811f863f082c4a4c31a6452b522f881221f2910c5cd2e81447e3b1911ea2bb1a74b1950bd8ec242f28a4c6972c4d432e34c96c08637071c18d4dd78596560a6e7c6070c1617f46474d9780ea193269ac4090859219e34792ff03aa219a640c6990dc131d63058c88986330c491e4c6da7e21c1c2b148c98b0a2322623c6e506665662618c6af213a0dfc16a870f225a1cdc233926891932324609c70720a11f2617884b9023a1f22327c4bb262e1db432786512e7d2d260dc8573015e1a84af8817701e65b4a570c7372d4d282616f8a08952f0dd4b324a5789561b9214cc7d50531268e0dc84ab066a577c2e247c98dee0cb216dc2df05b51bb60a395cb068114a62c294348753125c2e04397823a3bea0f1c39709722d2425d87c907522ca425b86ed0e4e1cfc46481e30a2e148c8218571163a48ac45988ad0fda214c84691b30a522cc42c882f123e248f48889045165e2a441b881ff10c60cc60ca83308a53164430691f1165d0ea61cb84b90dda1f24393873f134614a452b81e30a2e148c8218ff10ae20dac1e9922b253a292c1d48bfc94af16142b781b9268d14a64d18397096e1bb43e4873f1192078c28b85230a52410a4d1c397097212ec37687c90e7e25fc4c089a303c6145c2918a9720863fc4357857506d62cfc52b49a3872e12ec25c87c90e4e304c2b98bf924561a4445a88b3194e214c5708c351346295cb0482df0d365cf46184ae1872e12e425d86ed0f920bc45708a5727ba0dc42f9916f1865304e1cb84b909761bb43e482f11fea0dac52b8ae1186a1abc25095ac95c326044bf87270d0a2b843b28c31116a4ad49f1944b2c0a45a4a7b8acd005a5d3caa98c3296930e5c37883692cb114a62c8852896831e1caf445298a461c9c60a8b410e3a2a5c2b8839709721bb43e4872718021a143b288b3115a214c84691b32c12181c3068a4b17fe08ec1b5915d0a512d0654b8571072e12e43e4872705e25b1c6008ae117f92cb62c892bc952f0e5c25c84bb0f921c9c1788c350d0a2b843b28c311166214c8d9860725de268c52b4a0f8392084a4c3c3d11d6d23262c292268bcf1abcad645298e6e1ad42ff85e727ce149e1bf96ee872f1c9c1cb8a0f072e1c9c178888f24d50e5e39382f118c21bb43e485230a3e044454b864f0eca22cc42983971bc215bc29385290d2e1abc3a286070dc21b7c1c285a9222114a63e48c6d1659149e2e4872705e231846cb836b06ea2cf46198c312d12295a1cbc2f10e4e1f24376851f0a46044454b864f0eca22cc41496450b9214a42938c61037237842b988c90eca22cc42987ed0dda1c9c17887450c0e261c35a873722de17fc1b88396930f1f246368b2e919334fc32787651166214c45a88651032365c1b587450c0e261c9778a5f11922d045254987988e261c5fe8b418c3e4694067964a952f3184448888f1166227c915876920ae1d941b486810d0a2a5c3578c1328521b8416f8a4a952f311c4c8898f1802297ca258b30919718343058b488ddb1f2437684b911aa232c3938a971682301460ac3d324552d06178857106ea4f74b5c8a62952f2354291961b02212836910842e8ddb1c9c50686ed141f193c466c3d30ec91bb639387c9119623341788c61141a4e043768891116648ac3b28c212bf61a045a046ed980a312c59a922b0d2e1c743764a0d8e4e0bc446687c90a46147c0888c05245622cc4488a972d3230e2466c8cb0d321f24393873f05e223345068c150b2e145c6408a0f0ae231d2507d3811a6a193c32d8765116622b44148853222a5a3c8ac8a0e9a6b1c9c17896870e3a5ab459d4c81919623345068c151a6a15c46404d358e4e0bc4630969f18bd320639f87c90b2e145c39382f118eb373c44788310afa4c6260ac7c90e7e04442b9904316473bf49424a0d8f92232c46682f10e4e26744d08c612702312c59a944b2e32298a466c51b0a460444255857324f1232e3e48a0d0972314446a88cb03c6148c39f85170e4e48bc60288cd18964e04b428b351166214c7f8960906d6298a563c84922b12a66291888f2cd9283639f87c91196145c0f1872705e22a6444888b318c22834b424a998a46375a465d6a30f921c9c17883430372232cb4288b3153212e4628868515c2) (ReplayFast.packedGroup 6 0x1aa41bb823f20b231ac5c58a8b05ea30b4b8b92ad015e185e1fb8319066a216217ac6830b8e2f1c3b689a50c2e22d4653887d05ea4d9a5c5c71b2e322eba5a4c00d0d061c6c5a48c910c122f1c5c58c2c978f454c6da4b49801a1a0c38d8baf06ea2f1c616876d116a329c5a44bc78e362e2e5d7971925e62a2a5a4cdb50c0e4d4c5d7966518a52bae30496e0903f15cc7fa45dd916a4a72293c4bb2c750036006871b0e3a2e8c006871d0e36207c575852718ba17745f48803001a1c7438d86f90e5a322c6248593256d207e38d871d001a149c62e84bb0bba2fa437f86f9050a08fc40f872b0e5a322c6418c490d6a225c2bb941a903f1c6c006871d0bba2fa4293880318b9149e38d800d0e3a322c38e800d0e361be440f852715d5207e38d800d0e3a17745f486ff0b22106ca1a856b183e0524b74922a8bbb1c74006871b0bba317440f8c8a8bbb003438e871b0e021be45a48aab219a0d7c53e86730292415c4569115228617746454b4986fa322a59fc5912c492b9e88a908d114121668fd82788f5f1be484e47818d421e022c0c37121990bce0a4972c801b0bcc2c0800d23e103b61fa822f0c99003600681110b161602006c5810e3a1ebc00680ed0b222162076c58123e20bca006c58105e647c429183050aee50b400688ad222a03b2006c71d05e616043d785770a46493c42b85a1090250b425d86b5060a1d9482b90670d0a212c41484d5025e00340f18bc72b5a28c256fc0af21951ebe5b2858081db12ec9279067228644742a68857116610342d0882909a613541f180ed025e1ebc1d249df8d6e506a2c0c71d085e16040888ba50e4e0bcc4ef88b31066214c8d9860715be317c5f781570aee41dc5c54adf8af64d4c5c549dfa4561d9482b8c210d0a29fcb898c888b031c745d282f30dfe277c45988330b0247846258b8b187615dc9048c5e8b031c74217858102923084b96815718bd295e9f381e52b5d277e9158c2120ae1d9453f86810d0a322435682df14ad160638e842f26560bcc38084ad06c629fc3399057085e4f1c5d289e113ba22cc41989df18be57ac2bb85811715277e4598833174a30ec6088c4a86a7148c45988ad10a642341a986ef0e8d276e25086e68f0352b4b5b44d986e25b3a247c03500721362179cae7091e1c746428b3f174a07fc35587230b9227844ed89df13ba0a141828701169229fc20384ad048e317c0a48153029e3c8c017838f2b6e322456f8c210d2212ec1a1935f21be578c3b6823d0482212c1b788910ffe0bcc3c04f23a59207325a4c48f15ce0a1438e86931e46317c9648b489e47123c38e8c850e462cfc5d289e113ba2b9c5f781572b1215dc83981110cd619cc3b296bd25452d265738693091e1c746428b3f16922e940ff86ab0b920dc491390730cd619cc95d8111037207fc38e89e113ba0a1437e86fb0fa63c8c6449535188d4aee39187652d7a15ec951d1391911489e11c86930292437c6108fad0ae60444909c7650af65c3a5a4cb3f091e2b9c142871d289e2d241098ba517e307fc5e2c3791f3d2d26247871d19092cfe38e848f085d290e37f8ae8926b52b45a4448f8df2123c902811090b32e340f18bd0891f1c7424781e310b20d0c5738bc7126624d43578bc52456415c5218b3f14612f1637c86af0eea15dc0f1871d115a445484688a12d922e3242cc48f03c6148c38e8bd3173d123e24785230e3a1be442c871d0df20df48668d4d155619cc99e877d116e15dc9b948598a4641442bb8b6322c2168c5e888590b1e20cc5e2448f8e3a123c4028b650b222f4240fc37d2d9d201637c9050891f15ec29183050e024abc9278857242603440d5800d115a123c88a8bd3228606940a492ba801b4abc25d876920ae419c1b7884b0ffe20a43d5880509aa134c08583e30019123e25d88b3115a20a488a84d320ba0f8c247840d103d2fbe38086ff02ae0d8c33e856a97cb1abc9f84ae78e3a2b9c0888be515da2fb637c920497cb2f9438e8bed25ee10ba5f6c6f917cf1af43bb4be58e3a4cac1bf842e978b078c9b68bc495d3160c9134ae78e3a2b9c5768ae70e3a4cac2174ae78e3a2ba45738b9f03c64cac0d24bdd89fa145a574c52317a61c7437c8ae897a71c8c342860d283d2ba684e8ae8978f2f9c0f18ba095d32aa457481e31a9a0df455c4bb981ae02fa5b2c37d258d16ee2dd95a094872edc0f18b72885f2e940f18bea84b30964217478f8d5e1cc4b1346238f1e188a4b0c59120891ece39896c889db44749fb9366834b2f945ee81a50afa1eca0d2cbe517ba06945dc84ed17e247f45e3851d26d2216442b87852b822fbc39292a289db290c5f28bdd034a2ee44b0859f10622f4c20a857117e2549c5e38b650972586c39684ec97a72fc45e9896110622f945ee8a430b3e47f45e392d516c9290e5f28bdd12c2215c84387b29413062c7474961834a2ee44af89610f0a493c3b2905717a61a145218a0917d9449e35d847497cb2fc4acf8bc7034a2ee45f285770afe2f4c609852897cb567c5e381a517722f945e985290b0a1324093912716c92f96acf8bc7249e20c42c590dd17de30ec5b241a5a45622b488a81a517a644742bf87b3abf62fc20d2cbe5099e2f1c5f2841b0b0606945f8844b2d9243743838bef0ac62d942a1851f023a3c2c2d98f06834b12045f28bc72456)) (q (ReplayFast.packedGroup 6 0x22b488a84d9228513e637f86f90b26277a17ac37d0d6a0bd4134800d0e3a1c6c37c93b70aee4a744598b672d9e2fe42c48bc70aea400c90184f920aa44c226cc14925f90bd61b88269001a1be426c85810d6a4edc2bb929d116622b45b3911505ea05248a194ef17f116061b885810cfa4bf492e897912fa025c0a79249005d49761b8824f2199492635b871d0dfe1be41e8839d27de17f2904c51f1dff0e8c915928f249131763cd922a8fab1afc38e871b0dfe1be4b2f940d07aa4d4c29885350c0a1f54114801529c219348ce80bb08ed2fbe3588474978f148c0884adf879e11d24d1c71b13450d3e9a981a485eb0dc497e42699dfe22d465382f5178e1c6c1348a8b001a1a2c358834f09320b7caad86070bb60e7c56f434f85ea1ac477f88b51032329c5e3871b04d22a2c006868b185a0e8c9b38db5039e181c16f955b1116120404e843084d30034345876505ea2f1c38d8bef185a003434586fd0df622d43e79209073e550c8658237013a0d3c13482b90f950d3e5e3871b17de30b4904839f05ea1a6492e90cb0dfa1bec358808d069e280c4ff871d06d62fdc99593c718ba304292ec34f24b939ce28e937c869f48241cf88ad211a445417a8bc70e362fbc61686990dfe4a8c63584150292280c4ff94450ae250d45fb844f08ae0dac11d834f08ce057c739818b1eb54a8e0a486992b86101424c90cb24e3059c227525d978e1c6c5f78c2d244f1bfc95352098e362f1c45a8ca7001a1a2c2ed860705ea2fbc8998c2ca3f30ddc1a74bef8e362f1c00683a323f2165c833922b18d622cc414924b18a641dc2c6815117dd47e638d800d05ea2f1c63f91f90b7630b450189ff18d61ac425095ad1516482488e86610aee314c91285350a6245fc0dc9388a4130e8c345884d109e329c40c88b726ce4d84131876ca3f31c6c5e38c7f05ea47769e184ab0d321c7437e86fb2a861f2c172928d0ae6517c9f242598cbe096286fc09d1115418e11c90629dff4a7400649a3a806268a5e3d0df1dfe2fb417a800d0b8e1c6c37c832118b244ac8fe8b910aee2f1a86fc2f50df2415477f871b0df25b245eb5067a53a22cc41488b5103212ec1d192af2a8216642694effa3fa0bd437c90df1dfe419a86fc4bb0e362fb48a990df0019419e38d8bed22a60bd400686f923ba419c5f08bcb0a3a5d0c8fc8bbca3bb415452350df829a5a0c2a74eff9dfe1c6c5f6915311361c6c5f690df22a715ec2bf8c40a1bf2fb417a800d0e361be48338be1179614748fc8bbd1a9a0e143e550678df2415417a4c478d360b7c623505586fa35327eac4ab24b93c8e3968d829dff0dc46a64c5d8932104435886990e021bfc865844f02de059cb05857308f2165428483cf26fd304624c84110d62463423a960b28be432a5f7c71b0dfe1be419a81212e412d2625d83a309ad280634d95550dc924d67ea8f808fab1bfc37c95bd0a1d13c62b781b90b810afe15f84890da10bd627882f5001a1c6c38086f9126a1f5425d929d115a44548468a010ef215dc2a78149029a0d7c5f04a0186fa0dfc5f08ae326262e6a4fec2bb2a5924d627889fc900b481449a46178fc64da2278c2f5001a171c38d880509e2313c25c857d0a3a185c1be8bf314020eb230bc80505ea1c6c37c96ef1822319a278c71b13ea27cc17a86bb09e21bfc37c94ef0b260df41bf941b17e60eb4997971910062a1c30b8c66900b0bd435d800d0e361bfc37c929d116a22cc45691691066445440284bb0af6153c0a68c1106fa0dfc55e8b6927d22fbc0d28b49179530462bd800d253a22b488a84bb0a9e05340a488b310661c6c38094ef06be2f2c28e92d516d12fbe2bd92d8900b003494e88b310660bd438d86f9100a5bbc3bc94ef0aee30dc29f8b90900b0bd400685c70e360df440285770b22164c5eb8b91178f30dc5c5c4b90a3a2802402c80505e92d262c9941a95d342745794a698fc6421a500c2f1023a1cb453446618afe4832278c66109e20bd4006871d0e361be450085972d9230342ba83a3090a407cb5a903a940313c44fec2f50e361be43ea8935ad9231623eacbed05e9198627882f50e361be4b648c6689e30bd400696830e3613c488e9143029205345de837d25f913c637c905485eb00342e3871b19261a0c17a8bf7126a31ac2788c2d08125cb40a484ad15164bf48398371046e09343618af7109a1aa415d8661223913c638d8baf0e360bd45fb932b15ee0de464986a9001a24d463587d518fe280c4ff8781151608e415d91dd1922478435b8c530afe047439684bb0df243c49278607106213c42fe47d58976324c341857b0eca484c92788ad02921f5488a84ad20ba2a2c97e90730cae4f1c1b8824d15ee0aec14b90f124e2182462996eb192124d638d82f517ee1bfc955871b001a30b41d18c930e3a1bfc37c922b116a22cc65388291b6a181c3048c9108361adc2fe935328be314c924851d18fe160c2b58baf0a86047477f42f5801a1c6c64986ff05ea30b41d1893518d648ac45a88b3194e20a46da86070c1232449a98c53249214745748c7e926b0534b9642f58e360bd41b58a8b068600346498683140627fc37e86fb0c2e31ac0a69213126a31fa42cd70f0ec9185e05786ff0dfa1bec37c97170c2e4ab217ac71b001a324c5018a0113fe27f418286ff0dfa1bec37c8b4915ee) (q (ReplayFast.packedGroup 6 0xe56113912e8483090c4d14011938e270c0088a7504821fcc89093c715c62e6c63f837d06be0be42ff8b43072a0db44404c5d846a0d025f6c22704152d9611781ec872b4f1c1af83610e021c24180866b0ce60944ad88eb7072a00ba4e2c2ff049e0d923f9c7f302ae31624e0d70b0e72454a449ceef030a39d2440cc77042647623f9c2f3182e004463f837d138e270c0a78153289e00bc20b87f3013a22040b08165112617fc34e915d07561be437f8453073a117c3bc4893938e270c1be944f082e00bc008800d05f25b14866831d0cd60ccc0f683ab20f6114caa5838c91030274a278241002229d47ed836d04c609845a18f871f6e433411581ed0cd60eac22b47f3829e0df4120801114ea1fcc440836d16865b144498e1f02be582c7b28e7b066a06140908ef491270be44e389c3029e054ca27802f048200440b381651bfa0c74199833503da0eac83d8e1b2ae6134470e48819fb6059c70a47f3802229d4349837d0df21c040068d4d070241ac5a18c7b15c608dc1b69075057658a238ec4230ae917fe638944f0482004453a8b4303e21fca25fc149228509061208b4326562b8c1bc8b9a848331fc5cd837129de31040088a7506da0bac1bc872d023a2b8c88d8f9919de164483a8c59116612f4448423d8d5e0df4449401198fe17fc5a18b9b05d61c74638869f048e271c4e189c513820df49549069289e1c24180815302ae35340178c5918f60e3c3d78c771102172439586a713462b8c1bc81ff1f36059c0b0816504fe383c7a38ea50572032409787ef2ada06bc120823d097e00424d1c6bd22d91ebe1be944f0d3e091c3b193788e3b31fc38e8c17048e0df495483610e1205240ab8c592e164b0a38ec6a1048e21ac0e787632e264bcc5cd8c7b15c652f48618c768bff1c7460b92c118e2595462c85ff0e3a305c3508c7b095a05241238763253a22d445687af194e44542a98657218631dc304909321e11c7617c871d080e31623d7c8b522d217fc63d82f9001a12dc63f838121662e6c57193e918ed1c7617984ac8e37022c01745ff8d62271c34d89c3095a0be400682470ec6054c0a7953d21e620e40ef965d21110d2e11d836b069516061ba8b9a86a72f1c63f851d18a50bd600682f92de250c2076c60501da17fa134c697144103be0f181a4801b09a417a8b6501de1be42c090550b0200343d780ef04d21c7438d86f9240a04444d1929d16ba44ac1a9814d0b222df24d1c1e30e4e1abc0888bc70a2e4a7448c88b3034a214c8d9912b0c0e15dc570913928be1a6480d83a31761160613489a30b022fb45c247af81de09a437c8c5d1a9a1ebc5b28aa303c60df455947af8f5e03ba62ec58101de09a437c8b6515a22e1487f8bed83c62f225b2d1fd01dd16060778bed04d2003430985808f7f01243df435386ee08fc1a94a43829a4d0437a854e93df1a84b5549eb82ae4daa4d1cb6501dd253622f839c915f44dc94e474d8e4a441a1a2c1e306d628da087c5732bbd03be006929d04d20d14393894d021e03bc4598853115e268c5e3874c868b03bc13483451165268e5c491e11751253600682691166214c2e5410f801a03bc459885309d6043c13449198e462462087c10f0b96309a30dc1c504a518663459383253916065e3858089d731746da4267916648aa077c00d04ce09a4275894d021e0c1430d86190c0e12ec9159209116620a4b2280ef26a6267a4a6c61b0c1618641828c2713de27ac077c3a309761a2c915972d116a22cc653881910525a2caa093611692134c07780cd026247a2275c267001a1a2c134860b09d6309c1d1894d18f21d94459882910a654ca4a6c00d04d2182c2758a4318c913ae2758a4304ce043c3038269001a4d4c9048c388df71a6ca1b44eb84ce043c134800d0d1604443b288b310a60e8c414953289b319f42274267929a0034134860b0c26181c37c89a304ce323c6348c7d253a22cc41986b71b9e4d4c1dc84eb18a1099e13489a3129a0034305860704ce1364632426784d20034345860b0c0e2f1c25d8765116a22cc3e7882909a60e7c2ec86990dfa1bec35884992a86432c3718237013a09bc15c950b04ce2a1226cc4d922634d4c61c49a38c0e268c9079131134545c6199820aa26309a400686130c0e13649a98c5093470034134860b0c264774647494d84d200343058613129a323c898856d134544c637f9435001a1a2c134860b129a31e43b288b70f0e22cc4298829178e184c6478699082a15dc2d08481244e156c227839f2a65253637c86072cf609a400686130dfe2534955897197ea078c5d6494d8e3a517c20d86990932494a27cc56f22e1136613482f5801a5a4494e410f84d2043c17a8bbf091f078c5bd42f584d20bd45f6811085eb123c2bb857b0afa043c13482f50df22fe495b84f8891f09a4291800d253a22cc414848f116e1e1c45691150d6a043c37c8b670b4616840d681ab09b244c430c86130c3620fc4b8934b129944c62918581a53a22cc429874c89b309a408782f585ea078c8048b6c85eb40245d8410f85ea13644bc897d26561c041b182510cfa4f1c37f92492dd600bca0b810e89b30bd426c85808fab184c35482bb21e113660a482f5001a5a0c13486ff0df2450c2bb857b0afe044426c8c048b03055c60744d98faa277a17ac00d05ea0df49db8577253a) (ReplayFast.packedGroup 6 0x44b45b282b907160e1418e947920d61fbc2e2857302de480c42f8d8796f630b40f18bbe90bf17342e78d8706d62dac5f58abf034a217c5fb52038b9a173c5458a7f150a284ca0a8a368fdf004453b8c7917c62b945ce872305e208ec35581ff06e61fba4b6d3012e760d9a491c923061e25b28fcc40123b947a611a906ca3bb08cc3fd514d8b9a173c8a68a7ea3b317342e990b29a97353c64f84271a9546ce691825d1a4d46ae8d591a386da0dac58d516d8b9a173c11a916ca30719b433286e49b0f32946c384271b1545b61fd864899cb52046704cb999ca32e40c28d08a2bb089443c51538b9a41d41b688ad1a9242340ea836717d514062e785d10a020f5a8a6ca8b0c162a128a0c9f10c16280a89cd53b06c534b66968d1e9ae717342e78d72a237174c2e8911a9ae72d343048b5289bf362c6c685971a4e0344099876d2a4222cc26f962099a333442688d72a26f35646bf825f196544be2e685cf00ee01d432350ff8b9e43fa88dd4672299441e2e685cf2cd543fe87f86130c12324287fc5cd0b9e571464550c38d9635fa859c22b03d942060ea8a888fcf07546ac430f85da08ec0ea90810fce0c3a6d7cd530bb236ba849c0f9297141ee20086468f9b08e43e6506d87fe1fea831c66b0ce61b82830c3fd23053d167a28e0904be3d4a80dc11100213ede7ba903b0b3a412a7c3cf752086167c81d4f478eb213ea75bc6632ac13a961fd951e9c3f2f1c3a34e1da6ea1db270dc6910c1a504c9154dfd8c7e190403f4dcf809e324e7478f0f030a3dd2646c73909822bca4d1c41b1345321e35d841108fd31feb2596e298f7493c42b4c7780d201942a04c678d62014c02684112281316630481a4989f1ad439b965e985301940348544982f1ac4334845b0dbd2fce1f983fd08e92eae1bf858b24752d56349906295e7013c0298518938f2bcc5aa857713f627dc4e34b9b8e1256fa5aacaf317e92d0eaeb869f0c524f9c9d94af395e623245ef857d23fa2f22579c37d0aee4cda574c2a501252a1e27084e71e2127d6029950e93e7037407293c0914315ec63547af91422fcc3d78c6713ea27cc54387d725212a1e4508bf30f5e319c4fa89f3138f055caf548a199261ebc63388a115e6164491d88a106fe2bca450d1fd11421fdc3f687af18ce313cb648737175632340ff8ae291432eac3d78c6710c6226e0a4844a8f5f2d0c2bd889b16aa22845438c93138e0da45f9824706fa41ac1b08713029231642a8884f116e27cc1be824706c241ac07f815313ea513c01787150e021d9494e922b0d02321c61487af075602bc8b9839d08a60fc4a2649c7938e2fcc123837d20d60d84389814918b2305c2a849c785da053496890a106ee4d04579865325e6561461448a191362d5464988a120ea2ba445948a1a0ea22b4846911519262e6c4508bf306fa271a5cdd08d222a53bc1be88a117e5271e62784bd0a9e05245d58f99138d2ba657487390e6e2eac6278c8d05d612f4b10489b97362a1c349889b17e60be4649837d06be31c60a4885891372e6c543889b06ea2eaa5cdcb9b029212b40a68bf298b310142048c290d7643b25cdcb9b10b12d0e0088b4318ce324c62c8bf3029a2eac1ba82f10b1647f49fc923d189e323457984bd0afe07fc2aa87eb15c53166649801118830df43f8c58b266d17de3f885f6973727d44f9868b0d222e6a14ac6ab0529305e86b876897c308c41734b438ade2d0a5cdd65b190d2d0e649841b0b0a158c383920495c70dd49744a75817e485497d49c7989e04741bc8ebf029a2fcc83492fd150e2d541b68eec938305fc73e49a38d7611fa439c4112cdd20161f883d68f9304748c545818ec259fc2b5434b801a1d84260858f0e725a04b7a4011802231048fe8c7e802331fc1a58c590b0200445f08591100a47c43908c77173617243e445fb8e0e157c3ba4581802216045f0434d897622421a5c01117c221cc2fd8b4306d20bb41a5884f029a268c456908d26820d3432f8c7f06e227042a849a380222f8443985fb16860da43b4487380222f8453a9719173517ee2fd8c170696213c00896af17c117ee4e189c728964bcc63f8ae310e63164b8b92ad07ee0ecc2fd8399269121ce0088be1050a053463f834b109e17ecb8b8c590976153c8fe91528bf7270c4e3944b0696213ca2f85fb07ee4ab462c84bb0a9e570c2bb8405224d17eea2f800d00222f8457183b310ee00b41cc8b9b2aa60bc44318c770fee59e43958c41100617ec2c88c58886308fc8fc442b8862194421547fb8b9e173432447f3a4561e6c9b3434b80222f841a5836b14ea0da45a188b7138e270cb728c1728964a74638434b8ff62b8c3f98a75069631ec45b801117c2475ca928c7127c62d0a3fdc7fb00222f848df8b9a8fe722dc92f45ff8d0a1d9a1a5c8b700222f841a585ff18b21fcc638887314ea4f8c5a182ed06d241b43fd801126822f82439c7fb0bfe31640088be104760dac0a6801117c241845cd47f3916e00445f087f3182e21cc53a836b11031a343b64873869621a4ad147f3ae8a0d2a2ffc01117c217fc53a834b05aa22dc3e58c170d2a0dac3b645ff869621a434d824322961734ad18c70869721cc3fd801117c22b8c5cd82f110c60dcc1a58a750d360b7c63f86af0dc2181c4388c770e6e0534402429586e646fc0ff91a30529)))) (q (q (ReplayFast.packedGroup 6 0x33c46a04d1d846a4322678cdb32afa36cc9298db32582331c68e8cf0a5a3173ca498b4a9a3b17342e8846f1bc605840b5816d1a3a4b1e21183b49a3b0fb46df8dcb1bb237b46598d1d19c2012c01980cd29e204c43ce879104420e2c6bf4cf18372199433686df23a237b46789208a58349746d952bb8cda173433285cf0c86477437252ab8432098414687dca54736cc92e8db3016619b433a8cff08f14a26336867508f149761fb8876a4a717342e894fea18737b48618dca99ff1734a2f4cf19b9637a42cc8dd889c333fc92984e109ca33c2929cdb909d233da150c04f01f20a82924c6750cda11ea280c3f30a01489e3828711241f013c0298514a413468c0085203809a4c528ffc3fd294947361fe8546a34717342e7948ea2db03c487951538cea199494447ef809a1fba8a6c1cf1aed20162e785d110091c6e5e3852e8543174c2e8803b0e35089611282a110f1450604280cb013d44e634693f4a20f020c04f50ff85464852101c30d0215003e10185ef001e0f0a840c3f508e941b6024821b0f19001e003809e9f8f0f648ee8dac9b53098c9b74d73818a033c65f4cb78c1618243d74923924605f40bf8cb69ab719b433b8c75809a014415b4c598d9e43bc2ff496d8b9e174c112820e9247339c0c88cba8fdf00f42e985d1012203cc017470f810a1f72187c14d0af64b420fdc1fb1bda35840fd866d0cee173433285cf0fde0c3c38786e118ea323c5d6833703fe52446a2827b12d91c3e18787ef0cee1c4c2e782b9070a41ac3878923191e2eb45fa872b0d560dccad449238462356c0a383410e2619dc1c2906b057219940fd866d0b9a1b7c16f82e500c20ff48bf918511b6468c491470f8462356c0a381fb0cda1c4c2e686650b9e1bf419b96f118ea1b7c17283fd22fe45048c2430f8fde356c0a381fb0cda1c4c33286fd18b208c418783372de231d436f870f05ca0ff4482807e861f1c4c33b838520d608c415c8d5b028e17341a08d7319122bd45fa8b5705960da41878a889ae719946ad81fb0cda1b7c38782e500c20ff4482909a98b31fbc33281fb0cda19dc2e685d30dc231d457a833d066e3f1c0f78b5717ea09ec1b4896d1a911fbe3328d610cda19dc2e685d30d8243fc19e833703de35cc62c8da91f8e1fbc157827b06e2454c88347ef85961fba62cd0ff066e35cc2e985cd067a07bc33b87130b9e41b41c2906b1b320da462c8beaa0db19dc332827b220e41b41b68d70a0db0aec8834da98b9a173c5788af50c122bb26adc1fb0e0a1bf43ae8d5b1b513f1e38991909ab7174c2e681fb0cca19b437082e305be07b43898677070a41ac37e86df0e0a1d746ac8ded229a36641318cb31ab646ac19a94b310bd36a663a8dec9b0b36146974c75a1fe17342e787af18ea323a1f6cda907da0fac6e14da99f8e37526c4c5cd0ba251da6c2cd210bde34f2668ccd11bd935de345952b253935862e785d328ad356e2178c8a9aa3139ca904cd19ada17bc6df4949929227c40ff890493f317646a8485f9bda36cc2ec8d588dbb34b469e464999a235da0fdc1fb0c920cdca4185cd0b9e1b7493794710cee199413d885f0fdd25b6644908116ad217e038835d8cee1c4c89c41fb8dba51c4897823528d244f43248337290652842e685cf24de47fc1ff83d906ba165c3ad873f0ba6083c33b8713070a0e2c835885f03f6359c6b28d631a8a35846908d5f009604cc06891ab0596137c4b696d5163525b61b48beb03a6469226fcb0b06d22daa0fdc7130cee41ac2e685cf009207ec5d28ba916162dac34182ed06d235246c4821709bd07ee2e685cf13f232140fd868512d927e634189f903f625b24fcc7130cee41ac2e78b53034a0bac6d18369150a3614165837315e125b6024859712da36dc6dc8d2f026654724b6c1ff0e2619dc835896d23560b2c55f8369153925b60248d85063e137a42fc5cd0b9e323c4fc8c89175a2d5c9758bf506d21a2c6af8d8903f6137a36ec6490cca1b743f3885f067e0b949e9485f8cda19d46ad46dd86ba19948e2435d90be0dc42e686dd18e60d7432486070cee199419b838506f6520c5a28be304f625b453b485f8cda0d7433b85cf0ba608d410782af0dba2e742e68c730c92181c389833705962d148358a7705d646ac43347e78b9a173c3f346dd8dba0d723f3c3ff29291b76324875b0b9e174c11a820f0cda19dc2e68665067e1b741c28387239a0ac4a3c80db07fe4f4c93746dd8b9e174c11a820f0cda19dc2e682af10be0b54acc435d8c92173c2e98235041e1f9c19b948320da217c1ff916d06ba1b746d4435d8b9a2bb4481835d1ab11b762e685cf07fe49bc36e828b1afd45b62e785d3046a083c6b6506d8e2617342e78c7918e62b945ce8b4503fe35846a2837303aa2f8c9548a768fcf192430386770b9a199419b8385290609ec3f3906d18e62e745a28a7705d60db4433506d8c920cdca4183870eb6173c2e98235041e173483694791ada35641ff81ff15da240c1ae506d8b9a2e9432486770cca0cdc1c29483161609ec6ac81d5146d1f9e2e685cf190a2d4c3f38a8490bf192419b94830eb619dc389866528f20e2c835827b0fdf46ac6cc435d953a24140ea909b06ba284a1a2ca8b068a2922324c5cf0b9a190c11a906d0c9201ec1a0840122da174c33686770e26199437e95ad0dca) (q (ReplayFast.packedGroup 6 0xb0673281951c6900c678b93771da5002600490ab063e247c00483c30062277416089b1058615bc24181b92ce5120e1b6814902ae25ac176823b2d2e428a161c1d50d260db4036803d007e01c43b688b5194e41bc99d89790ae23a8c26897330a823e2a160c3c303aa1a4c1b6803b008212ec3b688b5194e4c0499d860712f2432c3be9353128a2674175872d18c100c648f83c30d260db412a8017007e010438587192ce217ac4fb869d0c0e18a44bc89ed0d4e1db445a88b310ca20a434988bf007600c401f90f10d9a0ae416082c30902121424189c9037250647a289b1234a12ec097813309a90c7e19b800992da1ef44b680090d7a01b400a801300e20c7c4b3893f0242056c8928545132a1bcc4a5901a8de704742be851d19ea2e2a18fc6bd002a004c0ad9125063e01c403686bd002a004c0ad91250a8a252c08885910afa00f40209404801325b400486f312ce24fc008923f132a1cb440189af1297161491e46f3801201b40388111247e15144a581e30de5252e0368015024624944a887270a3e047478485730ade252c54a89548de700f402089251256147c79d96df0ade0534496400980da01c42cb8549188a47f4004831f9256078c4a84009889631142918c9912aa15e4492872500da00548fe812300d601bc038837f22de00244af92e1023a20c47798ee3063e1bca64cc44b0a46078c91a892c988b259c49f806d00d601bc038837f247a42748b787390012265412084b911ae08ec2bb844b112e26ba4c5c68b0d26233a4b6d32b0fdf01bc03683408f7b25144ff81e312d51e5ea31912c8efb27dc30489ec8c932f1c5e9451985da1a4491143ef874641ba1e1c8d90596583a162c051009a19f433882b685430fbcb264205851a0b12101c6cb07d60b1a100c72b0f2d03063469438801703a400580c119ce05b467d40c18016030407481691a81030600580e90182057c0b38d368183002c07487110e26040c06082010e221c4c081800b02da080c0c88d16840705b40608cc480b3374402c8cdc8403248c684411f9a66016466640c18076174c2e8920280b313440004055873e1922005c0e900020e7c65980cb0402002c6918d7902d61922005c2030402522c4028cb3018603a40608001073e17342e787e7001625b41c58ce7197634cc69e8d211b0a34bc19284e71a5231141518d2d242a52640b8400b9966030c074800b044a0e2c65d400b84061f9c100948b100a03a402a805900ae0004150838b1a6634846c28d2f0722139c1e1811f1026002c10242a181d20e2c6734203840632ca100ccb3019a372c3be8cb30196030c65f8463054205141fe82010a311df61c582a08a331c1438884670a321502150ccb30196030c0748cbb1a46119c23180e90fce08946c28d2f009a339c1fe80c10e0a1c442e78d390a3213a44c59180840332cc0748201040616e42d98d36840703346e542018e0a1c4410085870a25080665980e90402080c3be87bd0542339c2db8cfa8f7b34cc2db8dd08efb00041cf86750cca115c2db8d408543032c06180e9000217342e782a11976348c69787e7044a139c6c28bff07463112150c5b71bc5080e1008cb3019a03a433686751a6237142d58474840332cc06180cd000220146798cc31b8611bc6e381951a2a1fbc2688cd881d3032406280e9293e32541008c9908ce06246574201819203a4150949f0fce32c40628c95044a32842318ca90bde080402690930405080600085cd0b9e00fc10089cc840703a406480c5192a527c64d8467030632ba100c5d9193d03a615080d101821df468d804d011208946c58d6501d2080468a8cab03023672100c5d30b9a4c6c6a78001073e19d4332946b19b24e8412a9271016103a6068877d0ba60a842e6931b1a9e346c1128d65037e013401d808921e603a402a87bd0f861eb41018cf304020e146ce42039b1600ec8b6820319b1080602b80c1064a08023bec0c5198e0a84044846701821c143368cab0efa07ea655c2a3017d0a8606792c11ae603446ba82a10312119c6bd42a199da0a842338d0f030635ea64bc3dd0f25016e1f08792800336ccabe8db324a6000402d8dd5043635846b3405b9b66468c2e685d1293a016a050c5cd0ba6357498d8dc080b70004655821b014236cc8d18d8919e235846b2859f00b6015c10a85cd0ba635846678ca11b8252440f6830504aa325a655c0a10002016c02b82151b66468c6c48cf10b9a174c6b58cdf254652440f6830504aa4ba46588c97800a539a1f6c0d921fd02860009499254500066ec8db32346362467881a928f236cc2e685d1258e468c6d98d8907da33fc97b8cf1026636cc6c480410b9a174443b83b500d21124a4f8c970f1a017c6b78823091a36dc65594f11a2a0284a8980011986139c8498cf2992f00d401b803325a2325a97bcd611ac54ba66d991a30b9a1744a4e4cff99fe36ca6abc221043a52646ab52d9846a44f2968d499193d273e2e685cf0c2618344e7516d809e45b28d1cdb30b9a1744a7f91a2a4bb06bcaa882c4a34736cc92e91a2a583033c0648ca299ef04cc0958cf69ac7012c0248d62a347468c67852a39ac237028d1d487035219b433285c523a2004436f91a31bd921e610a88791b81346e06894b69a03346c0be8d00969f3754a5f8dbc9697173c5a592d1196e184c5a74cf1a546) (ReplayFast.packedGroup 6 0x6ec8bf46cf84c61e82340c0c929e113361f183eb20250f0e42987ed0e4e55a4195860721f10c9e24292410af2445442a957485fb1a2411c82bb04c90bce175933e841b00dc9b8407182620344a2c406f801a0bf418e406d978e406c28e8bca80c304dc8de4041849a0aba01fc009230100f6004916480771a5c31a93b2802f002402791b08027429cae140098026003400482e92de10026020868b0012005c01e88df047e336401e8945002e0dac01d88c4807b00f40f180168077004c00696f10e1200ec01f960f070a1ddc3318673050100f600b803d00821a2c00489ff11fe24fc11f8373134a0dac46b8c452c1e45ac1c2916f13cd005e00b929d0081005e0308925007a259c393800911c625ac03780170416010434585c7116a22cc653916910a62244ac681a52c3e181c2ed84cd0e9101ae1b5942a80830184004806b11c60104009895b256a231c01f87b10d2e258c15d86a9001a0c9c2f5406b80260024036806b0076005c01f804100de01c4179820d256a4614b07820b1266222c15c8373066e563c4e8961f0d52230c4e6420d85e6004c01f8041041a0f0c3d888cf06d61bcc49943c38786233c462868103c6235a340c013118a0bc401f8041001a17ac303806100122c5431487d887870834009833706d60bcc004801700de082c1e188850d021b3c379d0a5237d1b3e499869712751a06009800d00da01ac03780710d821aa415d86cf198a181c8c289d72c3e1bca1e1c7850ecd0bce0098009008223cc95a88c1199e0dac00488df22c65c52106c013007e010434087b11315018664c8012807b0cdc00940199d26403c1498fae802b19f42294013841a018400989f7002a25aca9280090026240c00a896b041a22b4846837726990056030801313ee1a14106800912061aa400c8015139200f446c8cbb12f248ac2429530807b1a1400489030d5241d4ac088b513ba219436886cf090a181c65f89788033002448182b90576583c46c401580260024481820d00da01ac01d804100de01c400a8979092e104465d845311b21a741b6823920ea55ec8c24015802600f401d81b913da05c417989b0802700243bc801311fe1aec00c88d080271de400a80130572083415d86850fde1aec1e188d08fdf1a1435d87ef2e0a259a3f7d4232c1e235a3bcc73f0fdd1dd63429704861f1a1414ac37323ed00563f786bb002a0dc446840158d7623440309207137a1cc4106837d1276258c97596c906d20c3c4d54013841a0184004801306e2005447c837d1276258c9758369052a278c39b9205137a0c3cb6489aa802b0834009801500321a141e1c37123ee1cc435d837d23fa1dd4b64892512a215dc4aa82eb0e5a12f498b876480331cc41b8800906fa47f4b6488df11c623a4476872d097a2cf200ac68500260834004801500320df446f81e311c50066342837123ee1aa4004801700de0df410589250e4e57bca0081a50c0e587a00ac371001223fc8fb837d12cd004e35d80130b161dea009c03f0082004c37c873100e2018403787370c9617ac00c94ef07ae0f0c35d80150b22106c23a8765090222d4459886510a61de43d7893b13a23334ab4477980121b4436986a90de623fa00ac0610012005447689ab135e24b4af789a6802b270c0308765116622b488a80150f5e263c4e88ccd284100561068061002a43c4379893f132a279c1759678802b002432b86a922b223a2009c6bb0026002403580bf0ef215dcb77961329de234400a89951256260c971897e802b01b400a812300de002400b820b11ba12f44838061001223e41cb893a920f0064038868515ae22d44568865222a1534202865721e21b4430384812a2e11e246ec00911da0e5c49648d18e621dda1cbc379072d230e39595a8841b234448588c3121e083400488dd123e15f435d96c90eee24341be84bd120e4b2c48448d1a3fa247a461c20d240a247a106c061122e002446e891f002e01bc03887370e62083448a891b0c96478c4834061807600fc44587ef00c2198c468891f1186508c4839719121123460308663007600fc44588d1162a0db4463942311b12346030869900821c2c01d803f1116002400b806f0416471c46888df118a24cc493893704721aac65548d185d601bc00480170416471c030866300821c2c01d803f11161b0464d88d911822344467942303fe1f647bd85d91f29326e0378009002e082c030866300821c2c036806b007600fc0388cc3230a326c479942303fe256c7068f7b04be0a5266cc3771349270e08889c2852b08fc14a46f3999a1bca667c009047e08ec4604ccd8c26182c4f14cc79efe384c1318fb4998b00fc020969d0bd61a04ad24cc383aa00fc7c24cbf807e0104b204cbb807600fc123944899631e1456b4cab86da1a442e381d5196241bc83a88b50f9e32ac43e4cb1901a22cc83a4cab884a09aa58ac337162932a600690889937010438591c71399326600691ba988b00ec01f87af1116235a35ec2eb0d792a5634890a7223927b601e803b037215bc0bd499d87461e6a4b6c7190bd51e6e83a879b20dd257e1bd838c929707d48e348d38e6618ac3ae48d191a6471c46848bf8566434c15647bd83aa49aa3bec48528251bce30689cc8d7b171c4484483897a487c96a43c38d021a2c342969d13a10c7e8ab865f14850b0e0cc81911db5))) (q (ReplayFast.packedGroup 6 0x7ca6c2c4a3093a01fa6bdcb45167615e459a4d738e6a1444537875d07aa49ba6b3d3b5207934e613185d98bb206f263ac07700fa0b9a571cf271e721b2c7a14a7f86ea2dea53dca7b173929f62be857b187129ee1ba8be294df1cd45374a798b3a166c81b4a6fadae1d72533c66b0cc631d252dcbe3173a0dcc5724a5186f20ddc5b54a419ed217647b04a319d92061472a4a0b80fa01e42a046258bb20f9c312492596b60bac586489d96220bac5af488d96d60bac58d42a38552117433f423384660a8c44645558d621432258c5431df506f62aa8a7e837706f40dd87d913ce12c4a1d44b3896612c43ec474b898224922aac74b0e72155484e8a0a8e9735cc52d874b0b22299a3a5cd730e96162c537474b94621cb42aa8a0b213a42ac39b8a7d14f2148448188311042212444e924114a21d2c303860d226629ea2aaca3106f20a146b985771ace29e40ff8d7b14ce47f452d84bd1a7229041788ae3029a155269ccd39146135ee2c88d729acf1cdc8b7837d1482359c1dc8d7b2d92299a6bdca3105e208fc1bc8d730aee41fc3fb883323fa296c39690ea9acf28c452082f1047e1ad439b83790c0a07d4b648a671ace41fa6b9ca311ae6437453e4d739ae650fc0f18a409ae71cfc91e8a0b23e229e40ff8a7b0c8618349648fae8aab15543f54d6b8b4a1f8c3b74d678fee1fb457191fd14b534e652d811d14160de41be8f991df534de0fa91049a5f18249804d2d8d565b72694d36718bd346e4be89fb090a272a68bc7270e8d1b4e34384850da534562bd911c99ff10248aa4cfb80f64afa67ace091eda109c7b74cf3894a0b5c05d88e391c61b92678c687090a5b8250dca1b06d62c42676c69b2e720b7c37081b10f610e661cc83b299bf090cb2b4cd98066032c3c94ccf825a0f7c273871a8caf0d8c9e38713060220e20fcc36903f1195632b86552e7d277e0ab89de999b173438c8716998b1a7c9d942038442080a661c14129e932fe0b39078856709341bd82b29977171c18683092bb6177a655c409284a48aa64dc08d016132661ff84b4992f12b412382f926721a7c0f495f4991b1684b5086cc988f1044a2380d921b211e2622c2bb2bb12dde057961116ed308e209839c97cb0df48e74b9b836a06c44f34b8b9c06389c2738e22941b1cc45f249ff806600e42048687141a27fa59ec301126d2c56a42955e92c703d4ae7463d8e3214cc39a875d0c7618f419f8b1500a6258c4964b158e6a14cc8bb4a718ae617024b1c96324f91bce34b85870942338c8e286370de64ff449d42679052099a4ffc4bb2c8927de9d0830d0f861eb40854009801241824fac0092a750d76004835c93db002488d49e7801237f21a5c0090695278e00489f493bf0024845478f80121e3a374c0090dd11e06004878093bb00246234839801220e24ebc0092bd52746004962e939b0024ae944a78012129a4e4c0092b39270e004919c937b00248b949b18012512a4d7c0092a8d26ae004955c934f00248ba49a580124a424d1c009288926560049466931f0024a1e498b8012509a4c1c00921ed25fe004940a92f3002490b496b8012477a4b3c0092485258e004927492b700248e94955801247ea4a8c0092371251600491ae927f002482948a38012228a49dc00922fd24de0049108882f002420b4933801243ca44ac009112924b600490b6805f0024017407f801201fa164c03304c20b22495ce1904be3e12493d56927da2272492c75f2dfd247ebaa89029237171cadc491780120ff48ad4915a40206740c58ede921f15f45c5486f8d5621ba486c58727110eee02583ba90bb0de442e4205818e0812485c71517351efe01b87be84b3194c12c48778cf621da484c763228d241e3469304920715fc96a48ff8d1a4872085c129021523e61ed950091e7130cb7648ed8b22268a120c37f048123a600692a4863b003418e471f801a1c7a45ec58f19190a5e0c0829691771a0cad348878e46221a441c69d14e121de335928c8feb136c9cf46a590ee4302340c73b13bd197600690b0813319d404c43bd98460002085c0eb02150eee0688c968523109c34041fd83fa3dac7bb81a31ccd07f60fe900d03163a420fec18f031a3a020fcc7850fea0bb483e93d88237197c32e84bb2e7d046678781911d1d02de0bf8e3e8087010c4be88e90d6227ec35f89050ce2018c0338b7711b60b9c15d8fce808723a435b89f10d6227ec35f8905117a272c242829120f226840298051008601340278f051f4e40947438119023607f40fc83bb077a02dc45d429191d21ac44fd86871396121435b89f10d7e2414352804d00a601444d984091f4e409474385ef0522220c36648e9809a014c23b857708f2104420d897d255e26ca471c6630cd211e246fc6f90dfe145246ec7350a292366099874691af014c02784c12a9d233e0c581871c81231e88e93f71b690a8e89987cb09321a6420886b10ba2173c382800129fa0e7c23a84792196511c8a994af054635342b98fc08467002489987cb046612643588411231a11d4a9c80d907ea42dc38887050ff614e409c8512918b03e4a089214918711cca0448c189fa4b3a42ac1390242049428593ce8fdf09848a047d98012426a3d8c00929d51e861168317285e4ef23bcc03301861e0a292c04b0a4a1474994474980ee01d432546f38012) (q (ReplayFast.packedGroup 6 0x2543af875901313bc68f1817a9d87485423c40998132051c4f1847907da580c86193929cef456c7b740958b160254661c3fd1973051c2a041c98392082a04ac517215632e404a94b1259e458c208909114160514852816d13c63e8423c4cb98a2e42ac3989091141602543af86c1213e104465c907b0eb20e1c19b896302e132e61c482e70d4205c466184529247248c65c4df1819e37c2727c6a104fd36ce7898eeb0d963c1a2d7c6cb201d02568f290ab1b6616bc2d685a702ea05dca58875b012a08c485594b1012a03744a2833714a536ce6d992cf0b2242ac2ba8177296202da6d9d253071216446d94e3d9c7a3b0c727819d1e5938f67788e771c793bc60cb81911de1494e84886c12376164475184010aea3932921c7730cfd49067448f3903223c1a08cc1191e7d48d606e803ea44742d4571817d228e24443658f12a43f438c7908edf03263daa90bce131c5e1b2c71250e3a1c63cd40c38ecca1c706048714ae988da2ba28f2c58b0a2d025685a9217012a1b2c8f2521d99f6151a72fc17f1d01393681d8fcf0d96413271dce5f1c9a05fc0be8e3aa42f42d4571917182fe3a2204ac09515c5458e8b89162a3770ff425a507b8d82173c2e6907b218545c68b88e59030a3b328b8c17f02fa3912711c0d9007d24468b88f26816f46ec71180b7122139de0c98e76a16b42d47a94f3d9e7a05f47864e058d761d7c1eb8093017e19a40138bf32cb23812901c093017e19a401396609cc73b640ce8e62a403106c2088574a3f7022c05840158cd600528f1c55b0ae93c56227816f21113c060238f00889f199433a844e97071c4c3888f148e471c94393872317053c1681c81891e0946fe03e91bea3bf01dc0398544a3a7100432591bf80f215128ddce231d8d46e60a38340a36301f49d74e058d7638128d7d47b2511468e20895968503199433b8280a33b09bc13a867ea31b199433b827ea2ff19a496e50278cc65cc260dc6130c1a306a22ac6a108a9405ea7094df02b5396e49b847884e309dc1384e0786d2291a702d3d1224d37fe012918c9afb00d401c80331bfd35c6a7d939122fd083e113820e8c1f35f46b844cd8c1e133481383db202d35f60678e049ae3381406980cb1c0d351e01395fe87e7061c78643d788ee0fcc1eb4c83800209e46518d711afa34e46a3461d882211e2266c3dd0999183e30a861d0c1e320a018ce5b0061094e129918d8052056a26cc66b09b13c5608189329d83064c78a4e4d9c9a0614760447b831a38ca0e5c1cb005d0f5e35d847b08ee10641eb4fc181a20fac8d24fbd807203447de4ee1808e3b82018c0311f82391c0ce8eb8a30b05f40c381891e614606067925c9c8738f43658e428f2353ec01681c32a2d02e6022808300661e4405c879d0576027a8bfc5d30e2d3ef61f191a48ef309740de40b981721de2770c04b00923b82773c46f1f793aee7738f25033a3aea773c19703223b9a8bacf531cde061477551719ea605f47754fc98b3a167c7e4516ba7ce45ac8b84d67922a3a047b581851df529e653c8d66a2e719ac1258243253145b606680c31d113b1676281871e5d45ae17d831ca2cb0b14aaf50ed81a243b2883ce25220e3a22809cdc9013e020c74147a5a9be02c205cc7a50171396e7e090130316061c7194e1186ea2aba702ce05019203447084e059c0a03347a541b7836e396c0618e04801f0f8400751639e42399c0c88edea2b73a240c28f06a2af013406a807ea1db03147444df587ee43b20dbc0c9018a37d20d9c1b3036e01fa62cc68518b143b606f90eca2ab0e1c84f4e0b809a11b42378e0aa2a702ec07351479e723dbc0be8f06a1e704bc879511b890a5502884c64b189e01fa87fc20f215a0c7287cc25d24d5097e12f81bc8bb3097c2ec4df1818e032c6f850f79e26061474950f3826204a476b4e97825604cc74b50eda9be546a02dc04b00b543ae06d8f94a1830aac9f350b781be12d2858c509024d426e34f90858e324212849d09b2125429e273898ca14b0514a7a509b870e37ac6d5909b06ea1d843af857b1725426e3b0875f0ec615ec5ec50939b9a350c2ce8deaa1171d7c3b08594a113199433a845284e709ccafb507d8a0a4e2a837c9e308024a52830c5211205414e180890aa04b02742154b3d86f64644484944f1679404e75f8f17030a392a7e0cfc1032e06040c98e349f8300c40bf817d1c710b0e16082c302fa060c72042c19f820b0c1604fc19c8e3ae40cf8f1e9f4f40ec7158427203d382e1ce89ae998f331c495ce0b12552b7e35d859315bd3e561fb84b4882f01349c28089082e0e740174f8b81ba2f827bdc533230d3db620b90ec9ed3050c07187b09ec312f42bf854e98db090c0eec5cd0d3e19fa0edd14321ae497a02bc67d0ce616146364009809a0022003c10b0f5a1e7c3e181dd03b6015c0034f45838a07aa779c66f0cf211e23e3c023017d003e3e3880f001d3b8e06d804d028e1ec2751c1450a810b0e0bf82c29d2301e4ba94e878d7e560a107c1cb041d394e517811d14b1388e08a891102fa061472947cd98562b2c52a8b270f9a3082706c2ed05e22c2a6feca6d0af2298a6eac59f1e71362e1768d8a9ba30dcc5bd4dc78b3e3aba6d9d2df0b2929f653e8c430afe316a6cec4110d6e11e231ec5870c79362e1758b6084030bac1004d89867a) (ReplayFast.packedGroup 6 0x9540b18277235a3d6c7d98f83043a46028d6c24b134a46b27b2ca7b07063d9471f94b12ab24b42852c69f21494ca6a6284c90496406c98a8174a6333d54776817d1e514c5619b833f02254c4e53d8be322fa29da21ec43d2c613b0e150931508f23b0c9899214a62b51d47ca9313805a01d40f751ad97c60da45a24a1d943a0db48d64a1d96260dac50e5305876e0ed403e94c8a3033a5c8c052fbae0a0692974d0431e1e139c8184edb9e3e064c76d52e18db60b7c8d752dd893e129486452d5826a37c28a4c2a122924362968c17b01e64b42125c24b0b2a482294ac2df0d36222c13f93ab048a07ba93bc49b092a1f624b8c9710f5d420e35f8c6c8497092c7c34d9780ee365a4a6ca3706ea292230dcbf506ea0eb22afcf450561092e4a6824b210605d40bb84c9015a04fc0898333092a01fa125c94d0c361d8493b80e5046248242328495219205eca3980af2736157c1258f8aa4ef253424d849524ee05ec0a89294a4ef48244a6861b28e626943b084650abe4e6c125931e929b106c93b856708ce05d409a91628abf106c4e489950abe2532968c17b277a09e2708ce11157d4b2e2be92c1979a2e240f18c52a57f037c8fd52bb8a46147456952a3a16e05ea93bd27708ce482293bc61b19f605440918c928c37269430d5179849a0dec8bc48a387ee0fc41ce461b9f0e12644518f86811b19fc046861a914749dc20d856909924a8c358841b0d36228a952c49f094a1f6293bcf8724ee0544951c49f094a256c94ac13f21920ccc08952918156039a93bc7610836562c93b4ec387620a8403b8ec2a51b19ac1584ebb8f0a5c5219dc33b1d754a264f3875ca4fb12bc254807e8c4b087c3125221848a00ba904cf752086166c82551298ec244a28d7c0df1935442e732819d1db537de34d910a9be719a433886e4984b4824910428f8d6212648d787ca85173094145828f1be530966128df69ba32b2c6e88bbe9bfb4c646fe52758cda199495d86dea4bb1abcad5525388ce458a789cf031e2617bc7724e7b88020ff43714e3f9c7e061c0c28e7a9c7f3bd40c58e3ea49339141468ee4a0230f741f19010a4771ac423f523188020ff4373521d87f2494a6dec00107ce0f6c6de4973936e0e8c4b9520385620e0a46bc55b11ad474e2b889eca35f54dc23c504f809a014c23b42d7a0624f5c7d642d185a20b5c03f464f85d6193a811c4330dc93b3634c96da9d770ce403f4e2385e20bb457f4d3b97ea0ddc57a4d019a0234f2439c411054a21ca695c04d1c4534660cc8e5c9a27408c145828f1cd528c65188d130326065c7224d139cb206747664a319d023bec0c88f34926f3aec68c447b8cce19e422942c3926e58b2160c2c3058228c40c4847a9a17344c69d8d0b033634aa81cc2bb149136de93a8db72bd13d2682592311ee93d068058f0f033a3a3a161c14905852236706888c997f32fc83b4cf38d6633ca622c6891889081610c82049e7b46bc9244adf88322b7a74bc12f1d2d22f61fb95188827104cb95434b917a0d2a479c41911e5149e34685269e031aa4b0a4a5783d2295a01ec3fd0079269e34f89a6863f15ec18f420381a6080a70dc6a71c3526f633e89bc9cdb412c79f819b201539267dc8f2703363f4271bd04b1eea060c79f4da59d1e3dd40bf8f3e9a3339b471b81931c91344e68c8183031e344a68ccda503023462763cf491dca061473545af8b5e4002707d4d508e938160258f009a0f19bc33c847e9993350c6838185199137f623b9249202930961468e0e983f40f48278fd0983737f453b4a0ba07238a4213901c812b306c04a48998ba2173c33a866d2cc11e46331866b055d10e61ab8382845708aca2994dd0f21026e20e809a8397014ca6d83d103950f5e341868903790ea61d48f3d0306062476343a99e3a3b640ca8f72853b0a747908edf032a3dda14ecf4102fa060c7884095984a307a047c16322c5009e967802707ae15cc1d4802707ae1134360808f012a10e414e80dd015e282c17343d7804e0ea404a91f10d8243741eb4027804e025492e927d24ba0ea404780dd004e02548f8875f0d82414499b86bb1c0a1c142e083fd113209d41518df19be249d244cd385113202c2702d0510e0a47c490e923d1c090a7691d829d2a5d37c68258db7831a0624722408f804e0ea4360925d011e480c04a91f10d82059c8e99222811f49746db808f0d8249746db921d012a009c9a34db7812a0ea492e802723e21b042e093b1251236da1ebcdf107ae4a2691e94b0a4fb023c2e08516a407110c6f850a583c217b21d4d25d240643dc04a920324ba145c1d4814529c642942a24027812a48f492e91f1004d480e360925d2406487404a8df123e248f40139346a40702548f8925d247a414438286bb0ebe0f5c8ef92029c0b0ad470240278d76538c1eb80d7017e009c20e9660a4eb3b7c7bb819f1ccd0a8e1518092a43b0ff490e4df187fa16cc90e41b79be206da938c40900253d0676681891e81497604a90dca4a70ff422c489391263d7a8f2c9af0639456e1be92a8a1ef15cc28b50a587f211627bcd0f71ef102562c580950a2d3ef677581871f7102562c580949b6f42d487b91750d9639da661c001234a3ef41ed8db6812b330c04a507b818a03246fc40958eb6025204cc55f2b69025696f9091141616441be87730e62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328e6908ce50b2e0cdca4c83e30b9e174c868800b1982515c8cb8d091a1e328c1c28ce9030e05f46884ce999d2085c6754d09800200e43c691a51ade34c468494f319393486672816f0b89343e68f82171a4133de6ac82171ad9328e0008039035e46943db8d451ade328c6ba82911a1d339e69381331b19334e0008d8d09a2334a08fccdb000200e48d2811e80ab00046a28054998333dc67340458096011466043e380020f8c1f28dc299b7336ca514cd5800236842688cd499cb00041cf8ce49a67347c6938c9d1a7234f2673cd33025a339a8cbc049008e33aa6a7cd65042e353a6a2c21d0432351258ac6bf162909c6034806309690236138808ca313145c0a8513790be44dc0de51818b1a04d2886c66d0cca4434370514980d2019c3fd510da3d21b92879c699218f11b435884672a6e1b92859c50b0a0a23a26cbd0010b3e4012326c6431b2e193449683ff1b39422696683aca0471a64811867ea0730b94339866b127618e436f83f72e5d27b693e8f58831727b40c581811cb10d663b1835924853a6674c81851c611f6e813827922fe1f6c0f74ec18d6219fc22d86e49d7b4c6475e8ec11da131b66368f3aa05f01ec03e83409d7b061c0c08ebca0572304491501d8dce4eec3724db987b60f946dc5015a196104486c828ea00f46c48dc4ffd84f2443413f4ff38552230a7f5c63117b13e0e7c1903680b7086c02d4fcd89a23ff2756c03500723ab27d8c3f112693e0e36590469ee729ac15d8ada9a2740e455f42939a263ee47c882931cdd3d6633591a69d2f1ac475b86e4958f16fc904901a92f3144c7a6871512f1138e7ac84e3158d288e74b8a229eb71314081c30102053d3637c86ff0a2513fe27f90149d2b3d6c59c4dfb8b323d32511d0f31bf604b474a4a1787fa0a0a347ca171446078c50a448d87d212348c4868e9ecb14e429b807e9ec718a48424f5d86360d8a7abc92d0a291a3e1f4852e89c7166c2cc8f5689bb1374271426b83aa1a3c1354b05834a078c5824f5b9622078c57f4ac79fd6167c7ae474d8e9a508444f8651158d3d16123973920d2057cb194f31897a15e498b4f2f809a014c91d4f2195ba31940ff8b92905f18344174f1b8e5a1af2319cb7d03c630da318cc6b03c62e4a1e5c6b7079618c4b344207840e18ccaea4f1183c62db2786c9450eb9123e2478c2c9e0b1c643ae4ef78d72082430243c385d60f0a417d74f105e311276dce1b03493b5e35b95d49d8b1a3c0ea91330f96181c15c91b526013b0e53c803a9d733fc477784e51fed3a7630391329d1b1cb417888909cfb1acc16695aa8c4b04bc3124e618cda201423f4e418cd219c436f425f84be3ec260bcc172c7916be2d78fb888e339f42388f669c2b282c78b81a11d71020e04192aa9bf73a5c8798e9c931700041cf90888203262c2b44099820202626eac035006637ea53cc22d03d5094e28e8a78812f025c1294a798a46300a1f9c3f31e363d8c0c98ed6926b29e449a4ccf9d1a39e40c98e4098db375479045e198da090ca37455f8d7e3d142f088c30abd29e653c8cce926b29e47b8425f926a3e0412f8e148c7318e431b807e838b071485943a987523d8c1d48f1b032e3982759c45d0db61b5ca9b4e8d832e39e22afd4530abd39f62388eda9cf339f479881911ded398e23a956708ed394e81394e9252939467fa96091f9d38a61f383db205527067148181138138a6798818b1ca911c62388e289c7f0b54aac4e29a30a3b240c78ebe9c471d5c3a887169bbb19ac33986e2999f3ddc2cc8f6e941706540cd8ed293db3c8473381971ed51ee636b92e088e306040be8ef688d703748ce8c9a87e74bb476243a987523cbc0bf8e78875306040c58e50849740340c38f1082a3092c0a88a7d0b2a3772125c9ed02a30ea40a889a514f905461d48151049644840ba8177026a52c4160424b875205441258ff31ee641040998e0f08d6108c1f98163026a38a478680c9035e1edc6b79513014a3a341308fcd030e0fb4803446ba0823dcc09983f302c604d47148f0d019206bc3db87b91ade465c667902f1c4611ac1bd8187200d11ae7b98e29019204d47868ff308d6394c96a82612ab23f32235ce290ec60954123809f014a020c746955908c611c4a67846b04f2282c34f8ec29c4704d47868e291ee63fcc96a8187200e0decaac84631f9a452478282611b9240726bdc2472c650fce7b98d7b06f6401c7cc83f29af705eca5885431be1306e16a895e913b39f477b81851ecd1326b3b8a7c875313240ba8151026a0ea2264c4c90496383a264c89d099205241258a1d1c462f8c6bd8c1b05da08ec1a890f523b5388e125889d143a05447f9489d84962274707c337203522762648a7d02a2092c44e80af25e605ec09a8f64913b3fcc820889d1c1e56ec75980f909a23c3480e84e729ee40ba707c0f32c064b52264c24b09922f8c662ca772e322e72264c24b20360cdc264489d97860da459544c982a2106c2b186ff0496406c4e48245099207848528cc510d6581a264c2450836158c26487070dfe1d8444e93150eba0cf419f817b01564efc4968e0f08ed22760579717299605ea2b0ce23113909de71f8e632d8505462ca9329134a092c0a493130496406c19b89a50496150c7b282cb25a215840aa824b134a150c7b286bf02a2090c86382cb050a) (ReplayFast.packedGroup 6 0x2e022898b0cda002c02a80010b9a19942e780a123f21b7c6f68dcb19660ef4213809481430114336800b00aa19dc2e686650b9e4ee43218a4e808b05bc005866d0cca02842e685d326361c4c18e805523f21b7c6cc80dd00020e7c7e385b50b2e08c41c2814713c601142b982252646358415b42259ab219b433286df00aa21e4670830d11322d2c69e40a18016199433685a70b6a165c02a8001073e17342e785d32772190c6d6857302ce0a449c29457014232f41124291814e2e0c280949a801706e41ae8ce502ca124c00581afa93202a2005c05523ba0fd402285cf0b9a19b432195ad23b2358436083e30b2e4e640058cc11a12343c0748001073e342422781af1a961edc10b8d6f194234341488d64892733940b2835d0ae6124c2e694991906355c332866d0dc634442cb90c327320f8c02a85cd1982340468483bd13a5124e02a866d0b9a19942e786e50c850d762b9816f02ce165c1ae84e10b2e4e142e685d32636336c1f18d61197a000401c8d4119ee124a270c5cd0ba64c6c06e83e300aa19b42e780a72b5a0b2c499864310f2457466d87c7197a35040008039092703a48d2435d8b860d7402a866d0cee173433285cf0dca0e343218493270a248ca0b8d610b12480a249c001073e19dc33280a7015609ec5c1822d002e100c2849416812b025460e444f889e343c0d787bb1012124c6a7444f800200e402f91a51046124c698437385e20dcc9ee428189c2262202cc2811b2501566f18059089e0e2c02a444f80aa05b433b866504fe1d6c08f880480b301646f14281800217346f38caf1a72355202cc05502d6339202acde300b201543ad949902de02a6140880480b30cdc3328055015208c40a38001073e19d402c85d1288e113c1fe80090c4b005c1c28d668ba3016405489cd00b202a4a53805504621d6c0a3873f050203744f192f70ef20ff400480171a82002c2e893ad0d8218922e8c5ad1b6d0166054823100aa051c000839f0cea19dc38986650ba2511c46b805907fa110ca7094df070a41ac2b8935480b301540548231028e00041cf86750cca511c4f1875b0e0a19b436f82e7213a0e146ad805923a63d9474348d781521744a5380af0501201600085cd1b3237b46598d391ab117464ae8055015208c40a385d107fa03942d98cb90f4a235a2e8c95d0152529c33280550eb619b436f8d61070a370415b88050ba2235c63b8b648ba303a402a875b00020e7c6d680390b9e17442cb85332cb24bdc661889902564b3c66542b78cda19dc9c282b71f15257605480550eb619b437d877907fa16cc9d6477980aa02a416594a7050252c479e427d9b3233841868d5881530cdc02a875b015252443bc42259a82226467040a98cee199413e80a9088609fc02a875b13e902a6054827d131601543ad8225015e047a112c001073e1c4c78a831c815309f4000839f1e2a524402a875b2186460c13e898b0b9a15cc05480ad02ce257419e8f65044a27524aecc77259e2e0a3bcc6770cca09ec000839f0b9a36446bc8ddf1aa636bc3bc48d78aea2d9446b817084fb01543368665193a25743709499193e25cc1fe90b704f9327e64e895d00aa000401c85cf0ba2165c29996591b7a4bdc6b08d5d1a8203a48d2812b026a341264ec66500aa19b44b983fd12ba1b8464e92a3193a01540a3866512e619d433b85330b5a05d40bd92bf04f639841168008993b257402a897307fa199433686e10cee16cc85b8a4e992b09741308c9e96cb174c2e88575132a05c24b9c95d0cca19dc4b98a4f84fe27d608f827c92e701544b98337292125ce332867704f64e1479e495d8eb60152312c0010072354c66e86251bbd2346a4c827c9133000401c80e9025e469213ec6770cca09f4000839f0b9a44da112c0011bde356202cc0550a66169c44c4045808a08946b1405580aa04fc67580588dbb347c36e91b30379016602a80590e0a17342e786fd0eba257411a926f25ba013c02689228d9f0cdc50e405980aa526409f8ca300020e7c2e685cf0ba6174402c80f32c3a0c14a2b88d1089e52240b18973005e02046e28d53195a36446b484270d9d234602a816500b1201614080010b9a34ca02cc001073e19d4332805908a60154a4c8ca328f20a044028d311a3e3274693842704c6293a402c05900aa526414086770e260d8ca3c83e31946000401c80e9066e358450e8d5f19ce352402482172349016602a816f1bc5015602c80551a81176600085cd194a35242ec8d9480ab173438286fd0eba173c02a895d24de1b043f380e911a2059c66d8001007219dc33285d304fe2d946bf8d99067e35846b68d45237a0124a45880519d20b1ca468285051a0984b818c9491a305d402a817111a21f9c8e848d18886037c33b83372922199413d93850162008c93f892280ab0164651805511a2374c8f181671315234619b8001073e19d42e6866502ce114c66994b512e627d450e4055994619b433b871300aa0cdc1c2836328f2234466a8cd314b60b2c50e4d218a12049208fc001073e19942e9822d25310156688918307c61c1437e875d28f208d4a34912f066e3584496949125ee015408f4d1181d234c40698d2299d70cdcb0e4989800217344b783a31311328e65187050b9a19942e786fd0eba25743f391c524dd33a66dc80009947339465181650b89)) (q (ReplayFast.packedGroup 6 0x273e5f581a5139e2f32280c149030622d414e8f7110324e6495e8e9e866314042b984bb13a20cc45938b7b185630b4175872715ae22cc98b8853263a15fcab48c27231e3012198c50113a215cc25d89f906620eb43eb8b57244a293c1758af506f2579424e8a0b191d0cc69578577244a0cc4527d12123221c2438a9282866312042bb8331175e386c24e8a0b17510cc624083310e4e386c915972d116605240ca819b0fda4f1c9ac8bed220a2d4a198c57709762d6457b82eb06f212745058c910b924c740ff872b2b66212c3f583312bc5282e39d83d5281a5bac9a99105243645dc37f8025289e58ac9f396cc93f34abc25d857f1712314c59a922b2e5a22cc0c18d3f269d27462b98501001a4cac17c89f916f630ac6168ad7116620cc1f18c3b184e30144e8910502ca45aa4fcd2af0aee149491249d59092482a280c5010b0e27524e9c9d31ef527d639a91212322257c0a787010e2a0b3c169927f0eba0cfc7ab4501866e15cc20c8501097627d45938c0516f62b2c17584e1184e1adc25d8b7b15960bac2708c270e5a0de408e8b431842246e48d95e689c31cb427049f593aa27662bb92ae883344848c8895f029e054c38087090e2a0bfc16782d3005e1d7419f92d9125a10641ce45018ae60cdc28089d5a44a274e19f833d1b0914062bb92af164e30145bd8a5506da14024e7c72d24cd0d3e303860d069d270657d81e31649269e55f81e3155d262e08e8f12861f2e1c5e58ad3061e2cca4c4d2151b6d25ceb818db692c70e1483540418d7e01024aec14d215100060008ff2926700048634923800242ca1acc00106b11b5600086d49213000481148e98002405246bc00121e523460008ec089ff000427f48cb8002516a235c00108d5157e000855e91870004711489980023aca21ec00108791ee600087b8851f00041474885800246ba43cc001225121ce0008df6811b0004046485f800221ca151c001054521560008ae89073000459e480580023db23a5c0010e951fee0008c9a8fcf00044b147c78002215221bc001086d1eee00088c28f6f0004484477980023d1a38bc00127e51c4e000954c8e23000441c47058002447a37ec0012da11bde00095348dbb00049e6467f8002452a33bc001217919d6000958a8cdb000488746658002550a32bc00111d10a9600082a48c9f00049c946338002535a18cc00106310c5600083148bb30004a8645d380024f3a2e8c0012791024e000809281eb000407a44fb800213ea2e7c00121891736000867e8b13000438b4581910a1b4229fc333066a270a292c333066a3612280c72d0c9d13862e486f710b9124e3198bc089070de4b29444f8cd619cc36f43f598d215fc62840958d36091c04a43e7ab22091c7ae43e595ae22cc1f1c8532c8509ee238827b1c2a461475f43bd831e38521aec35d077a066c0c781a31c8d0ef61ae89c11e3e065c732435d86ba0ef468c8f16877b060c0c68e4a86bb27047b3418b86e2062a161cc1708ed0ade0a48cce8203040489142818b2e0d4a13ed04f058501563b0805484f7060c505426d85e22a02005c07b0015001629b8004840f15f429f41fb8b6647fa0f8c3e51c51072e35c8206838b09b40e241af87ba149208fc72d090503a67a68d72815333b4ad640a18936311a04ac7630cad0166baf81f080ab15c44d340458e12072a005c07d20dd00167a68a6e8003378c000800500aa019403485490002489c02a914900a6014402785cf1bb2341466890a71b7d00160008053009e015438287110ae600145798c29050100162b9805500024524029804f00d217342d385a924ea489c0028989169e273c1de89d8800b489c02a914900a6013c2e685cf132227544f28cb7169d0006050800502d600040058055008a47fc02c823125b9016602a82b718490116002816f01510006002816b012a0014050800b00aa02a48ff8045293219dc332827f00aa17340d78c8300b2176464a81bd0002406a054c7130dfa1c440508705000a05942c0800b131615d2000c0012976166c4fc409582de001604a838b0009025633b8665015209fc04a811f0cda1994370827a815305b4002c27d014207ec1ae8001007235046708ded196603a409783e70152529c8ec830504aa00148368d611ad90d7602a866d0cea1f9c84091dc856f37a46a0859b1bb109f638986fd0e22028438281670b02002c13e8291888615d213ec00b014207ec148827d0cda199436f429184fa17342e9931b04f509f602a91f90fce374c80d41fb8142002c336866503f609f4370827b023e463406f84432376339213ec05523d107ee33686650dca01546128de91b9616746a040a181420e14382866d0eee07ea13dcded00aa00041cf87130b9a173c42f831d04fa2d1a112c14700110286050816f008a23420d7c6770cca09ec000839f0b9a1b72050cce500aa19b433280a1035e39ec14141af8cee19940b6827f00aa17342e7864313e9028604a8ce500160154050811f231a029c0b38bdd17050286332867704f62014332866d0dc20e340b380a121860ff49d440a181420dfca58902a814301543d78713063a17342e78c8f04fa232c6f6409580160154672840123d61fea022c0550b9e173488686428017002c022809502de1f9c0d7409580aa011488680550b9a173c321816f11a1011600585b319c9) (q (ReplayFast.packedGroup 6 0x4b3c00985c323be46fc287932b23711b7e34e968e8b8703bc2d985a7002615bc87b91bf23be4b3c14e8db70a1e05940b38dff1a8e0244b0c814729f20d044da91e51cc619a497892988a7b53e4373450f93120a72115c23f23dd01ae0ff8c2680271b7c08a85330ade170c035853d0a7616cc2d386e90ae607bc19b92cf0d0a009c28d822b1872301459a8ad50812143c3798955255e298c0ca836d00251bce3ad90b50312307a287c6a90d0a009c379895514c60db483a823919de143a379c75b1b6508ae46a872d023a08ac2bf890319fa20c442495b9223a2c9a115c11d0e5a23546078b3b15ba0bac27091f518ca08ac62f46e98ade170c36f81150a66009c5c48b930afe15cc9578b7a84571ccc38c84b70c52574494b822b1b65170e2b786df022a169c03593310a66146c1d6857318a231a43798c2a83df259c4af406ba40e15bc2b986df022a14f429d85330b66146c0f785c300d61f9c1ba86e88fcf2efc5e686f38afe483493289028dd30bc479193dd14c501ae5b58b7b171228dc2bf806a83df07bc4aa931e83df259c12187d92522259c19b87530eb20cf48ab827904fe199c34f87e703de37fc0b84471a01a3dac0c48efa877b2944708427b88e20ef413d46df81de14f429d85b30eb61ba231bcf111761173e34d85ce861f1a5c31c86de81df045407784a10b164892077c1150c6e15cc0778b7b061e1bcc4c78b0a8de70db4379430f90062dea077c1150ae60c3c31b80ef1356274c4ec8b270a7e48944fa8587180927d661d883110923d840a4907325fa0e147ac49d98ae6306c565837909760bacaf28c2713b20b7c4ab83e693b329546d194d31841274e31b8573022a0c3c4d589d3131f14fc4c749d3a432274c84b89d9166a273e25089ce93b31a4420484bb06da41d454a80131166060c692934e900712844018a9493a7425c2508a63139f161c91240ef9356361c204869101de2dac0a6801306d61bce90c8a3681df078c84b8bcd01de0b5448640ef8d2210241c183312e72294452482390de64cb415c833510f624ec1e680ee8de7292458d899d0de62faa4d5cc2d0942263e4ec92248c6f15bc2b98115061e31ac5c98c0f09421ac491295ad0aee161c5368c39023a5a5441888270f0a4c3483a8b3b066a4be434b94d10c4e471431b89aa91a71314104827c900715dc91247978d221a2c604430f822a15bc401830f0f2d14062808e7c8f2f170cb9c8383094239f22e1cb9314da5c645ec430f822a0c3cb1145018cea11748bd430f822a0c3c40185730b5215dc16a86e70c7e181c73e850106e21e5c9c291530fb114062808bbf14aa05348be45018a02273a187c803022a0c3c25985c2861f15bc2b985a907060384b9c8337131e234c31591c70e661bfc19e86e7041600940148dff2bee0c3a4c7c577235612ec54a8dd113a62b2a410c6930d222932401c115094220844c78c1b10062bca410c62b0e661b9c1c2882093a72dec6138b25164d200e25d8577022a15cc4018371255e2b2c5bd8c27164a0cdc5934821871a0b8c172833f13ce3c34380844f20d50f9e6bd816707cd200e1c682e5067e279c671866b12c61bae38086318e121d722fbcbd50f5e078c5c745139542078c564450fa45e22d225bc7190c521a7cb2740ef81de3242198c9a715ed0c3e18a8170822b0cc408a830f075a15bc90387af03c612dc5ea430f866204548fe856f0ae6481c342858b27f22eac99b85c306e20df424085250a1e124c25c8e9523ee0c3c5d9450f954a2b345498ab506d22a5a20cc3d5247245dc23b866900e6024a198c11508320cc41d691fd0f5e15cc25b81e31776425c5e444b786fa1f5c8704331822a47f420c81150ae612dc2878bab0d0a12ec2c593f90b8614941988bb116b624940d284e11561143e28789d92479143e2c5920527f24cdc2e1872106e2120429284bb0d0a0c3c4e8814d0dd6200c546430f834a386c55e830f16d22c6417584e0896f0df49b592c5071a3e64aac8d668833481c08a433193a22bec7918b1c822b15bc198811517b218c42b78573181e12dc5c98375066e2cec1b485191ebe060c7fb4115866215bc2b98c0f245622cc4298833116a21943488c69022a31ac5c984190b86120470d8c650a1e293c56e86a9231e1b32287cc390a3e345a20cc57726da161c61c4115866215bc634850f022a10642e1450f8ade15cc57989d3104112de2b78b930b523dec1ba8c392cca0da457444198796128c3ec411597260cdc59d82eb18ca1a9c395841913ea1cd456e8f2106f22c9425b85130a1e04541dc85f6964b0bacaf244199726106461c88d509c22b72410cb93066e2cec1758577181e106461c88d50d6e1cb459288210f2a499c2e38c5e964b1a4441288ad220241d45368b4318be0e8c65d84d695e716a47bd856f18ca2e4c20c8c3911aa2b7427082eb15d30cdc59d409b814e02f404d4a818c0e29be9a98c2694175bac57849f98e4e4d624e8c14d05da0da43b68013115a197cb84450188120e8c46391390aee12049124331866215cc2808b7b1b0e2efc79189d318091406348840909764abc2bb8cab0a0248aa4e7d11d109620cc54a84bb066e223426f91ab260e27440a68a0b139d27464e88a0b0a322d344fc8b5294172fac0d289f98e321a7c3148c5493a3447442588330976273c28c8f231669) (ReplayFast.packedGroup 6 0x16cc84d854882c7014c74280511cd6141c2f18e9304360f84454842302c506fe02781a922c6059c7474163804201a41d7408f80b6013c722812b00a63a140288e6b00ca019c01b8217011e3a0c0b18a531c6227dc15482550f5a37d41dd8e8882c70144735805b009e39146fc826313ee1782047c0511cd6085c01b804f1c8a04ac0298e850a0e0f6c0478df920f6098c3c689f71ade38c474794ab02ca3962047c08f1c62016c529408f80a239ac10b8037009e391409580531d0a0194031806700d227dc15482550f5a1e941dd81631d11016e0288e6b009e3914032806300ce01a40478e3100b641ec06790ed00e206fc73489f704aa058c3d241bf803609cc0b1c4431d1d016e182804f1c8a023c718810b0f5a202c3cf87a9006a04ac0d480531d0a0144735806500c6008403380690a0e016c74981631cd20c4c0df878d272a3a0c1c881d90baa4ce41d2834708463a243d284271bf107660288e6b043201c400f806703da4c6c12a8df901ca11820dfc0531d0a00841ed862482c70c140278e45011e38c408587ad0f8600d409580531d0a0144735806500ce141c10b81bf1b5207641dd87931bf2175474483db29663a0a047c305009e391409580531d0a0144735802100d20c5c7348163011e37e41318da90f7e1f041ed879d1d06541c052408f809e06a40474163835241ec0b1804f22c518969ca8e828bc3294c71845d389b6139c745875b2399039610a821900e20ffc0728624868f13447458e8f028e1d6c2d9957285530c34085400784c60c3400340fb8d6251ca075d46102e101c60388f5301f603ac7758f2703260e1c7dc40eb80e203ac7a9422d826653b207dc137237a3c9c7da8387026e360409080fb06be08b43e38e48845b04dc090802926f63ee41a393991d4e00340978f7f061a53bc58d412f801a08b46dd8719068103c613c902722fe1782075c1611f9d01c67e781a901e2244403881671c2501c60788eeb035224448ba81891fa205947538fbd1f6a156c2e984671f8a0aa44088047025e01c47e986e70d4a46943c985970f5a042c182830d1efe08b40758dff03d609542ba8423115103ae3eb848506da22a2038c0f11dd606a4488917503123f440b28ea701d63ed42338fc5100a3f2c7dd8071060a0c347bf9395005a5392402c1470b4e1d6cab946a5843e086c7bf90c11f21174e01a80331d4e058c70942a987ba3b9a078c0f11fa2060c9408f2681e349fc4028fcb025e00ac01180f101f23c9c0bf81811cde3ee4408847308ce3f142cf85d3024a360403d8073017e0aa43528fba8ba73f2c078802b1b02136c28585870ba604447dd8011091a1c64963480591822012408c0d108ce3f12402c13b1fa2060c8de8f26825f04ac0978eeb27323a9a320c7fb0d2e55ba29cd4b108ba19d49c24537846a24b2230d16d220e45b480943ab9b8e3ac20e3c3ab2232091c43581c712c5104e7168e090b36389a1d5d119015e1a8427a8247270e26f4402853702a600bc1d5845312c61c5423084128a6f44641c2906889eb0c040a7923289e708e415d8f0083931adc88285cd21fa0722276c57d22cd13162d380ee89674474425882909da0c345a443398afe094a0d9c5330e6a06cc48986ff241e0ce425986e68987053c7ad4339898614cc0d982310e6a244c37f920f067e03bc4e1833889870e2c4ed81b38b0e18fc2618641036614ccb1144c38a66161c3e443398716171201cc4f709ea130c26284c109e61c3429b8d2b0a66136c23a867d08221a942ba903b1f9e40c480f8f0f1c0a404406988f90072204440a8d6f0a72085402f81291d6a0ce4ae745398a7214dc8ab8e511b9238aa574d0ad0386434cb344ac18af64b6a54bc11d13f117ee35d844b0bf62cb2549c68510b1293e342857b029a2162525c5d32341286e2ba89cc93eb47f42c5802713552766250858b0b81274e1038cb1106126ae07785be931f18343048be892df286c1b6836914791f4607785bc84cb1a4c92f87d104c91f2602790488c6f1a441768369069a3df22f9c1b90021140635d942287a347f401343c386e24b7a129c25317621f2460292070481094e6028c41048325bc5b68501180a42ac1bf8c0304820dd45d8824d22420e04a27823d029e054c3808709180200bc56b88b310a617ccab4958717fe181c5fe83d124b109065b68501180a42ac601872704a62c7417583c317620da40fc87eb065607d41208a4b0d265bf21e1d0ab1806094c58e824d047a300456b88b310a60f0cb218bfe8a0330145b68ac106f2094c58e850118021a1414a8bb106fa513c5608b6d22de2ffc10990648a03094c58e850116da2b041bc8fe106fa41c45d8450186d20db45d88a4b06fa3d12129c337180a1d7c1298c0116da18dc995837f0a022ec4525837506d63f8231bcb6d18062b041bc863715822db48b78bff25924192129cc03180a2fec129898f0c6f0df431b498f97f61a143b288b70f0e22b488a8bd317fe009c9db85770b4616445fc85752286060480147c99e22300a05bc17702ea52c49cc80b68e5308fc39481ff0f9120de4278787106e51fc89a85a293130e2c6b3495f84924882410c4a10b8620848c388d58a6214d449d4821921a170a401c36b06891f9e34888210f2e325c58f42b19eb20ac2379c4011c822fca374cbf513a22d5a2e1c0ef0b4e)))) (q (q (ReplayFast.packedGroup 6 0x280c31a89fb07131a141c445e380a60144ab282d713e113b64e5804313660064240806300d213b42f189f10c3a12d44fd843b15ae1a1435388b5110e219450186cd0c0e04ea30ec043232600622f1c05300a2178c31392e48bc7272c00c848100c6014403484b513f610ec220910515ae3d8c4d088b7050215e490844ed80860064240806500a60144026806713c21a2c94e88b510ca1c744be8c6713f62bac4f885e10d6e19343004043803213b424c897d008616344d0857713961204534922a871315dc041c04d000e00642408051009e3eb47878f41192604640c2838902be35ac03880831c5513b6021858d0032018c03484b50ae226844e583c38a3a31dc82140438836272c00c806300d23cbc25a9733134231dc2764019803218944fd80190c4a0f0c021805300a20134027861d0bc6058451883891629178e026804f1b6e359c8b1837b0bc518760268053009e19c473b861d1b3a346a338c05300c6013448288770086013c0b08a3124820e2468d8071222e0aec46d461d80a2013402789491d8d0f0e00c806500c6014c028804d009e019c03481b91b6e359c76391630aee160c2c389b3202e26841bd89491b3a43a44be40198c4a014c0268477078619fc00c806500c60144026804f00ce01a435d85910b26187480b8a3124820e141bf80710cf2121412989290ce2239a33cc051009a013c4c2893111e219c608e9248878700640328063009e019c0348965209e16442c989ad1322405c9f5893c858b014c028804f206a40b42738f12803319fc1be82c50ce219e4338837d0032313c4dd904f0d7616442c98777135218744c6873112ea0c9c4f4401986fa00641e1805120c919c61be82c500320f0c627805113ca419447e401986fa24f4627806700d20b1447086bb0eee1cc43258018878719c41e1837912790f0e3388371189e019c03483c30c960de400ccc4f00a201344a08019127119c61b88671058a23f433cd04f0d7616442c9858b0eee187447788eb11e21cc4473832712010b161628a670df919c6627805300a20134027806700d219c4352873f0c9619e447a8007033a3c4a33cc067189e01a4352873f0c9619c433c46a58ce20dc435292df12011a961bb837125be25a233cc67906ee259233cc37106ee19e233fc58b209d19e66278051009a23940d280198c1a006233bc2bb00e119c61b88053009a4592312c625009a013c6b38a3102c23d02312c053009a1ac41c288e28c3b014c026861c8bc7007400d91c08bc3014c02889f10d6e4c9a2e9cbc70a3a266227bc51d132111fe4618c5c88eb106c2b181612c490a9e39b8b6684531cac696413b8d3a421201cc17725ce05ea004c73b0d6e44149a9965f0452100400485350ba6361403f91c908ea03646f940098072510409d93532ae61adc9a99105045200e4a20813b0eaa0a9c0048d07011d0a9e23a86790e2d00e69a98401220a08a439d86b72cbe051cab9807f0c5613dc01c849b001255246db41c98e1a1bfc9a991050d6e58ac67d84110d3a11fc2e682a7039100e601c84768ba74d4c200910504521cec35b965f0a66491c29a93511b0a01fc23a84771d4a19a405d868127ce1bfc2f645bd931e06922b3c59d1bf5159641b88b68a0f457c3b443db88220f6a281c8b92a4912c600689af0b11118635082450b99109e05791a284e30134029904f190e09c21f0c3d5252d0f6e35085cc87831cb479843bf938e15e45ea43b18b0a159c2b286710e0e4fc21d7c6af0ced0e9656f83cf2e0623b21c8c57d210d0d1e9cc8178855315ec573427386d62852109c213153609cc59c8da716b10a0e121867e84270a0c3d782731672084c58c8b5915ae22b4846844b0292218c584428384e62ce45ac86af224a2c2459982a91536226c14142a9908e30c2141c21316320dd417890fb0fee1fb4b64885d0e6e2d42139cb5904262c641398a9b24520dfc5848b33029a0dd408e84b11e6909ce5ac82730afe47f4599427384262c6411f8b0904264b5c58c421ba6121982109c21315364b145ac4213850a2d641be916f289e2c245a8821317e107ae896870508ba45e20ecc1150b7906fe77c81911cfd058e6cb8f6a82573dac72f8f34814b1ff4b0b408f9496140c967405b8d2249c2003ce7500b6399c003815f009e01761c38a30800f016c733800702d63a3a003cdf900b6399c0288e6b009e391400f80671c6204a402e8e69000e023c0f58f1904aa04ac0b1408f809e39140288e6b1c620174734805b1cce007c010806700d20c1408587ad0f3e023c0f683b104aa108c052812b81960392047ce31009e3914182810b0f5a0144735805d1cd204a402d8e6700a63a1428385e31d26086c1f08cd901c9001e6fc805b1cce001c182808f04c203961c58070800f013c72280511cd6017473480071e31023e741804f1c8a37e408587a70f5a203c3cf846128ca014c742839107b6013c72280511cd601942dc83bf0782174c749405d84c627da003ce83009e391402d8e67003e019c03485d5000e39a40f584d11d1e3a2c141875b2135016e0298e8500a239ac0278e45003e019c0d4812b00b6023c73481eb1e3209542ea81bf1bf241ec5298e3102f6058c741839103b2086c02e8e93084e039474441d980a63a1474183db04aa013c722812b00ca01a428388a9084e13447448e8b068e) (q (ReplayFast.packedGroup 6 0x168c4128829222a22ccae1876d04c652a22d1c4bb07462d2409884d283af5a0c88e41c1838209640eb452d964e419c5a24493a03615ec2be84928a572d142428b26898b09440a98360890f44849f08360877f0efc5e443c389825ca4003432d8b561312036d0ab00d90ac627484a5017633cc85d82b080db369c1e18bab17ae0cb426d8b690cc2212c419806d12050f0e1e1927906590f0e196872517562f3c2908c14865b0cb491f922b115a445491e85770b0a44745e0432d865a48a45e5432d86fe48a484e923d17861c842bb922b116622b445b8853222a1e1c1e1857708460cb4021859117810f0e4a9894f050a168c2d2852d0a561214243874517920b54038432d829206a40bf90e303023a04967846702c509a613486b5156109a61968ab70d020f0c00687c915661f0c290826924562aec5a088b68d6b1f0c19687c90e7e145c3408ab3156e148439290430ae249b455a4681865a2adc3e4857d15650f0e3e48ab30f860cb455b852107862ae435a929c87871f0c1968ab70d022ad454787c9156614841e186b59166214c68b8a9e878748ac83a8ad7156228141e18aba8d031f2455987c3065a2adc2bc92e3153d10662c59337070a4712196c7c915661f0c19696f715610cb620c8abb065a003434287c30f922acc28f872515ae507c45986131052214c36f8ab888330cb40dc800d0f921f0c39f8269156215cc5918fd484d31f0c3e48ab30a3e48ac77f88b304d22ae2196c32d0b162afa196cabf23e206942e48a8f153e0bac3e187c91566047439283e5157644441b8832d25161faa0e4c6b50ebe1cec2c983d500121a048bb81c908311f268fe8abe87870b7c1e147c3957a2afc8fe8ab3240e2adc3d98ab50af2493c4188207153d185e30b8ad68f831adc4c3441da73205c2124c249083a17322b4c279273a057c2b447bfac1a05da07ac0f50c9e05c23d8c86510321a1c21686d1013a0ae49a247a98df60ffcad647a78b2e01b23d2c0f5022512de39984b68547036c15147938b8617123c7c1bb0dce171417282e3018509961b5823b04c91e360dc87108f030b7c1c6816d252919c67ac867120c51dde24f806289cb13940e347558b0e00261ea8008896303d4b494007800e12c20ecc00703b1131600384c48e9f001c3e8471d800e26aa0e3c007038d1c4600389f48e1b001c41046fd800e257a187c007061d07be00381ee8a4b001c29246a5800e235208ac007022903be00380ee8a7f001c29f45c3800e170a009c0070025025600380948cff001c81c4679800e27b2338c0071ed119360038e5a8c8f001c8c44639800e3d9231ac00712f1189e00386388203001c0804625800e5d9a30ec00725b9184600392768be3001c944433b800e0cea2f6c0072549054600381508bc7001c93e42d1800e0b422f0c0072469174e00391e48b73001c41c45b1800e36120ddc007037516a60038b9a8acf001c4ef40a9800e02a22a8c00725b113de0038916807b001c01e44f3800e1ec2276c0071a3913a600389e685eb001c17a44e5800e1e02253c0070f1d116e00389dc8867001c38843c3800e220a1d8c00713ad0e2600384a686b3001c4e44355800e270a189c007136100fe003803e80ab001c02a4303800e269216bc00713450b1600389948583001c4c14271800e25fa120c007227907c6003896a82b7001c4b3413b800e255208cc00712a1030e00389448107001c49f407f800e24ea034c0071161019e003889480cb001c864402f800e00ba031c00700fd014e00387d880a33f247df404f9f923f0a026cf0b1dbe167c78340438b2e51fc2a88409048100ce34484f280433d442b38f4a803f0674764401d8312397200cc6af0b99001e00f8019000d006e2b783b0803306e4029801d00360134027858b0fe223b41be815b0581001e00c801f006616a400380208067001c026804f1b6d001e00f80190b7216c43e489a100a6013c0038a871e0613948194007809a001c00f8019009e16c42dc8f0b033e4112010c04d1b9d007e0218019003e1264029804d11da15d4041401f80a6013447691fd0d76020c627875f00320194031801d0042019c03484b5275209c42118433087611042bb8c7709961734061801f20364424028803313c9007e3af801d003e1cc466687190eee0d542f68313060501460618c770032018c03484b50846014c028813b205a406c019935c818731dc00c806300d212d4211805300a2019c32380c3137e13dc81689e4818731dc01989bb130a0b5c4db40338d0a0134003805300a2013c019898d13023c4c0c888588067013400380190902014c0278b8b0066030ca89879d023226a463d90868233014c028804f1f463c4c81682c503e21844ab14083a3fa020c08c801885af1824162411980a6013447686bb130a313c4dd806500a2007400d804f1e1e40c427682d709d24734013874f209626fc3bb845b0db204641ac815a81070f0c8fe808318ee410c2e990dd18ce0e244c840838786014c026825311da1a444c0857b01050f0e26d83c289db014c02792e88087272c276804307862682021c4ed1396010c4d9805100ce01a42f185e113c2419c4be910518ce191a2f0c9cb008626cc27685e30c0e014c81880511f5a006424080650c3a410cab985e10c6a17c44fd86850af6323230ec9cb09da178c28d85230f92) (ReplayFast.packedGroup 6 0x17c02d81c701462fd2034c08700d20db40ea85d528663e12043ca8900be01a404380c10baa016c51b80cd14ee4cf425d88b31e364c7453191e11509033651b868b09762b5c2bd88b310b23c6c98e814914c6287c54240c1957e29248d5957e8147021c02f805b038e2afc35480af115e017c02d81c70c120694303929d116601a425d80c0810f01a402f805b010e028a060d35316d63c6c5e640a397ea12ec9798a4920ea1ef445986070c2618245fb81a50e661ae42fe8b6b1e360f545e64087810e016c06084bb00d2016c02f80a320ea22cc45a8ca7020e1ef430380cd18f22e749a98f1b18850336034805b00be033405141079a5e4c745d640cd819a41d2051c7630dba12ec5448a3715ae22cc4568f1b0d7a4c740518a630e422a141ea8ef7222a450c85c8149090d028e78d931d14c62a148f0857b14ed021e3b1805b0dba01a404384bb0b8e041c5458baf06da428c3de941d0c0e028c9a98c52820f12ec2e38613124e1ef451b40878976171c54487af20ea22cc9a78bac80d3021c5a2805f163601a45ab8ad7019b22b488a857b2542450a043c06900be2c6c02d8087018315cc1bd81b9071a0b3c169833f07120462043c05b010e2d5c5ac86130baa4a7c9358619166a073c1cf91e10b0e15cc3218f8e810f2d645ab805b0afe2cd48f083e516a501a654e805f16362d5c02d81c7144a0aec0348b450af61aa434184bb15ae43c445a88ad0c0e182442c90d5222a2d4c14b93530c2e2cd2034ca9d038e28945ab84bb0ae606e43ea8213092e2c2c05b85c11ef61e4c0a48577166a146c48f405f80b6017c034808716ad026e0f18b0a810f289411d86830686152c8d5876d115a4454846840b153a1afc0a69059063e290c5a28577031e06842b981b92bda3c74b028ed880d3017c17680cd1b462a2202fc34300b6017c34586e880bf1a0c0a68fef24262d140668c7c80b7021c04d84bb0746017c13384d309ae1a3402d87411976042465393670616318202dc1070382021c04d84bb00be181c060805b26a61984629405b80b601a404d808709760304af1814924661c2438083a300be099c94d84d28383021c04d84bb0746017c02d806904ce134c28d860719220304af181490dd648ca083c4bb0136021c1d1826709ae1a342e3810719760424653936706160d344598880821322d4880410780be182402d8069013612ec043872b01822eb4af181490129028e65b8c9080d3026c133809b010e12ec03480c12bc6052488e83a309ae134c08388171032203445a80a326cd041e1d1868d081210a4293859903722f8a060c3a3109a212c4278ca7105222dc9b384d701470c34880409b80be021c04d85d70976181c2e38b7b21ce0baca0e80a30f29026e0348bbf0976016c02f8607010e171c04d882b104a20a465388b30d16177c3b6830701821e5204dc4bb0c0e171c26b868b0136177c430880d11661db465d80c196f65074051c72b14de301204dc68b0976135c08384d3048e1d8c4bb897b04aa181c2e3854b03a20c34185876d11660d343908741185a0304202840f01361e6443980a31856182461386b70bfa53dc7f18e170aea05b400940c18d161db44569115116613d428d84bb0b8e570c2a681490aee1374602927f0c69026e206840f0efd01a6043868b13a1016e043806900b626748338a7680b701a402f8607010e06e404d805b096615fc5319353150a182c3048a8b03662a2202dc68d0eda016c45a88b3029220644148526813701a40dc808703aa0fbc47f88690292206c416852680d3021c52a907511661f941b682f316f5017e084868321ce017c25d80870b8e070402f8087021203345df80c1080a445425d86c10baa171c5bd82eb283a1e54602872b184e0f2c88283b711e6075c04d96eb004a4f1ca278149228615dc034409b89ea082401781530135075e2ea81d70d461eda0ebc5d514aa0db43e641c1985a4fb45bd40c1818230140668bbf222a12ec2e387bd2b8629540a4923305d21e545bd872b184e4f1c89096ea819b1a0c4e840c1a22a136c19c905c80bf231c2bf80870812030424081090d8212ec916851b118e15dc02f81c1178d017e25d8907118e48b420480c1019a12141f48db510c24454af18869105a2d242d183a3020e02144ff85c70a5e210c41d883d108a203c6b7809f0336065402f81d90f2a0bac17781d7078a0e4c4a3877e83af36d4430868303ad0766377886683af1a9c3c582572bb9017e40787e90d06096c65d83090f161cbc1e28329072601243bf81f700bd074e2c387552819042608481d71856021c3de921914a904260eb8c2b02122f1c616808709761a2c3de89d114aa2efc34d82df03d6470c5658b7b0402309a084c1d703b230644bb897b0976021c94e926b0c32458492788b303a60e8442b88290b4213540688109107d07662bd8c1883af021c6da880d116641d46da890710c24454af184bb118e48b420480c10b320fa406694a90f46208c2484087964e102425d852d0b2e075c2bb8087120e36d491680c1019a2184434851b07d2120488a882d2bc62d242d196470f5a202424886c1038306e40ec4087964e14b42ee868d07461024653881926ce10a49b0821f019a0fac131808704b24e3c0e0426387461a3440c9361081210a40668ca726ce165c48e89210d861244455881d1ade))) (q (ReplayFast.packedGroup 6 0x34606c885480571c54705400385c60b941c580d10006030c077811880070b94029863f01a2113c720833f070a000ca27906b06c21c04384871501fe17c48db8153005d000e06882e500a60cfc1c2800305aa0b7c1c5802b03ee03cc8fd80b1270a008c091803081e718fc22780e10cc900ae029863f089e390419f833701c2044c2ec802b0052008c0798ec30cca05442ba83b500ce100c23781f302fd07de17280530c7e0344227833f0006038416a838b0cca00dc0b8935b0a1d0346172849f00a5000e07082e305be0b941c581b3066e1cd431c8053067e18fc2f8952300061b6c36b85e307e2221484788df21a200de778817080071cd417282e30c720cfc2f8870105aa014c1e680030c7e0e148e582df066e36240d984db0716113c83580372356475201bc73f14b61b3c7eb8f551fb23e047c98fdf0266034401b821f009259f20f9c3bd02c505fe52d86cf1ce23d540bf8f2883b307641b68369144d07ae30690f083b309cc57c414380c2050a0ebca9d06da284a0d7c375163506661ba837904d1060e1bc8bae82870d7c18092b8826f1cb48c54103815e09e45bb89ef07ee04ea062c4690545009609b8eef004a0a5c7af81d704dd00960128e75026e3bbc449819104c63caa012c103018a3fc40128ff70b323fb40a183df04cd050e0628ff1020600947fb85991fda036c7fa859b1ebe04dc75c8eef04d63aa40948035008e3f9421d938d028653dc1c7878308fa3f9a0a1c3f7028500960628ff1041a040c062846f1fce119c7f691d51fea058406b80c51fe204dc77784e704d63aa40948035008e3cac0b68e19033206bc03e83fb03b23fe405f802503d61e0c407820b03060f120d7c199020603147f8826b1d5204dc7778143006a02140f9838f035d050e10a814300c507ce01a95632a11076614281371dde09ac7548129006a011c1fd8ff90406096a0ccc0c504d63f92081c0c51fe206647f3826b1d523fd409b8eef052e3d7c0be8f2b1126061c7f083ed00e207cc08180ef178d06660628ff104d607647fa8fe529ee108c21d8fed07d207dc9e280c51fe204dc777826b1d5200d40cc956283ef09ac0628fe51fe23fd4a7b843b1fda108c7af8573041107ae110825a83330e2c0388219044208747cb8ff903323e120ecc0c51fe204dc77784e71fce136c1358fe50a3e076412c801083b303147f881371dde139c7f3826b1fca207ca7b40c581aa07ac7af80c50b2e04dc777826b1d5204a401a8047112605f40c38f2b1fc20fb403881f3234a07ac7af81371dde07dc7f681891fee224c1ee81d883e7086410e8f9721823e120f5c1b901a90756a58817081ab07547f681371dde0a5c7af889302fa061c7958fe105de07ac84880d5026e3bbc7af81891fee061c7f0817d1e5647f46cd84390ef1035606a83ed22a507ae09b8eef1ebe061c7f0889302fa3cac1f6807103123fdc068826b1d5204a401a921508de0aac7f38f9707ba08641dd87ad02160c140f5828500e204dc777826b1d5204a401a80471b36080c9318ff904aa331c117855f03e50bbe09b8eef052e3d7c0c38fe1112605f479583ed00e206247fb81d51fda09ac7548129006a011c9599215050a3fd410188051ff10a5e7fa81371dde05847958193070e3f820eac29703aa3caa14bc26303ef3d7c09b8eef112606240fb41d5826e3bbc0ca819103aa3fda135c26b052d08361f4820c852f3fd47af81371dde05940be8f2a84df06247fb40c581a203147f64259a1b2416c91b94551dad082609980d1022212320c1c5ef1f2d04de12c8f5f026e3fdc0c192811e55031606780c9018a3ed470c8e75092e0822135c16b1fe9099e2318fe684c705847fa4259826e01841c38ff71e56066c7f0420d88ce3fb209bc20d070e04dc7f040fd8f8e003438086f901fa089c93f8d2108fe00a4a814137826e39d412c81971e55096e1c58fb484b301841064137841a4dec106806101ae366c3e38701026e13f42848ff11fce0e2c1c3804b00e23f841af8ff502d605b47548dd50262119ca778fed1fca15447fc86e704061b2c1428d3a841b505c12d8d9b0f8e09649cc84fd1fe214247f383df00963d7c09984db03ae3fd47f284490b0e003438d901b10821d5c38c8ff9260a08347c2425b84b24e6427e91d524fe3f9401588bc84b34e649408170849f04542df4209a70a366c100c26f04ea18ca0fbc4671fed07ae0b38ff483b311bc7f341d781a203147f681d588ce39d20e8c1470676151a0e1c6c119f503ee21f83f701be03ec3209472838354542a04199838617e20c2c0df00c504263608114820f0ff43e24103825200d402383df1aa103369cc81690061030673c80a3814606640ca8e388147392c0cf8ebe810f2e741bc8ae480d3380c6fc81851c11017e2ea805b00be1a6403484ab0ae61044b0093e528be58f489694b080d3016c02f86990d62126403480af05be5afc7fe86e280d3016c02f854b0baa03040438499235601a445a88ad194e1f3c88a80a30aee424c11940a38976153c2a6865f019a0e7c865809d029a028c58d40cd897615343288e9d0bb5030620886990e0a30442ca80c10ec61994128824f03e2126434c945f079e142489f90cb005e05bc0b3810281831d8c34c8411051d028e1358a48810f2d145f19743235629dc11d8ec480d346ac8eb405f80d2) (q (ReplayFast.packedGroup 6 0x156416044298d5e1ea4170830c877706c419983ba881f039c51a42a9855222b456b440d978e4bfa205c7310bed100e9c283ef8d6256aa1e8c5ab07a1011602285fc87d31024881972c87bb0db401243d391e600ba1e8c5a702290d1e0dc8a7083cb1a84057817702f206c41c581b5020658dc8bf845707ee018c0f281e729990ca61948346879b2ebc545971917ed092e1e6824b1eed0f360d0818f1dbd0f16757901909a240da030c061298e1c721ddc3ff01c6018a15fc6070c264bbc193406d80da09a215bc7392b36096a0fcc1f90fd627e2060c6a9057d007e15b80c1003e3952166c727283d0a963d78a4503c628ca100d4b1053e0b341dd4089811208c41e282a5040257da152c445086a02bc15282e6878b12643dc43c38e66180a1ddc6652709003e0078782809f013c7a842038252080a1d2c1bd00be29b21d0c41b0da90e4e7998f2d0d963c921c7d07718a500160028052869b19bc5cb4327974a0e4c5d2838f069a0c9c5d0851d01ce2e8c39283a1037a0f4c82b43a18e4a14742f380770902181c84388a70e850e3e2be834d972a0d345c6832717422e9435793f10e0e14a45b986910b0a1dec1b8837f06fa2aa45b191f7160614fc278434d864e2e845d2875f0afe0d3411990e916e50d362c58ba4864f0d345ca8ba5064e48f455483a51702009c2be838f208a0df42908b6307422e8a1d2d1fd17490c9e5d283d1174a0e3c1bf837d15522d8c19383a1866e0e82193cba5071e0dfc554838500e20aec0de837d16c61dc43b9834d172a1d7c5d191fd0b222e045c68521064e05345b98f3b0d421c4c00683a18d0a5c14581438f869a2e545d286c122de2e7c1c78ba30c8618348238521072747f45c0438fa5be2e921a6c78d17490cee299871c84ff161c1ea87552dd614449e5874e838b0d3419b82b305de0cec159834d038a3d6417c8363066e0bbc3b1901b126a09fc8f1434d838a0be415986e71be600343b194f909f613fc5f7406785f2444c006876306be0d8c9e383b10cfa019c3b88588838b0b9419b81c505660be43128963070a113c97e840102ca171419dcf872035071617c800d063a258c19a867f03890c3619a833300c50ace2528333066a1dda157ceab061a3e220c5c4e90dcd04ae0c5812a81fb04e407e4219844208647d7419b98d2017c64440a3814606840d1819b1c650a86331928c84ff1ac4484420ba89e1f6a0efc2ad29aa0aba078c24304fe199c07840ed8416434c15940e9805a0e1c0af9068805b03b4074819106720a841238e4f154e09e43a987590636091c3b183630b12193c0ef8533099600b46dd42a1832203a401c824704f22a9c150433982ae0ec218cc5b500250c2e3d0919a81d309e4553824701d20a8618d838720d503a6076830b048e5c9c553827906360a84123836325021c7407481508543091c553827906360d8cb938e4f022a0c7a0efc55d0ae9064619b80ed848e393c55382790ec64eac18d906b06c60e1c19d80ed02ae054c0bd81912372077c18c81f10b8615d20c8c157067103b613c8aa7204e091c727972706164eac18d906b06c603b4940873d03220a84b52851083230c2c13c8aa7204e45fc1238e4f2e4e4eac18d906b06c60cec076873d0e0e1be41c3876302ae13d40a9817b067246e427f81df03210ce638e857481db0c6c8c893e7070e0ce4076433babe604fc1a043398e760ce40a39351136a180219cc71d063e0542185d02706fa0c2a194c061273205ea18fc1570ae90c2eb7392a8858704fcb0e41419da2380476a8edd1a723b3a03fc14100fe100417184f705ca278c16140198ebe0062184c38522210bce08a85c480b7016c61041bb837606cc19f833d05e60d54a7c82ee860f55640bb42f3867e0d543c742ef81de1712151c0d30196389214bc1b90b861702139c73d0cad01a6034826100e109be1b5857b029a428418f884f116e5c52135c7370afa2d9a02bc56d00ad099e2d985b70229098e3988f0480cf155c033422ba7de5ad4373421d86d200920c8c39d005d04de178823f0d5607fc43889b927aa21d40c8878881cf039c1c391ce81cf1cc4895859101cd048e263839c81cf04dc5f280e704c6129c19b8123043a08ac58689251472368c5db422b8e6244ac2bb8a94843b15845e88b111b4628f209bcbe52156039c13482630e6244ac2bb91cf06e2000c19b812312de07642f686e70c0e18ac0d28871261e21b437a89d51249039e2f6813717ca000c19b812312de053419f873122560384373875b0eae13a40738a1d065a1712073cf8718da059c327960301cd048e19f86af0006048a09bc2630e6244ac2bb91cf06e242ac09b814d043a428421892d3154104de09b8263239e0dc425390ab0f2e099c5be8acd05e2363a09bc2630e6244ac2bb91cf06e242ac09b8691043a599455291f7066e2bfa10ec6910812257209bc137154208ac5b74137826e3c8c5614137823a08fc10e91ef026e252c60542678e62164c8954123a4ba299409180df09e5098e3e5800380060e148e7425f809601247d2425b8ec20f0a12cc423008508be1d2907684470e144c4421d86f21ca2091c33702450836208843c81a311cc0684209805a1f020fbc22315d101de35786fa801701dc00541f38262591a0bfc27904bd031e929829c8173031c05c412385be394a079c4fb1bf9) (ReplayFast.packedGroup 6 0x4984255832d0716013c2e2423d8e120df41af81570e6e41ac507866b046e1a540f587310e721d7c3f88b7f002230f45678c2f03fe0de420495b71f363e4c43d8c3f02ce09841458933287d07ae39b87310e721c84384837d255208f40f5823314c2297452f92510702281a0f5c73106fa1cdc39c870903d62e1c626919120d62b4c5078bf083d71a4c1be87370e721c240f5835f0292055c9098c3283d708f439c83dd09962a8c5c286a9057607aa265c23d07ba0df439b87390e1241ac1af8a0f0292055c2658ad1186a0de40ff857b1f361f5c7ce44cb8d261ce4417921315990f763848380847b1c241c0870906fa4aa439b873907ba08cc52e8a0703fe08f45078bc487bb0df426387370e72135426b84cb07ba2bf226bc3dd165d13561ee8a90899707fc1bc92c91f3d131e1be90cd05663d641c581c489671624a2e92930bd510663048cf121de48aa055c0ab2c650f5620c8bbe84ff0f5413f445b800653a220cc4c716b612cc5da845b177a10642c593f90fe22eac25086970d363adc0d2837104d22edc51c80b3047221ba263cbbb09661e345da44b388b62ef48fe825309662ecc26384571775131e22d8bbd23fa094c2598bb30e9a181c03b8b5b1472418494390568967164422d8bbd23fa094c290857d0b2e495a22dc45b01ce2eea22dc45b176a1ecc5d9833715ae47f41298b5b124a0f02246c11d1235116e9038bbe88433fac1c58c6b0c0e06e4210830517261c9c5e3941f0d261f9c88c8a6c884306c462e411588b6009408a848d14da0dac1b6842117b22cec63492fd22422b7415d84a7870a01c2246c11508b612342569121278e41a427a838524fe458ca5893ab0fb512360128bd906d22cec19b8fea822b009422d8167022a1234634842114da35ecb19888b05be2f6483181cf06d2181c59d926b03d2317a210c36b06da2f640e28b3a822b0594012845b002631ac7f584910842170c5368c69022a14d4298836d0a3607bc59d8bd322d64414632449182ce35ec2e183d1022a14d4298813b005912360128ad71166214c2ba847d17260cdc63584878e4e387a22dc16d02c206e40da838b004a01c422d8c690aea121c536836b05762f648908adc890f009423e911725e644643508333204e19ec66f8add01260e0c149447d96760da41b68bd9038e29b222dc38b00e200940d881b5037205b40d4845b18d611f42408487091a317c34b862719ad123662d929d24d622dc303860b0f0e31942d2935314f9121e0e7825d111629b223ec071004a3d6437397270c0e189c53690f918bd116e1c581b1036a062c0da81b900a612a42ba442183721c32200c57b18f90b6e0b5815d1cd904f60dc8517027a1d7c39883370eb212c209ec51702d604f419b87530eb21e943b0908b14fa412a0cfc0df07fa014a0c2d55504f2280416d8a6507fe061200ec19f00390f960dc82ee875f2f3456b88b310a60d3c3a183938e4e2daa1b2c1b902e90d7631282df12b50d261758d9e853f10040a3806285371d5c25841bf9c7a24dc36581bf0536395c0c98e42853706740cb8eca837f24dc71e86cb037e0e4a14bc38b0ad1040606591a88107020c4e2810106ca107c210826b860200ba0b9c7610f4904d611086228137342c1ae827b273205c40ba94b129aa4c8c1c69385053e1742011c2272371006e36084db0136009c4e9901b0046147c00d8adb0afe49e4564858b0ae6412a011c11d09b63c2c3fa81350a8629cc09385c305e605ccb6f92330046546a04dc09b15ee24bc56e8c3b0afe28fa04dc72d15ae0d2457b405785be116c359932c80ab084c1d7805703c62bf4392829700aa27041a4922a80ab015c1d7821303c62bf414b80550222026c135875f0d320a6c19383e52e2a1a3c16f80af12ae23a21f2c057075e084c0f18afd052e1c941a4c8b310a6387a14dc51f0e4a1a2c48c941f160a181c3328ecd0536536a02ac21300ae078c14b8111013609ac35783af15fa12e439286f90e6e2c142e48919064e1a5c54c8a21109622ccb8a876924561a3c1a48afb00aa51fc74a429784d60ebc109809b0b16128414b426b80ae084c04d83af03c62c1c57e826b16024fe41f28b0484d7147c56b8bd311662c1435d826a80af0ebc1098af9161e015c58b847d13a6044223ec057162e084c04d83af004e2c3c28f8af90fea1c4202bc3af161e11f458980570afe16ec74a4057842611f45898af9075e2c3c08e969510621e14109809b249e48ac74a8057161911f657c83af161e084c28f809b0b2e081c2be85171062493c4b08e94875f084c8fe809b81362c6a02bc057075d103e1be93de87ab074c88283d50b0e234a119ca37046628bc0dc840f14664fec2e189d8881f08cc3c68a2e8037055c00d4233946e47f451582331466103c5168457146a1aec56b88ad222a3d840a69423144d115e2be87250a42159456b440f945608cc22b8a32846711f45168233081d11f6515857921d228a4515840f1d3a1d32119ca2b0a421c941198c15145108ce3af85910465115e2be802715ae147445b85910f0e41048438571090a28a2227c7250a4220da028c6b309d20b44370404f838a41aca82844e80430084027859b00a1111602f8b4c887f1aec1ed443d8afa15ec61b44398b1a3fa221ad005201a166c7b5443189723a3215bc58f056d0b06181840702ae))))) (q (q (q (ReplayFast.packedGroup 6 0x264845858880df0b6c18e402b80de0034015838b04e20e1c06a807d047a47f452880d2847b0bd497e92c90479034e1c580710dce36ac800900f0b5e023c06983eb0442045e1d68efb008e0e2c038811701020b24710408182be52c4518407d80e2003437391fd00fa36ac800900f0b5e023c06983eb04420eb447b88fb1df6045c163407d801a0ef43b192fd219a0be427d84ff2886555a037c1b500de0cf48f5402b836a00ac0a2806f00fa0cf42a4406f8c7246e2015d229050a09c40a2838b0dce0e1c19b8333265601c413980d700c6278c1fc8c6f051a08643c882b305b6375c18e806f0e2a0bec48584170056331c04082a50fba485a16dd1732b8d0ace1fc816b02d20c5c90e8fa7268a331c52a428d87f2083c87f90ad0cba05ac13c8cc71f4e487452a4273866600340a2838b04e20e1c156834d036a278c637820f21fe13ec16d4271846a06d414f41b78c1e119c0db41c5856607141c58f59070e43320edc15704e212b40ed821284e3055c545892f20ee004403382d7185a44840ed83b1278e09c40198baf04261ebc103800d04e620c45f68827100e493464541db82ae24bc80d8baf03b62a2c33690770f5e274c03341dba0ea22cc41982070519015e02b80b51515015e1a182cb00e2076c9f18c8b25e6015c61687af245613ac45a86cb1032131a1f4cfd501de2732157c2af00490f760d881b500c5098e314826287a715cc0f24397a14a0f4a125c24b08e10e3eb968c2c86e712b4af98ca88697053caca432f8aee1a4425d83e8862323647e042b786da381a12cc5c70861082635b8b42830b1df491540a5897615ec44b4043814a41fa00dc1830572446456b88ad222a0adc00d8c0d185a31041be801120d215ec0a494ef0085006e0c18ad7115a0adc88a88b30fda13d40c28c41009e0df48ad801120d2513c174814902a600bc00d8cff29de08240338c6310ba2e4200dc01b155906160c18185056e096427a8307037249fc2488c9327fe4852183c1b9016e0cb493f829c84b300444508258856f24bc8a7815700220df45d789d3071d0a3683b8066830b060c15c92b1030a15dc1464185832203a4a588184851b4464b2a8c2d04b34abc6354239851a0cba0c2c4ad250236da0c1c0331422060c7b98185148e2a2c620837d046600444e994ef00cd0616154801103721c445454183806628440c18a470c8a1a141199593068a291c17887750426061415b80670972274c2708011150616148f841858eea084c2b78ad7002222b44e9908d00ce218c0a4834a8307055c4978233076200444e980670b1e2a2a019c03303060aec57b418384aa00cc0c18071070a061210bc36d042506161c5818483fb52c418341858d822f8406c93ff1b5607f46b3800d0f8d060e0c18af6806706143f88011042e00cc11c82590a0e5bbc1548b9084b30dac019423980660dac0198217030a1fc400883730e72019c1bb857d05522e442c88fdc8067096410b8b69047222d435d90d50332120c0d28737006509660c2804f213d08e63448764842f0614556821704d2006ea77801b00cd085e556837506222ab20c2c38506fa01c415d80b504d1019e0338bcb016a019c5e5818503b7087410940b586d60092033c0b503b630dc181815700ce314a0edcc53016a0e5c2bd81850d260df463892fc816b0e5c629837d016a29840e39069229e094c0a48c37087a48ac86b8258816b0e5c629804f20aa084c1b68b870f5e009c1be899713263e6405a8ad3224245440a48c37087a076a05ad075116a219486a87cf06da1a1411c83790d520aec43f958105fa31144fe96531fb23bb43688217016a04b431043978022310462941e9809e41520c2ca61030a0e5c3d786850b2e1d9445a881907ba0fbc24081e91892131c12992f32d62446456981cf179635dc1cf9717055230da0f4d2b503d251cc13c43ef8d0a1d9445a8819081e0fbc6248313256a07a4129839f204a09e21f7c3ef04a6131e1d187f30856073cb5943ef815e445cb588015039e0fba207c48504a61a8405796b106265afc0e78c4907df0e7c6bb43dd8f5e1a143b288b510ca0ae41658ad30d5243c436896390c0e120412992ef0d4202bc62496bf196e517c6298ae118990e5e2f980110f5e1494179802718a506161cb818514c10e5e53082df07dd06160c283971891061616f81e9066a06121cbc481253a22d440c83970932094a1cbc3a30fe610ac0e790de87032b8c0c98db285cf4a049c0927e84172aac9d5820a85331c541808c23005d0a2e7ba8a09201507ae11c8b550531013e1be804e83a325cc14e404f8fe2013a050d4171df5013e398901b0142013c28e870906fa464439c8f990e120d7c8028f0b030e06747b894431d1502860508739004e0eb439884c7200d028602787370e621ce438387090ebe0df48ad919120d6513c1af8f990cd619cc33e8251029e00bc99981d101420e5c0f5423d871a510c14941eba576410a050c16702c20e3411891e311d2028417341d1856a401c8db81d0809f1ce438481eb009e31048ad8a58809f1c241c0837d03d61cdc39887390ebe08f4129804f16fe004461e8acf06f207fc3e98c3f0d5e131c34c8411165617341b68a0f1f25013e9998739047a094c027837d04aa1cc4384832d081e41ac7488c7513e608c41868340809f0df438486af287e) (ReplayFast.packedGroup 6 0x323a052c20301332fd401ec03d0f5e1ecc01e87af25be0eb41be90ab004647f404c80c3047e029461a890f023a505c68140c380462f241df8bd50a3a081c418884922b2196c08f833725d500f68fe803d075a008c0f18bc9217e081a01ec3ad00460df4a7790e10aee27ac01e92e3186900f60118597178e1cfc1be94ef0a2e43843eb900306f215dc4f58207023a20c4784924f007a2b62027c4a3093a014a011c0c3009e310401180f308164812079c8c9009d008e0278023188203cc5e48097075a2cc40f183370f5d03ce0278c41240e162c3d783ad212e3c8c08783d48187045c07980c318d2008c1fa8c51009e06e4a0b811917ea3c8c1d64119a6562bd405b83ad06f20524396811d1ec23bd44258851070a1fb43da8ee90472069a08bc0c318d22d5c04b8bf5022e066c079802307ea314425c804f075a1cb408e82eb262e046c32a90751512139427a869f0b7230ac09380b70d22102467c81492b91045e0dc804e81e7008c02783d104ce170c2da92248187080c06180d5866e25c2061cbf50046314425c8b5706d20bb430d80c315ea4d3487a80d5117242543b340c397ea2d5c30d804f0ade030c61582ed25e64f7454440d58e5a0eb2061c04f2c7e146204bc14d13a20da417686530ca20d443fe95c280470eb48fe804f0372025c25d80c301aa0cec01187af0dfe1c040f18bf516ae0bac8c88af506f257940e98c8e8047013c0dc802301de1d3c0799399250205d2079c51108c637c2011c04f03720cec8fe8097075a2d5c1758971099e066c25d85350a6207bc011950529822bd433183792bca4c4464740c3875a47f404b804f066e25c49958af506f20be43b1800d03720ccc19a80c31856102406a824f0a620c34292800901e6323c05994b101b2172435581ff005a07ac54440d58b0e013a061c38907ca13ec1a34097809e133c8fe8c68809f013c63e807f8f66406a027cc57009e2f7c03f8c3f1e462e6203fd1fd18f9013e80d850118f900fe0ef80f0807b29cc2a193628033013c1be909e802f0cfc118838507160b4c92d815b0232030c380870907fe1d72001c03d00060e2c01f901b00fe005c24c8f86802f01fc1c2838b007e000c00b8019007a0b5417182e50932406c34c8163240244cc04b8139027e0ef43b1944f0cca0a3c12883cf098600ba04bc92d0aa258f4a5890ca80ff00f408b9132807f097c00bc03d05ca0e2c00b84ab0ae6171477e803e802f006401e80030716406c28b86470ae2165449a84a9002d006601e82df05aa0e141c58309272e1a6420880190ebe353437c87c711ae07a404b803080cb09cc012403d85aa0b9403f857702b208f406a84c12e5202fc2aa803d00c908f61c285770ace08f40018517203615dc18482d5070a0e2c1de8434847b0e2cad0415980fe15dc18480030716056411e85c3268d08f62ba864682b308f406ac2e307161a943a7827106a901fe06a82930006406c1c2953f05aa0e2c11e807f00ca41dc18f91e32ab20ef4a63889c80cb09dc001901b047a01fc1c2953f05be0b5417182e50716058c49a855b077a4bf40ac902f2bee019401b42778006406c11e8761070a54fc16a838b0f7209dc01b84350ace0ef213bc2e30c3901fe3b0838505be0e2c4e6807f11324e6413b423d8006406c172838b0aea0d7424f807f87160b7c4e68f8700fe4e1411e429384be0356172838b004a1ac406a84a105260cb43a786f3007d0a4e16f82d5071627342e281fd00fd0a36a58817681ab000c1c58517051a191c2ba901b05be0b941c2829301aa159c18691aa85270e14001838b0a2e0a34323857520360a0416a91e3052600dca5883a88527406c140851723020fca146c00320360b941c583090b2215d47c3849f06b909ce80d93a506d61e9a138c2df071604fc1f4425f8d4a273a11ece3f02ed045e17182e5053d005e16a83850716045c17182e5002e088a10bd19f28fa094a0eac21703a9083e2998587049d080e18181570fae0ec20fbd1ab004907ce233914683ab381c10941459d323a7a09ec7ef26ca07ca09ac441018904a61bc8a12822f026c076d5590719038e9cc88c503a9035e8fb8ae481ab1ac424f86f31269034e7d8851081431004634409984d22b447918ad880fb28ec1b48a1880df15dc19c8a7c80570bfc14c400b8372051400580e307fa018c02991ea801700ac0058516808b165453e8c1e801701140058145071601c4015813d04e20e1c39f833d036a018c4f183d907f23ab403e83c300de097ca588a7505460ef4050900f0b5e3aac8578fff025217bc09a406fa6f601c43738293013201bc6d991e7064a2aba03ec06307964b22022c38725be00ac013838722de002c138814507161b9c15a91b113c60114037d37b25920eb41498aef13162b42022d3a307b246c415a80d5004e45bc1c580710dce52c453a94c3266e0a8c10c88c12112045a005c02b027a0e2c1388387001645bc5f387090e624e8c8d8900707f243fc037400b8056145c19b80d5028a0e2c138838700160ab43c880d7067a018c02083f905b6375c8d5400b80564dec3a98759050a05141c58071027a09c43738387044e01140da806313c6002c0fb820f07f23a8403e861b01310116113944f22424644180945721a603b4048804481330284800900f1d56011c101407d8b5e36cc0d08381183e)) (q (ReplayFast.packedGroup 6 0x121c5bd40e9a036006424285a12de60a0201fc1c7007e006406a80e9181e48ac00c8b9311661fb442995692b0e590c3038c5f18ca09f456e8379152e44c2074c0e90292071c00c80d52e5a2b5c45988ad10a644547b08b7b04a655a4b218a8081d3071c06a80f901d25cb207cc0192466448417493c7038e035427a8acb16f62b5c1838727183257bc7988c272dd6094a074d069070a448491993c70d0a006427a922b081222d445688b7222a1e1c183807124fe03a42bb854d0de203e4b75859481f300648b490e502b21aa491782870bea3b9463c817d228903a6074829c81ab00640ed8c6b071e05248349121070a006c038403f8032071c01f892f01aa2c9a01fc019038e0d0c12a802506de20043cf803f034604d407c41a3842600640ab83b10aee2b5c80d88b70a561e1c5e385a0826b1a1456b88b5115a206488a8b3b164e14ac5a28409070a10b467f914100e103e60e39069063e402a01fc01906e2036c1659325072a00fa06dcb0b06f22a7206ac019038e48ac45691151676111493c95e3223a1a7c59a81490aee48cc82987010861034e467910a818b4e640ba80f92b7500160628387000a099c7a440cf86d20f52002c38701a636dc19b80c5070a0e1c14e833f2c3a184419e90dd08c611a422e80db2e0608941f982c9000a13cc142837b0556288c0a883d91dc2059c6be8071004a0864067926304aa09842098a1c819f032c0678e0881a703141c3829d203636dc0e8846308d202441bf82ab026a55c40d183f707fa125481780d300922b1c39e87610aba035400341a381b600941c2830d041e5aec1c441359dc60ffc1638ac70c0a1c0c09a40498aea2b1a023c049008e3b92062c20103de0c341c380c50e0607ac0d1802504e20fbc0e8838986f60dfc8d541eb870e36da062d051070e07bc100805303be07ac80d8db708c6031493d9208818b406c1c383850aea1d84062843f047a08ac38f84b102e20c7c23b900725965012150d34504f2433c15042ff8b5e069a147c2ff034e0e2495f41a3851e031209ac3ff01b604d4107418f803a063c0d18e3489432d1453b879b18e5127e7ba8f0f030e402a0c1c3310306344c15d849d83c608ca08fc1b9023d12661cf911a89232b5c9478e7288ef1304ba8940e84fb1a7c2dc41a189f6165205fc02f078e11dc13e80be807f090c01f40238342008a07bc6c101ed07160e280228007000c01144838d822f82055c0ab004510a6214802280a3014401143a18742008a127c6c1049d0f4636083d088e319c401141bb8376008a179c6c105e5062e0c5802288db4864011422b8456008a073c0e70045099e360826688c31ea4011407780ee008a22dc78100450ac6158802283931b040e444418b9e008a21fc539004510ce386802288631b04a14430f861e008a061c0c30045107e29f802287cf0f9c0114095812a008a20bc6790045103e80e80228817234401144039d2e008a200d11100450fd622d802287e71b0487543ef8df6008a1f5cddd00450fa66f98022878721e401143bf90e6008a1d6c5ed00450ea62f180228713299401142d185a2008a1c0d23100450df6360954886bb1b048dd435b8d823e521acc6c11f150d562d4802286a3283401143478d823262054c0a90045045e08b80228677501c0114339ab22008a01dc03b00450c763608748862f1b0465b430989d2008a17fcc8100450bee3608a5685eb10cc01142eda7f6008a091c12300450b96afc802285c719d401142e1ab5a008a16fd57700450b6e3609472821f1b0408742d5a8da008a164c6c127a10b1e3609272856b0b8401142b3a38a008a152c70b00450a8e3e5802281c30384011429f8d82192a14cc62f00450a4e3168022851f1b6401142778d66008a138c6b1004509ae357802284bf1ab401142518d36008a11fc699004508f634b8022847318fc011420f8d8212d2101c4af00450806252802283df127c01141eb8932008a0f4c6c10c85077e250802283a712a401141b38dca008a0d3c6e700450686100840282275874bab811283372bb402f8adc825304a41194173879e145207bc01902e6066c01181a115ee2b5c459885301ee4784b218af081ef008c0cd801915ee05cc0d080f715ba2b5c4598acb2e5a05241f193c71415068657b8ae50af62b74804864915e1066e00c817303365bcc56e419b803205cc2bd8ae5066e18f402f8aec82e7006456a857d15ca05cc4978adc82e715fc56a415b8372026a0accaf715ca2bc456586850d4e18340c2413f85fe09aa09bc76306c200c433586f6806f11b4237814f02a61d8c38a82ff06b600bc0bd80370f76111c1ce40dd827e05ca044c0dd0111048e001890c823f06cc107401d83420072060c6870181046e1bc813682331d7c21f41178006418a087c267275103ce11a829e81ab107c09140c3800614f2052c4b31ae1028602783e4813311841ac403d89764c72011c02301320d0c01e80d4804700f404c8b570686186c01e80992e362bd404b8c6905da0da43b593dd10622a249798c2b0a320524011907718a1008e0118207075902661d680230b2e00f40508099014a2fd2050c9c70141029601e9321007a1ebc101802324da31a204cc03d0046165c04c80a5014231a419b8b5703360bac061933518a1030e01e8b5709764abc61581c7151241d4459931d07c2) (q (ReplayFast.packedGroup 6 0x10a458f407f80fe008404a8ad7116e1e1c1c882530e72163c95b87b30d0a03341ea80552e0a144a066c58f0e724adc117825a80b71a14909403b810200ec00c802f003e30641c2805b086607140dd902f27fe00fc4ad84ed0157077c0d3405b803230641c280cf00b619dc52a405b803224bc6078b7b005600fc19b8b2705d6016c25d84b72bca309a01dc0cd0032303c5bd803b13a65bcc129403b82ae4f1c00c8b7b0156295401d8c2d0a46415c45988531a2d00ee52a8337164e29e4175803b1b463082055c303007e091c203825101561c241f385e500a503362a580cd0032295401f80d315ae0232069c5970af6152c4569115097e00bc2ba80b6819f006456540cd8af6165c0179057115a445405fc5752286052405b40b18586256a051c27107e9023613882b508c2014a045cf3b1d36134479b408994fe0f52041c38124f502061bd801e80e71134046402180e6008203ac6cf004901ce2c88073286900862c891f100e60c8401080750e125b2203ac0950032164424084750ec21d2c2c480270e62406c02a8485019e138a010c0950b221204039847500421cc439c901b004e24d2010c0950b22120435d850d00e62cfc20d972908ea449ca7b83b90ec25bbc00383ed11e6009c03f8481090a008412986cb0d8e15f428e84b9106a274c5ba40738b22304a035d3a708a100de2bd8114805f0e1c00fc02f003e00ac84c402f871a00bc035801e805f007c06980d92ab216e4334801f0122464409f83010e2a513c0398075003e055c35f8017003211bc2ca839d006e00ba039c017003e00ac039838b2502088c118824b2ab2119c99591b902c6406a039c02b003e42641c64017a7be007c00b9559037201ae9408d66802f005c9ef401f803e01ac196815a80d7007c0358a31224206e4146406b803e4e641b2401fa5fa271483480190ec64484262835f06c204fc180867300e606c45dc8143003e01ac041859511e60f3c32680fb01a901ae039838b06c2131403591211772050c00f81b1036a117c29b80a280d701cc89084c517720d8433e867308f20d84339867d224213140398bb906be1c5409f839d010206d41ad806a810310ec23c407386c219f4339866b06be0c0438a84c5027e44848348763013602040448171296200c409090b100e60e7422487fa81130d843399121273204dc1c6408182ee05d4a5880cc80d7000c074838c80570dc4035808120d24bf41af8301005600641b8812901b60db493f8ebc81030dc4035802b01da4a0448a806b871600ac1b88019028602040728025098a082c5dc812904c20642020c53b0bc200e2015c24d06e20b9c02083710056005e1c5806b0026005a035c38b01160b3c995824d0ec646e407785c500d602240bd408ba2420b4c99581650c4a005c817402b80820b3c1c5932b06e200648c891210e121c540ab8153027e022c19f81130055022e8dc8173011500ae8c8912102a604fc0ab838b05a60b2c0298a1b074e0f1c015404186e202c41c69191036a06c402080bf00c60f2c82f40bf8082513c0e5945681630dc41c68041044e06c49958340806f09343b18437006d022e2ca824a80eb014c45180be806f022c12680b12bee4e1403a944f117d00bea279121029e054c8c88709265600dc01781f12732573c0b941c98e5a12e410388310f0a4c0c44741bf8d9601c20d1ce4d034d06466fc819d1c05063e013824e831b06e420d84f90ade06342c19346803b556400e418d809e06e4a0c40679722019c10d8b7882f3185c5ae4159856208e416841458e4a360a08dc1590e7205140ac86850032165c08d8bd70af648a401982690392291c0d28b690e561d9425d924f11664c5c4368829263a0ba4438821305ee263a08dca4f0b2e0564342922900662b6c0e48a6b2e0a318c1098b910236181c18b966682b31e34008843d02b2019c00c818d02f105663c68159002106360a68a9282f3274c5b4415980ce274c5c84145a40a004207cc1b901f1050614c829300c503e62c580f8826b04cc09681408217000c0d340f985da1c7416f800307024a1204ac095037202542c2800323e20d44176826b0e3a0e048df81df081d02562c8809481d30e2c2384095889603a4200401d803a0252074c0e905be406c07c810b06fe05840e8893482171d7c82880030e0e158c33e83e907420cea07cc54304d64492074c26b224a039c28b40d5822605e200ec18f003a38e40c68ed2814706fc1f5401f8146007a069c2cb2ab10256069889c804300842ad8f4e80d74f7c1c582e71acd00fe123834304aa13d401f8305095a4334995838524fe0dcc9f3802500e20dbc3ff88010f561f7c1c395f300d652c47638145040a042c722406b848e43341c3838522320dccb2a8c9703224d0c196830a807f0064035803f01aa48ac45a88ad194e445407482470672073c001825109ea1d8c80d83bf012a0bd40a496f919fe34a2074c247007e0f0a035c06b01ab00fc236406b838e00fc5938c2d01aa303c1288c1906722dec39382eb01d21fac418889f20c255a412986070b722dec56593e706f20b94035832a81d3071c123833904a213d43b18785253a30840f082f481ab1d8c4978407229e0b04174837105c611045bd8acb04be1c9c6138e1f03fe578201fc1c70032035401f892f02ae0ec42bb8ad7116622dc429878701d2) (ReplayFast.packedGroup 6 0x7bc100830c8033008407c801901ce406a00cc0310066008407c809500060a8c2ba80e723fa145c00c904320161e9c1398375178e019a019c02104d60ad405440318042000c15180110d2247f404a80e7003203e42ba851706e20dfc018805520861e9c8fb92ba8063008407c809500060a8c2ba80e723fa145c00c803100ca410a018c0210851009e03d8079053d00860128019004200c48fe8027066e00cc01c90510e0e11d4249811b178e411201cd1fd0042505c01883370066406c0138039008b001449a403980624cda019d1fd006206e40c74031804200cc3f892df0b22046c006875f066a00e491480270f8e2f1c8028f0b033a061c0c98e8b1ee23cec23380bb01ca057c0b08f830aa200c201cd4ef004e45bc19982110fe24b7c80d811b001a00643af80390f8e2f1c78590051f560c941bb8aa508ae2a8a01cc2690f4e06947d581ff16be115c5ae40338f1a1dcc3b8837f070a164401080190ebe164c01383370236406c0388bc700663e0c81b86070d9212140088411208600e4022825d04c23e340398e26808b0b34119403986265ac417d81e88067164c0138021282e0cdc2c8811b178e1dc423391552d95008602280750132008435d859111da14341f8810e80430264019804500ea023403680110d0e00640c680210d761644476850d00720ee40e183f100aa2b5c09d8369116a09e4134916910ca4f9c35486cd0c0e587c0d2860d04522da204cc033008a01d404694b1016601b4008868700320634010875f08361aec2c8924515ae406c02a88b506d2435443282690d5206143688607057209e49f3961f034a16f430681dd16d208dc0cc913a811b0dfc16580f102da059c2c8809a80eb17ec022406d8ebe10542b886bb0b220262022d1fd0066011408d90ab00da01d41b4808d05522a447918a8c811b2bfc4e98b2880eb006403a8bc113a62d7a03ad2df070a01c400c90ab04d20af435d92450aee0dc4398802704aa1d7c03a8953129e2c3c5ae8ad7116a22b445b8819222a1e1c03e80af07b609e412284bb164a0694131945080fb1a140088217090a31fc69a814b0b4a49a40d5810080eb49142bb801921d22b5c00888ad015e4454a3e814913a605e4b4d849080db011408d92df06e247f4855878d004e00640368bc3179e2c4c1348b61097a362c3968b25034a098c2468bda80db0da45958b371e462c02022c78d23fa00cc088804506d21cfc00c8054808b1aec3428019008a01d43b288b5116622b445b881910ca20a488a8787089e0064022878d0d0a09544a9894f00fa004410b848500da31fc69a80850b4a1aa4060809f030a1e7430f822c80fb011439f87a70b421034240839f011901d600c80451782148456b8bd311660a9c0d240458afa15ec5e04039a5be49141c29026806747f400c803303b2274c00c80388083119cb6540398f1a2872019c07d06da0dac587403188b2033a00ec55d02aa001a00ac01529f2042c00e814700160ff408385410b5a38da00ec147001600741fe81070a8216b4a6c8f48803b030c00ac033002a145c00585c2802b051c0198107004e002ca7c87530eb200543b188cb003e0e1485a8db3244606241ab8157183e169c0d0401580660c6419b833d0eb21d4c0a38033020e002ca7c8cb907f200e400e8571015e1a8400a847b01ea114ca24839b0149007601c87590ea600cc00585750ec2232c0208385059600c42ad801c80630e1419b80dd0ec205c413d82750ab211ac239803080831d4c3ac80330aea1d844658147020e002ca7c80450082307a022c00b028e00cc08387530eb215d43b088cb29f236cc0c490b48083478c9114039866e009c0fb4033804e01040198337007201d465c921d015e07da01cc033066e0104013800b29f2071c04082d7007202b40cf835901aa011203ac337001603540568038806701040a3956b0a8a0fe490e8fa10dda03640578517004e01d45fb8a8b00ae00ca06cc6ed0082051cab5854507f2136417c896301b101d605794f9028e15141fc930b07ae009c28d807523da1c8446640758e4657343a388a5113e1e142ff8345100610bc0d286a7117501060a380410a8a0fe4ab58011001653e47d3941700ea4e14a5882cb1c9901d67bc8e77044606fa020c00b066e01040cf80388083036419b833d01b6009c0a3800b29f20e1427b8041212201d416580872015036e0088597090a42441ae903a81b353e472640d58a76014a03ac075004a2874181804480eb120c040807481a748747518038819f3e9c008403d96d600f40d240cd8d521a1415d8ebb0b01023605780150231022691588ad211a22d44328819090a1a141ba971921b64b4c32c865f2c72061421682210e1d01fe16582a080ef1cd438c875d0c76014a01dc1f50691004601d8011037201dc38880f880ef0f5403b8b27066e123a03bc3d5031a025c607401180760f54008848f07aa01dc03f8685183202245bd82f1066e2c9c1b49255029241dc0e4825280ff30645278c0e80ef0f546c38b7b011a5c6452a401180760f5403f91fd04a60334073801104de033c5bc82330e9a181c03b40cf8afe00ec1ea814d28fa212c3f682f106ea4d5a008c011028a2dc2066ca4f203642ac19b8ac50eea2c8203fd1fd00fe301c12980cd13a62dba066c07f07aa039c6068b6f06ea0474b8c81f9149a)))) (q (q (ReplayFast.packedGroup 6 0x20401780b72502324c233921525663e1a01bc009006e02b42c68039004a011403184fd028e55cc6d88e4d070a127a031c01d1f0e410c5e3849509360c340ea4045806e06c40da838b008a068cab98235048211640b496de808b06d40d880370012125422f84671b62018c8188e8f208608541ef80451e7e065c1c3900a808b0e2c038815f02ba38ac75a8131017100e620880af0d4211540f28427092a11946f28d47041a09241d986fd0f7e04348cc81e7020500de01b801d00221214004903b01be0b6c0e1846706ba407c8218039192646f46d2403982d2134475a4037803a00442428687001215dc01b81a9036a0e2c038803909b640ec6f08e2b0b4a117c233834706b6032c42d90311d1e413480f82210d8a109447c887d10260a2412b87e0807300dc1c58071036a007400884850012005406d841b2a5240ec71590431e1e119c1be8347025a3a3c1ec904d044202e201bc01d00221214004903b006e119c6d240378012119c9408c92801300248258037001200742ba8039008a03cc21d940502d64e6414e40f3926a06c40da838b02d6307c2a894048073002401c81190226285c0794119a56648040a394971b62398a089c41d053903ce0d8838b2ae6307a022c161126a4a04002824a806f002400e85710022121481e81c3006e41dc0b28db1280a53dc5d340378012007400a81372089002600e8009008a058401b907700c9011600480452e6a02b600a81132085011600e857d0af602b40604009803a15ec02292090a360054004907901662f4c08c4045803a00dc2b88011090a106c012806520ee5bcc80484c102ca05d41b5836901e60cd419990ff024246f40e6824b2e420b1402291b7038105d676d80dc81e7084c70d80a480cb0074037818680730074032857b01e6009401c8167006e0a7483b94168073007490480391f6e41e406f835d07fa0c340ba40f3803a01942bd816d02be59dc0c780ad823205cc9a980b30c1a4132032c199003a02b40088485207a037c1ae904505b6408404e8f772412019424540ad803a0664056893508864822056c0af015a37ac00e80f303363edc60f844d10be0d620cdc147092a15220ccc16d209502160d881b5071605b40b0816b00e2389479c8025010a58d410a82210016018c81f83fb0789010602081d0821b06c4086817a807b000c19b833f0316069ca8281b51f0d006600c803c832300641c9418f8032132201bc019006d062600c819a830700640c1418780324b2a0bcc0190661015e00c805680df0064037417780320eba0bac01908f905ce00c842082df00644014115803204520b1c0190889056e00c92c082ab00641d24153803210ba0a8c0190799053e00c81ae829700640eb405f8032017a0a2c0190a55050e00c83bc827f00644d3413b8032344a09bc019050104ce00c894c82530064446412780323832090c0190689047600c91aa8237006426f411980322282089c01906a5044600c932c821f0064524410b80322c2a083c019175d040600c8aae81f700644a340f98032250a07ac019070503c600c8af081df00645e640ed80322b52074c0191669039e00c899e81cb00644cd40dd80322fda06dc0190b29036600c8a9c81af00645c440d580322daa069c01917b1033e00c8b3a8193006456e40c1803230e2059c01918c902a600c8b92814b00645a940a380322c6a04fc0191449026600c8a12812b0064536408d8032298a043c019150901ee00c8bea80f30064625407580322bb2039c01918bd01b600c8b4c80cf00646424051847e09dc1688051040606ca032c1a902de38b4209859d03f6389201cc019002a054200ec019003a316c00c803920360cdc02f401d803201b47078039003a0e7c1d197170021007600c801d0072175403285712e2e4ab4057849501a60e640a8914d052d01960088039003a019c012922b06d222cc59582591601007600c80390222406c26084db00ce0d0c2ea8a7b00ea00743fc8ca710325ccc0088073074636d49b38607039e0194001838507160b6416e8615148218e47fd8133232a1224064842a80cb32fc13c401d80ca01d480d84c100ce00e42ea801d0ae24a9cb8b92ad015e0524a2f83f7065209b4444813b046e445a00ec01900ce0d0c53d901b098200e42ea801100e6006480d873500ce1d8483b907911e6052400e8519168901d600c806d998a019e80d806705ae00440368337003200e41d185d5094101ceb5283b5076e517c8f988dc80db007c1c2802f05ae004401c83a302ae0ec404085d50b1a101c384870109ea055c00a812706361d7413c93ef296238ea033c01917c500e680d8337007200640338b9d168a0bac0368c430e5a01d462d84bd00e6360c5f1407380322e74040807280eb00643b0806d18862e745a282eb00ce106c25c908300e72b9410484e118f101b603680670d3e028cb798019168a2e745f180190d0a0a541418ae480db00645a2806701461a14036801918b600442048b9d097615d425b8c790b921cac98e863710962f8c2a98081029200bc05b406d80322d140e392f317c6021c06b40678032028c0328b4514ee0db4033802b01022b9483a88b50f9e435417e9653039e574463c406780322d1453b80a317c6019c1b390f50a05019e00c8a7a80cb00645ce4039803231ca019d5fd245500c6a21838c8043) (q (ReplayFast.packedGroup 6 0x22d4432800b2e665cd4804858d20ee41e423b81670792006403f80bb00a5006600880f5071a4b2415c8038801700a456b88b3001e0034342802d25e6006404b800a80331a1400080d300be00641f08026805b006c00e802915ae22b488a800f002200b401887751a2a034a018c2692c2e0322016c01b003a00440148ad7115a445400782851a2a034c01880a88053003c094800d0036007408580a3029e00a4067857b1582053406c92f300220514021961708124b0c32c884d0f621a7c0364029ae66028c085801b0d0a00440a2802901b20b2c1218765116a2064263832300d900a63b284ef1159003e0e380110102003456b88b5115a22dc40c91150f0e5bcc00780f7223a0322007c01b003a0044242801f070a00bc04080010e6a1a1435481850c0e4d4c01485a10a361d7438c800f098e01ca014c01b003a121400f838509ea00042bb857b005a02cc04e80a7083210ac039839f0e320e5a006c01b003a00a412a8685000203a407280e7002a2b5c45a88ad116e206443291150f0e00340778081038e01bc00f80ed00220e143548485030a1b44303822100fa131c0608079080e1c64318400d8052035c00d801d0d0a0da414a80ed0112003200dc01b002d00e600096390da61aa43538607006f3b5c078402980020cdc014801d000206e419f833d09b6005401c40298052136c3428765116622dc4198787002a00dc0e38011090a0e4201bc14301ea1474103811b1fb100a626d8001006e00a201cc5b105e500de9798011090a48ac01ac8b70f0e0e42018c369011100a600e81b9002a013c179401b823e000200bc001002a0282007c54b017d00369798010801702a40648295019d001e04f82bb01b10006000800b01021d8c003800d0d0a06e400b8765115a445400d80112ca24abcb96800f032a04240478ede803715cc1a580b724fe05248a195c30aee10146f89703296201aa00bc0010016005c1c2892f007e020406486770129002e005800100360634069401b8002002c06e80d5003600443428765116620cc24b83e31876069413f815a803706e40c680d324f2003c0bb851b0211003e91588ad222a22cc41488b510320cbc88e400b800e0d0c0058107001e006c97993e3002225640a9401b868605bc012400f801603ec07c810706861a1400081b90b2e04fc0a180f50d52003c0c1816f046609946c78c591eaa3aec066821f0dde227c188400f8016041c1a18007027e1aa400082bf21e20ae4088400b868600040dc837503c6015c0a8811101ea0b7480583d10a1e018404d40078016020402a800b01020004003800f25e6004410e80d5245622cc4298028801f002c04081290002001c08e85ff116622b4429908d0036003c06a8029aad2345c28f803080371274087400fa5ea08ec9a0818d0151002e00080290016037400d84a7002d002e000800b002e00fc1c2800f01b219dc04f400f8002002c497803f00561a14012836d0466025439382eb0eca12ec45988ad269e4c5c3f691150cb627e40ca95c2801700a4342800101aa050c0518269032257bc007800b0bfe22cc3f68853152e55a4018c34f02b5002e05181b9023a002c00895f105860f4a005d22b001600ec4594029868601541a186852e0a05e2013c07500da5c1403d400f81e24bec052400b831a4414069927901dd00260b180ce800f015c06e40018072009401b8009003a00041c5816d02c205ac038800f08ce009c14280bd010a121436580110ae24bcc1c380db071601c40da81b1001600a40038f430aa2022a003c193000e098409940079c5e380c65a8551046a41f428588f3000e0d02014cf351c424014755813d178e0ada013c009001e119c01b800102d60e2c0da81b1007203d40a1800b200a3aac17f85511f99003e000838b00e200dc0b5816102da06c401c80250012003c07a8143001628c479a8e21200a3aac6d5927f027a1f1c014812f055d003e01b800102c20174000838b00120e1c156834d01f9000601c8037001200c400091630256505c9cc838501ea1634284817105223bcc07e8b14800300c401c800101ea038c90f4001801200dc00e803108ce11bc0078485002215c406d8035243e0e141559223220a009cab981e92af21a742cf8d43000100d6008846711824e646368171089211349ed859f0302376c0009004801f016c6e68f6f2052451c14281ab035a012c83e88c1282e1f1c9cc813901fa40dc1d584db0e02003423f83411f520f7c01a903f042a003a018c039006e00242ad80450062011c2ba403181ea55640184047806e059c00492810ab6036c022846708de00e46ff809103e20164b0180ff1a8e059401292f3008e0e3406882310d3a07b42e9811c808f059c1c281b7008d0166381847b0a2a051cb6c40478556011c882838500e24bcc211846f08ce000434e84470e3e07a402c84cd09f63e0c90b8219026a24ac454404580124a0401b81670ab600e40128d670446332407a80690aea1b740904039806e0024022803880b73dbc8a38f3901c645c2022c02f003a15c40ab858d0022505c24281f322c500e600f8385005e02043b18037001215d406d8039278e5bac0229163018e488c239831d03d21a740494045a78e00fc3b185050f8e248c09c870101d61c7c53c847f089211342f44039806e00740a4805b022900de004801d006e) (ReplayFast.packedGroup 5 0x7401e81a7080615d42c68158801b000419f80030176014c0f7818a8017000419e833f066e000c00581b506aa0e1c1ee818b003e0fdc0a182a5201605b422d9433023a05fa005c0010016007401e800d066e000c05b82c302f609c4147400d80020cfc19b80e10ea20c2414d95448017000419e833f01c2000c006823f0ae20ea420b840b034e1d6c005400d8002003419f80e10aea003c3ad87570e2e10e2007c001001a15d426080030e6a069c19d800f23c6119c09580010006069c08b80e101ea0d8c1808701062a1d740cf8170801f00042608003002500360008003001a003c0d340138ad6055c07a838c801f00041d6400d8002000c19f8015001a049419b80e10ea20c2414d800f23c608048b1802302e1003e000801d040224d2006c0010545002e000801d126a48241d48574800f000413b823f00a2074c16a4001801e006c00c80010686049c0a193dc80030064003801d03720004009800d001e017c2a5801b0d0a002c0b18189004e0db415d802b1f660e147ed400b800e00740dc80010026003c00d800b0d0a005c08e8129014604ec70e8fb3020a0d640bd401780021c640dc80168033001c00e81b90002004c006800f0a96006c00586850132027c0aa82330e320a5408780178ec6005c39a853312260a6c179954500ed001e00c800d09762b5c45a88191166003c2a5801b0016000400380d903120404016931d28a600da003c00d15ae22d486a800f00be152c00d800b0d0a001c0b18155004e0c9c015965305d60f0443f80671a6e01e2003c6a90032003425d8ad7115a44544598829116a219440c800f00161a140008719005a514c00386d12c720044b24839f2496134c28d859920ba196c01487210e6a224407482eb01ad00a63ae8000800f003c00d800b0002001c15d82331dae00a2016c0010e320034a88896d0932004200ccad71166003425d800f0a96002c0008019013e0554314823300534c7404340198c0e2b5c45a88651166003425d800f0a96006c0008c4501b206240808629263a03c2006c00b001a00540128019003e00a4b7980948033002c000833702390036016818d00160004006802f066e0062006c01d00160004006823313a6023419b96f30031003600e801b0052007c0a1800d006100a600d800b00020e1403882bb004a0cdc0a5400d803a15c4008848500161a14000801f066e10d401491e320ee0032018c30324123e1c07a8467051500b600d800b0192025415d8071022a0e141c581fd051500a608e80350edd006e040800b001e006608e8024801f0cdc000400d81de5c6406b400b80020cdc00d801d0002003439a800f15ae))) (q (ReplayFast.packedGroup 3 0x2d40008005005e06d40d881a900060a8c008801d04e2001c00080dd245600cc459848110a6069c187814100f6172c0d2400b8af615f4069973501dd0016000800d040200840058003071a0a8c003800f002600542c690772502001200ac5750092119c0628c9280270204b79803f0aea02c405b400f8002003400380210902002c001801d05460044012922b116e1e1c0078081282e04dc020400f803a01541b487a700ca1682006c0010016000c151801104e2001c00e8f87036624d41708667047a478c38f822b18da1f1c026916302fa4e1467a400b8002000c041800780020eb4000800b001a0cfc00382770006) (q (ReplayFast.packedGroup 2 0x40ef83052a0a0f92002c001000e000c00e8271054600443488005035206c40da800d0016003c0198481034e0c3c30384eb0379003e00081a905c212042d287e30ec9002e000802f04e215ec2be800b004a0da400783ef05c205cc1dd973501d1003e04a973501190036002802f003a003405a800a801b) (ReplayFast.packedGroup 1 0x280030016001c000818d056608f4004400b80160014000841f05de048c061400b83720012001c0010005001e0008005000e000c0554007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36798 : (runProg 6 (evenMask 217) (s36798,get4 s36798 0) p36798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h63 h64 h78 h91 h92 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36798 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3602,(R (R Z7786 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z938,(R Z4727 u63 63),Z938,Z938⟩,⟨(R u68 Z1864 68),Z5676,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2662,Z6749,Z2662,Z2662⟩⟩,⟨⟨Z175,Z3823,Z175,Z175⟩,⟨(R Z1127 u94 94),Z5183,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z5853,Z2030,Z2030⟩,⟨Z2753,(R (R Z7008 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z431 65),Z4244,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5320 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6226,Z2224,Z2224⟩,⟨(R u121 Z2934 121),(R Z7274 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4592,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1594,(R Z5475 u91 91),Z1594,Z1594⟩,⟨Z2428,(R (R Z6492 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3321,(R Z7522 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R (R Z7816 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z5084,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),(R Z5697 u63 63),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2690,(R (R Z6855 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R Z250 u14 14),Z3860,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1161,(R Z5210 u91 91),Z1161,Z1161⟩,⟨(R u103 Z2064 103),Z5978,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2789 117),Z7087,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4311 u63 63),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1353,Z5356,Z1353,Z1353⟩,⟨Z2248,Z6298,Z2248,Z2248⟩,⟨Z2999,(R (R Z7306 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z724 15),(R Z4620 u63 63),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u42 Z1726 42),(R Z5495 u91 91),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6582,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3378,(R Z7608 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,(R Z7843 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1039 53),Z5109,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1964,Z5799,Z1964,Z1964⟩,⟨Z2710,Z6914,Z2710,Z2710⟩⟩,⟨⟨Z334,Z4122,Z334,Z334⟩,⟨Z1195,Z5249,Z1195,Z1195⟩,⟨(R u121 Z2121 121),Z6074,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2859,Z7180,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z587 68),(R Z4360 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u92 (R Z1444 u91 91) 92),Z5399,(R u92 (R Z1444 u91 91) 92),(R u92 (R Z1444 u91 91) 92)⟩,⟨(R Z2290 u106 106),(R (R Z6346 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3060,(R (R Z7396 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u1 Z817 1),Z4661,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u39 39),Z5551,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2504 u128 128),(R (R Z6652 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3491,(R Z7674 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3775,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1090,Z5162,Z1090,Z1090⟩,⟨(R u103 Z2009 103),Z5828,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6941,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4196 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1224,Z5294,Z1224,Z1224⟩,⟨Z2194,(R (R Z6166 u64 64) u128 128),Z2194,Z2194⟩,⟨(R Z2907 u128 128),Z7220,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z682 78),Z4404,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1497 u94 94),(R Z5424 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2336,Z6414,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7453,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z897,(R Z4692 u63 63),Z897,Z897⟩,⟨(R u4 Z1828 4),Z5569,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2599,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2599,Z2599⟩,⟨Z3550,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R Z7792 u46 46),(R u1 Z14 1)⟩,⟨Z956,Z5066,Z956,Z956⟩,⟨(R u53 Z1879 53),Z5681,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2667,(R (R Z6792 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3829,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1132,(R Z5189 u63 63),Z1132,Z1132⟩,⟨Z2046,(R Z5859 u63 63),Z2046,Z2046⟩,⟨(R u53 Z2757 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u42 Z456 42),Z4258,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1294,(R Z5324 u91 91),Z1294,Z1294⟩,⟨Z2233,Z6234,Z2233,Z2233⟩,⟨(R u121 Z2938 121),(R Z7283 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4600,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1640 96),(R (R Z5480 u63 63) u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2433,(R Z6542 u94 94),Z2433,Z2433⟩,⟨Z3339,(R (R Z7538 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R (R Z7822 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z5090 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1945 u46 46),Z5702,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2694,(R Z6878 u46 46),Z2694,Z2694⟩⟩,⟨⟨(R u78 Z263 78),Z3866,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1169,(R Z5216 u91 91),Z1169,Z1169⟩,⟨Z2068,Z6002,Z2068,Z2068⟩,⟨(R u53 Z2810 53),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4324 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1362 u28 28),Z5382,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u42 Z2258 42),Z6314,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3013 57),(R Z7353 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨Z1741,(R (R Z5502 u63 63) u91 91),Z1741,Z1741⟩,⟨Z2482,(R (R Z6598 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3413,(R (R Z7622 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,(R Z7849 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5114 u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z5804,Z1968,Z1968⟩,⟨Z2716,Z6920,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z345 4),Z4155,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),Z5255,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2128 121),(R (R Z6100 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2875,Z7185,Z2875,Z2875⟩⟩,⟨⟨Z599,(R (R Z4368 u63 63) u91 91),Z599,Z599⟩,⟨Z1453,Z5404,Z1453,Z1453⟩,⟨(R Z2294 u106 106),(R Z6362 u94 94),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3076 u28 28) u58 58),(R (R Z7422 u64 64) u128 128),(R (R Z3076 u28 28) u58 58),(R (R Z3076 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4670 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1796 103),Z5555,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6666,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3505,Z7679,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3782,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1100,Z5168,Z1100,Z1100⟩,⟨(R u103 Z2013 103),(R Z5834 u63 63),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2740 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z4218,Z387,Z387⟩,⟨Z1235,Z5299,Z1235,Z1235⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,⟨(R Z2911 u128 128),(R Z7234 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4412,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u62 Z1507 62),(R Z5428 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2346,(R Z6434 u46 46),Z2346,Z2346⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7459,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z908,Z4700,Z908,Z908⟩,⟨(R u4 Z1836 4),Z5574,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2609,(R (R Z6706 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3572,(R Z7754 u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7799 u46 46),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),Z5070,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5687,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2673,Z6823,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z212 65),Z3837,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1141,Z5199,Z1141,Z1141⟩,⟨(R Z2055 u39 39),(R Z5867 u63 63),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R (R Z7035 u64 64) u128 128),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z478 78),Z4290,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1311 u28 28) u58 58),Z5332,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z2237,Z6258,Z2237,Z2237⟩,⟨(R u121 Z2942 121),(R (R Z7291 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4608,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u1 Z1663 1),(R Z5485 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2441 103),(R (R Z6554 u46 46) u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3353,(R (R Z7577 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3718,(R (R (R Z7829 u46 46) u64 64) u128 128),Z35⟩,⟨(R u92 (R u68 Z1013 68) 92),(R Z5096 u91 91),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨(R Z1950 u46 46),Z5790,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2700,(R (R Z6900 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨Z1178,Z5223,Z1178,Z1178⟩,⟨Z2073,Z6022,Z2073,Z2073⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7166 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4344 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1367,Z5386,Z1367,Z1367⟩,⟨Z2273,Z6326,Z2273,Z2273⟩,⟨(R u121 Z3026 121),Z7367,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4646 u63 63),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1761,Z5523,Z1761,Z1761⟩,⟨Z2489,Z6622,Z2489,Z2489⟩,⟨Z3430,(R Z7643 u94 94),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),Z5132,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1972,(R Z5813 u63 63),Z1972,Z1972⟩,⟨(R u53 Z2724 53),Z6927,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4170,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1215,Z5281,Z1215,Z1215⟩,⟨(R u42 Z2151 42),Z6122,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z2883 u64 64),(R Z7192 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4386,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1472 u61 61),Z5409,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6382,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u92 Z3087 92),Z7431,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z873,Z4678,Z873,Z873⟩,⟨(R u103 Z1803 103),Z5560,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6674 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3534,(R (R Z7686 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1108,Z5173,Z1108,Z1108⟩,⟨(R u103 Z2022 103),Z5840,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2744 117),(R Z6992 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4228,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z5306 u63 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,Z6206,Z2215,Z2215⟩,⟨(R u57 Z2926 57),Z7259,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4483,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1553,(R Z5447 u91 91),Z1553,Z1553⟩,⟨(R u78 Z2383 78),(R Z6454 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3256,(R (R Z7482 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨Z915,(R Z4708 u63 63),Z915,Z915⟩,⟨(R u68 Z1851 68),(R Z5580 u63 63),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2632,Z6716,Z2632,Z2632⟩,⟨Z3579,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R (R Z7807 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z5079,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5692 u63 63),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2680,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z219 65),Z3854,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,Z5204,Z1155,Z1155⟩,⟨(R u103 Z2059 103),Z5962,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2782 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4300,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u92 Z1329 92),Z5337,(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2241,Z6284,Z2241,Z2241⟩,⟨(R u121 Z2974 121),Z7299,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4612,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1694 65),(R Z5490 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2459,Z2459⟩,⟨Z3372,Z7600,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3724,(R Z7837 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),Z5103,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1959,(R Z5795 u63 63),Z1959,Z1959⟩,⟨Z2705,Z6908,Z2705,Z2705⟩⟩,⟨⟨(R Z304 u39 39),Z3879,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1182,Z5229,Z1182,Z1182⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6038,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2845 117),Z7173,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),(R Z4352 u91 91),(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R u92 Z1435 92),Z5394,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2278,Z6338,Z2278,Z2278⟩,⟨(R u121 Z3037 121),(R (R Z7387 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4654,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨Z2498,Z6634,Z2498,Z2498⟩,⟨Z3471,(R (R Z7659 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3760,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1082,Z5158,Z1082,Z1082⟩,⟨Z1976,Z5820,Z1976,Z1976⟩,⟨(R u53 Z2729 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4186 u63 63),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),Z5288,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6146,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z2897,(R Z7198 u46 46),Z2897,Z2897⟩⟩,⟨⟨Z645,Z4396,Z645,Z645⟩,⟨Z1487,(R Z5416 u63 63),Z1487,Z1487⟩,⟨Z2323,(R (R Z6398 u64 64) u128 128),Z2323,Z2323⟩,⟨(R u92 Z3094 92),(R Z7448 u94 94),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z888,Z4684,Z888,Z888⟩,⟨Z1818,(R Z5565 u63 63),Z1818,Z1818⟩,⟨Z2576,(R (R Z6686 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3540,(R Z7736 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3801,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1123 u94 94),Z5178,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2026 103),(R Z5846 u63 63),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2749 117),Z7004,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4238,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R Z5313 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,(R Z6217 u46 46),Z2220,Z2220⟩,⟨(R u121 Z2930 121),Z7263,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4510 u63 63),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u15 Z1570 15),(R Z5451 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2402,(R Z6478 u46 46),Z2402,Z2402⟩,⟨(R Z3260 u128 128),(R (R Z7488 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z924,(R Z4719 u63 63),Z924,Z924⟩,⟨(R u68 Z1859 68),Z5672,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,(R (R Z6730 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3594,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R Z7787 u46 46),(R u1 Z8 1)⟩,⟨Z940,(R Z4728 u63 63),Z940,Z940⟩,⟨Z1865,Z5677,Z1865,Z1865⟩,⟨Z2663,(R (R Z6763 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z176 1),Z3826,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1128 u94 94),Z5184,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2042,Z5854,Z2042,Z2042⟩,⟨(R u53 Z2754 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z436,(R Z4250 u63 63),Z436,Z436⟩,⟨(R Z1282 u91 91),(R Z5321 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,(R (R Z6229 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u121 Z2935 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4594,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5476 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u103 Z2429 103),(R Z6533 u94 94),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3323,(R (R Z7527 u46 46) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R (R Z7817 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z5085,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z5698,Z1924,Z1924⟩,⟨Z2691,(R (R Z6868 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨(R Z253 u14 14),Z3861,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1163,(R Z5213 u91 91),Z1163,Z1163⟩,⟨(R u103 Z2065 103),Z5982,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2805 u126 126),(R Z7091 u46 46),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4312 u63 63),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1355,Z5359,Z1355,Z1355⟩,⟨(R u42 Z2254 42),Z6302,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3001 57),(R (R Z7331 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4622,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u42 Z1729 42),(R Z5496 u91 91),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6585 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3380,(R (R Z7611 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3730,(R (R (R Z7845 u46 46) u64 64) u128 128),Z88⟩,⟨(R u117 Z1053 117),Z5110,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,(R Z5801 u63 63),Z1965,Z1965⟩,⟨Z2713,Z6915,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z335 4),Z4126,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1198,Z5250,Z1198,Z1198⟩,⟨(R u121 Z2123 121),Z6078,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2865,Z7182,Z2865,Z2865⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),(R (R Z4365 u63 63) u91 91),(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨Z1447,Z5400,Z1447,Z1447⟩,⟨(R Z2291 u106 106),(R (R Z6348 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7397 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4662,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z5552,Z1789,Z1789⟩,⟨(R Z2505 u128 128),Z6654,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3493,Z7675,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3776,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1093,(R Z5164 u63 63),Z1093,Z1093⟩,⟨(R u103 Z2010 103),Z5829,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2737 117),(R Z6942 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4198,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1226 96),Z5295,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2195,(R (R Z6168 u64 64) u128 128),Z2195,Z2195⟩,⟨Z2908,Z7222,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z683 78),Z4406,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1498 u94 94),(R Z5425 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2342,Z6422,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7456,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z899,Z4694,Z899,Z899⟩,⟨(R u4 Z1831 4),(R Z5571 u63 63),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2602,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2602,Z2602⟩,⟨Z3563,(R (R Z7744 u46 46) u94 94),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z964 u91 91),Z5067,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1881 53),Z5682,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2668,(R (R Z6805 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3830,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,(R Z5191 u63 63),Z1134,Z1134⟩,⟨(R Z2051 u39 39),(R Z5861 u63 63),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R Z7030 u64 64) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R Z461 u14 14),Z4278,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1296,(R (R Z5326 u63 63) u91 91),Z1296,Z1296⟩,⟨Z2234,Z6236,Z2234,Z2234⟩,⟨(R u121 Z2939 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4602,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R Z5481 u91 91),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R u103 Z2435 103),(R Z6546 u94 94),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3341,(R Z7557 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,Z7825,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z5093 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1946 u46 46),(R Z5704 u63 63),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2697,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u78 Z268 78),Z3868,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1172,(R Z5218 u91 91),Z1172,Z1172⟩,⟨Z2070,Z6006,Z2070,Z2070⟩,⟨(R u53 Z2819 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4334 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1363 u28 28),Z5383,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6316,Z2259,Z2259⟩,⟨(R u57 Z3014 57),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z765 15),Z4634,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1744,(R Z5503 u91 91),Z1744,Z1744⟩,⟨Z2484,(R (R Z6600 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3415,(R (R Z7626 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,(R (R (R Z7850 u46 46) u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),Z5129,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R Z5806 u63 63),Z1969,Z1969⟩,⟨Z2717,Z6923,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z346 4),Z4162,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),(R Z5257 u63 63),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2131 u106 106),Z6102,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2878,Z7186,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z614 15),Z4374,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1469 u61 61),Z5405,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨(R (R Z3077 u28 28) u64 64),Z7428,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4672 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1797 103),Z5556,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6670 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3527,(R (R Z7681 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3784,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1101,Z5169,Z1101,Z1101⟩,⟨(R u103 Z2016 103),(R Z5836 u63 63),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2741 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4220,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5300,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨(R u57 Z2920 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4418 u63 63),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u62 Z1509 62),(R (R Z5430 u63 63) u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2347,Z6442,Z2347,Z2347⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7460 u64 64) u128 128),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z911,(R Z4705 u63 63),Z911,Z911⟩,⟨(R u4 Z1837 4),(R Z5576 u63 63),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2610,(R (R Z6708 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3574,(R Z7756 u94 94),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7801,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z5072 u63 63),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1903 117),Z5688,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2677,(R (R Z6828 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z213 65),Z3839,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,Z5200,Z1146,Z1146⟩,⟨Z2056,(R Z5870 u63 63),Z2056,Z2056⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z7036 u64 64) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z490 u106 106),Z4292,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u92 Z1316 92),Z5333,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2238,Z6260,Z2238,Z2238⟩,⟨(R u121 Z2943 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4609,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1680,(R (R Z5487 u63 63) u91 91),Z1680,Z1680⟩,⟨(R u103 Z2444 103),(R Z6558 u94 94),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3355,(R Z7588 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,(R (R Z7831 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5098 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1952,Z5791,Z1952,Z1952⟩,⟨Z2701,Z6901,Z2701,Z2701⟩⟩,⟨⟨Z281,Z3876,Z281,Z281⟩,⟨Z1179,Z5226,Z1179,Z1179⟩,⟨Z2076,(R (R Z6026 u64 64) u128 128),Z2076,Z2076⟩,⟨(R u117 Z2836 117),(R Z7167 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4346 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u92 Z1431 92) 96),Z5387,(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2274,Z6330,Z2274,Z2274⟩,⟨(R u121 Z3027 121),Z7368,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4648 u63 63),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1762 u106 106),Z5524,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2491,(R (R Z6626 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3460,(R (R Z7648 u46 46) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,Z5134,Z1070,Z1070⟩,⟨Z1973,(R Z5815 u63 63),Z1973,Z1973⟩,⟨(R u53 Z2725 53),(R Z6928 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4174,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),Z5282,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6130 u94 94),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R Z2885 u64 64),Z7193,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4387,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1473 u61 61),(R Z5411 u63 63),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6386 u46 46),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u92 Z3088 92),(R (R Z7433 u64 64) u128 128),(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z879,Z4679,Z879,Z879⟩,⟨Z1805,Z5561,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6678,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3536,(R (R Z7687 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3791,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,Z5174,Z1114,Z1114⟩,⟨(R u103 Z2023 103),(R Z5842 u63 63),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2745 117),(R (R Z6997 u46 46) u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4230,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),Z5307,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2216,Z6210,Z2216,Z2216⟩,⟨(R u57 Z2927 57),Z7260,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4488,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1564,(R Z5448 u91 91),Z1564,Z1564⟩,⟨(R u78 Z2389 78),Z6462,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3257,(R Z7483 u46 46),Z3257,Z3257⟩⟩,⟨⟨Z916,Z4710,Z916,Z916⟩,⟨(R u68 Z1853 68),Z5581,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,Z6718,Z2634,Z2634⟩,⟨Z3589,(R (R Z7763 u46 46) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R (R Z7811 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z5080,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5693,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2681,Z6848,Z2681,Z2681⟩⟩,⟨⟨Z225,Z3856,Z225,Z225⟩,⟨Z1156,Z5205,Z1156,Z1156⟩,⟨(R u103 Z2060 103),Z5966,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2783 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4302,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u92 Z1330 92),(R Z5339 u63 63),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2242,Z6286,Z2242,Z2242⟩,⟨(R u121 Z2976 121),Z7302,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4617 u63 63),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1703 65),(R Z5491 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2461,Z2461⟩,⟨Z3373,(R Z7601 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),Z5106,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,Z5796,Z1961,Z1961⟩,⟨Z2706,Z6909,Z2706,Z2706⟩⟩,⟨⟨(R u103 Z317 103),Z3881,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1186,Z5231,Z1186,Z1186⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6042,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7176,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4354 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u92 Z1436 92),(R Z5396 u63 63),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2285,Z6340,Z2285,Z2285⟩,⟨(R u121 Z3039 121),(R (R Z7391 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4656,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1773,Z5528,Z1773,Z1773⟩,⟨(R Z2501 u128 128),Z6642,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3472,(R (R Z7666 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3761,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1084,Z5159,Z1084,Z1084⟩,⟨(R u103 Z2005 103),(R Z5822 u63 63),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2731 53),Z6934,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4188 u63 63),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1221,Z5289,Z1221,Z1221⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨Z2901,Z7199,Z2901,Z2901⟩⟩,⟨⟨(R Z651 u79 79),Z4398,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1490,(R Z5419 u91 91),Z1490,Z1490⟩,⟨Z2325,(R (R Z6400 u64 64) u128 128),Z2325,Z2325⟩,⟨(R u92 Z3098 92),(R (R Z7449 u46 46) u94 94),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z889,(R Z4689 u63 63),Z889,Z889⟩,⟨(R u4 Z1822 4),Z5566,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2581 u58 58),(R (R Z6688 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3543,(R (R Z7737 u46 46) u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3803,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1124 u94 94),Z5179,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2027 103),Z5847,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2750 117),(R Z7005 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4239,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5315 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,(R Z6218 u46 46),Z2221,Z2221⟩,⟨(R u121 Z2931 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4511 u63 63),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1581 96),(R (R Z5453 u63 63) u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u15 Z2405 15),Z6482,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3261 u128 128),(R Z7491 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z926,(R Z4720 u63 63),Z926,Z926⟩,⟨(R u68 Z1860 68),Z5673,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2659,(R Z6738 u94 94),Z2659,Z2659⟩,⟨Z3595,Z7771,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R (R Z7790 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z941,Z5059,Z941,Z941⟩,⟨Z1871,(R Z5679 u63 63),Z1871,Z1871⟩,⟨Z2665,Z6781,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),Z3827,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R Z5186 u63 63),Z1129,Z1129⟩,⟨Z2044,(R Z5856 u63 63),Z2044,Z2044⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7021 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z440,(R Z4252 u63 63),Z440,Z440⟩,⟨Z1288,(R Z5322 u91 91),Z1288,Z1288⟩,⟨Z2228,(R (R Z6230 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u121 Z2936 121),(R Z7279 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4596,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R Z5477 u91 91),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2430,(R Z6534 u94 94),Z2430,Z2430⟩,⟨Z3331,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R Z7819 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z5087 u63 63),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,Z5699,Z1931,Z1931⟩,⟨Z2692,(R (R Z6873 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R Z254 u14 14),Z3862,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1165,(R Z5214 u91 91),Z1165,Z1165⟩,⟨(R u103 Z2066 103),(R Z5990 u94 94),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2806,Z7098,Z2806,Z2806⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4314 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1358,Z5360,Z1358,Z1358⟩,⟨(R u42 Z2255 42),(R Z6309 u94 94),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3002 57),Z7334,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z726 15),Z4624,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1735,(R (R Z5498 u63 63) u91 91),Z1735,Z1735⟩,⟨(R (R Z2478 u46 46) u64 64),Z6592,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3382,(R (R Z7617 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3732,(R (R Z7847 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5111,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1966,Z5802,Z1966,Z1966⟩,⟨Z2714,(R (R Z6916 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z339 4),(R Z4130 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),Z5251,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),(R Z6086 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2866,Z7183,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4366 u63 63) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1448,(R Z5402 u63 63),Z1448,Z1448⟩,⟨(R Z2292 u106 106),Z6350,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R Z7410 u64 64) u128 128),(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4663,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u39 39),Z5553,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2506 u128 128),(R Z6658 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3495,(R (R Z7677 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3778,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1098,Z5165,Z1098,Z1098⟩,⟨(R u103 Z2011 103),(R Z5831 u63 63),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2738 117),Z6943,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4200,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1228 96),(R Z5297 u63 63),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2196,Z6170,Z2196,Z2196⟩,⟨(R Z2909 u128 128),(R (R Z7226 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4408,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1499,(R Z5426 u91 91),Z1499,Z1499⟩,⟨Z2344,Z6426,Z2344,Z2344⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7457 u46 46),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z901,Z4696,Z901,Z901⟩,⟨(R u4 Z1833 4),Z5572,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2607,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2607,Z2607⟩,⟨Z3566,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R (R Z7795 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z966,Z5068,Z966,Z966⟩,⟨(R u53 Z1888 53),Z5684,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2671,(R Z6808 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z207 65),Z3833,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R Z5193 u91 91),Z1135,Z1135⟩,⟨(R Z2052 u39 39),Z5863,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2759 53),(R Z7031 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z467 78),Z4282,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1305,Z5328,Z1305,Z1305⟩,⟨Z2235,Z6242,Z2235,Z2235⟩,⟨(R u121 Z2940 121),(R Z7287 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4604,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5482 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u103 Z2438 103),(R Z6550 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3351,(R (R Z7560 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R (R Z7826 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R Z5094 u91 91),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨(R Z1948 u46 46),(R Z5706 u63 63),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2698,(R (R Z6882 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u78 Z269 78),Z3873,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1176,(R Z5219 u91 91),Z1176,Z1176⟩,⟨Z2071,(R Z6014 u46 46),Z2071,Z2071⟩,⟨(R u117 Z2833 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4338 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1364 u28 28),Z5384,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,Z6318,Z2261,Z2261⟩,⟨(R u57 Z3015 57),Z7364,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z767 15),Z4636,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1750,(R (R Z5505 u63 63) u91 91),Z1750,Z1750⟩,⟨Z2485,Z6606,Z2485,Z2485⟩,⟨Z3417,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),Z5130,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,Z5808,Z1970,Z1970⟩,⟨Z2718,Z6924,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z347 4),Z4164,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1212,Z5277,Z1212,Z1212⟩,⟨(R u42 Z2138 42),Z6110,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2880 u64 64),(R (R Z7187 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4375,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1470 u61 61),(R Z5407 u63 63),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6372,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),Z7429,(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z859,Z4674,Z859,Z859⟩,⟨Z1799,(R Z5558 u63 63),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6672 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3530,(R Z7682 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3786,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,(R Z5171 u63 63),Z1103,Z1103⟩,⟨(R u103 Z2018 103),Z5838,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2742 117),Z6973,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4222,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5302 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z6186,Z2212,Z2212⟩,⟨(R u57 Z2921 57),(R Z7248 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4420 u63 63),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u62 Z1518 62),(R Z5445 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2376,(R (R Z6446 u64 64) u128 128),Z2376,Z2376⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7467 u64 64) u128 128),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨Z913,(R Z4706 u63 63),Z913,Z913⟩,⟨(R u4 Z1838 4),Z5577,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2611,(R (R Z6710 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3575,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R (R Z7802 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z970,(R Z5073 u91 91),Z970,Z970⟩,⟨(R u117 Z1905 117),Z5689,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2678,(R Z6839 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z214 65),Z3840,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,Z5201,Z1151,Z1151⟩,⟨(R u103 Z2057 103),Z5954,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2763 53),Z7038,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z493,Z4294,Z493,Z493⟩,⟨(R u92 Z1317 92),Z5334,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2239,Z6270,Z2239,Z2239⟩,⟨(R u121 Z2944 121),(R Z7297 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4610,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1689 65),(R Z5488 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u79 79),(R Z6562 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3357,(R Z7589 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3721,(R (R Z7832 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R Z5099 u91 91),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1954,Z5792,Z1954,Z1954⟩,⟨Z2703,Z6902,Z2703,Z2703⟩⟩,⟨⟨(R u15 Z289 15),Z3877,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1180,Z5227,Z1180,Z1180⟩,⟨Z2082,(R (R Z6028 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u117 Z2843 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4348 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R Z5389 u63 63),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2275,(R Z6333 u46 46),Z2275,Z2275⟩,⟨(R u121 Z3028 121),(R (R Z7369 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4651,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1763 u106 106),Z5525,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2493,(R (R Z6628 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3467,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3758,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1076,(R Z5137 u63 63),Z1076,Z1076⟩,⟨Z1974,Z5817,Z1974,Z1974⟩,⟨(R u53 Z2726 53),Z6929,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4176,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1217 96),(R Z5284 u63 63),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6134,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z2891,Z7194,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z634 78),Z4390,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1484,Z5412,Z1484,Z1484⟩,⟨(R Z2321 u61 61),Z6390,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3092,(R Z7444 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z882,Z4680,Z882,Z882⟩,⟨(R u103 Z1808 103),Z5562,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2560,Z6682,Z2560,Z2560⟩,⟨Z3538,(R Z7733 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3792,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,Z5175,Z1118,Z1118⟩,⟨(R u103 Z2024 103),Z5843,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2747 117),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4236,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),(R Z5309 u63 63),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2217,Z6213,Z2217,Z2217⟩,⟨(R u57 Z2928 57),(R Z7261 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4496,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u15 Z1565 15),(R Z5449 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6470,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R Z3258 u128 128),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z917,Z4712,Z917,Z917⟩,⟨(R u68 Z1854 68),(R Z5583 u63 63),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,Z6719,Z2635,Z2635⟩,⟨Z3591,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7812 u46 46),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z5081,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5694,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2683,Z6851,Z2683,Z2683⟩⟩,⟨⟨Z228,Z3858,Z228,Z228⟩,⟨Z1157,(R Z5207 u63 63),Z1157,Z1157⟩,⟨(R u103 Z2061 103),Z5970,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2785 117),Z7077,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4309 u63 63),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1339 u94 94),Z5354,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2243 42),(R (R Z6290 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2981 121),(R Z7303 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4618 u63 63),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1706,(R (R Z5493 u63 63) u91 91),Z1706,Z1706⟩,⟨Z2463,Z6578,Z2463,Z2463⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3726,(R (R Z7841 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1036 53),Z5107,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1962,Z5797,Z1962,Z1962⟩,⟨Z2707,Z6911,Z2707,Z2707⟩⟩,⟨⟨(R u103 Z323 103),(R Z3970 u63 63),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1189,Z5232,Z1189,Z1189⟩,⟨(R u57 Z2095 57),Z6050,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2847 117),(R Z7178 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4356 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5397,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2287,Z6342,Z2287,Z2287⟩,⟨(R Z3050 u91 91),(R Z7392 u46 46),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u96 Z804 96),Z4658,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1779,Z5529,Z1779,Z1779⟩,⟨Z2502,Z6646,Z2502,Z2502⟩,⟨Z3488,(R (R Z7672 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3762,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,Z5160,Z1087,Z1087⟩,⟨(R u103 Z2007 103),Z5825,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2732 53),Z6937,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4190,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1222 96),(R Z5291 u63 63),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2190,(R Z6154 u46 46),Z2190,Z2190⟩,⟨Z2904,Z7200,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z679 78),Z4400,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1495 u94 94),(R Z5422 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2328,Z6402,Z2328,Z2328⟩,⟨(R Z3099 u128 128),(R Z7450 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z890,(R Z4690 u63 63),Z890,Z890⟩,⟨(R u4 Z1825 4),Z5567,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2582 u58 58),(R Z6690 u46 46),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3546,(R Z7738 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3806,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,Z5180,Z1125,Z1125⟩,⟨(R u103 Z2028 103),(R Z5849 u63 63),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2751 117),Z7006,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4240,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5318 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6221,Z2222,Z2222⟩,⟨(R u121 Z2932 121),(R Z7268 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4512 u63 63),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1583 96),(R Z5473 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2408 15),Z6486,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3263,(R (R Z7500 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z930,(R Z4725 u63 63),Z930,Z930⟩,⟨(R u68 Z1862 68),Z5674,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,Z6739,Z2660,Z2660⟩,⟨Z3596,(R (R Z7775 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3629,(R Z7791 u46 46),(R u1 Z13 1)⟩,⟨Z950,Z5064,Z950,Z950⟩,⟨(R u53 Z1877 53),Z5680,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2666,Z6787,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z181 1),Z3828,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1130,Z5187,Z1130,Z1130⟩,⟨Z2045,Z5857,Z2045,Z2045⟩,⟨(R u53 Z2756 53),(R Z7023 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4254 u91 91),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1293,(R Z5323 u91 91),Z1293,Z1293⟩,⟨Z2230,(R (R Z6232 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 Z2937 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4599,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R Z5478 u91 91),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u103 Z2432 103),(R Z6538 u94 94),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3337,(R Z7535 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,Z7821,(R u65 Z30 65)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R Z5088 u91 91),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1937,(R Z5701 u63 63),Z1937,Z1937⟩,⟨Z2693,(R (R Z6877 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u78 Z262 78),Z3863,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1167,(R Z5215 u91 91),Z1167,Z1167⟩,⟨Z2067,Z6000,Z2067,Z2067⟩,⟨(R u53 Z2807 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4322 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1361,(R Z5362 u63 63),Z1361,Z1361⟩,⟨(R u42 Z2256 42),(R Z6310 u94 94),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3003 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4630,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1739,(R Z5499 u91 91),Z1739,Z1739⟩,⟨Z2481,(R (R Z6597 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3412,(R Z7619 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3733,(R (R Z7848 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),Z5112,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1967,Z5803,Z1967,Z1967⟩,⟨Z2715,Z6917,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z340 4),Z4134,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),Z5254,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2126 121),(R (R Z6098 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2869,(R Z7184 u46 46),Z2869,Z2869⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R (R Z4367 u63 63) u91 91),(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨Z1450,Z5403,Z1450,Z1450⟩,⟨Z2293,Z6354,Z2293,Z2293⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),Z7414,(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4664,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1792 103),Z5554,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6662,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3498,(R Z7678 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3780,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1099,Z5166,Z1099,Z1099⟩,⟨(R u103 Z2012 103),Z5832,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2739 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z384,Z4208,Z384,Z384⟩,⟨Z1231,Z5298,Z1231,Z1231⟩,⟨Z2198,Z6174,Z2198,Z2198⟩,⟨(R Z2910 u128 128),Z7229,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4410,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1505,(R Z5427 u91 91),Z1505,Z1505⟩,⟨Z2345,Z6430,Z2345,Z2345⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7458,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z903,Z4698,Z903,Z903⟩,⟨(R u4 Z1834 4),Z5573,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2608,Z6702,Z2608,Z2608⟩,⟨Z3568,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R (R Z7796 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R Z967 u91 91),Z5069,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1891 53),(R Z5686 u63 63),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2672,Z6809,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z208 65),Z3835,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,Z5194,Z1137,Z1137⟩,⟨(R Z2053 u39 39),(R Z5865 u63 63),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2760 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4286,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1310 u28 28) u58 58),Z5331,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z2236,Z6246,Z2236,Z2236⟩,⟨(R u121 Z2941 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z715 15),Z4606,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1659,(R Z5484 u91 91),Z1659,Z1659⟩,⟨Z2439,(R (R Z6553 u46 46) u94 94),Z2439,Z2439⟩,⟨Z3352,(R Z7561 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R Z7827 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z5095 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),Z5789,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2699,(R (R Z6883 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u78 Z274 78),Z3874,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1177,(R (R Z5221 u63 63) u91 91),Z1177,Z1177⟩,⟨Z2072,Z6018,Z2072,Z2072⟩,⟨(R u117 Z2834 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4342 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1366 u28 28),Z5385,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2267,Z6322,Z2267,Z2267⟩,⟨(R Z3024 u63 63),Z7365,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4638,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1760 u106 106),(R (R Z5507 u63 63) u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2487,(R Z6614 u46 46),Z2487,Z2487⟩,⟨Z3420,(R (R Z7632 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,(R (R Z7852 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z5131,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1971,Z5811,Z1971,Z1971⟩,⟨(R u53 Z2722 53),Z6926,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4166,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),Z5278,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u42 Z2140 42),Z6118,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z2881 u64 64),Z7188,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4385,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1471 u61 61),Z5408,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6378,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3086,(R Z7430 u46 46),Z3086,Z3086⟩⟩,⟨⟨Z864,Z4676,Z864,Z864⟩,⟨(R u103 Z1802 103),Z5559,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6673 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3787,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1105,Z5172,Z1105,Z1105⟩,⟨(R u103 Z2021 103),Z5839,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2743 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4224,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1244 57),Z5303,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2213,(R Z6193 u94 94),Z2213,Z2213⟩,⟨(R u57 Z2922 57),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4480,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5446 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u78 Z2378 78),(R (R Z6448 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R Z7478 u64 64) u128 128),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z914,(R Z4707 u63 63),Z914,Z914⟩,⟨(R u68 Z1848 68),Z5578,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,(R (R Z6712 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3577,(R Z7760 u94 94),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,Z7806,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z5074,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z5690,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2679,(R Z6840 u94 94),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z218 65),Z3841,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,Z5203,Z1153,Z1153⟩,⟨(R u103 Z2058 103),Z5958,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2780 117),Z7048,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z499 15),Z4298,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u92 Z1328 92),Z5336,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2240,(R Z6278 u46 46),Z2240,Z2240⟩,⟨(R u121 Z2945 121),Z7298,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4611,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1692 65),(R Z5489 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2454,Z2454⟩,⟨Z3359,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3722,(R (R Z7836 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R (R Z5101 u63 63) u91 91),Z1023,Z1023⟩,⟨Z1957,Z5793,Z1957,Z1957⟩,⟨Z2704,Z6905,Z2704,Z2704⟩⟩,⟨⟨(R u15 Z295 15),Z3878,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1181,Z5228,Z1181,Z1181⟩,⟨Z2083,Z6034,Z2083,Z2083⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7171 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4350 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z5390,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2276,(R Z6334 u46 46),Z2276,Z2276⟩,⟨(R u121 Z3036 121),(R (R Z7376 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4652,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1764 u106 106),Z5526,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2495,Z6630,Z2495,Z2495⟩,⟨Z3470,(R Z7656 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3759,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1079,Z5157,Z1079,Z1079⟩,⟨Z1975,Z5819,Z1975,Z1975⟩,⟨(R u53 Z2728 53),Z6930,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4178,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1218,Z5285,Z1218,Z1218⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6140,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z2895,Z7197,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z635 78),Z4394,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1485,(R Z5414 u63 63),Z1485,Z1485⟩,⟨Z2322,Z6394,Z2322,Z2322⟩,⟨(R u92 Z3093 92),(R Z7447 u94 94),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z885,Z4682,Z885,Z885⟩,⟨Z1815,Z5563,Z1815,Z1815⟩,⟨Z2572,(R (R Z6685 u64 64) u128 128),Z2572,Z2572⟩,⟨Z3539,(R Z7735 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3799,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,(R Z5177 u63 63),Z1121,Z1121⟩,⟨(R u103 Z2025 103),Z5844,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2748 117),Z7003,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4237,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),(R Z5311 u63 63),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2219,Z6214,Z2219,Z2219⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7262,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4509 u63 63),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u15 Z1567 15),(R Z5450 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2401,Z6474,Z2401,Z2401⟩,⟨(R Z3259 u128 128),(R (R Z7487 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z919,(R Z4718 u63 63),Z919,Z919⟩,⟨(R u68 Z1857 68),(R Z5585 u63 63),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,Z6722,Z2639,Z2639⟩,⟨Z3593,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),Z5082,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z5695,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2684,(R Z6852 u46 46),Z2684,Z2684⟩⟩,⟨⟨(R Z249 u14 14),Z3859,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1158,(R Z5208 u91 91),Z1158,Z1158⟩,⟨(R u103 Z2062 103),Z5974,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2786 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z517,(R Z4310 u63 63),Z517,Z517⟩,⟨Z1352,Z5355,Z1352,Z1352⟩,⟨(R u42 Z2245 42),Z6294,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R Z2998 u106 106) u126 126),Z7304,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4619 u63 63),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1712,(R Z5494 u91 91),Z1712,Z1712⟩,⟨Z2472,Z6581,Z2472,Z2472⟩,⟨Z3376,(R (R Z7604 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3727,(R (R Z7842 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),Z5108,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1963,Z5798,Z1963,Z1963⟩,⟨Z2709,(R Z6913 u46 46),Z2709,Z2709⟩⟩,⟨⟨(R Z328 u79 79),(R Z3971 u63 63),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1192,(R Z5234 u63 63),Z1192,Z1192⟩,⟨(R u57 Z2102 57),Z6054,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7179,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z4358 u91 91),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z5398,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R Z2289 u106 106),(R (R Z6345 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3052,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z814 1),Z4660,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u39 39),(R Z5531 u63 63),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2503 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3489,Z7673,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,Z5161,Z1088,Z1088⟩,⟨(R u103 Z2008 103),(R Z5827 u63 63),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2735 53),Z6938,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4194 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1223 96),Z5292,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2191,Z6162,Z2191,Z2191⟩,⟨(R Z2906 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4402,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1496 u94 94),(R Z5423 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2334,(R Z6410 u94 94),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z895,(R Z4691 u63 63),Z895,Z895⟩,⟨(R u4 Z1827 4),Z5568,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2585 u58 58),(R Z6694 u46 46),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3548,(R Z7739 u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3809,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1126 u94 94),(R Z5182 u63 63),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2029 103),(R Z5851 u63 63),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2752 117),Z7007,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4242,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5319 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6222,Z2223,Z2223⟩,⟨(R u121 Z2933 121),(R (R Z7271 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4590,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1588 96),(R Z5474 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u15 Z2414 15),(R (R Z6490 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3317,(R (R Z7511 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z935,(R Z4726 u63 63),Z935,Z935⟩,⟨(R u68 Z1863 68),Z5675,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,Z6740,Z2661,Z2661⟩,⟨Z3601,(R (R Z7781 u64 64) u128 128),Z3601,Z3601⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36798 ok36798)
