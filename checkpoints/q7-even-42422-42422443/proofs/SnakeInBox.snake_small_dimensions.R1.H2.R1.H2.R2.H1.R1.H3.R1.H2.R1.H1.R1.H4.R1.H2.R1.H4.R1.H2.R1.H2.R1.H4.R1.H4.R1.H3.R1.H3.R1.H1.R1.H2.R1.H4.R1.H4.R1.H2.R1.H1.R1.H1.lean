import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s37002 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3195149) (lf 8191147093527231856678) (lf 548869)) (node (lf 56628540153895) (lf 1008908580038639674) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023060679) (lf 9371927887421373104206) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025113761) (lf 6051207674188580175886) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1384593) (lf 3178821) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 95669054717996) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 1022425976594284558) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789404841) (lf 8560289127390813863950) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 126457662455886) (lf 12550840499) (lf 12550840499)) (node (lf 14161584277) (lf 124805307662368) (lf 14161584277) (lf 14161584277)) (node (lf 16040911055) (lf 8191102048734865047574) (lf 16040911055) (lf 16040911055))) (node (node (lf 119859250946186) (lf 16912539772) (lf 119859250946186) (lf 119859250946186)) (node (lf 9224227823600260169882) (lf 8412643134799017001006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107521051) (lf 1022431477910601798) (lf 6107521051) (lf 6107521051)) (node (lf 8121147479) (lf 7010501426313609642016) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1138823) (lf 3227927) (lf 891809487940714544) (lf 1138823)) (node (lf 3825541159) (lf 1135020364721520718) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 9372026973210245202010) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280644) (lf 7674539167076483022862) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476787339) (lf 3260753) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 102266258800686) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 1022424877485293588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 109412288176133264657432618) (lf 8560009907512451268628) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 131956025983066) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 1022425978070679588) (lf 52232775720983) (lf 52232775720983)) (node (lf 16175177905) (lf 8560117995003019984918) (lf 16175177905) (lf 16175177905))) (node (node (lf 6375563279) (lf 1080958477495304236) (lf 6375563279) (lf 6375563279)) (node (lf 8523341879) (lf 9372080992216517935150) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701915) (lf 7674485122781442850828) (lf 69825498701915) (lf 69825498701915)) (node (lf 1024123) (lf 8191147090228696973344) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1220741) (lf 3211559) (lf 8191210153817619808312) (lf 1220741)) (node (lf 15637815465) (lf 119855693889626) (lf 15637815465) (lf 15637815465)) (node (lf 6107521091) (lf 9372081023002843512934) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798886) (lf 7010501416418004992014) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5301739535) (lf 3178845) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959783715651726) (lf 123157382692916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716473473078722576) (lf 1022425977131155478) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941613) (lf 1044916484390223892) (lf 1941613) (lf 1941613))) (node (node (lf 963853893275631750) (lf 1105974) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 15436021862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 124806381404208) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 8560262110191096102934) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123156108083344) (lf 1080959577006932014) (lf 123156108083344) (lf 123156108083344)) (node (lf 1450145) (lf 1035945568885194806) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 7674566187574735667212) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544365527102) (lf 7969849211738563002400) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 204817) (lf 3408183) (lf 8560262136579375169606) (lf 204817)) (node (lf 11745452171) (lf 1135032459483644004) (lf 11745452171) (lf 11745452171)) (node (lf 15906414733) (lf 1022439170599796748) (lf 15906414733) (lf 15906414733)) (node (lf 66527500755045) (lf 7010591488410552565774) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3391851) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 16912449590) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 1130507970409906202) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 6789122477532624715798) (lf 1957999) (lf 1957999))) (node (node (lf 12416393367) (lf 15301910628) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 8265105209906579554348) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526426882073) (lf 1130525564609478712) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007157) (lf 8191147086930162090010) (lf 2007157) (lf 2007157))) (node (node (lf 88255274378863047984037892) (lf 98964972961844) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571876035) (lf 8855419042361449857082) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843297) (lf 8191183108030599725068) (lf 1843297) (lf 1843297)) (node (lf 139654890127584) (lf 8560081973902582349860) (lf 139654890127584) (lf 139654890127584))))) (node (node (node (node (lf 548871) (lf 3162383) (lf 8560118003799113007142) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1135009369605242938) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 8265123247394833252438) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101272225) (lf 675618013457858574) (lf 15101272225) (lf 15101272225))) (node (node (lf 1646761) (lf 3293509) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 113261241024556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967751) (lf 1022439170734014478) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080992019110461608) (lf 7010438369321756573716) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 139651802185806) (lf 12550824083) (lf 12550824083)) (node (lf 16443285653) (lf 1022425977802244128) (lf 16443285653) (lf 16443285653)) (node (lf 16040714415) (lf 7010555464011580047382) (lf 16040714415) (lf 16040714415))) (node (node (lf 4228128795) (lf 17046757502) (lf 4228128795) (lf 4228128795)) (node (lf 68723570810925) (lf 9371873826633658515502) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245001371) (lf 1022435876628267088) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800631) (lf 8560027928508030550048) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1204363) (lf 3490079) (lf 1044931877553012784) (lf 1204363)) (node (lf 7046766629) (lf 1008923973201428566) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 8855464099248444571744) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132901) (lf 6125039686479826386958) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 123156980039726) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 1130525562193559572) (lf 1712209) (lf 1712209)) (node (lf 1941707) (lf 8560027921910960783380) (lf 1941707) (lf 1941707))) (node (node (lf 12147925139) (lf 11543085061) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 125359358771296) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 1044959919126413348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16174948529) (lf 7305766419586253045782) (lf 16174948529) (lf 16174948529))) (node (node (lf 6375858199) (lf 1135001673023848492) (lf 6375858199) (lf 6375858199)) (node (lf 17114325167) (lf 9298122882434240004148) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701903) (lf 5682272791614206427148) (lf 69825498701903) (lf 69825498701903)) (node (lf 2072827) (lf 7674674284960909033504) (lf 2072827) (lf 2072827)))) (node (node (node (lf 122887) (lf 3391789) (lf 972891874627551292) (lf 122887)) (node (lf 3959791659) (lf 1026943869269082208) (lf 3959791659) (lf 3959791659)) (node (lf 1663115) (lf 1022401787203895308) (lf 1663115) (lf 1663115)) (node (lf 135805324288199) (lf 747675607495917582) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 113811198697611) (lf 3375457) (lf 113811198697611) (lf 113811198697611)) (node (lf 26941189365777) (lf 12080578612) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085573321) (lf 999881587292880918) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389501029) (lf 5903651740395191353366) (lf 8389501029) (lf 8389501029))) (node (node (lf 1677910037) (lf 13825064965) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1022431476434206768) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007251) (lf 720660606801412122) (lf 2007251) (lf 2007251))) (node (node (lf 11208532131) (lf 1144009971790233646) (lf 11208532131) (lf 11208532131)) (node (lf 5570601027) (lf 1026943867054456886) (lf 5570601027) (lf 5570601027)) (node (lf 123710025162959) (lf 6789140486433576091660) (lf 123710025162959) (lf 123710025162959)) (node (lf 17114783935) (lf 8191246169420499304480) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 598041) (lf 3277113) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 1080990361923141639) (lf 1417261) (lf 1417261)) (node (lf 129756332376204) (lf 1022399588314824718) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129454243881) (lf 855761998687207438) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5436219409) (lf 3375473) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849681) (lf 119859250413626) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107586579) (lf 1130517866014703642) (lf 6107586579) (lf 6107586579)) (node (lf 7584210991) (lf 7674566193072293806102) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877013) (lf 15435874311) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 9298122878036193493036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297584074776) (lf 124808529051708) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389566565) (lf 972862187813437466) (lf 8389566565) (lf 8389566565))) (node (node (lf 125905692565667) (lf 1144013270325116980) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646789) (lf 9371954898024021098554) (lf 1646789) (lf 1646789)) (node (lf 53332690018385) (lf 7969930265536739541004) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293443) (lf 7674674287159932289060) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286739) (lf 3178773) (lf 7969930279830390702118) (lf 286739)) (node (lf 783718705347707014) (lf 1008919572671741957) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489772093574) (lf 8486529212276024311894) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 843875) (lf 7969669057857863204878) (lf 843875) (lf 843875))) (node (node (lf 1812045835) (lf 3227975) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 1022401787740766228) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080992018976014504) (lf 8191048004439824875540) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 33538661834789) (lf 126458199326806) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098997070428668052) (lf 1022439171941974048) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13577312605488510992432) (lf 7969786155846221561878) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6375612439) (lf 94566925910060) (lf 6375612439) (lf 6375612439)) (node (lf 34638576148527) (lf 8486511175887282241582) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126020317460381850) (lf 1022439175700070488) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114783975) (lf 7674593220167616217120) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597587) (lf 3277089) (lf 7674737344151785357360) (lf 1597587)) (node (lf 11342766245) (lf 1144031962022789206) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 9372081019704308629600) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229124) (lf 7010483402019495477262) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1206988890263601156) (lf 3277145) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 96218744414351) (lf 11677925422) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 1022407285433204758) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958091) (lf 792714902304587796) (lf 1958091) (lf 1958091))) (node (node (lf 3691192343) (lf 11678031918) (lf 3691192343) (lf 3691192343)) (node (lf 9002839869819446395028) (lf 138553498501216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1022421580158320678) (lf 119311441748167) (lf 119311441748167)) (node (lf 958547) (lf 8560145016600784257046) (lf 958547) (lf 958547))) (node (node (lf 10551960982613844475918) (lf 95666437537838) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12819308705) (lf 9298185932829023305780) (lf 12819308705) (lf 12819308705)) (node (lf 69825364451415) (lf 6789077436038792790028) (lf 69825364451415) (lf 69825364451415)) (node (lf 2072701) (lf 855771894291857440) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1171591) (lf 3457327) (lf 8191291221909447508030) (lf 1171591)) (node (lf 3959775267) (lf 1080987064931844192) (lf 3959775267) (lf 3959775267)) (node (lf 14698504387) (lf 1022413881831981068) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 6789194530728616263694) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 927837190414786694) (lf 3424613) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11215841098488869093392) (lf 13825065014) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178595473) (lf 1022405086678351898) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974509) (lf 7010456384819777716246) (lf 1974509) (lf 1974509))) (node (node (lf 2214797333) (lf 14362402902) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136281) (lf 139654889193596) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076770979996205891734) (lf 1044959919931719728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 7969714100451206758426) (lf 2023635) (lf 2023635))) (node (node (lf 12013854883) (lf 927840488210939956) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1144040757645852726) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612375) (lf 6789194529629104635916) (lf 140202699612375) (lf 140202699612375)) (node (lf 9408965512754617893054) (lf 8560226086891635212320) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1253511) (lf 3440955) (lf 1253511) (lf 1253511)) (node (lf 33538124849165) (lf 1144040758250029158) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139599) (lf 1130491476929937422) (lf 44535523139599) (lf 44535523139599)) (node (lf 66527500738633) (lf 7674701296663068655630) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940559) (lf 3482023) (lf 14026940559) (lf 14026940559)) (node (lf 16174686381) (lf 131953878499386) (lf 16174686381) (lf 16174686381)) (node (lf 1728659) (lf 1022439171539320858) (lf 1728659) (lf 1728659)) (node (lf 8523735119) (lf 6789140491931134230550) (lf 8523735119) (lf 8523735119))) (node (node (lf 7969822190145161576596) (lf 16107233392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124557991190806554) (lf 9371981911925203976236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384921) (lf 1022435875420307518) (lf 14564384921) (lf 14564384921)) (node (lf 2072821) (lf 8191210137324945391642) (lf 2072821) (lf 2072821))) (node (node (lf 125906229502117) (lf 113258757996598) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1144016568390189114) (lf 1630279) (lf 1630279)) (node (lf 6510288929) (lf 5903624714399380570126) (lf 6510288929) (lf 6510288929)) (node (lf 3383707) (lf 999889283538452516) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3293461) (lf 8191183127821809025072) (lf 1138821)) (node (lf 1035923583015338118) (lf 1035941172919189582) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 1135024762164019286) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 6493947546356924235790) (lf 1859779) (lf 1859779))) (node (node (lf 10403029131) (lf 3457359) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994319) (lf 138550008840236) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 1022413882368851988) (lf 131405532684431) (lf 131405532684431)) (node (lf 909355) (lf 720657308266528788) (lf 909355) (lf 909355))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 139652339056726) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721043) (lf 1022413883442593828) (lf 52232775721043) (lf 52232775721043)) (node (lf 16175194289) (lf 7010591492808599076886) (lf 16175194289) (lf 16175194289))) (node (node (lf 1812127759) (lf 1026915281966759980) (lf 1812127759) (lf 1812127759)) (node (lf 69823216705583) (lf 9371981913024715604014) (lf 69823216705583) (lf 69823216705583)) (node (lf 23354900576) (lf 5534662810227242549260) (lf 23354900576) (lf 23354900576)) (node (lf 66527500640313) (lf 792721499374354464) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 172037) (lf 3227941) (lf 8191327243009885143088) (lf 172037)) (node (lf 11879653541) (lf 1026940570868416602) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 1144039658134372452) (lf 15638077641) (lf 15638077641)) (node (lf 9003074083391570215076) (lf 8191075022739054264334) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11611021453) (lf 3440987) (lf 11611021453) (lf 11611021453)) (node (lf 131404458745999) (lf 102266661453876) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396644407632502259728) (lf 1022418280549646358) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056395) (lf 8560117993903508357140) (lf 2056395) (lf 2056395))) (node (node (lf 84023517546404981246148614) (lf 12080021511) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 15301804132) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 1022435873809694758) (lf 135804250415303) (lf 135804250415303)) (node (lf 974899) (lf 7969930271034297679894) (lf 974899) (lf 974899))) (node (node (lf 6509830161) (lf 981880385338818606) (lf 6509830161) (lf 6509830161)) (node (lf 1564833) (lf 1144013269855305780) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 8191048000041778364428) (lf 8523604059) (lf 8523604059)) (node (lf 2089087) (lf 1044923081459990560) (lf 2089087) (lf 2089087)))) (node (node (node (lf 139271) (lf 3260721) (lf 8560289153779092930622) (lf 139271)) (node (lf 12550774955) (lf 1035953267681312868) (lf 12550774955) (lf 12550774955)) (node (lf 13624713357) (lf 1022424876948422668) (lf 13624713357) (lf 13624713357)) (node (lf 9076843046387410583718) (lf 7969786151448175050766) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731791) (lf 3424615) (lf 2214731791) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 15301640246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101206673) (lf 1022413882771505178) (lf 15101206673) (lf 15101206673)) (node (lf 15906676909) (lf 8191048005539336503318) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972959257) (lf 15033475168) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289750265880) (lf 810742498980167724) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287348809) (lf 1022431476971077688) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859795) (lf 792718200839471130) (lf 1859795) (lf 1859795))) (node (node (lf 29140078338083) (lf 1008905281503756340) (lf 29140078338083) (lf 29140078338083)) (node (lf 1459205866317692932) (lf 8043708259921224646714) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1144037465621479638) (lf 8191147079233580695564) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980517089) (lf 6789194542823244169252) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1253509) (lf 3195197) (lf 1253509) (lf 1253509)) (node (lf 97318390292621) (lf 138547391594616) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 1022418280012775438) (lf 52232104501263) (lf 52232104501263)) (node (lf 108807751488355205487591464) (lf 7969930266636251168782) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11879587985) (lf 3424627) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 117661569302606) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1022408385615937568) (lf 14698569923) (lf 14698569923)) (node (lf 17114734831) (lf 8560027923010472411158) (lf 17114734831) (lf 17114734831))) (node (node (lf 120409073868939) (lf 1106040) (lf 120409073868939) (lf 120409073868939)) (node (lf 1126004372998078634) (lf 9371756733043346669614) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1794139) (lf 1022425980218163268) (lf 1794139) (lf 1794139)) (node (lf 2007221) (lf 8560289133987883630618) (lf 2007221) (lf 2007221))) (node (node (lf 8412526040113556504708) (lf 138547391594550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 8855401038958056620110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025179345) (lf 7010429358823966933006) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260681) (lf 8560226089090658467876) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 8560081975002093977638) (lf 90119)) (node (lf 56628540203047) (lf 1026922978548154426) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393151171) (lf 8855446074954330406990) (lf 118211393151171) (lf 118211393151171)) (node (lf 15101321377) (lf 6124994650483552600078) (lf 15101321377) (lf 15101321377))) (node (node (lf 1646737) (lf 3195205) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 98967589650476) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945547) (lf 1022431474152505358) (lf 122609573945547) (lf 122609573945547)) (node (lf 132506789388489) (lf 5682272796012252938260) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 131955220676686) (lf 12148170915) (lf 12148170915)) (node (lf 16443449541) (lf 1022421579755667488) (lf 16443449541) (lf 16443449541)) (node (lf 16040911023) (lf 8560036930209727168534) (lf 16040911023) (lf 16040911023))) (node (node (lf 981886983751221386) (lf 17046683653) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064504365) (lf 8486430111093989425198) (lf 33539064504365) (lf 33539064504365)) (node (lf 50033349713947) (lf 1022435875957178438) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147447) (lf 7674584212968361459744) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204359) (lf 3277079) (lf 936845484885508144) (lf 1204359)) (node (lf 7046766631) (lf 1135020364855738446) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 1144034160576233562) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280612) (lf 7969687072256372719630) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624270987) (lf 3293521) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 113261375242286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 1022425976996937748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958125) (lf 6493992585651732906004) (lf 1958125) (lf 1958125))) (node (node (lf 1243022086067363844) (lf 3506559) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 99517816152213) (lf 14630715482) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1022431475628900388) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145169) (lf 855766396733718550) (lf 16175145169) (lf 16175145169))) (node (node (lf 6375858203) (lf 1080958476085460999) (lf 6375858203) (lf 6375858203)) (node (lf 8523341871) (lf 8264979113515059462196) (lf 8523341871) (lf 8523341871)) (node (lf 6510338139) (lf 8190993956846249820172) (lf 6510338139) (lf 6510338139)) (node (lf 1040507) (lf 8560081971703559094304) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1351813) (lf 3227943) (lf 8191327247407931654200) (lf 1351813)) (node (lf 15637881001) (lf 119855828107354) (lf 15637881001) (lf 15637881001)) (node (lf 1695947) (lf 1022395190134030348) (lf 1695947) (lf 1695947)) (node (lf 108203214782563297027211302) (lf 8191093037137563779086) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5301985295) (lf 3244381) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959783715618958) (lf 125356405981236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206735) (lf 1022431474689376278) (lf 15101206735) (lf 15101206735)) (node (lf 7584194661) (lf 8191210134026410508308) (lf 7584194661) (lf 7584194661))) (node (node (lf 117657945956486) (lf 12482723845) (lf 117657945956486) (lf 117657945956486)) (node (lf 93696104730989123407855638) (lf 138553901154406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 138000520937520) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023669) (lf 8560289131788860375062) (lf 2023669) (lf 2023669))) (node (node (lf 1335331) (lf 95666438078510) (lf 1335331) (lf 1335331)) (node (lf 104465954111648) (lf 1135024762163740726) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025195735) (lf 7969714092754625363980) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457101795695841518534718) (lf 8191210140623480274976) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335889) (lf 3424567) (lf 8191327260602071187536) (lf 335889)) (node (lf 12550758563) (lf 1144039658604183652) (lf 12550758563) (lf 12550758563)) (node (lf 129756332376260) (lf 1130525561656688652) (lf 129756332376260) (lf 129756332376260)) (node (lf 57731273498697) (lf 7674674275065304383502) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957261) (lf 3441003) (lf 5435957261) (lf 5435957261)) (node (lf 11879702697) (lf 17046683702) (lf 11879702697) (lf 11879702697)) (node (lf 5839151171) (lf 1022424877887946778) (lf 5839151171) (lf 5839151171)) (node (lf 7584211047) (lf 720658407778156566) (lf 7584211047) (lf 7584211047))) (node (node (lf 14563877015) (lf 15301640199) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 8486466138791496826924) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 1044959920468590648) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389599349) (lf 8191183115727181119514) (lf 8389599349) (lf 8389599349))) (node (node (lf 88255274414891845003001860) (lf 1135006070465789957) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 8412724206189379584058) (lf 1614019) (lf 1614019)) (node (lf 6510338137) (lf 855760899175579660) (lf 6510338137) (lf 6510338137)) (node (lf 3162371) (lf 828752495416639524) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 855775192826740774) (lf 155659)) (node (lf 88859811120685952419553286) (lf 963883578881130574) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7896134315035445444742) (lf 9371927891819419615318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101206689) (lf 7010438366023221690382) (lf 15101206689) (lf 15101206689))) (node (node (lf 7379454317793767374980) (lf 3342661) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693907596) (lf 117659287601196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912858267791) (lf 1130525561790906382) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855486620552901755048) (lf 8191029990041315360788) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 119861129461846) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134154915823812) (lf 1022431475360464928) (lf 134154915823812) (lf 134154915823812)) (node (lf 1974385) (lf 7231916392896497319958) (lf 1974385) (lf 1974385))) (node (node (lf 6375612443) (lf 783720902088310828) (lf 6375612443) (lf 6375612443)) (node (lf 1423171021246464044) (lf 963865985822670894) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1126021967331868874) (lf 1022439175163199568) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 7986798679) (lf 6494001599448057430048) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335435) (lf 3522847) (lf 7674701315354766327856) (lf 1335435)) (node (lf 3825606697) (lf 1008923973335646294) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 9371972933313251541088) (lf 14027399367) (lf 14027399367)) (node (lf 134705812644037) (lf 6493974567954688507918) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1155085) (lf 3178841) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 125356003328046) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412361) (lf 1044959918052671508) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941675) (lf 6494001592850987663380) (lf 1941675) (lf 1941675))) (node (node (lf 12147957909) (lf 11543814188) (lf 12147957909) (lf 12147957909)) (node (lf 828761849185206420) (lf 126458870415456) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215052822) (lf 1022413883576811558) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8892402629997261095088) (lf 7674701301061115166742) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6375858191) (lf 1144008872278605868) (lf 6375858191) (lf 6375858191)) (node (lf 140200551866543) (lf 9371927873127721943092) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338127) (lf 5903633720499123699724) (lf 6510338127) (lf 6510338127)) (node (lf 2089211) (lf 7969822190140798730272) (lf 2089211) (lf 2089211)))) (node (node (node (lf 188423) (lf 3457325) (lf 999917870841004092) (lf 188423)) (node (lf 3154468899) (lf 1026943869403299936) (lf 3154468899) (lf 3154468899)) (node (lf 13893198019) (lf 1022405085738827788) (lf 13893198019) (lf 13893198019)) (node (lf 135805324288167) (lf 7010510423617259749390) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 783705509597364358) (lf 3514795) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 138550545711156) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595529) (lf 1022439171270885398) (lf 132505178595529) (lf 132505178595529)) (node (lf 7315693613) (lf 6493947550754970746902) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797335) (lf 13825531982) (lf 2214797335) (lf 2214797335)) (node (lf 31339772813353) (lf 139654083887216) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571270) (lf 1022435874480783408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007219) (lf 7010483408616565243930) (lf 2007219) (lf 2007219))) (node (node (lf 11476967587) (lf 1144009971924451374) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 1035953265466703926) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862871) (lf 7010501415318493364236) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114718431) (lf 8560181050895361425440) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 598057) (lf 3309881) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 1135033558861054054) (lf 33538393350181) (lf 33538393350181)) (node (lf 129755929673868) (lf 1022401787338113038) (lf 129755929673868) (lf 129755929673868)) (node (lf 66527500754985) (lf 999877188910546958) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9731956877) (lf 3408241) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 123157785346106) (lf 11879686313) (lf 11879686313)) (node (lf 1761491) (lf 972862188551864346) (lf 1761491) (lf 1761491)) (node (lf 8523735143) (lf 7969714098252183502870) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416458905) (lf 15436144742) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 8486484153190006341676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900407449987383320) (lf 138003608223804) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389566517) (lf 999883785980313626) (lf 8389566517) (lf 8389566517))) (node (node (lf 125906229436579) (lf 1144013269854748679) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369576645) (lf 9371972912422530613306) (lf 15369576645) (lf 15369576645)) (node (lf 53332690018337) (lf 8191327223218675843084) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326211) (lf 8560118002699601379364) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3195157) (lf 828759092486406192) (lf 548883)) (node (lf 8486285992611741450374) (lf 1008919575154917454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 9298194958719975735382) (lf 1646665) (lf 1646665)) (node (lf 811043) (lf 8191029986742780477454) (lf 811043) (lf 811043))) (node (node (lf 1812062219) (lf 3260743) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 126455380754476) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 1022405086275698708) (lf 113813078204559) (lf 113813078204559)) (node (lf 909421) (lf 6051252713483388846100) (lf 909421) (lf 909421))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 131955757547606) (lf 29140480991253) (lf 29140480991253)) (node (lf 134154513055892) (lf 1130525562998865952) (lf 134154513055892) (lf 134154513055892)) (node (lf 13577312605488510795824) (lf 8191147084731138834454) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4228128783) (lf 837764097616855084) (lf 4228128783) (lf 4228128783)) (node (lf 4228341815) (lf 9371954891426951331886) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956382669815962) (lf 1130525566756962392) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783959) (lf 7969741125347505913888) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597603) (lf 3326241) (lf 7969885249331675054128) (lf 1597603)) (node (lf 11879653543) (lf 1008926172224684122) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1035953266674679908) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229092) (lf 7305631307199385174030) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1206988890464952324) (lf 3293529) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 105015105904783) (lf 138550143057966) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192777) (lf 1022408384944848918) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958059) (lf 7010555462912068419604) (lf 1958059) (lf 1958059))) (node (node (lf 5838675991) (lf 11678048302) (lf 5838675991) (lf 5838675991)) (node (lf 1098977826827436180) (lf 139653010145376) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881991) (lf 1022424878693253158) (lf 122610110881991) (lf 122610110881991)) (node (lf 958515) (lf 8191237156723686408214) (lf 958515) (lf 958515))) (node (node (lf 10551960982613441822734) (lf 95666571755566) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1564857) (lf 9371972909123995729972) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 7010438364923710062604) (lf 6376087639) (lf 6376087639)) (node (lf 8389566525) (lf 936836688792485920) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1237127) (lf 3506479) (lf 8560226103384309628990) (lf 1237127)) (node (lf 3959775243) (lf 1135030260326170720) (lf 3959775243) (lf 3959775243)) (node (lf 14698504331) (lf 1022418279878557708) (lf 14698504331) (lf 14698504331)) (node (lf 9076870068535266394310) (lf 792711603769704462) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 927837190347636870) (lf 3457381) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 91882494582086001678942224) (lf 14362001462) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101206729) (lf 1130491477735243802) (lf 15101206729) (lf 15101206729)) (node (lf 16175177901) (lf 7305604289999667413014) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825410069) (lf 14630821978) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119897) (lf 7895990184446622285868) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061472918) (lf 124806918275128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 8191075029336124031002) (lf 2023603) (lf 2023603))) (node (node (lf 12013887651) (lf 927840488345157684) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1135039055815114806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699612367) (lf 792710504258076684) (lf 140202699612367) (lf 140202699612367)) (node (lf 2089213) (lf 8191327234213792120864) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1384583) (lf 3473723) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1135039056419192944) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784583) (lf 1022407284896333838) (lf 52232238784583) (lf 52232238784583)) (node (lf 66528037642313) (lf 7969849201842958352398) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715085) (lf 3506545) (lf 10805715085) (lf 10805715085)) (node (lf 16174686377) (lf 12483231802) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 1130525562596212762) (lf 14698602707) (lf 14698602707)) (node (lf 8523735087) (lf 738672806287671318) (lf 8523735087) (lf 8523735087))) (node (node (lf 1269787) (lf 983045) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 9372080991117006307372) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 1022439173955239998) (lf 15101272265) (lf 15101272265)) (node (lf 16980549813) (lf 8560145018799807512602) (lf 16980549813) (lf 16980549813))) (node (node (lf 6641602578041397330052) (lf 123154362794038) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 47834058006599) (lf 9372080998813587701818) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510223393) (lf 6124985643284297842702) (lf 6510223393) (lf 6510223393)) (node (lf 3178761) (lf 1044925280483246116) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 8560118009296671146032) (lf 1204357)) (node (lf 1384489) (lf 1080977169192976462) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 9298167939321234718810) (lf 7047028807) (lf 7047028807)) (node (lf 1859747) (lf 6789095451536813932558) (lf 1859747) (lf 1859747))) (node (node (lf 11476770955) (lf 3490127) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 139649520484396) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 1022418280415428628) (lf 131406606491791) (lf 131406606491791)) (node (lf 811083) (lf 7010483405318030360596) (lf 811083) (lf 811083))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 123159932829786) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 1022418281489170468) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175177961) (lf 7674674279463350894614) (lf 16175177961) (lf 16175177961))) (node (node (lf 4228079639) (lf 1026915279751708679) (lf 4228079639) (lf 4228079639)) (node (lf 8523341883) (lf 9298239972726016966702) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 5903597691702104670220) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164312) (lf 7010555469509138186272) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 303109) (lf 3260709) (lf 855785088431390776) (lf 303109)) (node (lf 12416524453) (lf 1035947769988956250) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 9372081021903331885156) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 8560009904213916385294) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3473755) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 113261777895476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226540187664) (lf 124804636573718) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056363) (lf 855765297222090772) (lf 2056363) (lf 2056363))) (node (node (lf 118207768879251) (lf 12080701492) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930775) (lf 138553766936676) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 1130525563401519142) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 8191291199919214952470) (lf 811091) (lf 811091))) (node (node (lf 1297089471455625232) (lf 1008901983103090734) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12416589985) (lf 9372080995515052818484) (lf 12416589985) (lf 12416589985)) (node (lf 69825364418639) (lf 6493974566855176880140) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529118) (lf 7231979448788838760480) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 335879) (lf 3309873) (lf 7969930297422576746566) (lf 335879)) (node (lf 11611234443) (lf 1080989263820882020) (lf 11611234443) (lf 11611234443)) (node (lf 15906513093) (lf 1022425976460066828) (lf 15906513093) (lf 15906513093)) (node (lf 9076870067985174806694) (lf 8191147080333092323342) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473615) (lf 3457383) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526761) (lf 15435874358) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948497) (lf 1022418280818081818) (lf 16174948497) (lf 16174948497)) (node (lf 2072813) (lf 8559982887014198624278) (lf 2072813) (lf 2072813))) (node (node (lf 5973155865) (lf 15033171975) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 9371756731943835041836) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769431) (lf 1022435875017654328) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 7010555466210603302938) (lf 1859763) (lf 1859763))) (node (node (lf 29140078370853) (lf 1026919680013271092) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940559313576148996) (lf 8855364999165921312826) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1144037465621479630) (lf 8560081960708442816524) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 2072817) (lf 792723698397610020) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1384581) (lf 3309885) (lf 1384581) (lf 1384581)) (node (lf 95119232770189) (lf 138547525812344) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 124804099702798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807751488355205353373736) (lf 8191291195521168441358) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14027071633) (lf 3506547) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 119860592590926) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 792721501991600160) (lf 14698569875) (lf 14698569875)) (node (lf 16175194319) (lf 6494001593950499291158) (lf 16175194319) (lf 16175194319))) (node (node (lf 102264984453258) (lf 16912449541) (lf 102264984453258) (lf 102264984453258)) (node (lf 1126004372998078618) (lf 95665565122606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376087635) (lf 1022435875822960708) (lf 6376087635) (lf 6376087635)) (node (lf 2023543) (lf 6493992592248802672672) (lf 2023543) (lf 2023543))) (node (node (lf 8412526040113757855876) (lf 139646903238710) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821732469624815622) (lf 9371909873022863589454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321433) (lf 8191020979543525720078) (lf 15101321433) (lf 15101321433)) (node (lf 3293449) (lf 8560262117887677497380) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 828753594928267302) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1080966174076698682) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486173379) (lf 9371954909019137376334) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101272273) (lf 6493929531958414721038) (lf 15101272273) (lf 15101272273))) (node (node (lf 1384601) (lf 3227973) (lf 1384601) (lf 1384601)) (node (lf 792728653582860428) (lf 11543167020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858300559) (lf 1130517865209397262) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789388457) (lf 5903633724897170210836) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 13825409102) (lf 12148170899) (lf 12148170899)) (node (lf 14564237461) (lf 1130507970812559392) (lf 14564237461) (lf 14564237461)) (node (lf 17114718415) (lf 6789194535126662774806) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214813719) (lf 17046741118) (lf 2214813719) (lf 2214813719)) (node (lf 68723570860085) (lf 8855364992568851546158) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825607806998102042) (lf 1022439174492110918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800679) (lf 7969732118148251156512) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335431) (lf 3326231) (lf 972874282441343024) (lf 1335431)) (node (lf 3288670245) (lf 1144027563976278094) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 9372081016405773746266) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076771388835266596) (lf 8191048001141289992206) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476885643) (lf 3342673) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 117659421818926) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125265038) (lf 1022431474555158548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941731) (lf 7010501419716539875348) (lf 1941731) (lf 1941731))) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 138553095848026) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1022435873675477028) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175145137) (lf 999881586957058070) (lf 16175145137) (lf 16175145137))) (node (node (lf 4228046863) (lf 94566926450732) (lf 4228046863) (lf 4228046863)) (node (lf 12819325103) (lf 8855274923874838855732) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701911) (lf 5903624713299868942348) (lf 69825498701911) (lf 69825498701911)) (node (lf 1007707) (lf 828750296393383968) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1613957) (lf 3309863) (lf 8560289150480558047288) (lf 1613957)) (node (lf 1400875) (lf 1135026961791287386) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 1022398488668962828) (lf 1663171) (lf 1663171)) (node (lf 131407277777095) (lf 8560027918612425900046) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723237347941498886) (lf 3277149) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 126455917625396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948559) (lf 1130517865746268182) (lf 16174948559) (lf 16174948559)) (node (lf 8389533805) (lf 8560145015501272629268) (lf 8389533805) (lf 8389533805))) (node (node (lf 117657878806662) (lf 12482723847) (lf 117657878806662) (lf 117657878806662)) (node (lf 93696104730989123407757334) (lf 139653412798566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609976533143) (lf 1022421580829409328) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 6493974574551758274586) (lf 2056437) (lf 2056437))) (node (node (lf 2617548835) (lf 1135002772535476270) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1026940568519524406) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 8191075021639542636556) (lf 123710025195727) (lf 123710025195727)) (node (lf 17114783983) (lf 8560145022098342395936) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 598033) (lf 3473719) (lf 8560262142076933308496) (lf 598033)) (node (lf 12550758539) (lf 1144039658738401380) (lf 12550758539) (lf 12550758539)) (node (lf 114362766885004) (lf 1044959917515800588) (lf 114362766885004) (lf 114362766885004)) (node (lf 57731273498665) (lf 8191183109130111352846) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288604689) (lf 3457387) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849705) (lf 113262180548666) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839151123) (lf 1022425977399590938) (lf 5839151123) (lf 5839151123)) (node (lf 8523751535) (lf 7010483406417541988374) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805780629) (lf 15301927012) (lf 10805780629) (lf 10805780629)) (node (lf 34638710399003) (lf 8855401020266358947884) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691792317210438467608) (lf 124807320944700) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121131109) (lf 855768595756974106) (lf 8121131109) (lf 8121131109))) (node (node (lf 99517145063587) (lf 1135006071070359604) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369543875) (lf 8855446063959214129210) (lf 15369543875) (lf 15369543875)) (node (lf 6510338129) (lf 999876089398919180) (lf 6510338129) (lf 6510338129)) (node (lf 3195139) (lf 7010591500505180471332) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286731) (lf 3244303) (lf 8191210143922015158310) (lf 286731)) (node (lf 127005338443943) (lf 981897977390645326) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 8855446079352376918102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976446263456) (lf 7305586271203111387150) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 119858310889516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131406606508239) (lf 1044959917650018318) (lf 131406606508239) (lf 131406606508239)) (node (lf 1049465172316979368) (lf 8559964871516177481748) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 123159664394326) (lf 1482805) (lf 1482805)) (node (lf 118761350267028) (lf 1130517866417356832) (lf 118761350267028) (lf 118761350267028)) (node (lf 62129454063665) (lf 7305703369191469744150) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214780943) (lf 783720902222528556) (lf 2214780943) (lf 2214780943)) (node (lf 1423205656064114732) (lf 9298122879135705120814) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1126021967331868826) (lf 1130525566220091472) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 7986798647) (lf 6789149504627947126816) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597579) (lf 3211553) (lf 7969849220534656024624) (lf 1597579)) (node (lf 7046832169) (lf 1080981567239487574) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 8855473106447699329120) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644005) (lf 6789122473134578204686) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9887652990688889487364) (lf 3211609) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155279) (lf 126455514972206) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434569) (lf 1022401787874983958) (lf 62127843434569) (lf 62127843434569)) (node (lf 1958115) (lf 7010510426915794632724) (lf 1958115) (lf 1958115))) (node (node (lf 810731505810817156) (lf 11543085063) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 131956428636256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511432038389123694614) (lf 1022418281623388198) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974965) (lf 7969849206241004863510) (lf 974965) (lf 974965))) (node (node (lf 10551960982613844508694) (lf 1144008871808172039) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 139650796044462) (lf 8486511179185817124916) (lf 139650796044462) (lf 139650796044462)) (node (lf 8523620447) (lf 6051207673089068548108) (lf 8523620447) (lf 8523620447)) (node (lf 2056411) (lf 8191183119025716002848) (lf 2056411) (lf 2056411)))) (node (node (node (lf 319495) (lf 3522861) (lf 8191246185913173721150) (lf 319495)) (node (lf 3959808043) (lf 1035951068523839584) (lf 3959808043) (lf 3959808043)) (node (lf 14698537163) (lf 1022407284762116108) (lf 14698537163) (lf 14698537163)) (node (lf 128108608413863) (lf 7674593210272011567118) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 927820697673220230) (lf 3375461) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62125695688745) (lf 139650057355316) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353743) (lf 1130525562327777302) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389500973) (lf 6789095455934860443670) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410071) (lf 14362001413) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136309) (lf 16912449656) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191327264458147414166) (lf 1022439173015715888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 7305631313796454940698) (lf 2056439) (lf 2056439))) (node (node (lf 12013838499) (lf 98964972421172) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1144039658134208566) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862863) (lf 8191093036038052151308) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114587327) (lf 7969930276531855818784) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 79791760605869320014184452) (lf 3359035) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1135033558995271782) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756332327052) (lf 1130488178395004942) (lf 129756332327052) (lf 129756332327052)) (node (lf 66528037642341) (lf 1044913185855340558) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715087) (lf 3441009) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833321) (lf 125356808634426) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794259) (lf 1022435873004388378) (lf 1794259) (lf 1794259)) (node (lf 7449927759) (lf 8191075027137100775446) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563942553) (lf 16107217008) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 9298167914032467279916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272279) (lf 127558583386172) (lf 15101272279) (lf 15101272279)) (node (lf 7852564533) (lf 7674701303260138422298) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517413531813) (lf 102263507337270) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369576645) (lf 9372026955618059157562) (lf 15369576645) (lf 15369576645)) (node (lf 53332689952801) (lf 5534689832924518449166) (lf 53332689952801) (lf 53332689952801)) (node (lf 3416479) (lf 855774093315112996) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 3227925) (lf 7010591507102250238000) (lf 548899)) (node (lf 1035920284480454790) (lf 1008919575289135182) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 9298239994716249522262) (lf 4899528773) (lf 4899528773)) (node (lf 1876195) (lf 8559964868217642598414) (lf 1876195) (lf 1876195))) (node (node (lf 5033287691) (lf 3293511) (lf 5033287691) (lf 5033287691)) (node (lf 26941189316623) (lf 131952938975276) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439694991) (lf 1022407285298987028) (lf 122609439694991) (lf 122609439694991)) (node (lf 892971) (lf 6493974571253223391252) (lf 892971) (lf 892971))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 14362280022) (lf 33538930286629) (lf 33538930286629)) (node (lf 134154915709076) (lf 1044959918857977888) (lf 134154915709076) (lf 134154915709076)) (node (lf 16175194345) (lf 8560081966206000955414) (lf 16175194345) (lf 16175194345))) (node (node (lf 6375612431) (lf 981879285692973100) (lf 6375612431) (lf 6375612431)) (node (lf 69823216705591) (lf 9371972905825460846638) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402715) (lf 1044959922616074328) (lf 8389402715) (lf 8389402715)) (node (lf 16577781975) (lf 8560036935707285307424) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3424547) (lf 7969930285327948841008) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1008926172358901850) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 9371981942711529554020) (lf 15638012101) (lf 15638012101)) (node (lf 8707908163813707907236) (lf 7674566188674247294990) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 95117487743115) (lf 3342681) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105872015) (lf 139649654702126) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 792716004433461270) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859787) (lf 7010591491709087449108) (lf 1859787) (lf 1859787))) (node (node (lf 3691175955) (lf 12080021509) (lf 3691175955) (lf 3691175955)) (node (lf 1098979476296204436) (lf 126459138850916) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804653084887) (lf 1022425978204897318) (lf 135804653084887) (lf 135804653084887)) (node (lf 974947) (lf 8191246163922941165590) (lf 974947) (lf 974947))) (node (node (lf 1318945) (lf 837765197128482862) (lf 1318945) (lf 1318945)) (node (lf 12819243169) (lf 9371981916323250487348) (lf 12819243169) (lf 12819243169)) (node (lf 69825364451407) (lf 8191029985643268849676) (lf 69825364451407) (lf 69825364451407)) (node (lf 14020088513050675347516) (lf 972865486348320800) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1368199) (lf 3211569) (lf 8191327250706466537534) (lf 1368199)) (node (lf 11745468587) (lf 1144037459580928096) (lf 11745468587) (lf 11745468587)) (node (lf 14027415749) (lf 124803965485068) (lf 14027415749) (lf 14027415749)) (node (lf 9076870068535266394278) (lf 7010555459613533536270) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 14630469686) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948553) (lf 1022407285701640218) (lf 16174948553) (lf 16174948553)) (node (lf 16980484325) (lf 7674539171474529533974) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893717) (lf 14630838362) (lf 5972893717) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 9297942734051098345516) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798001593970114710) (lf 1022421581366280248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 8560009910810986151962) (lf 2056403) (lf 2056403))) (node (node (lf 8338730055520019054755) (lf 963869285229969460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 138546787582006) (lf 1613893) (lf 1613893)) (node (lf 140202699579599) (lf 7010555458514021908492) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089201) (lf 8560262115688654241824) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1646727) (lf 3506491) (lf 1646727) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 1135039056553410672) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 1022408384407977998) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528037642281) (lf 8191210130727875624974) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456909) (lf 3359091) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 138550948364346) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 1044959918455324698) (lf 14430134467) (lf 14430134467)) (node (lf 7449731119) (lf 7010501420816051503126) (lf 7449731119) (lf 7449731119))) (node (node (lf 6107389979) (lf 1089656) (lf 6107389979) (lf 6107389979)) (node (lf 105015911211163) (lf 8412526041208705155118) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 1130525565012131902) (lf 15101272217) (lf 15101272217)) (node (lf 2007269) (lf 8191291202118238208026) (lf 2007269) (lf 2007269))) (node (node (lf 8412490009117514285188) (lf 125353251864630) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 8043744299713359953998) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332287299617) (lf 6493920524759159963662) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211529) (lf 7969849213937586257956) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 855780690384879664) (lf 1335429)) (node (lf 2751782949) (lf 1080977169327194190) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 9371954915616207143002) (lf 5436416069) (lf 5436416069)) (node (lf 1876069) (lf 7010456380421731205134) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3211601) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 98967723868206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 124804502355988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811051) (lf 7674566191972782178324) (lf 811051) (lf 811051))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 125358956118106) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587159) (lf 124805576097828) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507057856689) (lf 7969822184643240591382) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6375563287) (lf 1035922481221517356) (lf 6375563287) (lf 6375563287)) (node (lf 4228309039) (lf 9372026949020989390894) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034775) (lf 6493893502061884063756) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872496543863466164280) (lf 7674638256163890004000) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 565253) (lf 3309861) (lf 936849882932019256) (lf 565253)) (node (lf 15637749925) (lf 1035947770123173978) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 9372026979807314968678) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 6493992582353198022670) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3490139) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078771728) (lf 1022421579084578838) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1663147) (lf 936830091722719252) (lf 1663147) (lf 1663147))) (node (node (lf 83573018345606) (lf 442373) (lf 83573018345606) (lf 83573018345606)) (node (lf 31339772698647) (lf 139653278580836) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1044959919260631078) (lf 135804250415255) (lf 135804250415255)) (node (lf 811059) (lf 8560226081394077073430) (lf 811059) (lf 811059))) (node (node (lf 15100813465) (lf 1026916381478387758) (lf 15100813465) (lf 15100813465)) (node (lf 1515697) (lf 1135009369000722486) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 6789122472035066576908) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902529086) (lf 7305766425083811184672) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598023) (lf 3424565) (lf 8560226107782356140102) (lf 598023)) (node (lf 11745452195) (lf 1080989262411497479) (lf 11745452195) (lf 11745452195)) (node (lf 14027366541) (lf 1022431474018287628) (lf 14027366541) (lf 14027366541)) (node (lf 1908841) (lf 8560081961807954444302) (lf 1908841) (lf 1908841))) (node (node (lf 5435957263) (lf 3309929) (lf 5435957263) (lf 5435957263)) (node (lf 11879702701) (lf 16107044918) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906933904) (lf 124804905009178) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16980484269) (lf 6125039690877872898070) (lf 16980484269) (lf 16980484269))) (node (node (lf 10268893333) (lf 15033491552) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 8264979109117012951084) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348761) (lf 999900278990553144) (lf 53332287348761) (lf 53332287348761)) (node (lf 1728691) (lf 7674638252865355120666) (lf 1728691) (lf 1728691))) (node (node (lf 55528894341157) (lf 1035926879268028468) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221259480481796) (lf 8855401027962940342330) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1144037465621446862) (lf 7231952416195958210572) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 2072801) (lf 7010555471708161441828) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1646725) (lf 3350935) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 139646903238776) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929432590) (lf 1022421578547707918) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789404901) (lf 8191327224318187470862) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 123159127523406) (lf 3959857203) (lf 3959857203)) (node (lf 14564352197) (lf 1022413883174158368) (lf 14564352197) (lf 14564352197)) (node (lf 16175194287) (lf 7010510428015306260502) (lf 16175194287) (lf 16175194287))) (node (node (lf 119857170497674) (lf 16912523388) (lf 119857170497674) (lf 119857170497674)) (node (lf 1126004372998013082) (lf 9371783754641110941742) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087579) (lf 1022439174357893188) (lf 6376087579) (lf 6376087579)) (node (lf 8523817079) (lf 6789140497428692369440) (lf 8523817079) (lf 8523817079))) (node (node (lf 1368103) (lf 139647037456438) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 8265123242996786741326) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179297) (lf 5682272792713718054926) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326217) (lf 6789194543922755797030) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286727) (lf 3293453) (lf 7010591501604692099110) (lf 286727)) (node (lf 88859811084653856798556166) (lf 102263507845178) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 9372026966613175435342) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709622460577) (lf 6789077437138304417806) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1646745) (lf 3260741) (lf 1646745) (lf 1646745)) (node (lf 1062946280693907620) (lf 102266124582956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609573945543) (lf 1022435872199081998) (lf 122609573945543) (lf 122609573945543)) (node (lf 1080992019110461640) (lf 6789077440436839301140) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5570224147) (lf 3473785) (lf 5570224147) (lf 5570224147)) (node (lf 12550824099) (lf 138552290541646) (lf 12550824099) (lf 12550824099)) (node (lf 16443449493) (lf 1022424878290599968) (lf 16443449493) (lf 16443449493)) (node (lf 17114718383) (lf 792716001816215574) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214813711) (lf 17046683655) (lf 2214813711) (lf 2214813711)) (node (lf 68723570860077) (lf 9298086850338686091310) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610245066907) (lf 1044959921408114758) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523800663) (lf 8191093047033168429088) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597575) (lf 3408159) (lf 999895880608219184) (lf 1597575)) (node (lf 3825541157) (lf 981902375437156438) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 8486529217773582450784) (lf 7047159881) (lf 7047159881)) (node (lf 130307766132933) (lf 8559982882616152113166) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624369291) (lf 3424599) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510351) (lf 119858445107246) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 1022439171136667668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056429) (lf 7674584206371291693076) (lf 2056429) (lf 2056429))) (node (node (lf 10268876947) (lf 1105925) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025317) (lf 139652607492186) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 1130525563267301412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132506789224625) (lf 7231979443291280621590) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6375530511) (lf 94566053412871) (lf 6375530511) (lf 6375530511)) (node (lf 17114325179) (lf 9371783757939645825076) (lf 17114325179) (lf 17114325179)) (node (lf 6510338135) (lf 8191020978444014092300) (lf 6510338135) (lf 6510338135)) (node (lf 1007675) (lf 7010591498306157215776) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1105927) (lf 3326247) (lf 999903577189630012) (lf 1105927)) (node (lf 3154485291) (lf 1144034161046044762) (lf 3154485291) (lf 3154485291)) (node (lf 1794251) (lf 1022399588180606988) (lf 1794251) (lf 1794251)) (node (lf 131407277777063) (lf 6789149494732342476814) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 113811198713999) (lf 3318163) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 1022435872735952918) (lf 14027448465) (lf 14027448465)) (node (lf 7584194605) (lf 8191327227616722354196) (lf 7584194605) (lf 7584194605))) (node (node (lf 1253401) (lf 12483354682) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 16107110512) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068439) (lf 1022425978875985968) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007267) (lf 6789122479731647971354) (lf 2007267) (lf 2007267))) (node (node (lf 87650737709102135901454371) (lf 1135002772669693998) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4765294659) (lf 1080983764853276726) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 8560009903114404757516) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114783967) (lf 7969885240535582031904) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 335897) (lf 3227961) (lf 8560289163674697580624) (lf 335897)) (node (lf 6862972516324592599178) (lf 1080990363332509798) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963874826322060) (lf 1022398488803180558) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 66528037642343) (lf 8560117990604973473806) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436088337) (lf 3285391) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 117660227125306) (lf 16174686383) (lf 16174686383)) (node (lf 6107586627) (lf 1022431474957811738) (lf 6107586627) (lf 6107586627)) (node (lf 7584211023) (lf 7305631311597431685142) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416393365) (lf 15435874309) (lf 12416393365) (lf 12416393365)) (node (lf 33539064487963) (lf 963864886311043116) (lf 33539064487963) (lf 33539064487963)) (node (lf 12691900403601495359512) (lf 124807857881148) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121131061) (lf 936833390257602586) (lf 8121131061) (lf 8121131061))) (node (node (lf 99517413499043) (lf 1144013269854748677) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543875) (lf 9298167921729048674362) (lf 15369543875) (lf 15369543875)) (node (lf 6510338081) (lf 8191210129628363997196) (lf 6510338081) (lf 6510338081)) (node (lf 3227907) (lf 7231952429390097743908) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3293455) (lf 8560145025396877279270) (lf 548875)) (node (lf 127005338427555) (lf 981897977524863054) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 9371954913417183887446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827491) (lf 7674521152677973508110) (lf 827491) (lf 827491))) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693858444) (lf 123156845821996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609573945487) (lf 1022399588717477908) (lf 122609573945487) (lf 122609573945487)) (node (lf 1080992019110232232) (lf 5903651739295679725588) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286643) (lf 125358687682646) (lf 33538930286643) (lf 33538930286643)) (node (lf 134154915823764) (lf 1022435873407041568) (lf 134154915823764) (lf 134154915823764)) (node (lf 13577312605488510992464) (lf 7674638250666331865110) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4228128791) (lf 810742499852582956) (lf 4228128791) (lf 4228128791)) (node (lf 1564735) (lf 9298140893534214635566) (lf 1564735) (lf 1564735)) (node (lf 1126021967331803290) (lf 1044959922079203408) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 7986667575) (lf 7010510433512864399392) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335443) (lf 3244321) (lf 8191210149419573297200) (lf 1335443)) (node (lf 7046897705) (lf 1135024762768031830) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 9372026976508780085344) (lf 15638012103) (lf 15638012103)) (node (lf 128108474179749) (lf 720654009731645454) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1206973497100812292) (lf 3227993) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 131403519221903) (lf 131953073193006) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192783) (lf 1022405086409916438) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056431) (lf 6789194534027151147028) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 11543830572) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 15033368672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610110882003) (lf 124805710315558) (lf 122610110882003) (lf 122610110882003)) (node (lf 958563) (lf 8191210135125922136086) (lf 958563) (lf 958563))) (node (node (lf 10551960982613844508686) (lf 810743599364210734) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12819308721) (lf 9298167918430513791028) (lf 12819308721) (lf 12819308721)) (node (lf 52232909938767) (lf 6493929530858903093260) (lf 52232909938767) (lf 52232909938767)) (node (lf 2056379) (lf 8560118000500578123808) (lf 2056379) (lf 2056379)))) (node (node (node (lf 581639) (lf 3359023) (lf 7969930293024530235454) (lf 581639)) (node (lf 3154468875) (lf 1035951068658057312) (lf 3154468875) (lf 3154468875)) (node (lf 13893197963) (lf 1022408384273760268) (lf 13893197963) (lf 13893197963)) (node (lf 131407143297191) (lf 8191102044336818536462) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842263877932630150) (lf 3391845) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 12482723894) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085573265) (lf 1044959918186889238) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175177957) (lf 693636810013884438) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972893719) (lf 14362001415) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136297) (lf 17046683768) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571222) (lf 1130525564072607792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 7674566195271317061658) (lf 2023651) (lf 2023651))) (node (node (lf 11476983971) (lf 837768495663366196) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 126451891093558) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099727) (lf 7010510422517748121612) (lf 122610245099727) (lf 122610245099727)) (node (lf 140204310257855) (lf 8191291205416773091360) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1187975) (lf 3391803) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 1144040758115811430) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 1022405085873045518) (lf 1695823) (lf 1695823)) (node (lf 62129454227497) (lf 7231979438893234110478) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456911) (lf 3457393) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 126456320278586) (lf 11879686289) (lf 11879686289)) (node (lf 1728707) (lf 1130522264061280282) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 8560009908611962896406) (lf 7449927727) (lf 7449927727))) (node (node (lf 14564139161) (lf 16107044871) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 9298185928430976794668) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384969) (lf 1022431477373730878) (lf 14564384969) (lf 14564384969)) (node (lf 16980549861) (lf 7969849208440028119066) (lf 16980549861) (lf 16980549861))) (node (node (lf 125905692598437) (lf 113258623778870) (lf 125905692598437) (lf 125905692598437)) (node (lf 1876165) (lf 1135009369001230394) (lf 1876165) (lf 1876165)) (node (lf 6510288977) (lf 5682263785514463297550) (lf 6510288977) (lf 6510288977)) (node (lf 3514795) (lf 936838887815741476) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 7231952435987167510576) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 1026933973798649934) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416071) (lf 9372026971011221946454) (lf 5436416071) (lf 5436416071)) (node (lf 1892579) (lf 5903651735997144842254) (lf 1892579) (lf 1892579))) (node (node (lf 9597722763) (lf 3342663) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 11543707692) (lf 61026184060967) (lf 61026184060967)) (node (lf 122609439662223) (lf 1022408384810631188) (lf 122609439662223) (lf 122609439662223)) (node (lf 909387) (lf 6789122476433113088020) (lf 909387) (lf 909387))) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 138552827412566) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1022408385884373028) (lf 1761367) (lf 1761367)) (node (lf 16175194321) (lf 828744798835245078) (lf 16175194321) (lf 16175194321))) (node (node (lf 6375858209) (lf 1008900883457245228) (lf 6375858209) (lf 6375858209)) (node (lf 4228341807) (lf 9298194936729743179822) (lf 4228341807) (lf 4228341807)) (node (lf 23354671194) (lf 1044959923018727518) (lf 23354671194) (lf 23354671194)) (node (lf 139654554501334) (lf 6789194540624220913696) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 106501) (lf 3178789) (lf 8191291214212866113584) (lf 106501)) (node (lf 15637749927) (lf 1026940570734198874) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 9372026978707803340900) (lf 14564335817) (lf 14564335817)) (node (lf 9003056068993060733092) (lf 7969714093854136991758) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11610988683) (lf 3391835) (lf 11610988683) (lf 11610988683)) (node (lf 131403384938639) (lf 12080037940) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078771784) (lf 1022413882503069718) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1859755) (lf 7674674278363839266836) (lf 1859755) (lf 1859755))) (node (node (lf 5838921751) (lf 12080685108) (lf 5838921751) (lf 5838921751)) (node (lf 31339772796967) (lf 131956697071716) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881943) (lf 1022431475763118118) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 8560181045397803286550) (lf 974931) (lf 974931))) (node (node (lf 6509830169) (lf 963865986695086126) (lf 6509830169) (lf 6509830169)) (node (lf 1564849) (lf 9298239976024551850036) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 5903651734897633214476) (lf 6376087631) (lf 6376087631)) (node (lf 139105000128748) (lf 999887084515196960) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1630343) (lf 3244337) (lf 8560262132181328658494) (lf 1630343)) (node (lf 11611234467) (lf 1035953267547095140) (lf 11611234467) (lf 11611234467)) (node (lf 14027415693) (lf 1022421578413490188) (lf 14027415693) (lf 14027415693)) (node (lf 8781695141208057757862) (lf 7674638246268285353998) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1140973581) (lf 3408231) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 15033172022) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16175079633) (lf 1022408385213284378) (lf 16175079633) (lf 16175079633)) (node (lf 1941733) (lf 7969687076654419230742) (lf 1941733) (lf 1941733))) (node (node (lf 3825475609) (lf 15033171973) (lf 3825475609) (lf 3825475609)) (node (lf 11511308765289750364184) (lf 8264952087519248678956) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1777753) (lf 1022425979412856888) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 8191093043734633545754) (lf 2056371) (lf 2056371))) (node (node (lf 1351717) (lf 981883683739484212) (lf 1351717) (lf 1351717)) (node (lf 55530236715075) (lf 139646433427510) (lf 55530236715075) (lf 55530236715075)) (node (lf 1008928926708973774) (lf 7674638245168773726220) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 2089185) (lf 8560289137286418513952) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1187973) (lf 3522875) (lf 1187973) (lf 1187973)) (node (lf 97318390292645) (lf 1144046255204073479) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784527) (lf 1022413881966198798) (lf 52232238784527) (lf 52232238784527)) (node (lf 108807751456828358694338600) (lf 8560145012202737745934) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14026940557) (lf 3391859) (lf 14026940557) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 139650460008506) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 1022407286104293408) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 8191093041535610290198) (lf 16175194343) (lf 16175194343))) (node (node (lf 120409073868947) (lf 983047) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 810743598491795502) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008925627905540248) (lf 1044959920871243838) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443547829) (lf 8191327230915257237530) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526037914533249156) (lf 131950321729590) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 8265105228598277226574) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738332016672) (lf 6789068429939049660430) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227913) (lf 8191210142822503530532) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 882802288551755824) (lf 1597573)) (node (lf 3288670247) (lf 113258758340686) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1026940569861783642) (lf 5973286981) (lf 5973286981)) (node (lf 57731139018789) (lf 7305604285601620901902) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403045515) (lf 3244369) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 11677384750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191291231262545068174) (lf 1022421578950361108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 614443) (lf 8191075026037589147668) (lf 614443) (lf 614443))) (node (node (lf 1243006692703223812) (lf 3441023) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93091568007182266614972436) (lf 126458467762266) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775721031) (lf 1022421580024102948) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175177937) (lf 8191183113528157863958) (lf 16175177937) (lf 16175177937))) (node (node (lf 4228079631) (lf 1035922479140667399) (lf 4228079631) (lf 4228079631)) (node (lf 69823216672815) (lf 1144009971320422446) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034767) (lf 7010402336126691033100) (lf 53332690034767) (lf 53332690034767)) (node (lf 13872496543863466033208) (lf 7969786161343779700768) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1155205) (lf 3162407) (lf 1044936275599523896) (lf 1155205)) (node (lf 12416589993) (lf 1080983766396960858) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 1144040757646000230) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563847118798918) (lf 6789140487533087719438) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3154255887) (lf 3539291) (lf 3154255887) (lf 3154255887)) (node (lf 8781442908838841073806) (lf 119858847760436) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461298454544) (lf 1022424877619511318) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9224444023323630321834) (lf 999880487445430292) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 963853893275631750) (lf 442375) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 131956831289446) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 1022418282294476848) (lf 122609976631495) (lf 122609976631495)) (node (lf 679987) (lf 8191327228716233981974) (lf 679987) (lf 679987))) (node (node (lf 15100813457) (lf 1035923580867362862) (lf 15100813457) (lf 15100813457)) (node (lf 1515681) (lf 981897974504865846) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 7010483400919983849484) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 7674701306558673305632) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 598021) (lf 3473717) (lf 8191327255104513048646) (lf 598021)) (node (lf 12550791339) (lf 1135032459349426276) (lf 12550791339) (lf 12550791339)) (node (lf 15906513037) (lf 1022435872064864268) (lf 15906513037) (lf 15906513037)) (node (lf 62129454243941) (lf 828740400788733966) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731789) (lf 3342697) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526737) (lf 983094) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 1022421579353014298) (lf 1728595) (lf 1728595)) (node (lf 1941677) (lf 6493974572352735019030) (lf 1941677) (lf 1941677))) (node (node (lf 10805780631) (lf 15301640197) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 9371783753541599313964) (lf 12416622745) (lf 12416622745)) (node (lf 66526426882121) (lf 1022439173552586808) (lf 66526426882121) (lf 66526426882121)) (node (lf 9224480056518695862450) (lf 7969786158045244817434) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88253503491431971867082756) (lf 1080962875541815348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459221259681832964) (lf 8412697184591615311930) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1144036915530088654) (lf 7674674273965792755724) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 1974497) (lf 8191147092427720228900) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1253521) (lf 3547567) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 1144052852743716988) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 1022424877082640398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789404873) (lf 8560262105793049591822) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674638256168252850316) (lf 3375481) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 125358150811726) (lf 3959873587) (lf 3959873587)) (node (lf 14564352149) (lf 1022418281220735008) (lf 14564352149) (lf 14564352149)) (node (lf 17114718439) (lf 7305658333195195957270) (lf 17114718439) (lf 17114718439))) (node (node (lf 119859250946194) (lf 16912449543) (lf 119859250946194) (lf 119859250946194)) (node (lf 1126002723126591642) (lf 8265069182209072152622) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6107586587) (lf 1044959921273897028) (lf 6107586587) (lf 6107586587)) (node (lf 8121147495) (lf 738678303845810208) (lf 8121147495) (lf 8121147495))) (node (node (lf 30239724216359) (lf 981886982274367546) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 981897976518230094) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101321425) (lf 5903633721598635327502) (lf 15101321425) (lf 15101321425)) (node (lf 3178765) (lf 792724797909237798) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p37002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9341c8836890bf0c7446988f110bd475e01f804305c2095414451d590a221ca47cc90509be23e2854d0a90e81474e10e8d3ca383470403651d180da470405951cf8dee19528e6c8f111a52996375863e8fef23f43fb806c897f12fc532806ca39723444828912a393058404542a98552084a40ec909103903e60b580f891ef244447b8740a18f22b4409c90b1025200640090c705b1471e1c28b5ca38b2d6c1c28b5ea387107c2b551c1a35a1fd2457c8af11fa46fe41781ba8b3b46fc2ce859f0b422fea8dfd1bf180a16bc60751bf8b6216d45fb51bd97fa16ec6044bf58b4a16a45fa51bb82c604f287dd0fb100146e648f91b7920a218a8dac90511f323e43a051b391fa22ba404c909101146c646d8872a35f22748d6c90b100143fe19e90fe81f303e404551ab870e0e144c751a981f6022a51cca39146e022a525ca491496022a8d3c4190ad61fe603687f91161299653287f6a34b108c0ac85f50ad613048d1c8af14cb23f444f483991fa20e2531ca6314ca022a8d0c0f1011506060b7808a82ff0604014817ea33f0bd4179808aa33b1bf4160519b86da465c2c24515844a077a286c50d0e9214528ccc7ad0e0a11343e887510b15465e43b887f117d46563d38395229945fe3c7917e914f241445351939196226a8c8c87f10ed463e16e82bca31b0b74160518b90ca236e47888daa21f1e9c1ca910e92331e9c17f839306d11ef648c886d0f461ef439c8368a313429c4865187a2561afa889c611222546163c286eb0f75460e07780cca3031ad43ac8590a2ff04dc1a3517d87ea18fa8bdc74b060e142c1f18034a2f30fbc2355177898a12828bac44308c545ce21a808aa2e315b4285506b8f5e41a41bf906b060e0c24899516f8ff201b2834c7af0d7a098c1329068a2db20bc433c8fd10cd45ae11e868e916722cc435c8c710d545a62708528a2bf15b48af51678c9a1a328a1c6e50f75239647286a0921f1b4c22691428fdb1fb448747f18fe224343da51658f5e097c1d2837ca2c7097c35f516187de118a227c44f114d457e275854ea2bb1d2c3ae850ea2b71ebc12f83ab0e0e0de43a987d0a2b3155c28751578de642aa3e0c7a30f8145563d7826502f20dfa8a9c083010e07028a8c6f10f81453e37d90d4a29b1e243df514b822205128a4c7710a1d451e27784f10069154e3d783a70fa115362a987510a99451637987a30f120e7c3de51438df61afa227c905123d112e227844b006945063d187850dd61ef2321c6110c8544fe30b870108121e5432d513d8886448a89dc237046218ca45ec6170c36084a3f7c7ef117944e62ba808aa26f244445b513388a644ca89ac0a702ee44ce2288034a26311242228034a13f427c45b512f806205f2896c8d9123d44ae30c861b006944a63c385bb0f75449e487891111d5449683888e8909f1b1c88a8711109e246c47451238dbe4352890c6e5223f1e8c3de511d8dae1afa88dc25f0581446630a86d921a9445e883891891b3241446c5115848e0b2c14e48e191c21a82889c3f50c8544463e191050539443e17f8368a21b0a8c34f847aa217030c09b81b2a213093417f83708f771e8c3dd510792362432428c8f110a1441642888f1124104fe06980d1005201fc09f510380aa084438190b4a20300fc87b812ca1ff0d6403688690ff3239c3fc50fd879a103219ac043046207240fb432b86561d2c19a50fb921620b287cc4f30b1943de087810d0ebd43d61808378a1e71d4c3ae854a8a5f14bc29a875ea1e343c47cb822f1f4543c6115822d1f5d43be8778fd5084a3f32877c42708463f42876c04102ce022a875c64d085e150a874c6170c9e1afa873c777065d43960e481f4a1c70cbc1958777047a1a32870c779065d437e02b83cf0886102a86ecfbd08363f120c1d0d50d7e1eb40c150db8dae1b4434550d99a12105c68550d7885210ac23150d58f5e096435f50d38e02110c35f454380aa150a868c055046a022a867c10b0259433608581670259432e12a86df2193111c35f50c7921621522a1c2150066103a29fc5430a7e1d7a862c057085e022a861c11909da05f2860c6170f561e443af50bf82160c9409650bd81761b7c14350bb87660ef47cd50b988721c8c34740bb807e02ea85ac231216942de1d883bb203942d602a81c9042942c615490b0a167015411a8215003a022a858c0550466085a446c9091119134e269808aa15f0dc40d9886f90de244441350ad872e030c0d750ab8f461e241d087c2a15323e44828870a11b13b43d685c52119429e48d886ca14b1e8c17f878906e242043de50a3888e42863d684ed0b15427e3f6891c8d131a242c950858f5a421284ec7af04b20df283bc60f0eda1b2c83b509b86020cca318c6150c61426627690978f5a111c2c8509582ea0dc2464d0711191424e09b81aca1230f9401a508f83da022a83ec7ad20f94236226858aa1171eb427985cf089a164a844c61507de18e2843c76b0d9a0e243da508589da1642841c7a30f7e1f0439686930f69420648e907f922221ba83ec4f3089a173c2c5507b85fa0da283cc6d50ec21ede3d487b6a0ef077431250758f521dc436d87b6a0e71e8c37982470f7a1a8448e88e192222382838c91b123141be3b887b6a0db1fbc491506b8b221d741bf50698b221a2627c84fb00691a1e34380890d11) (ReplayFast.packedGroup 6 0x102424e5269874a48a2933c44f0a51499622386d707de486c2fc8462a4c71974930c5570f35497e276850aa4bb445c3da525b8e06194a92cc1cd03e5495e1e6840aa4ab13b490d920907de10ec2bb81690a2522a63da918906d51d064548740a4a71bfc3c8842d0876194a928c6ff0f22196c32982370d21493e275850aa49b04f401480d2a49708dc108524987b221f4036524794ca1282922c90924871e6c920c8a111fd48fe27683e90a1548f61a4832ca477027c0655239822248de0b0813ca46b090c34552338eca19843ce523184b20dfa917c2430d1d48b6359837ca457059c096522984be0de2913c2fd06d5489604f80d2a4131b5c9045223a1ee04b2910c7f510b60b5a90fc1f106594876117822111f9486e276921987de142a90bc3ef09d615b43ba850aa42b130c909c44322c31b5c8b05211813e0332907c4c308861272906c2fd06e1482e36b877524130fbc3185207889a162a8f8c0f101a1477e07d81c0a3a314cc2bb51a5847207ea8cdc2410d1545f617782eb011545ee088813ca29b1fd442d82d8a22b170c279858aa223156c3cd5109849a0dc2882c2410d1d440607780d0a187091c46e449f8d62127a85fc3cd081d42ee330879aa15f0c248bd50a5806e474284ac7a7233541ee3d19110a0db1e9c8574a6580a2481a427c2cb109d246e0b291008d131eb43444911873a4412485c0e7234924263c5917c920b1e9c84a4903872a429247ec61120d923ee3d191f091eb1e9c83d48f18c222992477c6d323bd0aa602a82a881f308fc07c451580761452473c6e9222904fe029813e91cb0e4488448e38f46453246fc3bf217523560b390be919f0264861436d8f4e0db2310c60f0c4118fe308863e83c300ec0f041e38076078a0efc03b03bd0f7601e83dc87b300f41ec43db807a0f6a058c037016102b601b80ac815f00dc05740b3806e02ca09cc04b0271048601c8120818b01240624207809a081a104c04d041108160268204824700e409143df807a0f7a105c04d0415047e01c811e87f3013c1fc43fb809e0fea1fbc04f07ed0ff602783fc8f7f1e8c3df46418c221902424c9111091232e48888ce8ff7246c3fd48a192362352443c8e7110d20ee473883a900b239c402485991ce2162449c8e71141224647388928fcf23f43f3488591fa2212421c8fd1085208647e8820902b23f440a487f91fa2242426c87f109920ae43f882a9153232c4544829919620a246ec8f111c9234647888ee838f24140e348c7920a240a42ec90510b9222e48288d090fb21f444548b590fa237a452c87d1169225e43e88a4910721f444b487b918e237243cc8c710f5216e463885a908b231c422483d918e20f23f2c90b0fc920fe4858882906b242c43c47e392121f8a3fec909107d1d0647d87408ff723d43a046a191c61a820e3c835038d01b63fe806c8feb1fec03647f38fea01b23f5c7f300d9005e3f580168fd31fa400b47e78fce005a3f2c7e5002d21de43b887f124a1f0a45bc5b9073605d41b5873f0f460db434f87390d321f0c48e8911116e16128a8c7a322a10da63d3836886e31e9c1b8436b8f4e0daa1b7c7a706dd1f0e3d187c28b0b1e942c246238c1e188a312c60f0c4947ee02b91faa3fb015c8fe51bb80a646ea8c1c0512305473e30b91cea3db13148f651078da2441a8ccc5d32331440e1189102a0df1ea4837513b8c2a44ea87ec05721f9452e029914aa2531bc489450f98f5a43e287ac7af21e9439611890e4a19b010486650eb846e43aa867c041219d42e612190b884230154108421380aa084a10ac0550429086602a8218881f015c207440d80ae1032205c0570815104602b84108fa31eac3e8421780aa085a0fac04303e9163e3d6858e8b1b1eb42c643818f5e0e022c9c7ad0b25162e3d6858a8b231eb42c841d58c3607521e9c61907a504b6020812c819f014406740d380a2034a32dc6170cb505060298140828b014c0a2414380a6050a068c05101a1032e02880ca819b0144066413d80a604f2319c6150c6518de30a86368cb3185c32c46578c2e195a32ac6170ca9194e30b865283e7010c0f941fb808607ea0fbc04303ed07e602181f886f31ebc1bc437b8f5e0dea1bec7af06f90dfe3d7837ea10f1e8484346358c2a18d231cc6150c7147e602891f8984b1e846124025808600928ebc6d323ad46063d69180917b015445e47e38fc6005a903c0cb0142481605186bea4071adc13282630ebe13d627a84f70069480635b86b5015244aa8ffcfff20260cf4783506d8dd6190244dc7a30de211ec3e1906d113547e6078848523f147f624091fb879e10328fcc0a3019947de0288055057d441637985c1018642ac88282a2a3eb1b2c0ee8272983716b42dc8c1a984b1e943d18c24a3e7015c2a651f18dde1e143e14b978de61bac5cb51ef89d614428f6c6fb23d7110c25151e989da1d7a7c3cf871d3e0c647d6402580e600940fb504d9cea414423a904ca3cf0084011817c8fe31e843f851e5a0e223328f1c399072227ea8f0c6110dde1e348f051dd873247728f0c2030c81477e178828ea3bb1bcc3dec7a10f79476e3b486c90f6b1e843da4863826e24144318342909723c44255107807e011426b846ca0f7093483d47bd8f6a441c3de489991e22262436c5b10f751fc63f8886ca3b314c43af48d38f4e)) (q (ReplayFast.packedGroup 6 0x11420c8fbd079a015c2138fc50826340c682845508b6131c205840d0f2a18ec322864d0d7e3e3c9b99371038607147c0862f03ea07dc12d8779033213ac01a875f022e3d2a9b9c26904da3e0431781cb03e92e4e5bf8ee5083e3eec20c8fbd079a015c2118fbf084e3f149a784131a0634148b98237047a090c1208f8f1f023e9c7cd81c5067a117422a845b1b7e09b45c98e310916103432293730d7d2e4e032806b052a023c5c98204a6bf041408f4b7f88323ef402b841f1f76108c7df84271f8a4d3c032841316fe43f4237848b1c6211742638dbf22e6023c11b823d04823e3c7c08f9b052a09b49a6935f01592dfe2118fbf08323ef42138fc50c7619143268f8f16fe130c26c84191f7a107c7dd805708463efc2138fc5269e340c6829173047a090422e845508b63e047cd8dbf0d7e071413693711c624dce05080cca6e301940358295011e081c5c9c0ad108346b44204b7f88323ef42138fc50c92191420984231f7e107c7dd83cd26ce1f447e185e300ae4d3c5bf8b9322e61a0422d936da0de1f825c9c423098e3efa5bfc4191f7a109c7e286490c8a104c2118fbf083e3eec1e693670fa219347c78fc300ae4d3c9b680f101fa38c41618f9b052a2dfc2e08b92a6db45cc34084dca6cf121c2a2840aa69f104c042934f1f82109c2118fc51f7e4d9c9ab536b9f86069c7185367a69e3f0420f8fbb08463efc209807f084e3f1420c8fbd079a4d9c9b5848709163f0c718936d26df069c772536da69e3f0420c8fbd084e3f149b6864d1f1e107c7dd862f1f02071430e816102ba3e9c74d831926b14db69a78fc1083e3eec20984191f7a43f42118fbf084e3f1404284c507de1a2a9b5c40d0cfa13729b4c11502894d9e9a78fc1083e3eec20c8fbd08463efc2138fc5010a104c9b3936909860f3494a840aa6d318ac26b8690a6cf4d3c7e0841f1f7610647de83cd08463efc209815d0a02130c205840d0f2a17fc2a75365814a05f29acc06900d6078c9b18122a69f4d642b8934f1f7e10747dd84171f7a42fc2128fc50c9a3e3c0b18ee502d23a6c081816f1f4e0214034806b08261a4430e862f1f020c640e2812103c64d8e41e8818a6b305bc7d381631dca15c49a78fbf083a3eec20b8fbd217e10947e2864d1f1e0cf49ac87010c761014281864902d23a6c081807100f20214034806b1a06341433e84fd08861b443af84690d7e074c04d8035060a07dc7c0811f038a20443fe8208a6c3017c02e87e3038a08547c7535fa35a202a9a7d35902c63b940b48e9b02064d3c7e290dd0842122c7dd935d9c624d6e74d806900ca11746df808f023e4c14057534fa6b2058c772808508261c8c34886d707de1dd431c8fbb269e10547188fbd090e069c7e153598ae201fc20993551f7e4d647dd84211f8a15d49a853598ae24d547df841324ae437404283ef26af1c8c34853558826105c20e8fbd24ae3eea9a9c30500694d4639184dca69f104c262848b1f7a437420a86910c5e3eea9a6c08f01894d2e032806b04de0b429a4c19d1dc94d1e04b80eb01994d1688f9343a1020da29a0c23903ed4cfe2259312a2e701148b9533d918e1e7299dc779228e144299cc7650efa1e7448388ff239a41c43108693223d4cde3fd88fea66b472c31053338e720da2998c0db01b23e72997c0e701ba38aa25bc4b700ca12f2996c4231b1d4cae6c18d390c7a365233dc7f510f619ea994c4f50a9d4c9e3c29141225a23c2992c7530eba153a991c24d053d42fe21490bea643231c48f531f838a077a98ec27d03e94c6e022803f08cd4c6604181c0a62f057c0a1531581da0342989c7010d7d4c4604c817ca61f027c0be530d8de61f0a985c1991c614c261c0830902894c1e114916ea60b201440b530384be0e02980c77d0f7d4bfe0888140a5fb0bec1a152fb848e4ac297cc7790ebd41ee379907aa5ef075c31152f58e024bce3ca84090ca54bc621d8690a5df07743b68622a5db0e8447152eb8d3e0dc2974c3a30f7d4b961d192e4a5cf0e1447a52e58de61f023f4c8790fd14b8e3bf91b4a5c30e5c1268904a5bf0e1456352dd84aa0b0296dc2550d7d4b6638383ab0fa1480e180920321e94b5e21f86f508fd4b5630e83daa5a7112c35f521f8eee487a968c7950ebd4b3e261844324d71c0493552cd8eee18c2965c09700694a2e383928aa56b0e9495a52c98de242aa5d2c2ff17494b1e0ae813ca58b0c041bf52c383e218ca960d12d23c1462e3c6820323c2462c1a052bf86020dea861c6f521854af6132837ca577197432a52b9817a0b0295bc2c725614ad612f90f4a567231c3cf52b181861bd414f52af830a062479652ad826e156c79652ab828a452c089837aa5530bfc8bf52a7879a1442952c7410a514a8e19e879e974b0bec5d252a18d7a0a2a8b4c1370f1e45a294fc43f01861bd423d529d87260bfc1b5529b82c6050a94cc0f308cd4a5e04080850381461e0bc817706ea461a94ac4eb0a1d4a4e1f1850aa5230c04197522da45a1f42947c3b70fa14a360af813ca5170ea43e8528990261fca943c1f10db218e2942c3a724ed1b6e36d87b6a5071c2435f52818a1e0cbc2ab83490f3d49fe276909902f242ba93ec25906f149ee180875ea4f30284069527784b243d293ac26324e709948a35271813602ea937c1e7050d49b6223858aa4d7) (q (ReplayFast.packedGroup 6 0x105420e8fc51f7a3efc1208727218a00fc07f84dd0912122c240846b0d56436c36f864d058a0bda07fc05d1f7610747df8b7f0c0a3f0202ec0131f364d3c022805d1f7e105c2128fbd1f8a0904862405d808a004c7cd8b7f1f824d3c209805d0482022c02980511dca38c42828b931d35017686e80131f36104c022934f00ae022c11c8f8104663e3c0e2823f1f4e01746df8fc516fe3f04034806500d6141474d831926b2048c3318811102e1ff44028207015e0a44046808f1c62009624580ce802703fc7de84171f7e004c6df8415004903fe0098dbf16fe3f0407f8fbf03864d54299853b268e4dac77241d3860a0d820e1cd051a062dfc7e080ff1f7e10747dd84fd0a06004c6df805d038615b485f86490ebe19141e68057078a3f0c01f8d031a0a116423084a30d7e025c0e98035022e044c9a48f4a878b2dfc2fd8fc083872dfc7e0934f082647445bf8fc101fe3efc0098dbf00ba00fc9a784131f8617940e18243218a15dc075840923da48ba0e1c0ff1f7e004c6df8fa708de2dfc7e0805d269e104c2bb85170a7610247728b7f1f8210747dd85051d36040c034806508260fbc343868d0e1608dc25e8f8f113e0cf4410813881ff004c6df8b7f1f824d3c209845f01fe121c244848b23da130c2bb85390fa24db207fc0131b7e017407b8b7f1f82104c07f856d26a103fe9a78b7f1f82104c02fc6050aed01767e2842508423efc012c45d1f75004e02f805d1f02010c163934f0826004c01780230202009411e808b01fe38c40788fbf083a3eec317937b04d207d207fc0230826010c9a7823d0116040405580bd01fe070c7de841526b63eea0e1cb7f1f824d3c20981c3078914c608b875e878b008c021823d011600c426740258026040402f805d1f02010c5bf8fc1269e104c7e290dd084a10847df8fbb26ba00a401180f10916033c045925721fa1c0c10685390ca9004e02f805d1f022dfc7e0841300263f1486e842508423efc7dd8025010208c41e28e310916495c87e856d0a72473c26e43c59f1e3f142108fbb21ba017c74d934f00d20194209808f03860a5492b846f018a20340a088151dca0786081811e804b43747e284211f7610947df805700864d3c20980250115070e5bf8fc10a6614ec9b78fc2804b03c47188e9b16fe3f0420984c726b6495c081853b1dc9004e02e8f8100862dfc7e0934f082608f400987750a061de43468fbb004a07ec0fb83350c761074045826903863e3c7df80f126e1004e02e8f81047a017c74d8b7f1f824d3c034806500d6104c6818d0500263ef420b84151f7e3eec27e862f03c21d7c0e681f703ea0c34190826902463e9c40b881910b221ac16c83c506b50786348868d0f2a135c2bb401380be2dfc7e080130ea2192429c90bf0a25004e02e8f81047a4d3c02190c500be004c18685311f7610747df80f11c6207844208291052a08447c744cf8816133c2bb4841861a017c74d80691f624d2c091881510ad14c602b823d1d36010c5bf8fc100d201946818d0509fa18bc1e6875f0246073440b81f5006a2014134808d0159004e02e8f81047a2dfc7e08d031a0a004c7dd84fd0c5e1d7c1eec1cd03ed004e02e8f81047a4d3c02190c500be3a6c20e8fbf01e238c40f081f703e609a430e808f00d201940568803102a221408f801307b90786047805d1f022dfc7e0806500d6104c6818d050066070c0e481cd1f1e1d7c14a8531081e18ec0578841040d017e02e8f8100862dfc7e0934f00ca104c6818d0500be3d2c048850509fe141c7dd8421082a10747e28fbd1f7e02bc11e80571006022c44281e10c920ca43af8515864604b2194c23d005e43dc19484d18c5a07da1ebc23104210f1638584130ce63f1411e82d38c5e1a4202fc05d00be3e020f0d3610c3a0f741e2840d09a21a3a02fc043058e23541e1405da6f23eec9b9826d05a64d8c74d9377046e3e3c0e2806500d602cc40187ff107214540f0830d07ae4d3c02f805d025a433c08087e301223d2a9bcd3631d362dfc2828fc0a6ef01045bf8fc1269e43147de84150a0a3eea9bac06900ca01ac0ef883d1032201c090800b01592e4e081935a802301a4032800d00222e4a9b1d373269e09b49b1806926ee205c9ba5371a6e238c29bbc06526f14d8e034806b046e090c7c78fa7038a0c64091936303bd4dce13680651f8a43749b9880301654dce5bf8fc108423eec2828e9b269e01a440a811f0202040c772853b02810b4e13682d31f8a437421284211f7e3eec0788e31011e2dfc7e084130a0a4dcc74d81031dca14ec263925685a74ddc7dd841d1f7e03c4718808f04da0194169937f9072200c05642d381024ddc7dd841d1f7e03c471882d3002210547de826d00d6104c0f0861d26c218ec32693711f1d4d86040868c85a7023c20a8fbd04da019403580ad1006201c3ff883910b60b4c0f081c3002a07147c7864d26c10b4e20a8fbd00ca017c02e806b082618741eb87e3038607147c7864d04261a2c148870b05a54df6324868ca6ef09b49bb800b26f72dfc7e0806900ca141474d811f102e4de640280b2a6ef02041368b7f1f824d3c03480650a0a3a6c0568803102a4dd6091830d06320d847d3537396fe3f0403480650a0a3a6c5c9c0ad260a047a5bfc4231f7e2e4c07b8dbf01e238c407e8f9b01022dfc772841f1f76) (ReplayFast.packedGroup 6 0x1c3a904c07f0279154e382855290db0d9c55a85d124d911969c98367a4122aa41b38465211a2a9a232c367273e482455487dd15661b949f7844310da2a943c3851d08ca2ab430b870122462a048438a9d06022ac49189215155548c63ee8ab30d8a41e49de923c88cb1b949048aa90fba2acc9cf83670d8a21b4552851d123e231c49091cd0f0e130c2218579126224cc9ca92310a161194278931124e521b626184430b9221b493588cd155a41c49f353ef8dca4824554890d20e21474552939f06ce24548e6886ca7db10243ca854aa7cf16e48c2486d8b921f7455986c520f2110c26184eb0ada49ac2858aad07aa0fbc9d28aaa8a3b1e1c4364367a4122aa43ee8ab30d8a1b9455185c10a3a2ac43ee8ab320f21df43dd891d0fda1ed483c83669abb161c835451d9546357428e53cb8fee46fa6aed209155217ec9048aa90fba2acc362939f0b821b942858ab10efa1eec49091cd27e2357228ed20915521f7455986c5273e2a8c2e0851d155a1e148c28921123e473446393952462142a9cad0790aae2ac4333879aa463357432f93949abb0f5483c8621272914769048aa90fba2acc362939f154617043d1907927962a943c39129123e247446387ed0f6a4f9c3a98a9f15624fb4287850b27de2a7417d9231069a4334867879f1aba05748da851d1e3d4fbe36293ef27e319b49ca53efa0f248f49ca53eda0f2247c46385570f364fae32e866d24162aaa9f3d20915521f7455986c515461b949cf93cb154a44a448f88c7124223443c386170f5e1d7c54f8301060e0c2454e93e70aae2ac41a692f2a7cf143c285812d010e02140b292570422183432c84a90cba1c3a9e5c6170f5e1e543af8301061215b42a7850f02ba04b29cfd39f27d6166c3a4874324122aa43ee8ab30eea2ac4555866d27ce1704551908d154e16c4552856d0a960fc420493caa7cf1b1483c88d711b6232c3f6890727cd4fae9048aa90fba2acc36286e520f24e7c3dd8921123e24748e688c70fda4f9e9f387b4a7d319b43cd53e7a0f21de43ba8ab1153a2aac336879d27cb0c543115209a41241d455953e38ede1eda869c61721a54f861ea8620a7bf247c463879aa6a7095c12d9352a7bb4644492911ea1131dd484453dba75a188a9ecc6f715594f5e2e1926ca5e741e43cf46e1a23e45043df86e10de22ab42d28aa3154a4f5c39192f2a7af45043df8aad0b3616942d08aa5154e113493553d581c20b4405691ad10a94f4e9d6879aa7a3447c34c8368a79f1e749e6c8c711d94f2e4788aaca793473431153c7a642447a9e2c24906d14f0e1638710a0f341e455853c18cba482a9dfc7db155d41e63b18ab30eca41e4555538f8dca1df4336938f223d4e4e3eb8ab486cf24743f69137123e1e84498893309be1d7427584ed154a2a9c3c385bb087e16140b99231153a49cc550939306ce4ea48da860f155549ce3ae937724e60dfa918c385210e2a849188a80a77b19b455853bb898645d2849c3a1212548f6490891f239a231c311879d03ae48f29d4c77927514ee63a9832ca7474e8c49053b78eea499693290a2a75f18bc288539783e21b6414352098bc248249d7859515622a749cb866d27414eae46588eaa7431df455384ed088e162c2cd8a9f25da0d3499ed33d123d4e5e555877507de2a9c9d084ed24aa144c2b89396a4131b14372877915621df43b18595154e13b4223858b0b361eec490891f11a2231c9d5865d0cda482455553b58cda188c9d6879ca76713ac2bb53b18cda18829d7c7630ed62dda9d6c8cb12014eae38785ef0f354bde8e692f6a75307c436c9088a74f0a3c14581e704b600d29d2c65f0c414e8e4688710a7432aac90d8aa6a73f1e2454f539da0e21eea9cdc76b070a1ed29ccd1250f754e5e55390cf2131428622690a0a72b0fbc555539395420e1c540539187de144a961c6d92585480e3d79202a71f44943875329805e00a409d9328a71b0c640ef50df881e102c86f9312a7170454089875ea713025c07580bb268e032c9c3c4430e1220829c2c0dd015e200c43f847507ed4e0e38182bca70300bc946537ba6d61faa9bcc103024111b623686a908c94dde183826306fd4dce090835526e321ac40c480d882a0f1c08f880d07b14dbe31e8206a6db18f410383fd1106211a9b5c7fd040a0a440655363806e038c3f5535d890a116c35f535b8c8a126420653598c9214e4207535581be00dc0258103269f1fcc9a5c813023d4d2635586bd08d14b6e035806700c622be4578564904b220c41244a5878e0f6224fc49f094947ae027804b1e69437637f87d0a1b71a3c7dec0850aed2e4e03f857696ff03dc26e48d58e0a47aa42cc7430ea2143a420c6a30d6211a2410c6df25b5203643e881a8e3b05b42bb44fd8112020426e44bd822246ea240c41b0fed117e35486bd050d115e1ae83c2878b115c22f86be8387089c01d804b029a45ba07fc1550206148c09c405d89fa140c3af401388262dfc7e080131f36017404080fd1f7e10747dd84251f8a105c7de80ff038603d4234856d21bd070e313871d0d2103fe0098f9b00ba03f47df84171f7a2dfc7e0934f082647440098f9b00ba03f47df80ef1c62105c7de8b7f1f823f0c07f93550a764dba07fc0131f36017407e80f501de110c25186a308d101760098f9b269e104c02e8fbb0842)))) (q (q (ReplayFast.packedGroup 6 0x3c1ca528f58a98b10dc3038576a987003c05754c1813242f2a5fc04f09010c9e00d802301150c8619383210ebd52f620b847309714dc69b88122a9774e2ca4854b9886e121c299840aa96f013c1e39248a96b0c840fb54b38e021952a58c15126bd027604d809d0d7d52be29b94a4800b00e40dd882d105e204c3fb8005023d500e1189402a95b02140a1534f80724d3aa55c03902aa108c9a754a995da2b0c1c28b3a87f30f1c31e83f8a94f023c05654a582c64bfaa51c0eb0175528601f80f30115121624284910d7d527e38287d0a8d3127c221849d10821c24a3444938926126435f549d854e0abc35f549b820a2032a4cc41311021292a4bc105292b0c640905493885e19348fd42d3886a0b4a316c62d066952460b1853702811fd63fa948f90d60d52a46c1052917055408f90c70ac9522624b840aa90f08740e281e2a90b125c9084891912245bc00083f6a9071374368846aa903028415380cea8ff10a424b9256a8fb0aac109802b019d51ee21c92d50d1551e601e841f22dd235e2918cce9197188c46588d6a8ef037c0595475813e44aaa10d421165151ce68e8d1b1aa60c6c64d547181b2320aa37c70d1a15517618b81530241474ea2e91d31a5151b618d931ea8d703aca34c0970195519e021803f0519518635b875b0c2a186c3a3828b050e504ca304869a2de1e64434835aa8cb037c04880aca8c7185430d9340a8c30cbc0fb4d1d9a3a327418a8c949a3b0c5c18c8d1ca8bf34bc18b8c96a8bb08a41118d16a8af515c3f9545b81be039c62e545998522cbaa2bc8130245515643c87f4a8a71b743a387b6864b0c946165451812e033aa27d44f1aa2087c69e544f845a088c695493b885a24eaa26c29519194e3e361938ea857185430b942aa89704b4287542ba85650eca24c6670cda2cd2a0dd0cf00e2504aa05c15d281530b630a861b283530a630a8617165619845944c279852309c3368c2c985319843338c28a88f122c20654458c3e341aa21c88710455106027804b198150fe072914ca87b1d3c3ac86170c3215442a78487081950ee30a861728732cfc3308b36a86f185c30d8214a86b17cc2f88d88a867185430d823d03ed50c624793469277185c30c8533081d24de49b893b011524c64988933011550be19e8caea8270104a09542d9a5232ac18c8d62a857185430b942996722d1c32f8b40a84f10dc5c984dca84b01b443e83dea847185430b8ac7158a197c56154219656197c596541d82de022c11f941ca83f0cd415e541d84760a225fbc5c117ed506e11d81f6a37b1ee42ce91bca83333fc67b83191925505e6c28d910a46332aa0ac1fd057d504e08580992255504607e84dca81f1b943be911ea5871ddc9615167885e459a3fcc7f90ac922ce1ac88b30acd503636c8630a81704240965409902604828b3c23722cd152622684a28a8315042a4875ea80f08d410a5405821205740a05403839207caa00c0f501754ffe14d8ffea7fb0c1c1318378a497196c9258652a7f718e411e8630803f007c84c53f98dbe0a329fbc1792579007e00f83010eba1d2c93f83e30a264ec60b490ce9fe31d949d84de59bca3fc41369026a53303ec94c53f58da2136c9f5c0f308d14efe39483c28dc303b491d4367a77e2acc3708367155e4fac8518aa6a7d716549f553f3888e163a9f8c4e10b094ace959891ea7d71f7c55453c98f12447a935c443098a49aa9ced39d11fd4ef63ba92188dc34ef455a87af27d62a94370830125e62ab43c2859b230a0d9c55787db15662ac49798aad0ef213ac83c93a1155618541f7852f0a154e86364866124794bce30b879525f11b869de8ab506ce2abc83c8a9d0fb61f7c5598aa915624bcc3a1874b0eea2aac370891d0fda421c54085950da2096417893a1050e19743308335239e2ab2370c367155e1f6c55986c9277a2ad4558877d0fbe2aa49f58aa50b3641e48c287bb0dc22ab4378838f154649f497a8a810cba421c0ee93c912294bce9f58aa509d64ef455a859b27e21df41b38aaf20f2247c48e885d118e1fb48438a810da20964178828703ae2a7c17d834d063e4bcc8acc11d22b14be627592f8a7df49743dd53bf86ce4efa00bc87d002d4fae9f583670fbe2aba484c61112114fae28b8367155e4fac3ea85d8a7d7145c9de85dd089a0d9c55786fb156a1e1c554859b1562156c9f593f1098a4fba9f8d2ed153d4fbe1b38aaf0da22ac43ed8ab320f2247c48e88c70fda4bcc3cd83490cba1cac17982f11502421c54e830121ea1de4196920b04c607d29f5c367155e24c449987af21321b448c353bd86ce4e7e3ea8aaea0d3069471744658eba41a21b3c465277a2a9c2798aa50ea21d741b38ab5126224cc1d3939f20d3161c8348380a73f41e43e890dd0e0a2ab43eb8ab115461e2c9cf8aa8a7cf18fc3cd83f10aae152a232c465154e4ef61b38ab50fa61f5c559859515514e5620492f527da155432d91bb046e481e017821090db17443e8446588ca21b454f878f154911964368465240e4e545548367156a174c55184af0dce2a9483c8ab10ab649145568617088e448c54086c727d61e6c9e6870ea73f156c922539586ce2ad43e5920795624e549038aa2a72b1194554886d154a156c1b38ab520f249145568791074e4372922c6e70c22199c922539382c2050a918c91511a2) (ReplayFast.packedGroup 6 0x1fc06a87f7100622b43178f99294203b46e98e53294e09a40f981f5060a439a456c0290046006c0178d411a8653b427a832106c121f600d90c5104b05b47cc862f885e00c40c890270a665224a8340259a863504060902103a6407c758802f204a18bc30e882503e622bc80990e30c5218742178149009600e40358101005200c46a08d4307be220441f887d103a22b43f9881b26f2009413d90df0a2e04e41a68566804b374c14580e301ae095481180251ca5438e0a4804b007201ac06a9424915f00bc0f9861d0292012c01c806b284a10bc00d80311a82350c06a90c502d63e6406f80e701b2374c8118e5304f64d6c1e248258c5e18747588d431a82030481081d3203e05241869379102e221c1ef462f818240842178eb10292012c097803900d6040401781f7061a0c149bc8811102e20743fe916f01aa18bc871832f0c7619343a48fff23fe046c09c820b0a4202fca7990268c5f006c06a90c5005e07dc21780311a82350c0b58f990d1a039c06c86492046394c190848b09ee102a268c0290046006c017933a83a710bc0148023003600bc317914703ee0c143bc937d0ebd030675880290046006c017834b03a64094060901f0c5e451ca8181f68653038c81140c18a460524025803900d600a401783c704024de418681f70c3a0f6c440883f111a03043f942018a46012c03580291022205c446916f01830fdc06a846f018253aa0e9c34b04023ac4017843b03a6407c41284d1065207da412c12f0046006c01780d5011605bc0b6901323fe3e6419d821101b2535a268c61d078e0524025803900d601b443e83da8697106420a902503a6407a100ceb10292012c01c806b0402409421d81d3203e0f1c1a58525204e2094036887d25aa00bc26881f6904b00a4011801b01aa022c0b68f9901ce03648118e53091e0332316d49b1eb10d2e1e3843b009601ac0808023003604e41a5881f104618ec41f916f01aa022c0b68f9901ce408c391947a89a33ac4100832920490d2e09c882507f50ca6182843b1a861de419794ed25e61a320e9c02f0c5e07dc18281d321c108060a48101005e03fc40f88130402407c31781f7061a0482100c0ff103e204c0a488af26f2187418681f680d700bc10d806b0c5a3c1c1009013044e08bc7ed902909a210bc21d84352042409480f83291d6253c4186834b03ee187445743298402404c1179029044e3f6c1108fff043600bc6a08d43065113461009013045e40a41138fdb04423ffc10d802f1a82350c2688329a9fa0ca2457c3c701fe510c1ed465182da5282268c20109a2192e18290e089a3008c00d802f0052451c7588201202608bc81482271fb608847ff821b03ee13443178511042a53341009013044e3f6c11790290c5e407c30e8023003600bc014914704423ffc0358d411a8618ec326864b20421d7c1e3811707b63d64440887d111a206c1fd94b10a2e1c747cc46478c8e084c37e868e840322bc81482291fb600bc10d8201241607da100c21b005e22bc81482231ffe08541148fdb0046006c014914700d6019c0808d411a860c34182877902520c8497990c11d62194409090211022205c40d8887114a0804812816f299a15dc21984a5203d08063168f0700d6019c29182010aca11bc2f085ab0bba409a457c023003600bc0149147043600c46a08d4329f63ac44579021085e53dc7ff821d1fb653fc3bc83210c924d649d7868ca9ff53e40fb84d1275d53ee09494fa915f18b4783821b29fe0c34a7c90250a46086c035806700c653e4812836102d63e642f888aea9ff04743168f0700d6019c10d81010052048440894ff203e074c812820108de54141b0807f02d603347cc9507a9be394aa82c023003600bc01491472a071de428741d3886a350c0b794ed0a0653e40e9833325e65406317868ca9ff18b4a788f06a9fb192c10a54f180ce4de440b888729e153ee0b38360a9f305bc1b054f78c9a0852a7ac5f50bd6408c813842b090e102aa79d4851ca553c603584a4a9df10bc20754ed82de10eca74d4cd0aed539624b80cca81307cca0681f68c5b086c316901302c250241b054d98046006c21891a88c5b086c0178d411a860884113822f1ffe3f6c81482150c964e2c3bc862ca8130584a7281151a82350ca048fff043a3f6c1908795028550260888f59043600bc10894091f32537c0c494d7a9b2394aa04c1610212535c81494e50c9a408431d830d1d6201ac0338101005242dca7480ed019a050c237851707fa502444754e982223d640cf8e52a9af04447ac81151a82350c114822f1fb6404ca6b8320a9cb086c01794e52052088ca7054e5861a0424758806b00ce086c0808d411a8653a49c5877729ca1a32a75c0cd1ca553a608481111eb2044c3a1832f29af535ca73c3bf1f31535e0b0818b29ae151c81354e5885e10d4810901f0242205c44384a4a9c70454017938b06421342100c21b103a2234080802f0a4604e41fe863b0402538610a8ffea9bf06340c38f0702223d62a61c7992985537604880aea9b71e4c2ea949ea9870efc809489d913e227443f91ad2986105c1fb54d9856a4072a6bc18502863c1aa6ac16f21a15336a6685fb204d534e41681baa9a335046a1818d299f4e2472954cd8ada1824a638f98a997042c04c90a302f9531e0c58191298d53260848140a98f)) (q (ReplayFast.packedGroup 6 0x50c481344cf899e021c2529021004a40a41429025084e00bc218901f078e526444691c3267722bc1fd51c380523ac407f8285204a0094814842721ce04447ac84a520420f1c8e18dd301aa147c81394311ca603647cc93198c0207028e1c0d501ae4d7c7298811019a2234237848f07ee147c81344cf9a82350c3169022894b03548738029099e04ec193842b07fe408c06684a4899f03fc7588101023e0354873802520520a14812842701fe008c00d803110362294267901f0852022c0b0815f20263e643cc94f50ad5133e06a90e702223d640129029050a40942138eb10062470c7cc84cf01b2408c72992d58856122c20551c39036229440b8887112600c48739167204e03540129029050a409421380ff02be0c9c215902301c603742f48dd31ca6470c9a383df08de19b425b51678a8a14ca873c02520520a14812842701fe3ac4035810100623c1c025934f21ce145c2908523204e4084299c5330856408c07180dd1ba6394c24b9346a1cf047c40d88a5084e431c2b287990372539c80950c7823e431c2b34883910601b2871d01d0676404a862d1ff067e42da457c63b0c7a5382412d4c30ad120766a08d430c5b038c316480d856a48ea299c40b090e522481184a581ba394a142c2851f321294810842d006214cc205880d2a0d14ce29d85331e0e0644813480d9f32125c81381911e0e14eca6344a581fe00948148eb100d60404027841b094a408c21b880d1e0e058c19380d5269d20361428f99094a408c328c0290322537c8138e530c57123c07880cc894b3ac407f82851f32009481480e7007201aca5f882f050a3e6407380ff0be606ea142c023003605b41428f07094a409c2fe862b011603b472981a507724072315c16d263112962529021050a3c1c025802520520804811842502da03fc758803900d635046a1852508e618ac219901f078e0fdc446862f8fd64d8c316c0dd21cd18ae011801b011603b40d38e52894b0a14783816d0046006c216808b01da394c25281a7204d1296216816d0a6617f42bb428582da008c00d81111eb20a14810842d0a76022c07685771ca617f40d09026850b04447ac8025205205b407f8eb1007201ac011801b050a407c21994a10116374c06a8091065352fc40180ae850b04443164201886e18ba0b5c42d0c8d03fe758815320260544a7340259d62008c01280ff02a205547cc8285204903fe0128023003603fc812843b050a3e640b5808b01d6541a0b5c023050a058c78394d11f3103fe01290e31d6201ac080801b023e204440b87fd110e080407f901f083e51e425283df07b2408430e8015085e43148b3868d1ffe18ec1038209052205ac7cc80d901ce394c811848b28a105ae0af816b23fd0806035810101aa03dca55902281ff040408f881b114a438c035802308ba408ca55842301ba17bc06a80e71ca615948b98f990a2e057c78385210a46409ca3f9020804b3ac48718dd3004a080481281550652040408f881700d600c4328880d01fe4d3ca5594790832408c80f90210c56102c262869081ff0c9c812815501be038c06b8f99204603fc729432980d60404209843906524d3a406c5171ba604047588025040240940aa811f102220743a587490e86008c00d8651064e04ec9948f07023604e42a8802f290a53dc72991ff29be05ac7cc46518202055408f881721c601ac06a94ab28f2408c80f862b09b61a42100d0e300d60404011801b0876140c80f82011e0e0524328808b29d203549a78415083a40848118533115d19460a4806b02da20947cc9021082a4d52100c43b21c601ac08080230036058c04580d504024d3c20a90210c8f14eca74420182223d64048801b0876008c0b1808b00d205440a98f99202618bc07694ed2046394c28b853b20420f1c9c240259d6235046a18025029205540a98f07204a404c99d938a804b374c75881010046006c08f802501aa037c07180d71f32408c72984390c5e022c81280ff82be05ac07f8651204103fe78384391022207401c8029005e35046a180ff040247fc1e380cd0196191c158935d203d1946014828f89160332012cdd31d6200947ed90e3020201ac9a78413023e205c41d88050052008c00d80311a82350c057800d001e02440478f591ca6044408c81171e0e1d7c147902526b2408420b902301e2022c0b790130632078c30e8691098a0332147c10100d64d3c209811f007200c4a55820120464084245864908190a1621d86508403106410041d3850a1aac14740c188de11d4a7540259d620094783935b21c64b547cc815f018201ac080801b03a64d3c80f80d5218a2034810535b9a82350c0aa8153204a404ca71933b8a7a53b2871c02f21c5074e0128f0725aa3e640af80c11d6201ac08080231a82350c0e9917320420354027934ea5ab3ac40a880c100d604040178d411a86438c9a780df01b2439ea678dd2a1c7013c026902129ee3ffa267c0e702a201ac0808029269e013c024818b20420d2e72994e5204d03060128f07006235046a18413069640840e9901f083e1074812902302c614ec2678326804b00c46a08d430182408421781d3203e009420f841d204a408ca5c88afa04e18bc0c88f98915b09ec1e2487da35a02ba317c16d01f60c9a012c0c1204210bc7588149009600e40358023005e00c4012935910fa) (q (ReplayFast.packedGroup 6 0x11bc23c94ea8183001478381091d6200e4035804f00d2000407f8fff04623f6c11a901302223d64a4b881722de020401484cf1f320814060862f204508160028f0702123ac40358069102e2064435883b1022223400080ff1ffe08d480982311fb60c6411b902907fa0fdc00a81e30cc20d6a07fc04f00d2001478381091d6200e40008085010201ac080802901fe394c06680cb08de0a442999013040a123c81187e51fb608f4814863d07fa223c44a888d1026211443d88ab0fd60484105834d0cf2050c25a85370ad240923f2c0ff1ca6013c000808100520334102848f204614cc809846f00d2001478381091d6201ac08083190242205c40e8890840b14cc8098069000a3c1c0848eb102223d6400087e5047a3f6ca4b80010fca08f47ed81c50a66404c07f8e53010200a406680cb0e120a4423783f100d635046a18811111a1ff41fb8205078e0ce480f901d0566110c9ae849c8fcb03fc7298001010200a4066846f205218f41fe888f102601a40028f0702123ac4316c101023d14ce07f8e530052000404080cb05220334237806b0476090c7ed9029038a4db20b5c57d161503fe0008081005203fc06084792046409c31794df1f3103fe0028f0700d20424758810101fe00541fb934b111d03fe0278069000a3c1c0848eb1007204447ac800100d605ac1fe83f70c7a0f1c814901f047a090c7ed901301fe45bc40b949681ff037406b80fe82d7001478381111eb2024c027806902123ac401c806b0202223c44687e50fd60f1c06e80d7203e03fe811845d1ba501a60028f0702123ac40888f5900020214040808900d600a4034815502a64094809823502d608ec1218fff20423f6c81481c529d2145c29b902701fe068472940ff819a032c237829126d9001600080850112001428b80ff029e14ca07fc0050002022428b808501fe14cea7490248a63102ca59840e8277046429840ff800a145c0258001011201ac01885230a424084813840b0a66522423784871ca6408c21180ff1eb2042c75880390fee227c00094df104a3e62087c08f021d03fe0028521204e148c81080310002022428b94890275001607f80050c5a3e6240fc60b0381194636b90888c5b182c316462f8002021404093188c5b4a5c000410f81ae02ba07fc0051f32408c07f8149029a3ac4809810b1eb2066c85b40ff8c5a3ac40858f5901fe00040408029033253aa07fc81d006218b4758810d021e080407f413984f61afa07fc46f02163d640028f99009604bc000808100d60404014819901fe066c7299021203a032c44882b51046194409c462d8c5a18bc07180dd1ba64d1c729462f8072012c000806b020218bc43e8235046208dc8098fdb20520c64212916f102e0482317c81f1046204c01c806b0c5e45ba43ecfff000a3e640978101218a04e2317c0010202109443e462d8072012c000806b020218b440e862f22de207c212881310fb40a411e82431fb65254809462d9a82350c411862d0c5f040409c846f007218bc7ac8119022e21f2317c04b000202040358029033203fc72990210196105c441862e90fb11bc01c80051f32012c000806b006208043fb889f104b4a5c2f084b88ca342dc8ff462f825e0ff431d862f1ffe47fc31e8243205118be0428081011242cc15a90e2800b012c0978001010201ac08080290062052c0c28f590232045c0858eb10072194481180e7040245bc3f58823111a04e40c8818f29be409c80e8e5324760ad406694851ffe47fc237902104860ff431e90288003001408581091eb23c1c00081851f311296011801b02d210dc045434b885a022a142c7030d7d08062098425082e40a48108d411a861074211901f050a4092000c00502ca00041008326850b140c9ac875e8403042c7ac81091e0e03b409dc1991ca500060009025010600140b2860903810006041800502123c1c0858f590052000481080ff833a06641a54001800a04247838413010604ec811810b1eb200a40178523050a407c21a902901fe0004100888d0332394c45780cd08de0ff2100c1091e0e053c209820081ff001409d9023050a407c21a902902123c1c291814f082603fc45585ef10490a160848f070a46104c0418029078e0a1444680c107ed0a1601e81091e0e053c100c04b00d635046a1862e827700140b281091e0e008c00d820101f65364812808b203e104c21c842b2052408429183c701fe22041ec40ff805e223499d402581da0c9a002d0e7000a057c252802520520a14812842701fe3ac403581010046006c9a7811f009e012400488172042394c44380ed011610a41ec901e800b12940129029050a409421380ff1d6201ac7cc813b204617d4002413b9d62439c0888f59094a00948148285204a109c07f803900d6470c6e98091265210c409d887d0fe504ee011801b0062013c02490211ca6122c078840b0276022a994c4a521ce04540129029050a409421380ff1d6201ac0808023003600c49a7804f0092408472985110856122c078874301164d9c994840aa3873ac4252802520520a14812842701fe01ac080802901ee4d3c027804920420a3c72944cf81ce036406f90231ca650c46e944a5894a408406a90e7004a40a41429025084e03fc75881010046006c267808b02c2057c8098f990f32039c06c80df218e408c7298dd30a3e) (ReplayFast.packedGroup 6 0xc7a79bc3f51e6d4ed636193b4aa0b1e0c57155038d8619b47f89501a7561c42a7fc6a329fb1ac423154fb8dd21c42848c6d70c624244319512f805a44ba036c06d112e12e2a7bc65d03ae18ca203c057080e00d2a7ac8a111d1491e35986b70d7a491aa79c163028130d63338c34a9e3029c04c8468a9db43cc8dd8554a9d70c1ca4e8380a9d34fec3478630a4831dfc37186670c8249043ce509183d64242a73c63927f607caa72c4430da247b49f18468a5ef19b43b286c32746503c163892125ee0a1aa71c42f0d21219612682ff04060d0414e885110c94ee63a193b8a4df095c93754e1a39a2344311826b0e21537e91280d329b302841bf54d7a726050c0ae832ea9a31b243b48622a2671d7418291330b25533e2298034a99b13e4228858aa98f111c89144d389b2134a48cc7b523122462a62c6d32987096414354b9a93a4ddaa5bc66d296b4cf4a0753a38dca1b0ca07866d274552ce33091e0a6c7243434c9362a95b095436986bea12b16e40ba87c10f7e1a6434b87372129529e217840aa947421c88b92e4a7f31db43369484a29f1b4c226914e90371bcc2e080c310361f0a9ebc4f327ad4d0636f93f926820a2aa4ec02b005e05f29e7d3cf0e214eb6365876d0cda52149d692eea93719b4a4c48cb8d86197c465948aa9330e7ca429497a642503a8fac389048e0b2c84391f5109b213448b525da4ba447aa4ac6c50ed61df4a07866d1242247c48e91cd118e1fb4311879d062a1ed2a47d39b23124b9aa45c65f23c1522617e8383278952161a687830f3922ce0ad88b2a67f185c99f51878f5e461a857c75d215d4db6362936ca8db089ca47400581c6001220ac415296d51863529460a6e7054c9b952458f1649129d7c789275d459e2139166822b1df408a48238b7e208a849c5bf21254d560a59354a58f042496350db8876436a92ac77524a9213e374884ea70b0bfc9c2537d8dfe4df29e4c6e5279122162138884a18b054c862535788764d5a6a1c0531a850fe621083f8896b114425a421d843a51b2a3ec0ef28f952060a8811ea6df088c9b7538d844e4e32919c5ad25d9184e3bf9232838f184c0e34509847a1422a3dc48f23e151460b694c48153112405444d182521342a21c23b29690b4e11e82d2a63f087498f4ff18d863fc2484c6ed12114d3606b934ca63b08e498e533181ba4cc2997c0e9265d48763c2921ca5931704964521b8eea486a47ec78511f923c63c288f0855308cc15448e58f4e2392550c36715414d660759358a7c7025ca5153dd81de5202943c0eb28a143763c890dca4af1ddc94351fd8852495a881c42b23f907260e49102a1fb10a487e50e5808643929d7c39527ba443a9c2c249072a0da29bec79124954dd60c681911cc9407e182901ea6db49749e45367884e522a94fc5b7253d4d8e85383688d271a4c34a934488ff030c37a83a30b821f0c490885111320a8c34f847e830308fc0c0535f847207ca9aec2410d214d6e3ba86368a1310d4a8045018a0214243af5359812e4d1c38480caa6971e5432c533b805e0502994c04b029e1fda966c1f3259a07d2902c0ef019e5204902527b84c20adc90251c381e246a62479210a33b1c242505167845e43ee0ad87f6a1cf1b4c395488582b61e642b54009807a22143fb800907b1438e07a8204a18f03bc91d401180224dd2862c319024542de87d81baa167494434350898d461acc143505f814e029435f50218eea078a80fc30300690f5e0e483d69fff1bec22186d10d7d374e0bb80349a87057c8d44c018f5e49ea5fdc303060a112a5c9d49d115f03bc53248ab88561032452c8a517f616dc60548a58b7a16cc600489d8a1a142c3bc90ce8587020c5c942bb85861acc15d48918dd20a7a447c6d527c5220e49287c090fb163c2c884f30bb920ae38383a904be0f0416048258772527a411d09310562494855406b80d6118a317c5bf0c5d20761c38aea903714cc0d747e58d864e9233cc0ed2421191e27985d10b1518be97690930a6720a449144cf85ce467225ac02d006213e40bd859087ef0f04395420b81e6081604c80ba84031b44120872722e6118a0f0c6c5273504563b193ee815302dc12d80a881ff093448140c19cfa418c23a905e80d71b7c05d846c80d305240f04015a5e604b2002d4bd08e62272000c001002a145c00294ad1e0d005603480051e0e04247588039000201ac0808031002a408407f8115205208dc11e824301823ffc7ed9013204a013418c8121102e206c8b788a522ce08042b24115822a409400a902101fe01a40028f0702123ac401c800100d60404018811f218e205c40d8799114a404c2b282351ffe01348b791670403178c81341e38d9e18ca08ac0150182408207fc0051e0e0004042808901fe40a42138647204903fe01880051e0e045408982012046019403481091d6204447ac8001020208f41218fdb20260c6406090250242205c40294dd083e374c22e901e818300147838001010a02243234015800a3c1c0008085011235046a1801508321054812901f0a0653a429e938a802b001478381091d62000407f8fff046a404c1188fdb063208dc814806902223d64089808500d635046a194971022205c40d888d107622940609027040a0ff41fb8015078e078c80f86610ace050c812853d00b9081600080810052))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c17f8783072a1d8cafe83852c2e1e9c5478ac112b6255c17886d327522ca430786c90b062aa412a828703ae16e48ca8921123e24748e691b520fe188c31284e909ce241433883d904a6094400b458385fe1e9caea80ff1242160c48f52eba5d61612964d6190fbe57f41c2961716362a3c56082f10da6587c55482552b860a1c59481d7259224848e694d128b255ca964c395232a450496485bf2bd22c32170c7ad05c255c430b90b4ac3f580c07f5619ac32586ab0ec3d50c49586e83a8b488b0746d42c19612ac3341d43ef8b30ac2f0e1cafe48f9918e23e2b0ac6b108d5584e3d386f3049a237247cc60f0eca23e4b0756118ece5212924c6dd20dd0f261ca940f1242473448f878305fe1e9c3078765274652dc9c78ff1236a03a41a8834f09660f24924560f9fe24fa41ea85570a154fa63b293e8a9c31d94a70560d8866144ab05c3f10cad2d5617f837111ca09245aa56098256022ab03c3d50a25581612a8286ac0705cc84c5095884e1fda45bc8b721024252170c2550dfa0b8415e492589da092422395bc8fdf464449288750fde13842d887c30d2e1612b00c54f0f2a43f2affd0fd0a2157f63c18763221d57ee3338908a7db15b49f65159a2b21e7aafcc173212d57de2048554abeb1bc42dd87c2970f1bcc5c3510f85fe0e5434987b5221e4972af9c7950e061952af8c08100fe0d829cbc27704fe1afa5c3c6f1170d19fe37b8656880319fc3ca86f70802194a9a9d4b50e220d24163921f26a64e5aaf7c39529122b2a07fc6f301fd4b3e2e492cea5f70b2c97d55ed8dae44c401a83e508c54b5e06192d6a5fb0d3497e525d8d264972887c90d0d32429c88751878b12461aaf5c247059609d2968c61725a157a659595bb15f9579e3dc87e0abcb044c0a255e38d620afaa97c66d2a5d4db6372936caa471bfc3c89522a9c319b4a70531b8da24c6a5aecb5d210e2e8a98dc045007e55ac98d55e18d4657828c6c70723195786420846b08621372aefc23f21d9577603f82f6abb7100c1e955d9808a00fc23555d78f5e49a43ad9162abab0e7cabd55d385ba570a968c4f325a11dce3b986daab7b0e5417f858b0b22166c0b995bd0f7d57461018871236e0d02ae7c02f02f556ee27985cf2b76422aae6d38b0289572e33391b191ca46c48f055c987124972ae3d347238611a2ae2d0b50579570e12a9396ab831984a6855bf8faa2cca9e9c66d27a63fc2aded08106e156ee3ca840927da12f42aa55b984065512adbd2251ce942a634f869b21522412adac39305fe05d445c509f8efa450a28ed09f0a3956ce372851c91eb0e5c47a55b185963542ad7c3a3223d4d161cc86f3049a4d12ad6d05f02f556ae16593a2aa5b05d43d392e1117221c4a968584ab5321b43588646aa9b10fcaa655a78d660a2aad2c6cf0c61568e1f283d2a99f5334a67858aa7a341c485393d0ab431b4c145559f85ba0a2c9a392dc8c871bac32151dd870e092436691dcab3b111c323559b872e030c73955998d862372a3ec23328f9565e1cb948eab2b08cc17b55938e8e1854872832cab231af4228845328ce00d2ac7c7930ebd56361248918ab1713cc2e88592ab13010c0208332ab0f1c1c43655858ba6527a436c79310d9560e20487950e02492aac0cf9b1e12063472a4c098b7e3022abfc2030c8555f637d84c50e5555ee379911e84bb460412e8590aaf341c4a075577898a1504ab64bf78b7e2fdaabac6e50d8a4972ab9c7ad2ae31bf48654bfdaae217042dc8bfcaae330742db8c04a2c71bf48b154ad8dfa52b2ab7c7ab0e0e458aa72c7ab0e0e432a27dc4c529c9097627c84fb04ba1afa98dc07d008a00fc03b9483263555b636884c52a3955ae262844308cd55a62f99034880f101c9255567831a3942914c3ab2451559637f8652aac701140218638aac31e4c2a5555f89ae5576368955b888e11a2971c61125c515069f184a089eb015c27a854102355566261860ca2670c0c899555782ea2c9a82cc70d20b1555636b8466aaa7187c1ed5551884a1fdaaa7c42509710a8602680490541553637a88dc88e711cc31f554b80aa015c32d550f8dc6543aaa4c0890425551e9eb8b12a35f46bc25c55458dc6199c3bf8640aa874844160554182e606caa9fc1050241213e333877f0f3909860fe884e84bb098412e8034aa7b114c228901f006a079c19643f587ea4182a9dc4f30ebd54e601983e529cd54de4768710aa6b1c2422686beaa671c2424e485f810e021434847398d8e077433693b50c461ce442f55318d8619b4387552f9fe24eae9d5870eaa5b1a6c8da54e38caa538c32d52bb90a2234414e871103fa4aeaa95c6ff0f22195245fc7052a1922e63d388b9117e46d48c8869d06e154a67eb8e3b034e3bba146c6a90d7a0a32a86c4432a19549e021803f03a554960ba8b24aa4707f432a4031805a00c40bd5521832a3952a8fc4c32a3b110c23450c98da24322a8dc795239d54667d08f45033a3b7aa8bce2f1dc6069c7db53759cd63c940ca8e089cd706440c68e6a9f5b4dd47d68ee1034e38b29bad3751e3e065470355159d0a3a7c0d38df0a58b09649625513832a3812a88c2032481543e3338710aa1b130c2515019a0320644782550b84be0df2848c58d0b1e1d7435e837e9eb3409c0c58f588eef1ddc848550988b2118435f550783ae) (ReplayFast.packedGroup 6 0xb8617f878320ea005c142892b12be2cec1708925123e2acc3d387650c1e46d407f857f164924ae170828520ea42640b980ff15650f2683a8b3a85c30a1400b85e120ea0b844bd82ff0f060e5483a828512be2cec3b2860f05ba09543d3891f12fe231c56591b509be1b7c97b8b4904aa1bf48fb86df050e07b414580b92a4e1de427185570f361974873845d12550b865c782dd2a4e005c2f090750f720f2417087e089a31eb430b870321950f2617f8783072a247c8db84d11242473460d84ed05ba09544af8285002e41d45d889e30dbe111c85190990eca0f2414582872b7a2edc05c83350d2a1bf415f91a92271306e4bf8b8fa32a2a062cd90a292ff1d9c1a6895f050a005c83a83950f060bfc48f91b7118e0d04a42879f03fa19742ad8b17167657cc3098b4292bf257c540897f050a41d49d48aca95030a1400b9075072a1e0ca07911f232a57545cd8b87172e169433e92f5171925fe3b3891f118e4f04a42495f850a41d4ae98acb12be1b6412a82dd050e075c14280170bc241d43c182ff069a25fc48f897a92ff1d9c463879f0ab62c5c3ba897e92bf574c142907515961b6412a86150f5a54d41429075072a1e0c540877512bd2a0648f911f0de22c1a4afc4ed0ece0d3412a82dd050e075c3c182ff12bd25fe275895e92f7306c8ca495f90ba231c8ac831e924b4654aea85a1171d0a1600b9617050a249454684470f5a57f41c2961715061d8c1ca878309da428c3bc95bd0b36091412691951502247c46387e71522094454a86fd2192185c3ad93a115250b8617884470dbe1eb437e825523ee097414381ed05c1139600b85e120ea579a142c97b09da139414287630f061b7c223909921464ea4ade859b048a1a54126919528ce24848e6897f05e20a1c14581d703da02e41708aab1266188c4af866127b10b8636f82f1050e1bf48fb957305c20ecca30497f8dbe1eb459b8aaf05ba0a1c0eb8623287619848658703167d25ee27282850ec6005c3c186df275223e41788925163a183c364897b154e575449091cd11b6584ca59843d163e1bdc89c84c512fe16a457d51398e56118c32e93e092ff2a9c00b85e1072a1ee41b184c515f6030c2ed83ad23e239d24bdd3a9163a255436f82f124de549c37e8255050e0a2c0eb81ed017202dc8a3895f119a41c42d6919492bf1de431186250cba0f54873892b8a261354b0449258b2a005a47cc5951641139614295fd002e4b7c17885952bfa0e1455f84470dbe1d8c3c184ed214656f42cd8245049a46541438a9d1242247c0eb9573239a231c30b84e52b822b12460cac30fcf1dd490583ef0cba4984285469d8df64b4a142c783072a005c3b18251281e247c46385952bfa0e1427293a90f061d8cafe8385002e0e542ca940f123e231c12884e50e162c744b089650f5a13b422386df2b7a09141268aab05ba0a2c14380b903da138c2ab879b0cce50ac1428b3489cb2afc561921b24c6482a128d40f123e231c9c785ef27d1005e83a87b9002e1c2c12887e089a301340258346883f1dd4289850f07da44e2128c25102ea13943b18017072a4db417f878304a21b14a07891d0fda4e6c268907f1242473448f90750f4e03fc1b882450d3a46d426f84e1083e1de447c93a912c22aac4b28b0f05ba1b7c2b68287051607b405c84e2883f138426f8363126a24e455e841f0ada4ef4a5444e589a2094400b907512fe25ec2728acb2592107e1ca940f123e231c49091cd0f060bfc3d3860f0eca4e8ca5b938f1fe24fa48da80e906a20d3c20f84e10ff113961ca940f123e231c3b393f9290a4f0459d44e38ef2142c28783e92c1113461ca8017281e24743f6891f118e248446891cd0dca1e0c17f87a709c61d8cb0b86c5273624ac4978a830ef223e454886d707de482c328865d03d61c3c3cd84a90aae118c268913089c709441ca8017281e247483f907504a70bfc54c8249120909461ca8017281e24743f6892111a2473448f86e50f060bfc3d389250ec61b149cd917104a22afc4aa89530ef223e458e92c324ae19741f3935284a3580c00b892522e21d8c1ca86c5281e24743f6939b20fe24848e6891f0f060bfc3d383710d3a094c12891b511821de447c93d72752165c587895f12c6230c27284e30fcd230649a89390b2e23049eb8abd09ca138c3f15171872a1b14a07891d0fda4e6cb0b8921239a247c3c182ff0f4e2a0c546877911f249945484925872a005ca07891f118e24848e690750f0645c43bc8925164a13b4b0792c9a7522cea492d0750f062c944928a98a2e341d48b892810ece0e54a07891f05fe1e0c1a688c727f22174a42879f0cba155c5928b3b09da1dd436c850f0c660474a835281a0ea2b2a8b8c395281e247483f95ef1531160e36f92f6802f005c59680170b06586288ac41b2795160eafe96170ec61e0c17f87a712e225b454a92df0ef2160c557825505ba570c59b860f0d92445459086df050e0a2c0eb81e7016e451c2dc91951242247c8e691b50c4a13841ea91711625445616e8779072a1e0c276908d16061bc488f891f236e231c88a8129060a4a0288ac363096a09544b6897105fe256c35186a90b2244540bd8b13013e50548bf495b850e0a2c0f380352b2202642c84583ac3e2c849d48b370c1e1b242c146718da213541f4872b0876143200bd6192592)) (q (ReplayFast.packedGroup 6 0xb62b1ec0430d6e1a9414581ed01ee022ab1dc5f31b0158e630b86190a76103a699cd170c3e34ca847c6b50d4a118a05ad12b0d4a18649d380b5211d5116a228cf69877125c87e4b73987607745b956358c2a185cb1a537386324dcab1bc6e90dc62e62b1acbb30cbe2ed2b19cb450cbe2cf2b18c0eb011558be11b88bc9873185430b808301021a2a61ac617186a19b432f8c3e986b185430b8c35187158b63a787590c0618242a55481847207d2a37cd1528de33f2a3ac00b2901490e08894748c831dfc3b2866124861902a26d44d1a7958ae21b84dcab5310e49a154eda132111c368846308d6136c1024bb997722ecc3308bb4a79b2d3c59e86611689480e3bc95892405468621b91a0a4db46148968642926f0e2449b495392b225f42ca8952a29313ac8a4517782fe05ec276802b299d42ee279926c985f1c1422184a6982f1bec02b8051088645da606c77f2175301e37893cc98071bfc3c8954a97f310b421b849c91c31b344704be580a6015c2aa4bdb97f22f6c9eb8be50b5a170483e8c0297f32f6c5f28bf90b7e16b46064bf997b62f9484685bf0b822fe25f2cc0717ca305a603d3d7185e16ac83e8c06a7771d4ca764be58b4e16f4617908d180d23c64788aee97bb1b7c9dd4bdbab521f5c5f285a70b562f7483e8bdaab530e9cad451e9a2561eb43bc91e88bd317a47df55a9ab5258ac2d585bd0fae3032b15d62b2332169c5fc562b8fae466460144418882161240dc3a310350d2e02b834aabb31af435595d8ac5303b4b13d5f1078558961d083a316f5562e115943e90db562c358886caac70bfcab1506d818641b295ec16125fd4aa608b817c91a71bbc46947ef87264aa234cc0cb24764af21b8c1871ce9094e2d884e10fde094c1b8891d0d321f0a47ed141225a23f2b11c42b081d1e2e39987b48ddb1e2c37656218d9a2462accc60f2b311fc63f8836e86db09341b653438c2e1854346516da2da06ea3dec3230a251cb63de872d0e664d0a396d11f0e5a1ef29c2c3872709587e36287b4a3ab196c32a83cf294d234e1c888d30406475414e518f84aa463ab0cc77907ae084411a832cac2f08f40fa56138252046aa9dd37706f60df43a5875306121aac359826529ce492c1e68034a6c70c1c1318380a22739a47d8818d1e451bb63769112a31f1c1c8c7525d813200d243bc7ad2a751cfe39f8737073221dc88446938d2649749b187b4ac131de40218041066117b62f6904eac0b46242bf55fd9c6e069477548bb8f4e22eaaa6c66112114b8627081750b0922ee2db8175087e553443988bb25c21cfc2c251118f024442329c60f0ca557de0db81b90fe957d63688462a7cf1dfc9f355f38da2135caf7c44708c557a635e8462abab0ef419555af8faa2b72a4bc77d292d2f6633088f0977f2efc00b8bd8a92f525c9f450c38de656ba329c6cb218511fe37b951b0ca607f423f55d182ae06ec8b68354ab87005c57055c18dbe118aaded2b506cd56863be909f26424fa223fc3f108fd564e2d692e4a22f445c3e0436d872e0db2887c387221d56461cc87c091c3091c47055719562451456f53338f821efc34c9332aa9b0934aa648b991721612ab5c92125c9559637287c09123091c1658890923309241c38918a54b1e9c17f81370f1e4a92ab1c13720d911ce239870e880b101492555598dfa009a2c9c44d0b25554e217823d0d214e563809394a9c70f5c0f694e2aa730e9c87a86b30fa154d63689162aa631bc42da87baa67b1df499e909e97131b9c3748b88aa0f1c1424e54eb8dca16fc3c387baa90b1274a30c42d081d510e22685d30b1550ee17895a0a82b4c1403453f98b8245429f0c77507de11b49fd84d2a7b316943c39142a79b1df43dd53bd888e562a152c233039e0a9410853a18866011402880ef03014dee0b290cea6db0c241c05353888e49aa99bc443098a118a98dd0a30c2a4954297921aa5ef1c6404e528384be4a0a083c10725c54bbe4688872a5d7040c9a748b7873622da96fc75b2b25458e3d79162a5a71084aa950cb8f5a432a968c6d72a71432613194ea804f1eb4864401f804e007a92ad3b724a94b263c395f4a4d7441c98d52658f5a4b42321c7850c85498e368956aa4c31b2c9775257839a510a91ec04d26f547de3b493a0a3531d9491e519585ba58128b8c67d241530de3308c36a2b30bfcae888d2a1cf1e44ab24c1b8b8e49b25dbc7cd1e7d2ec61c18b7297371b1c32e89e2972f0bc4a004b8f87260dc25c3c3a92b511b5636a956296df19b44f146358cfa18d25aac66d27d24f344f1c6e7095e1c3a4bfc66d1679214e37f86552aca07f41f882a308fa464c429497b9f82063473948d385fe234a4afc5c92ab124ae307933727d115fe126836885c31b9c2579530850b1e54afb425d84ae0842129d07f226e4baa00bd075002e1784142825d12f641d448e907f05c20a1412e8b25072a094a12ec285002e41d41ca878304ba15fca07911f232a57545c38b970b3616945cd926b171915fe1ca828520ea0b8412e891d20fe580c5aa44e5895e1c4a12ecb8f05c20a1483a825d04922a6212ec4470f4e0bfc48f825d0c1e1e0c3b291b509be56f212ec91d20fe1eb4170828520ea139437e86d10afe111c3d6828520ea0e5417f837102e625f44c0825c924b1b94387457f848a0924864861516dd) (q (ReplayFast.packedGroup 6 0x2fa4671857d0d6a1d642c58b95194201043a786a50c2e186c30c8bed00a2025c01a8463021232fc5b88b0b0aaa10aca234bf38382341a5f8d6390a152fb65f48ce31afa068463f4be98d6a1d642c58b9519422fa462c91e728252fae35a86a508d52fa635a86a517a302ac23542d180a20b425e6c6170c32588a5ddc0ed03812ee635a86a50c16118a5d9c61b0c3200fc92e48bd84660aac45e4bab812203840564ba7845a52fa5ccc2ad2475279e08289e6972b04745bec7590e8e144a5bcc2432b512dc628b86170c3214842928d7b28c235e25afc04d04461fca5adc75b0e8e0cbca3149fd84821c9434549e782a20482465c0d901ca31da320c6610cbe2d1a265c641030a061c634415d82ba2b8c4fe84cb071e1adc3528393073a2df44f388cb05ba0a1a465c15d099627f45718393174e232c1a68bf093fb05741c786b70eb60de24f3c6ad0d6e185c85a94630579132e4f386170c3608640ae8ae309960ce419d8cb300a627f45ad8d2e93fb2b8c1ce815c8997185c4f3861b0432132c69686b702ba0e3c87a8ae32cca2ad24f3c15d071e132c35686b70eb6185c3a389e7057a42d419649e782ba0e3c26582dd13cd27ae38891272c3d232e5af861517d6132c30d81f911962e9a4f3c6ad0d6e1d6c3a392df065a520415e415d82ba2b8a4e5c6170c3608cc10a466396e233fa320ccaf033231ba168c0410c36186404f810b0069057632086a50e8e2e644e58d650f6e132c6a9875b02ba0b441a69269173d0b4626582d10eb649a45bc42d18eb6354c30b8747065a0cbc85a89fc82bb132c3ad8747172a32ec0ae92c7065d05760ae8b9519762e9c1db8d4105a2039406d80e11a0231ec62a815f262e4d1c09e811119ba422c5d542d18996354c0ae8b9519760edc6a0822b177618545d986c90ed22e9c33188572b1a0b42331c4cb1aa60edc6a0822b258e32740a989eb13ce185440a86630fee35b4209934302420214080813c8cc7279c5d986630fed2e560ae84cb1aa61d6c30a86170c361d1c025833d029a34bc10a8219056a42c485a821b046e31ec6a0832d1ada036c4f38bb32c6a198c910415d8996185c30d830d02ba34bc10a8219056a42d40428c7b28e6103c65d8199219e3372207c109027905762658d53069a0c3430a861b067a32ec207813d010a05740fb8d1c881f0c342658d530c2a185c30d86190212044468e8cdd286607dc6b680890c7a359c206840f2116308c0ba8bf09397272c320875b172a2ad49348bb197422b325d5c17517552e865a8838515ed2e768e28bf317622eea5cac4cb0c2a185c30d94530fb607e43438c351aee0edcb2049cb8c82132c3ad8747065a272c5adc75b16b62bdc9348ab496e732cc667863d19812d6e5ad8b730d4a1d1c3db8b5096e70e1c54d4b5b8c2e1d1c265875b065a42d40eb832f2c121ab435b86a50c3618645ad828b156a0afc04b812900692d6ea2986150c2e0b1c16e82f1172a2e845ce965f0d9258dc5ad49cb8c2e42d435686b70c2a186c0398051139607d416e82be96e350bc67c4b5baa0253424fed2c71771232e0ee8d1a8c8327f430b861b0522086430a8b7117321bbc1018d31076e0ee467c8b5b17d62fcc5b9876903ae232c5f687df17e22fa42f8864096b734bc69586b70eb60dfc5e88b5b189e09bc54d4b5b9a5e132c696875b0c2a186c3a38bcd187a0cbc0fc8b5b04d6345a61ed41300de08125e8c75b0d6e0dfc2658d2d0d4a0a2c5e6875b0d6e0dfc2658747159a4a444c49412979b0c34a0d945e977332ec19e8d2e976b1adc3ad83b706f12dc630b861b0522086430a94530fb630d43438d3d1aee080c1db8b712b6230f24fecb9906c6185c30d82910432080c4fe4b998c2e2d125b9cd1709961adc3ad86150d4a1d1c6978287065a2dca4fec3ad1a61132e30a86172cae0eccb308bcd13fa2e641c88d651a62132c1af8167185a2ee464f831b1a3d2e66b3086ad077a1adcb2b83b3057a185430b8b99172a19845cf49fdacc21d6c35b83b306f2185430b8beb15de19845f844cb979a1d6c35b83b306f21ab41de9657057a185c61f96651aca598461a83b30c2e1ab41de86b72cae0af43ad8379187e2f34b328d45052a31f4101966313fa5954352872b0fb631041c3838516e22ed4b28828b2c7a132c9434bcdacc2185430b8bcd17a219845eb56658722598a61fd6610d5a0ef435b965707660af430a861717322e543308c3eacc72bbc1018b7cacc31adc1d986ad077a595c15e96551a7a35446bb82931569597e30a861717322e7432f8b94987f30fc5eb8203173d457e2e4940b22bd596e6888ca718c24d546655659acb6360261bd6591a1130d661a86150c2e2d1c61b8c3ca65b4cb421384251b114cb69968d94acbb106c20c8d94acb7363c31e8d36acb333e431e8d14acaf185c30d940694e335e430f8d2093fb27f4538820313955116a228d14acab090cad4964d211d594e54d8af7070e2d42a40c6150c365202b27ccfd04d634025b9d1c516e62eea8e2d64f2389594635b86a505e20a1ab27c389070e2e9ab26c6150c2e090c21a868cac97312c67e826d19ed592614581f4ac8f0a540d8564599aa33641368c48ac8733dc67f83151a01590635286b7050e35443a3875b065a358c6948d6d062a09ac5ad40b580861d6c3a3832f021202d2b1fc22b01ca) (ReplayFast.packedGroup 6 0x121c68881a7195e58e4963850e84272dc469780bd16e203e435a86ad017a12845b88213076a0c9c5b884350c2a185c345894b0d6a4fd48b943b5817a1ab435b8241046e351c69a82bf052a2a8a109c0bd0d5a1ad430a861701f212846c38b0115fe198458240f98d5a1ad430b90fd094642fc2e486a527d634b2049cb7101f20ff439380930d6a0fc435680bd09421adc30b83b91ade084c4e596591a6e0b1414d8b82842735bc6c780bd0d5a1adc30a86a50c2e1cac6a482c105322e045c1865f1709024e3ac87470862024c08788030ffe2054404934d04260ed42878c5d07760ee46a28c9f1aaa2d6c8628d1e98bb03ec303838f074605743ea84dd29b651421dac093021e1ffc404934d01f61d3c35683b5071e0e8c0ae87d10c0234b21dac21318ba0ed41ddc3bb076235121dacd3f076a355262ec5050426024c218810f1006035c01b83f1008a31746a18c7e98bb012410d8d1d1a960ed46b842138126043c3ff8809269a0a444018815235a035c01b8049017a185c30d829518ba513410982350462086c6b18d291a3a43146ca85051955317607d83f10eb21d1c20d822d0fe6317408e850f18bf181c6964c5d88ba011430b861b18be317402992010212086464b4c5d98ba141463fc431287a117407d86a51a5a547c3008c7e98bf051c22e80fb0d4a45ec62e85051a5a547c3008cdc98bb185c30d8c97191e084c11a814d1935202e65f80fb0e9e1d6462f409388ba03ec1f880490e9e1d64632841b0782314406d822d0126202c0af8cbf18ba311462fc5052632152a62ec15f01f61d643a3811d0a1e181c0e0480b88ba311c4058c45101f0524975480b88ba311c218850518be50f42918af9098630d2049c43108ba011462480930332311a049cc49012608b406d841b01f6012405e80531a86057c9008101021231149a7815318a6434411d8c4f189a0a540e280c526de2114407472787e210d439380d701b6202c22e887f18a11c9e1f887271006043c697880b886a02f435686b509423174193894b2942090411b8d171a920a5469b472787e202f43938d2b1016023c68b8d2f81f6182c696480b817a0fc469587270092031440591ad015e345c22e8723102a185421a86170d1648d410d823d18a6313401d90c51a3a31142828c5e9a5b0c9c0e04d17886a1ab435a86b7094231744a583271546345ca504d2b886a27f2393c435052258bc3938d37052a27f46a44727852258bc21a845d10fe1c9c01b8c4f052a314243fc6150c2e21fa393c72701f60a44b1780491a560a6469883b11a5a08ac68e8d391a0f181c64e472781f6012414a829b1a0e135c3938d451a5e0ec469f4d2f8442347464e8d4a9a3b106487d4d078c2a10d430b919b077235121fec6150c2e342c218845d189600dc04780d7015e200c3ff8809018a0a441fe962f19f20a5467e887f8e4e466a1fec81510fe012468a841b1a0e343c2828c9300d232bc1fe8cff02a608bc3fb43fdacae345420d83f1186e0ff428b93929a0f106c02487590e8e155c8b3850f19fe0c9467b822926524b1c6574cdd8e9e1d642a58cbf18ff147c57c44bb8fbe070207cc3f1082e2dc468384bb0d6a12a4352846916e21ad41f886ad017a12a4250841701ba01243ac8c7f0b222bec07c86a50e8e16543db8b0681f30c9c4a583e92942086c4a486171602185457f84b9113e1fdc07c8c9102a6336c582964d0cc233d207cc50519da03cc02283e90972528444f821b10721fdc994815b195a336ca05832501f243441868cd519b2335c66e826b263d31fe35a83f10d5a02f4250894b0eb21d1c105941328a62c1c28786b50eb231fc2c58afb0b2a182457e44bb8d6a1ab405e84a90942037402486150c2e334468e8ca1195e2bfc580894b28262ecc6498101029231dc2198069269e205c10d86651126345425d870b0d1534762548c409a371f342ed4d17846e0afa683c7590d6a05cc2c883f10d5a02f425484a10d6e1d6c1bf8ae502ea2bea671c0bd0d5a1ad430b90fd217e128c2a284ca864f01143ac808500e201fc0b684e3064d2fd630181c0864f1d643a383e90a1e0594193812c8b3b05743a787590c2e43f42aa859d17ea46f2290cd8b08ea361228fd41719c6147c2908cc099c7360c2928cc6997f057c97f4ca180a604445d94c9d82da070263fc7590e8e143c2fec6b50d4a17f40b6846901e607024fec6150c2e27f263bc7590e8e143a62cc10b0d4a53c40be4c5582ca0702620c6b50d4a11a223bc47708f2360261fc605211d2dc635286b508c6309c3028b7097a31d3c3ac805300ae154251eca3d149e16545364b9580a24b2a5b8cc3f1a0e2e546508bd10eb21ad42c882d118fe042c5b88747031a32fca48850a987f2e5465086b50d4a059494c81c0987b05a421b8576986b05948ef4c278eb21d1c2854c238c2a185c6134bd197a2308a614c10922552f465e886b50d4a1c8c2314bd1986a2f4430a86171afe1f6c6148595167619845a14c35965e308c5e887db0b2a2d32611c6150c2e1a1ca158d7e97e70c34a054bed8e461a1a5e8c6b50d4a2f4462c87470eb2142c5ca8ca102d21ad4352846301ee2fcc4aa8b951942010462c941319c6186c30c8bed016e00d40848185197d2fb662c8b9519422554a098ce327c6061c63f4b718d6a1a945b8846a97d31f6c5924b719afa)))) (q (q (ReplayFast.packedGroup 6 0x1e6466d40b195a6005c5734093801a024c5b880b118ce1d6c352874701f204841df8c7918f61edc197831715962b040b3c595157d04863ac87470c12143a07cc5fd0d6a1d6409040b18d6a1d642fe80f9016204862c586031a5903e62fe81650242207c07c4121ac5a0702058c617217e0ee463e8121016231aa090c1650e9e1ab435a8c5910160ff43058c890fa2129c2ce40b183365014634400d81262dc43ac874718de003421a80b113fa5934090866b0a1d04865b8809318de02c40068435268633fc67e822b1a1603a464981530072186421a8051008a1ad4352861b046e08f467c8cf7283201340b38d0f08d2025c01a81010242205c40c916f28da436419e9639195d059e2ab8c76816318640068051008a1ad4352861b0a0a343c0588d0b08d2108c0758097006a04240938129195e45cca19814f0436090c11b824119ee33fc67c8cfd00760cf40e280e9247902c630a800d0a0a343c21a861708ba1c8c29090b910fe312c3458d0919fe33f4300821b009e10640ad8566801b014411a843101e2003405895df0a0a343c30b8521001a22f461b8d1519fe1e645a040b18e4e08d400687291a2a1d643ad87470a1e4e84a0c83312845003621880f108ba1c9c67b87590e8e592c058800d0a1d02c622e8c4b19fa038435b86a50e4e0a24b258d150c2e148421880f119ee08a402286b50eb2141416880b119a2164467f809102ce02bc868880319f230dc42181c5040e2dac148857d28f6344211acd150e4e33dc114803b00a2011430b861b1a16109411a85051a1e1ff467e946f110a03a43ff8839265232bc084912b012e592ca038cf917e64c7a3ffc0e9113e141468785ef09811ff611a85051a1e342c68a8051008a185c30d8619117a33e43fe80e31896025c01a85ef021232bc1de8cff0f320cf45978bcf0c1a30ec61b47fd8e4e33dc45e8cf9038a03bc11a85051a1e34546858425045200ec02880450c3618643fe8c4b012e00d40848caf029e48f419f833d1a060ecc67f47fd8156310211acd151a16109464982351896038c3fe87ff02a6055467f93a11a1d1ffe3938cf7117a33e40e2804d1a2a08a401d80450fe646b43ff94dd19a11ffe45e8cf901de014404f9243195e48f419f8b991a051ff611a87270d5a1adc352946f0e56592c1448a94846b324c6858051008a1ab4352861b0c3203ac04b803502021ff40a381530292055467f8caf1a1e10cc9d08cfd28de1cac11a85e10bca15dc29b8d108ffb014430c861b008a025c01a81011926342c68a872719ee08a43ac8747131a03a467e88bd19f20714a358291055a29a45c0812110221ff49b787ff1a112e061de941894d3340c67b88bd19f20714080809701d6324c657833f26d634044088a5d863604824c6cd150e4e33dc1148d0b084a263402886190c36011404b803502024d3c649498d8eb21d1c027804b1a1232bc3ffc4292c72143a393cd1500a2011435686b50c2a1a9430b861b0c321c9c68584250ffe33fc117898d19262d6c0a98cfd28de1cac23480e9012e00d4080934f14d2190452e488599fe34543cc8884931b1ffc67f8d150e4e1ad430a86a50c3614146878799110a4c7423448858d5a1a94a37872b168d1ffe68a872704760c9463b8051008a1ad4352843302de58c4234472780a201143ac843101e21c9c11d8c2d011605bc271472788ba312c3938269290233f41378d008e4f33fc11786170a42342420d804f08ba312c058850519262d6c0a98cfd0acf038485240b188ba312c3ac87471a1e143c213815b0f320b446689099012202c440191b3110a159c2f085e30a2e344424785d6801b14146498c4b008a1c9c40b8805107602cc05880e1001a33f49c693a119fd1c9e64980510d6e1a9430b8069218a32bc67f963902c650748688c37152519ae22e843110fe18046258cfd01c214145bc8c9319fe054c0598803102a048c18694332831180630a861b04d2585cb2542359a163454212861701d2130444f8815023e01a40a38153195e022c67f9639046a30dc59f45fd8d6a1a9407d93ea8a43122c87e43bb98462cba1dac26d27a9024e5b8809307760ed223bc6c32a5d0eee5b886b50d4a0eec2fe816508d203cc0e0861708de43f423b86030a4117f63ac87470a1e185c23790fd08ee17f4290451f959211e655b801715710eee5b883bb0eb21d1c28780fb18bd0eee5b8845d0c2e11bc87e80bd008a05941dd80530212202c90043bb96e2117430b846f21fa0eec401810f18b611e41fe8c6087772dc4282861708de43f4218845d008a0ff4305851f0d6a1d642c5874f0aa203ec23784dd16162c342cf8d8518c20eec6c843fd8c0230d21ddc0d7006e059407d8049017a1ab435b86a508320ff49948d1d19720c948688cb1196607141dd887f04860afc65b8289011609b414a898c877732cc4218ccf26de0a5414d83ba87fb059407d86150c36086c04580550e46474ca2782f103e90ed630b846f21fa1d3c3ac8d0908ea11e46858d1108621174625803701ae043c401881523660ed42828d0f08324b1c65785510a464ca40a78b110436159c33593431a290ed63ac87471926143c03485f9195e058c109c5370aed024e5b88093042634241da861721fa015c05e86ad0d6a1d643a384a312763104287941319c633421dacd090852185c87e87590e8e) (ReplayFast.packedGroup 6 0x1ffe641818d19851ff62f9800c840f00343fe85f3001a103c0a8861b0c2a4c745b880930a0a51cc091881910d61ff43ff8817040e11742198d591a46179c1138d8b127627f44e585671b02363c40fc41b22dd1ffe07a8b7108ba1ffc006480b855a032a3fecb710126103c00681510c36185498e850528e6048c40c886b01ea11743fe87ff80c6039c11a8d59012e22f41aa8d370672032c1568d6e8ffb2dc4049840f001a054430d8615263a1414a39866b8246199640994d2881f2dc404985050c36185498e820701ea1174219800d008a32942f980e7081e014c0b196390302022c6518c9b0436013c20b81572795103e0068b710126141422e8ca501ce17cc30d8615263a3254647840f28e6326c4e58227192e10d619e95d0881f00345b880930a0a4e841fec18d18cd0cbe30a861b289e4c748e943298d6e1854352861b2c923462193c0ef1731049e082934e8123024401b83288127049c04982018c2a185c5f640b589b630e2049c201024e02d400686170c36024c04080fd01e220e410a832707f9024e006820102b22dc409384310eb21d1c28780b50c2e186c0498727065e085410d87ff0ffa103ca1e90bf0cd6510440582d10869103e3a3832f0c2e186c10a80850eb2103c287432f8126080409380b5001a1ffc193d44f001a02d4393820102b218545b8812708621d643a3850f008a185c30d8037258e50f485f866b0ace1fcc85291ad04d202bc087808d01220c9c8958129021607e4b2243278c2a186c039805103ea0cba049c201016a185430b89cb103e014c02b8bd112d625944a88b730126148c332832718b5207e4e5820116e2049c05a800d008a207c3ff832793960034100815916e2049c21887590e8e143c05a8617006e037c963943d217e19ac2b387f3214a46b413480af021e5204048832f05a233d42f883268ffb1ff46a848398c2a185c07e84db09b235442f89420903f1d6430a861b0436474c27181f6901700dc30a90a50fee09a4136880321ca537466a47ff98ca1ff62f8942b09ae516232fc6150d4a185c262951f2841180630a8617009e01244b189691902323432f90fd098a25ba21ac0370c2a1fdc852880304d209b408790e518e50ff635b86ad058e0afc30a861718ca310c62785f1052a2aac5568aa90cbe135c55742018eb21d1c287800d07fa321c0c6820087fb1d643a3850f001a0b44676818504034b1c6634127816a310207cc0e7037502d60068b71008a1d643a3845d016a035407380e5046a35240288097225603e4287845d1b1e014402280972256049c1fe942a81f331dc120812722e502d63ac87470a1e08045b8845d001a02d4650941317a2015c02a86150c2e25ac4b289512656596404986610cbe242a05ac0f916e2080405a87fe864f185c6768cd5195a00ec114804b0ff2145c29190bf19c902d63528435064a1d645b8845d04024cb40069435008a1ab405a872b047e03d440583270c02014c27143278d5a1a945b8845d0e5603d411f8325001a0c9c40f91d30ffa01441f490ec8ffb31cc3fe8c74903f08fca1b480b847e185c30d8cf519da33540ac82290ffa085466b40b5840202d4a158cf4816b0804a1580b48213014c61440b596e2011430d8619016a014c0848327006a025c646443596e2080400680450c361864405881f086a50ac029810919ea00d404b81871919207e5b8845d0d5a1d6c30a86a50c361d1c395931d0659202e10080f916e21ffea05812d086a0ff622e804507d20ff221ad42b01690ff601480230d5a1a94395940101ea0bb404540b5816a003207ccb7108ba080402287590c3618643a3808500e201fc271850f024e48aca0d8035012e03e467a8327191903e6006942b0e1603e41938c83190e31e43cc890a81f333b467380f9121508065b88435040202149a1420196e231dc006845d286a06d430b820102b20ff402b90fd217e504c237895f0a2e422c2b28ce7030a2c6c661857d0a8a362a2b2c4230972468c2b243fd801a08040ac8b71086a1174a1a83fd1b02108c9a1821b046e08f469a8d210ffb01343ff43fd840200345b88c7708ba50d420c804f001a05645b8843508ba0ff49a1821b047a1ffc69143fd8832013c00681590c2a2dc421a861707fa1c2c260889f23661a3428485650436145c29187f7280a00ec65843fd8c2a185c34342018c2a2dc421a8c77001a1174a1a86b50eb2185c6c487b72826164467687fd1b06013c20b82010d1648d410d823d07fa34943ffc03b27951ff600681b516e2185c87e90bf12be2c6c0c2857d198e15146c842018e162dc463b800d08ba50d421a87b7282633b46c486b5082e1304451885b030e321c07593e322e60804134821b05b2352a3dbc07326851c9e07280df18a119aeb2e8d83084e361a300c1590296331a2fec18518910cbe1979441191a321c6398c4318d2320421381590be208a406f85230ff116760c69239199d159e027804d1a690ff60ac81571ab50cbe01d803718990c9e0c3800c846b039ca384207807200ec64a40b599ea061466740939b2a235c6c3400d96e2003405a80928243333c20d8cc0816b03b405a86091a5902d619380ed00a21d3c35686b50eb21d6c35286170e8e0704305860307820efc090849d085242fc2a7850f08d2457c9f180b50659048635a86a5268e11a207ccced19ea)) (q (ReplayFast.packedGroup 6 0x31445d38c5a857f00345b8809108ba002c393806702a206ea154c20701222dc430b90fd098a130c1dd4207801a2dc4048845d00161c9c0338151040e0aa4a69800d00161c9c03381511026049c0918c53061a0c64a198c4c855300345b8809108ba002c393806702a2319409394d2840f00345b880930122117403384330e9e1d640b78b7918ca0aa430083f119ea167464686052472470c2aa8576824f46b44099475015d02463528091016a1ad4234820705ae0afc154804f082e049a16bc00b0c2e186c10d8215289d049e006806702a2049c4078cf51942333a15fc6ad0d4a002c048872b28550aa65b88093086600346c3893b2c721992103c6ad0d4a002c048872b2856363a048cb712c9a185430b8687016a0034033815100722dc404984330c2a185c38585090d1a01cc10d8237012243f42b38207102a1fdc15484171ab2431469142a980ce34848628d56840f02d4006806702a246fa05ac00b001a039c0728d48812300340338151001611bc048882f113e12dc6a480e5037502463528b710d6a11a4006806702a201143568815016a024425040b5902a1a945b880930d6a11a4006806702a20114356893b0946024604b862d2255019e5b880930a0a10cc0068067127658e46538191191d019e5b880930a0a00340058c9901ca328c0488ca5082e17cc05a84c1112e20cc451885b0d4a1ad423481bb00ce052c16b8c8f05223284648818728d6319a05ac00b16e2024c2828c990c2a185c385870d0d0e32aa048c00d00162dc404985051932039430a861b08ba31140488cab16f2326c0ab80b5037620b48d680b304d209b4b0b8c94816b2dc40498505001a11746228b791936055c1038c67016a10cc2f085e7194e123c9a84207801a002c5b880930a0a3264072810f235a20b40dd85e7031a061c2078ca681232dc4049850508ba311401b800d009e002c64c80e50d5a1adc30b822d0836081c64d96570122325c07884d90c7a0afc633810f052a200c5c881b70fed081e20d800b16e2024c2828c99045a11746228037001a013c0728157297e4f2c40185e7021e53746538c6723863242048c00b16e2024c2828c9908ba311421980450d6e1a9430b816f21a2325c31e809118ce01448d0941d047632541368a9281232dc40498505086605bc02290d1192e18f4622800b19321ab435b8617017a043c14a82bf100626fc421808b26de08ec0e28c9480172dc404985050866011435a86a5040e11a407e887f001632ac1548ca3012208bc1118c9b29aa325a154c20716e2024c282800b0d4a1ad4234800d0c2e14841fe82a8812300340058b71012614142408c9b02ae081c62280df006e10cc35286b508d221fc6558091009e4452240c00d040e2dc404985050016311406f803708661a9435a846910fe32ac07e8045274206046338053008e015c0878c8f1946200c0a58480801702445b8809308661a9428286b5040e11a443f800d0eb6185c3a3800b01be03646328c430a4222f49d08c5b189e2d6c1988c530c7a313418c8bad09ae508a005c00b001a054404890b6855302445b8809308661a9435a820708d221fc30b90fd2c72131426183bb199d002e04886a516e21ad410384690c2e1ff4253800b18b6197c87e400b8ffa129c154800d02a22dc404984330d4a1ad4103846910fe0114300810f015e0234001800b269e1ffc0c8883900a658e4895811119c920e630b81210a4231a23ffc09316e2185c41c85210ffe339241ccc81127632223ffc6170a42470c6c247fd96e2024c21986a50d6a081c234887f001a01146328601021e33d464680512386490c332cd970322333a253c04f001a054401c86a516e2024c35a820708d203f4219804508360aa440787f3269e204c0058123015e0c34623946300a631340c090c518a50aa63528b7101261ad4103846901fa10cc022822f0452088c1548c5329aa313a154cb71012610cc35286b5040e11a443f800d021e51dc134948123a622f4639409196e2024c21986a50a0a1ad4103846910fe00340da80450c2e179c15480510a4222f49d08b5b23a602448e192431b2e361420d965a81232dc404984330d4a141435a820708d221fc15488bd27422d6c8e986170a4200342f3866502a2178407e872909ba123c6cb8cf118c2361406f80908553003433282070126129c49d87fd0552310c635860181be52c498294dc85532dc435280930d6a081c234843310fe0034300866502a203f402280d90552014c0b192010116040410d811f269e205c402810f18ca106c62d44a7801a179c33285e10d4a2dc404986b5040e11a407e84330d5a32246308729021e137440184a7102a58e40348cca8ffb19945b8809308661a9435a820708d221fc07e800d008a24eca5782a9188632346408c6908364d54117822318f2535463a42a98cca003406c815100722dc404984330d4a1ad4103846910fe185c30d818d0326311c0908ccf197a043c15491ad16be32ca332c5e10d4a2dc404985050d6a081c23480fd086600342f38ca70e5213742478c67031a061c207cc8f295e3242103c0f50c36185498e8b7108ba024c2198505001a011435686b50eb61d1c199840f040e4e840c0823500a6015c25087fd0ffe19946608c69196232ec23a831b13a5199600681510cca01a23ffc7ff00191ff6029800d0ffa) (q (ReplayFast.packedGroup 6 0x301c3ba87711242247c48e8aed15ea473446387ed0d92198430993e523b508d6579816b15d6071457b85a90de21de455c877d0f7624743b887ed15ea421c54385950be22ba484c84d102e6206c550421d86323b02109d2f515dd07160e28ae902d62bac3b8859515e907163ea8af102d62bac57987610eea1dc45768af50d9219b40e28b6f15ca081e2e990a2838b23b446391112b3a2b9a0b5c16b03031f5c57b416b82d62bca084c66d0dca1b243be8109228505ae3ef877115ea1dd4576877915722bc4a4a812187422b3a084c921022a4cf48e693e481270d345674061821200340308093195d04260068061195e002c1ea8bb880c30184031860b00c2024e06a8c9d0123002c1ea8c2680cf1e64459406586f205fa031c6a50d6a002c1ea846280c3002c1ea86b50d4a118c00680650126018466880630eb21d6c08d86b50b221ec40338cfd01b631bc09094311a121d3c3ac8d110aaa14940b5406780160f5435b875b0c2a186c98e8091288a34041bf81292951018e0068cd100ca019c265406180ca003400583d50c2a185c30d80611a16018c5d9806700aa015c63780db19fa4c740489445186e2962031c00b0216018a080c00b00c70f545be406180ca0034030806301aa185430d810881270194006806100c6035430a861b01260404685810981ba03a46378cfd00ce0b4498e8b9914d1040603280d501260814a29800b07aa1d643a381010216144a080c00d0c2e2ecc033807500aa015c5368c6f186e036c43f8cfc81270194006809300ce132c66840938eb2019404980290eb6046c00680d50176514c011800b07aa18543a3850b025212940808325066a198c570410180ca10dc06a80bb007e003435b90bd012206041768d152c86508a049c00d19a2019406a86b70eb6342c06e80e918de33f445e93e319f2514c680837f0126340c19f83651779019e01f861b0c322e52032c00b07aa2faa006c0df01b20194a2d8c43001a311c2fe91c303223182006c0df00ca0034a2d809118ca036462188bd189e048462d863d0202014492180668203002c30a86170086295c30f8c4c80cf037c032800d01b2310ca2d8c490312315c156947b03163182032c00d01ce0354032823500a2025c45e8d691a6e019c0808ce7101606246b741018c36185498e8d232826329410e826921c5024e04b880a80cf039c032861b001a185498e8d23046a22f469b81c500a200fc04b912b0202018403180d5106e20ec40b809319864dac033833d1ade0ebc6ac40939ad200fc0848a5d1949019e03180d5067e4daa032c00d13960364033806501263204005800d0122323430d8615263a31cc30f8c750c7a0ef46438c8d0c2a185c63c87991865019606c806701263204005800d0122323430d8615263a31cc30f803f01aa185c21b806518d2272c63a863d14b2060463c833d1795019621b800b01b2019c0498c81078e00340488c8d0c36185498e8c730c3e00fc06a805302c606040458c79046631d431e806511124b4a032c1c500ca018c422883d10f60824a43834d0ced024e005800d012203640338c8d0c36185498e8c730c3e03545e6842b0126121c644805700160f543ac87470bce2fc401f874f0d5a1d6430a8c690a9e060463c89cb18ea0cf4a868bc880cf019c090c48b0125019e006806700160144a098759238632840b9803f012e44ac08088bd0122186c30a931d01b21d3c30b8555024211bc1038213191e329c64a8c971946187c31e85251821084e03080650016047c4088817111a221c1ef800b07aa29c41fc8d32840f333c0c882be8243003404b80d5019e0b7487140b58f120bfc12940938c2e18644554067812e019c8c1800c80cf025c0068091091e019c049818b19e9024e30d800d0c2a4c7404b846f091e122c03380d5031622f4005874f0d5a1adc3ad861719ae335467283f9038a202c31e88950fa20e0466f8aef108a05741cc936e80cf003406a806719e1024621c887e80cf062406582ad1ae5003607287271196039c6a4800d03224d1c2478d4c801b32dc650943119b2062c6a6400b96e2003400580670e4e117405a4067801a2dc4049850504261a9435a84690122019c0a8800b0c2a186c2f382070242086c15482d710062054091830d03ee08048e9965728590aa610d822d04520ca2103c21300ce024c00682070c02318449d8c5a840f003410986a50d6a11a43ff818d16e2024c21982071b0a58e4665420792763304a578ce48243003404885e70126084c10386a50d6a11a403381510072013c1f887f308360aa430082d710062054034820119ea365ca57812085af003403386a50d6a11a404882a90c02179c0878201057f33d464691c31b2d0aa630a861717da3192109c0910bc200345b880930866117415481630be6179c1098d8a85532dc422e82bf103221ac40b8091001a019c0a8800b012617cc2f38d491986362c025893b2c760b5c6ac822b07760d540c6818f030a0cf46418d6f055234dc075880c85af0034033815100722dc4b268d8f05ae207a1ddc3171ad10afe0488067001a17cc0348cc2840f2dc4033800d102652c4048812700d2081c22e82a9194217cc66142a9812200342f98ce6840f0244049800d1892311c2f394af18c10246006806702a200e40058b7101221174393820705520afc416882f024e) (ReplayFast.packedGroup 6 0x1e240ef89c113be0e7c379876b2b91077e0ae8043008a186c0ef8235210e0bec1a683891226243442e88c720e20c74b08914503ba19749ad89bc83bf00fc0229263220e12020e2c9f7046a441c843890d20e21ee401f804524c612044f79129180e07142cd90bb03bd08d636687b902ba01e403b807b00fa26bc4f086f3220e08d449b81148c371d8c3b589e08c2716943dd45af8d9e16ba300c041008617f63bc909a8b5f010c02286348b3b057400e8a1b145a560c53345678ef2010401f80430ace005c84d899311de28122b3c03f00862d1c47789a48a43429c83885ad07364cca288c5f908d9132e49088d1124913064d48097133112de3c4910e894f1b9438844a58096203a1fec03f008601147f38ddd04da405a0aec49902b90aa61a682fb06390a962d48c0682bb05743dc8077007e010c022807d0ca2121c3f082e70dfa475c93186d109020a9432e872b0552292452f8595146e111ca4142a98cba1b4401f804524c6475c021865102ba198425282a907fa2864526899d0b521bc42ca811514760e1c22395d715dd0ff637e861707fa254a252c6d105ce1bf439584a9007e0114931815d14a6288453585a90de2301c30b892107fa27e444c8a45002e10fc504847b04be0e9495c4481890e29e45978077007e011403e85951482111ca41846c854b00fc0229263090e010c32882a50552129450989970de21204aec87470ef2009c4ec81df07120452252c0430ca2121c01f804524c60a943b1877d008212943cd85570a19129601f804524c623fc8388595090257643a3802703be301c50642a58efa01040228a5314be26a451087650b52301c490891f239a231c930879b222227942ab8a2f0ef247ba11ac59b214608d20aec2a502ba129224cc041007e011424c44a5890e010401f80450fc21266286860508d9121e03c8041007e011403e87710a1a144c23684eb00bd057615286fd09021dc453f815d07fa441c523859514a9120603c8041008a01f42868513220e4eca207c043008a1dd4367863887fb576401343f989c21d048b443bb84de3f7a1dac0790082011403e874307690a961d483bb0bc201e4020804500fa0fe403b94db0776178401f804500fa1f5415243f98aee14321efc74b05d90eee3eb8958876b1d443c985770a210ebe0d081991dd90d5671c819d1bfd0ca67be831b1f490bb63ae851285af1d0c3a8851285a31d7428842bf9e964c2c77242b784e2263a158ca03012e2822156c9f5012e27e2154c6c90d9a2662152c4dd08d909fe4fc89e5069a29e213bc5d30199094e1d494da83bf077c51985a9141908d64f489d90b42275a0efc5a10b6a284a0e2ca31007e011493181c51416289c2d495f3145107160e285b10b5e28920e2ca310b6a282a04bc76f0da901662dc85c1141d001e0878475235d000e026804923d63c0470980590006025c6da81c50da21b5c87280eb1dee3d0c0ef8f1304da268c4cd80070c3e3cec22d8f3283bf03bcaca41c58dbe016204bc0590dbe025a075c237085e1934345409780924f8c70940038092384c0268f01055601643558003216a07140e980eb012e42f20e2c04d1e02000c85a8ef70092384c1558f13038a09b49f18db4838b071400180491c26013478082b500b21a8c8f5899f1346077c4d687d10f26269c87586671e85077e026804f24d9071636880588007016436891eb009a3c043268f430092384c15a90dd1e5e0aac789829100b21aac351800300b6333466581df0e1a3cec1e286df0dae36d487283b51ded01660248e13009a3c048f58ccd1996016404180ef01e23cec0e282b1056a0adc0638f2f0d7e524c8fd8f430e56437400381df95ba0e8453b41c58092384c02c80f11e7603ac6da80ef1e2602040268f0123d6084410b83d7039e193c3268ef705123d0c395826d1346001e003870d1e2501668f5804d1e0233340248e1300b20714665849914c90716067802d0056028405190e92a92103202cc0491c26013478091eb199a332c158927b09260332003c04d1e0201247098ccb199a47ac00382a50389001e385804d1e02012470982ab046603bc17b8007077a3c7a003c2811b6a012470982690006016402d937f009a3c048f58007199a332c1348235038a09dc0ef423584d209fc0efcf251dee0c540ef41c58556124ca3e864f240905ae27f85070ebd0486ae18b4c812705ac57581c515ee08d4572825315ce0afc0498af1055a0aa40e28af715e61df409087be855308d4572809315e21bec3bc8ab90ec2248448e91cd0fda421c54387750da60bc422184c515da1b2489c4093838a2bdc579877915721d841548aef0cce024c0e28af702d62bac1298ae7046a2b9415fc5a120fa2ba2154c1c515ee05ac57585ad04a62b9c11a8ae525ea19740e28af715e61de455c87610127024c99e425382d62bac129855b15e5094e0e28af702d62bac2d2825315e22bccad0877515d9094e579877515da094c15482ad8fb62bd2154c16b15d6071457b85a50b2a0aa45744253838a2bdc3c3877915721d841298912855308d4572844d0d921bec0e28af70ef22ae43b087470e8a421c54386d305e24e1c2628aa122724794972423595e608d40b58aeb038a2bdc2d4877915721d843be8c07123e094e46380930f3d08d60b58aeb038a2bdc2d4877915721d8411a8aef15e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x283c2ca8a228c5b01643ed862d0c6a223c50f877d143a094450b4635874227c2316c05700aa014430dc61b0c260f041dc82bb209a0e841d189b28c37014402985f31cf6063479d461380ae01447e78e3908ea3f22300c5ef1f9d16be261920f093e4d64420459d8032098c6e9449b8222482491d44958936125435f43318ef20cc22b3c5372535151e0b0813d0286151c9c544c1a32623ca25bc26f1755121e8a98576881f00dc06b87ea87fb1174286432d8f5e0c04979431d8106020434742ed807200dc6d2428d8b765682144c6c30f02156c5aa427f8f02156c9f441c9918e46dc3c1834d2c220d0432e9522838b0b7496e82bb039242220aec779065905060a581571c0d025e36f825b016e0a2203ec0190ea61d745f295db006901ee01d930680f342dca32407784be0af2022c3b324f9010e7168f8d052a3e5a020c01900a6472200cc0190ef2010402282ed2b1100fe6fa8eab05363aca00ece3b052a3e5200dc0c3072e39da00cc07700fa0064146801b0fae137401f804508d9006e04b89848033025c4c2815d003600644e1401b80320ff413f82c70596549c4d2401987fa09fc00c82c7090e057430989c48033010c0e2827f058e057403c801b00320e9ca9394db131605044db8389210e244c42e81c50ece057403c803f00f60d844d882fb069a04dc18e826d1b6100661fe801902ba01dc065804304fe0b1c16583a72a4e07140ae8079003a01ec108836113220d341ce840e89331b14acb404387fa09fc163848702ba00fc0218499138a0b2c0e989a889330ff40e2827f02ba01e403b807b00fa24c436284b7058e00fc02182cb0932074c4c944b782ba26c4acb89ec89330e44a4743fd87fa0a345a3848714e605744e0827f08de071403c80770032007403d80cb042227dc1b082fb069a1e0c20783a7140a0e14973915910e2218c2ce440f9cc20a5480343fd851a05744e0839d13ed09fe23781c5051a057413f83fd071e103c4e083a713ee28145d2838525ce08d4438859d236e04dc3c78343069a2d1a207c27f0d8a0ff40e2815d00f201dc03d807d081e24c4362838f0ed6523c374815d003a01ec1d3821113da0d343c19511279e2bbc32e952a881f0e3c0ae89c3291e0e9c50343fd8fae536c03c807d0aee0104022850c856f064c0d28ede84ff121c13f8487051a29cc243815d138a01e400d82b70baa28bc0a087cd13f20ed61ce81371e120ef478c42b7890e00640ae807701962714374870500f2006c15b838f074e27e409e8a09076a29ac3c8882507663eb21dac78d10c90ade3e887d707690ac618c8f7a838b0a344ef815d135e121c4f2809713d201dc00c807d0fae276406581c5056e13744e884af018616ac2ca82b11cf6275c2e889d4838b05744d7848713ca025c4f4828d00f2006c00e807b076e0e9c1d995270422273409e89cf038a46ac8ff42b7812e27a43eb89d9090e27944f08079003601f4a6d89d50aee05042ad82b70f2256142ca89d6856f00640ae80770196278414689df00f601f44ee868f0cce415c73f81a51e810ac604b89e90fae276424389e513c20a344ef86c500861e042ad8b550ca2276a156c33b201d0a3604b828d0faa29f2146c03f008623bc04b828d0faa26ac243809714fe0e240ae89c900f201dc00e804300f601f410889fb06c20d347f1900503ba080c53185af14dd0a3604b87d513d108d612688d2843b087481f831b1d7107164ef82cb131d025e4ba840f096e025c2b3828d02ba01e403b803f008601ec11a8361038a0bdc1568a5b1332276c165834d20263f641388dd0855b159c1468765055a0ac4165949b131d0ac603d807906c200fc02189df134207741a68fe304de3722156c0770ace057403d82f7051a451448f88c700f20d841cf877d2746277c4d0834d07f9071611a8017051a0e7c25b81c50dba549ca3382c704b2186c9d182b0846b12dc24c82ad0dba08d2156c4b7038a0a34379840f0efa01ec2b3807d012e1a44260807702ba0bdc30082ad007e010c3b286c30cda3f849e78ddb20520c5415b46018ace27da260c56713ee0b1ca93828d0596264224cc07b0ace01f425b80970d221df4207828d038a0104021861b0c020b1c16595270982264c4c787650cda0e6424c94b5062a0c5c754461b8ace25b2300c4b7012e103c4b0807b0ace01f425b80970d221df414686f300821d94361866d27461c449e7839911da273c445821d0c45103e2b3828d0de607140208043081e1804195834912ea1df430d89f7055a26443b286c30cda0b2c9e7461b8ace0a340e2839f002e28144c995ab0561184e16595271351159e3ed84b7838a25f224cc2fd26890ff63b2804307fa3f6430f879c881f010402195d52a4d0a360ae81c5090e271210ec315043907160e2870b09321ec4af341df8f0e184a0e2c1c503be0a348839353081d0a3601f8043051a49aa0efc1df038a010c4ef89a10ca21b7c52d86c9096e05744e0839f13ed12de0ae89c1291e281411ac25928cd077e0e2823503bd103e4ca8595132d08d601f804311de159c4c841df838a159c4fb41c582ba010c0e281df1382194452d876923ba180450241df881e057430081df137a26d44d88769096d077e36682690f721bcc123910703be08d48f18481870e1cb211aca010b2a27fa0efc04529d90716366815d038a) (ReplayFast.packedGroup 6 0x2856579859515d2561c8cc8ae724aa2b941448aec9427251c1c389808f170e1c12486cd0f160da2507c66727cd283646b9122816b05d405a4a0b84aa185436c86be890309242404a0984920e1c9d74a07a5824512502c10b2621280e0e581f294031d2c3ae850a8d5b1ad435684a08583027c05282c0875f061c1d749ff810a57724fece191e8a063476549ef805627ba4fdc1d1042927e671a8f91052a3e724fbcf631d220c647ab456b884615aa4facaeb02ea2c6a4eec9d113ba303c2d98c1c93e7369c6f083191b9927c62218701094127be014830a93db4204ab249e980aa08dc04549e5839a07e24f0c6e90dce1b8c5c149df81e248ec1d2817e93bb16e460443bb9bca0eec13582711bb10eee1dd8dcc9137030c44d49db8b72170457d49d98b6216d457c49d7845e055c8b6835a93ab0e7c55049d3895e2aea041c08301120bda4e8c5ad0b4e168c60549cf8596091c95d49cd8b5a2fda4e5ced9031a3892159c2b323f21afa4e4c5ad2ac9271e7f6903b06323aea4e2c30303e9236627988aa8c7f1e4c945451b8f02236446392e30c7e146c3cd49c39b5e06346ce46ef8dde55fa4e0c7651116231c311879d03ae0d240ae49bf869a1e0c3cf4331a2760842189c3b302b9090e11e824306610c4618883131d7d26f6b06850e937715b4597425d84aa09724dcc10526e526de0ae8303042126d63be85a10f75197e1c2865e93672bb41c38b3a93631d4c435c7ad10d526be1cc930c935b08e40ae49ab84be0e9416049a98846056c3fa49a7a3da51acab649a5a17e12824d1c2cb29f52686096802f03e5267e46983d2933b1b5c3d786bf22460994968803493231b1c4c8499b813205ea4ccc3090895264e2df813724ce264a4cbc0f505ed265617d918a8ddb0e7c37649938b7e42aa4c8c037007657aa00cc0192a75263e00c91e8869700641a5498d803245da4c5c01927c1138e00c84e2883f006420f495b8032256a34ec0190d39101e00c8406930b0064af6497d8032461a4bac019299d13d600c84f492df0064a9e477780321dda269c01909a525b600c913292d300645fd49638032407a232c01908c9258600c93a692bf006493a4959803249ca4a9c0191ab924de00c933e9263006493f490b803245f247dc019233d23ce00c90ae91df0064835444b8032112a470c0192269235e00c913091a700648a3468980321a2201ac0190069022e00c808a91971ebc3d6817e8ddb080c37648bd843e08ac72348b38516096c12c817a8eb31d64b03800a91571eacac748a380321d5c184830704b21a72376c6ed225a4b2244fc60f0eda0bec47b4897a22e587a44ac3932ac522260779628910f1b2ca70448782da121a03cc0df00f1049e06f8126910b0c04901487f8f42238243dc75d277521ae3ba931a8f1b1bec3c6476f8d761dba2cec0a50b3921963d7928290c71ac48ea473f8de61cfa429c5b322d11b563b286d4908b05249bc464d832e1932421c10528b90a3e078828e89cf0c040ae444189ce110241ec3a9231d20ee3728b888d2b0ea434a48398ef24a4241bc77918010cce3bc83328007012c001483385e2531240ac6d12271203e3c88852901b1de48fb480b8ef246a23ffc3972a591ff612a959e84a31df412847e58d6257823c6c4432aed1dbe35592468e731d9c39c474f8ece52623a0c77929ad1cde3ca93948e4f1d949e946dd8eca4ed236dc77d29691b563be94b6882b1d9ca4d403d807a105234ac25523191a361c48acc8cbf1fb483f82fd27361a541b4461380320fbc2789147226202dc235405980a2015c02c849f0cbe176422684a10df625c434680591312197c02b8051093e176422684750b361b548c28921239a1b6c23183d50fca184c8b08a608db71b1423183d5274a18b236ac0590cbe015c028849f0bb21134250870112d51a3602b805100b2127c3b0865f0bb21b6c4c087690c5b18b44b2468b8f2a552a332d09f23ca3fc232fc05900ae014422184a10e0211d423183d5233a305c4c4849f0b36197c52889bb149e0e8c47d8921239a01c4037807300ea45845258ff1165d197e02c805700a2110c2508701233a305c83e89890c2628f43c2916100e201bc03980750cca165451f89b91472197c5214665938e298453a8a7b0cbf0e8c128461380b2014402b906f08eb1a8c35484a080b301644c443778bba428a02cc95d129616a402c80570cbe111c83a887d0cca1a2c30985dd0b0e17bc34684751f8e34241bb468d8c26161c0288c6f1c6e0dde29a84470f5a01c40378023004201cc035817b0a060174600837306ee0d843f080270e320f0a345c95d0be6197a332c07100de0702331c193034a3ba232fc059088e21f483a894b0cbe030c0378023004201ac0bd83d5001624cca9a87e08cbf252c4ae85a900b2014473d85dd09e6111c83a90970fc21b44aad86d100aa01447268c8300de008c010817b0176458ca63894112661bdc101896a8c9f1d0c3a485508c5b111c8b0461b82b2055c3cf40598bb6262402c861b146a285421f862d0c2619348a8891f123a231c89b864f00ae014c0c68f3508ea3cea327ca3500ae015402880531c9e384c0c285850e621cdc2708a2b0a9a155c59792a313e5193602880530c6b064c0c78e128c5b015c02a805107820ee482682bb074626ea30dc62d00b2015c02a80510c36)) (q (ReplayFast.packedGroup 6 0x296c51749c38072515a3f1c22f0fc5054e76b818f1edd05260a9815102923b82422c9c31b7519be51d87cd148519a633a866f0cd230ca0e3ce9d1b8221140e38ee894bb08847c54a5b94b6061c0c28dec94b73a140cc8df094b309441648193031e37f252bc425045e129252ac239047e0caa529ca5301be039c6eb4a539b76038c7ce4a3d947a38ac06b8dba81b3036452a8a52949b293471a4a5581c603746cd4a539b82035c71a40d981be039c06c8da094a33e747d18edf084a1292527cee9034e3f3a2a5c049007236ac7778ee1021e054c2a54a4d8cc63efa525c10f084a012c0a6822f238129260c681911cb5211601c8e2d1c6a37fc71d81530096211411784252511291e70781911cf529160ab814b1d0d290e10c89fc94834cc49978e568f531ea43f0466b82a219aa434c5f12ad11ef643487bd1bd928fe7158edf034e3e8251ec0df01b2367251dc25113f928e621d857693d71b143b189ea946f476c3b4933484871de412190c10d1d28d619e87f494673adc6ef8e63038e3c6a518ce871d2e06346fb415582a205521adc15326e20d6a517cdef1d1e06347414a2d81b638d2515c41720c128560c68ed493d33cf40c79052939f17cc2f8906493333a84746818f1d8925b60248e0c8023371c070801091ff036c0708d9a80233e247778dc7044a09b400884a487a347f420583d10a25071e04781c691c706540c68f4290f706540c68e8a82ab05540a48eea90d306340c98e88903f063c70a4819831a064c79847eb809e207a3f1c42710d11ef60c78df88e8b0a4c14c8df28a8b15140a246cf8b2a2c9a310c6d1266d03ce07986211a1a179468946218bce17cc6c6454b8c42200a1fbc1630aed0f2e1d683c281e703cc367854b079503ce07985e10e3a1eac35786a70f5210ec1fb87e08a97179436743cb8bde364a079c81911961eac3d485e10fc21d5c3a285e10eaa1d345f287eb0782152c1df90e107721ef43d586bb0d5e1a9c3d787a90e560f2c07994a1043608f41438b9d10f635846798ca91aea349c3f189b890f71eb43d7887a87971d5c87087ad0f561aec35387af0f520a2c5ce83cb10f716842d48bbf17fd0f2e6318d4f1ac233cc6548d7504de0c5c0a983ca8e8b4b1c3a2454b8f561abc35387a90a961cac3f0454b8eaa1d3421d842f0a951d163a687550a9e1ef42f087450a0a1ae435384628e8b1d543a6854f0782155421687eb17ca1eac35c86af0d4e1d143d487e10e56144c87e868127ea022a40cc6cf0bca35aa3dec7bd0fd71d543a6815f02da153a3dec6b90d5e1ef425147e386760ce46668d3b02be27a2367cd8d0f5a1eac3aa874d13a21b3c2a78cc502da1ef40d38c848f7b17845dd46cf8bc2057c09e811119d22eec6c681a119090c8e3bc83230ebd19f633e86cf045a087c80446cf8cfa3ff4111901a8cfb0884117822b200519ee18b831b1fc904860908af48c87058c1a54621845e55422bdc23304210f2ea9f8365103221e41c543af8f0e264a1aac30910f500661bd837d00321d4c359954a8033459484e801886630e94934886527fa2662164ced11e96063470e425184a2067c0c4819b1bfd094615f8187030a382a10cc1e3075e06140c58e1283c7078c1d7835483c7385c76481a71ea5071ea0a80ac820f005c5a54095860228ac180875d0e9602540838aec812b0c045798763012a2bac18289470606235c567821915ee1e243d08a190eba0be43a5860f0d92078c46688ff2c1e2bc426b86d108c60f541f181c712c5078e3c490710ff6238c2cd857b21462ba20e3c75b0eae18847f8866115e22bbc26b86d10dee0274234409586020254576875d0e96041e32883ef0f7902561808a1904322bdc128809506020c0c4a383050eb61d5c37e8595142a2ba4368957329da417c052c3e3006902561808acf04322bdc919892111a22a840528aed12da2bc404a865d0cfa281c577409586020294576874b0606086457b8a19159e48cc49088d1154225b457886cf06621bcc48f91b711b621443c487a1128625143a982f9239e4b0c0f18aef150e075c308820323c2190c3668247038e41cc1a38341053a0a8c20d83cb243a053416480950cf61fac3f18763020d25b636293c113464ea454340a595420c041828a15014a0c0450c8acf04322bdc3ae83032466248446d8a2d15de1b242ca8ae9060a25b450a85890de6273c37b825195e209445794a2da9662bca4e7c8db0eb61d4c3ab80270d7e2bc436f948b150e273c57740a5814a05ea50ac59521322ba210cc3010fae2bac10c8303060a1d743e6896d928e16544ba8ae884330c0410c87d715d508661808a1706021d4c10c87070fa2171c57587d5142a2bc210cc3010ea656145728acf128e28641828aa1018608642e385d115d6051457381371c161f548f88af1095e3caa10cc7532b0a0c0c18090dd12da2bbc10c92250406392a515c77315e928a69058b1c944f1a1c21790fd29d128963288b1c944741d43f04a1d8f0e2b4a50cca19143a0e6c510c39315c5287650c8a1f1442288c50e83930fa62b82511c3932b5d28861c987d715ad287e1cb8393153d287650c838f0ea61c1c3e8839315be2874569859515aa49542e98ad905122b4250ec5d11437165456a4a19871e0c04567839d07422a8457b87d70faa1f4c5758af1142a2bd250bc59515d1) (q (ReplayFast.packedGroup 6 0x2d542358c3d091e140c08094bb227a05fc128454b8312063c76d451592761ab2205c44317f10f3e3048486838f1dd430a8505079e18e2067c0cf038e17ec92a85d6838f1c2c06785fb038e05a4161962b0f9a175c84c85d7219e042c2c4927713362d520e3c0cf0bf6121c0e380cf0bf61f341e1816f0aee02242eb84ed137a1de41b041c78202033c3e587ab05ba071c36f9204838f033c2fd870b24920b7417583bd07820b1c29287cb0f9a071c84e851524a6494420584b50bad14564f082510586014c0b1808b08660f7c8708a77145a0a0e14186c30e2223b444588c70a2a1d943b68ac88a2b188c10e8ac11592444455e4283958652a452942819d4219a47c489b91f5d0976a95840b006608420e3c1010e160b0cb1587ab0bae16245aa827905021afa067c0cf02d2532412e87d7058630f451c857700ea0224929848705060ca4867810b038e0e9c4c643cf82d243dc28a816a84bb033c0b494c907821f5c161857700ea0edc16e80d104a2433c08583b7038f49dc4c640cf8fae033c3ba86d9038e0f3c92987910dfe15dc1e8928b010a196c12e83d7050d0f3e3eb870b019e436c90541c78fae1c2c06783b707de152a067c70b0fae0b0cb1580cf24a649448fe840b005a0f3c03540cf819e1c2c3eb82c32c56436c0e3816f02da058c3e2934714e51f1619490a30f8a0f0a539cb7916a9071e3eb870b058658ac2bb843314e61f5c2bb84330e16033c161962b038e121c38582c30aee10cc16b8a7d21b64a6c194c32903c529f604c806b21461ac43e887c5874e05fa0e3c70b2c5611b2067c1c707821c2c3eb82c32c561f142bb8163057e4d1c36f846908920b7406742bf83c60edc15f47c58fae1c2c161962b08661f14539d34708d91f163eb82c30e1610cc0e383c12c5611b414083b716b609420e3c70b038e494c53e41c787820b1c38587d7058658ac080826921b62e041ea84330a0615dc0b781630f8a071c04f947d107a033a3e2c7ab013209e485195090f8a04ec0be41c781b228b40e38a73165e2ca459586e32a052e0616b846d013201ac358928e96fb3e643868fb296f31aa495040059fae371c7e880051f952dce35195a694fb49442058a33a99a44ba0e3ca7d024e3ecc5198317038d28b63858b72829328b40a44b779f8a0cec7774b758f5604ecad64b73a89250a25b8d0990bad1046216841096df01742364b6b82d2488a5afd0dd0e0e57125adc1630aee1fdc21982d729fa1f425acc505187a11b25aac6df08d12aae361876527b64fa253fcfdb20260c64758428381a2033441e802b042904e61418138933f267c01a49b993723d5253bc163147215dc0448433267650243ba81f685db0bb47498e97062a3a624b6ca7712da3af418c8fee85633a541588f9694ef25b418b83151d4d294e10e8ff294a3065c0ca8e7094831b1491889989387270c1658a910cda2d624e1cb750cda2dda4ccc76b2c3d25b67f48eb7063640f2335c14b007900160028eee8c6310ec8b5454b8eea437416b85130fa213ac35190db0c61129652884a48967063c0c68e70809f013c4b6414982923a140a68e9686b70d6c0c481851e110d6e7ad818f1d95016e1ad89e921ce294c52889fb1482266402d866b0966270a292c43b0d2242cc0428a58824f152c09340058a4a0012529ca770296055c782870d1e4129460728a52894b294c07480e11b810d6e52890f114d200443868dc11f523ba4070835b0ce6129253ec1271d3900467c48faf1f463a8418c801094e717cc2f390668cdf19bc0c2818b1e8519be76d81911ef10ca610c866f14e61c341944a51a1e229a47ce8a511b7529ee81b81911e1d29e611d8360949f38ec5278eee94b310b48e84a4f834a3f1219fce851d3606946f8433b86760cfc7c6425194b20942523ca4f148e06340ca8f3a949f293c71a47f7886e03dc3fb84dc94971aacaf446698e161a1c52586691f5d29de0a581571e3529d604189ff0aed29ce4718e2694c7066c7a4432994c606140c58f3a80d301a41944a6180962982538c1951bf9198e70786631e5529be07384252795298e7ba81911da929060258a628593039452042bf948a0b22128c2bf04a2385c0d28ec894d329a474e433986723b72401c803148129b6765818b1e2529160c2818f03223dc2194c32902450b2612882c9032637f2516c1511489200e0748a2c8fef536c2bb440f8092023c01b87f7081e200c16580ac94a312a40718a5094d7089c1178fe094d33a543868ea08c3f3e5c3868fae86b743c474e8f8306320d6a01dc03b0c3e1084a12440f881e20249a64a67879a437a531c04f009a3bfa530c04d0092380a52bc191031e06346cf87cd1b45292e113822f1f111fce02a823301150ca65308ef106363c5a176c329062e0c647bf4127824e0bb46f88e851b4a3a5c5258ea0824f03740738df080b7016c21287f3063201ee790818d1ccd016e093805b14ae01ec79082291de101ee0348817031a399c03d8e3e94af089c11787f39df2063472241278072129409383191c0e36c408780492381049e25280391b5a380402481270fe5152e25480d90a9601a440b880514c6295c6de810f1c59298e71d810f1b8d152e25480d90a9637fa530c31706323bca52fce61031e381a52dcf9d1eba06147874a3b94763d6c0d28eca9477067c0cc8f08945f) (ReplayFast.packedGroup 6 0xa9e4b183328507038c07480dd1b390a061838034839f073c108427988864672133c31b1d5e0c54751416b81ca23fa0a3c6df0515049e351961482470b24401406980d2033e06781871429033e71081851c1d00460088ed51c4206947b64011819e004470740cf833e066479540c98e0e0342050c9fd0142061c0c28e04814338ac0cc8ede80d33ba471a81991e9d00460cd8e70800b1c2c06787d7079e01a421b857702de0284851800513d205fa002c0a10fae01a421b857702de058c38582c30d220f3c33480050e0a033c06483b707521f24091848b27c6032c015924b21b6482c0fa8a2d0cde0042091c0c907520edc38580cf0fae0f3c0508069086e15dc0b789e90586058c0a386910cd200143d5812726ae436c32886d721a649c40e581f304ce0c340468a2f0432078c521812301ca205c40280af14ae36a2093c0c907520edc06787d7079e028403484370aee05bc0b186910cd2482c4f081e3145e3eb45218a390cde0c5c4e140c98e16033c3eb83cf014201a421b857702de0b0c0b180710d2219a4002870521ba1f441e190db0ea61d4417b920b21c2046c8d2825109160a9c15580c903aa0292050c7d700d210dc2bb816f000a1c2c16184430d220f3c33480cf0ba61f34050817f07860bdc5da956f24d2116c1ef40a1879e1f5c03484370aee058c002848f0f9a0942034c7d70cd20b0c002806902d20d2ca3487d700d205a42bb8075000a0b0c334834b0a0e1c1406787ab0f8e05ac9f1871c80d3001438280690142049c0bf912f074e110c86e9484824f1f5c16187050a92113491d849d25161e44a30915b00610286067800500d20afc1e787d70cd20b0c38287ab0e16110c46a849d00a20d2c0b789e9024e0ea43e480cb050600b40158029014227bca308211126e278419586292a55049e3eb82c30cd201a40028705088612741a5816f0c862fe41e780cf0e1643743e883c321b6150c3a9920b21c24694516828080d30f3c3eb866905860014382846f019e1eac38585d30f9a1f1c13c94a5040a05fc8f3949d225e110c141874b0eb6045c180844902fa26740f984a1011a14942168a590a62051c0b78211052201a2062c18f03263822034c0d9024e1ef40348811102e202440280c4824f049c526428382022dba13cc7c70f9a00141e787d70cd20b0c38280cf0e1609e40b1816f07860bdc14190db04a2125c155865a850310445bb828085071c2c06787d7058619a41e7827902de1f341e182f722ca058c00287d30886484c4f08283092e0942141d1a5058e1c1487384a1055628b414186e308222ddc56d42798fae15dc21982c30cd20d2c0028705019e110c2a0846c82d71454250827902d5152e41b8b6a818b03140578a571b310f1693883c488934c3c3ac813a8823152c7b981851e610ca67cd819b1e890afe9f188d484bb238c3e28e14800b1f5c002405b8ca2218c8b040058e16001406782c300b6097405d84490052081433493e322c24bc41e794f3057e0ca212ec5fb000a033c161820516e1090e37186e716010016385800500b71814a1340058e161c744c687530ea209743bc89bd04860b5c1f7879108221f2494d805b21460f3c9a490e121ea28b40b7817f0cde15dc2f08004931b016c85183cf04ba1de406787ab0e164a6c4c685e10c0a15cc23689c514a60f441f78301216628b40bf89b8931b1de43d582c30cd21f94b1587d108da27141d983ef1319016e1e7825d0ef2033c3d5870b0bf61f343e387cb0bae0b0c3349255213258ac23693490a4a52bc9088505086647f44e28a530aee0c0c4fd816f03ea0b1453a867d145a016a4dcc66f0009097612e871d8a0a11b4348c6051879097606787d70e3a26e4348929b04b91a463eb866929f10976385825d058658ac334843b21b61a4452987910dae19442338863a806218a12ed0a30e1627a40bf82c32c5619a490581fb14ee1e44945825c94ef28b43378a7693d30e9c8ad8a75078526e638e870b0fae0b0cb1587cd0bae495484c846d0a4a52bc90884330aee294c0b78a2d149e27a440c87bd137239b418b8a5e94ef3f4417689b894a747f41f792508e3b1c2c3eb82c32c56294c38e4a73a04e3e640c88f0694db196c9be81d12181294e219846c947308647358ece93c3263487049d396fa3ee2052c8d7014a267a4e2c75916dd26e64e98ac0931b2714195496992c643823fbc7810f061dfc5e0431b94fe0c6c18b8fd8809f012c02747c583223a0212ed25304ba439a3a3ca6d032206147b046ad8dbe22ca334c0891f79102e0ab803c84f325a45b540cf8fae033c38282790cd205a420585768cd319a413c80cf0d5a1e4416b845d217e110ca8346ad8e161eac06787050cd2040413c83cf293e4a2c1d3929b2712110c36f90a311aa2fe435f817f115a15dc12b8651010a1a44108952b145a19bc0f1466984f2033c38287ab0cd205a41618c3d0aee10b45fc849f0d521ad45bc82dd14c919a613c80cf0e0a1eac38581010586110c36f938717f211ac35f857707de0f8c12d8257010a01c43488035240e54ac85f8a65185d140e5608b31070a2baa231cb4d15e60e145644279819e1c2c28182790e8e1a9435a800b0eb20f5461e846284f31f341e787050f564e2422186df0d7e09e41e1816f14b21fdc2504503819e174c3e387cd079e1c143d584430dbe)))) (q (q (ReplayFast.packedGroup 6 0x180452c8bbf10f214341f78bbd08ba116c1f180db176609bc08786ad100e074c054828b10b625a412b8bc909fa07da4fccbc1176a18024efcbc113be0b5430049df978202cc22f81e310f318040788a5913a247e45df8bb927122ecc13786ad0dbe2dcc4108a648d5b2a642ca8a8c8b1b3d4c0cd8eec82d721a44fc85f30bde38dc14a8f9281c31ca4a0840b39782180422f80e1140a02cc0b593bf0fc105ae8668b710fc102ce3008a590216277c1db816b13ba2ecc5df826f0166201c43c817f06c60e342ca86ad151903865e0860108be27745e580e105ab1ca43f040e194e21804286845d176629645df826f01c202cc403885b0fc21c2c2c682d497971804286845d13ba2ecc52c83b3076e277c5df816b04de02cc403885b0fc22f263858723138a0b625e2c70b0fc12f0622f85d8977f40e42f88fa0977b38e42f88e7c977709bc1644bb99b2617c46894bb5898a1f825d9cdc50be237aa5d6c7510a152eae1cc9108974f2bd4565838315312e965788b49070e2a525aec3a107362b3a538ca7116b92e1650f8b84973b17bc2f88dc088bf41d422f4b9981622c525c2caa10b1b0e8c2c6486990d22e147ce4b958f0e1e245694b918d8a1b1c54c468d96a21a3454d4b89933622ca4fcc9f910d217c480882951cf12e162f78f9e8997132cab2445f88be1f8253fca7f0bde17c47df4b838836416a5c0cde90be6370a4e7c9cf1fa217bc7ea41d5842e075255cc18f03263842538c5e30bce3f023f1c15b0fc5254e0a68eea8b1b0e74571445f8b1a2ae4300895308be177447787ad14e1133e12f83a5099d117e178914f08bd2df697b940096ef0e6c1d18aa096e30d7c1ae8b5a96df10c421583d293471b344d14a7fa09e17cc7e0458d89da1634368909724362ae4aad94f114d602ec04087db133600bc08b810b03ea143c199868114fe024a55cd0a3098a177253fcb9d147f0e1c33b476f870e0e2455c468195ea28fc5a64671882e1fd22c6c58d09da0bc422fc5dd08bd162e3be939d0f39117e3d6858b0c021ac453f845e8b1b0bc436984ed0fb61eb4226890f0df6163401894ad2b5a0444085850d0a1e0f543ba956d098a269433880b90ede1974a778681011605c41a48a6b0ef22ec43bc80932952118c50f93388a3b1b9428e858496bb3f0c2f8905494fb063473c4a71a9da3ffc1f1859c8f1741fc3f6878a8c0329f43004a5994e229625adc4db09aa022a535ca6b0be217cc824462384ae00d22c6c4ed0c46163253fc8ad16f129de08595ac8c0329dc3008fd2921f1eb44874a7d8bc6179c2f28fcc94ef17c42f9906294eb1da49f74a718bc6179c7da4a6b9f6a17bc7d94a599f6e17c48254a579d86410418c8ff694a738e40d28eec942b1c5c50a403b801600ec01e8d20820f2d1c578810715b9292e05b80a494931df483d4a43802e2b5251fd5c316a128f65998a3b95ae005c57547458e8a3ab414a8df894731c5ca7f4a378dae539a517c6d10d7a0994525846b09b602ea234c4690e2e1afa50ac71f0d7d27f67668e1b031a3d1a4f7c6cd13b127b63df891d20fe1fb44f689ef0cbe1e2c5ab49ef975e52245b649ed96ba2f9a4f4cbe7114a2f8a4f1cc31114a30aa4f0c43b086e1caa4ecc2490fe1272e79d818f20a12716116822b2089270e3be876724660d349594883a322220a174c05100ae127a172c2e505d2022a4dcc8410e552696368957c93471b24548498d8056573a157c2af220125be0d08e308f8b28ec3e2493796122c14572801715a124ae6ff82951db923fe22595328eb31d647198ee703323d323acc7591c3e06347694759830e061470641e38432078c4e5819114e10cd619a8d1319a606846384335866a33cc0ca8c6c866b061c0c58c8a845308a4117867d066a3f622d0c7591a26334c0d18d0486d70be404a8a1906d5123e24785a091c7044498848d589e6425a451c8a3166616e458d48a38b4616b4593475b8eb6228a44bc6e5112d001e20b8006917f4dd4a8b421982e6086205ac395016922963648a3690c716dc96b481f8d8e268a40bc6c513c520462e688be901f08ac5354445888a568a406c6e9257507c60f894e290131bd440744f5805e13d223fc79508fd20163b2892a81c71dfc406400781c6001a084c7670211101e3ca840690071de44b747c59caa38140cd8e188eb31d640c5819719c11d666ba818919e51d1eab38f04856f560415b8e05031e38aa348c39b0d211c765278819103d19e633c902e8d2327b41b54679aa423e6a33bca97150e005c542466f81f61372334c789156d1686078962a8b3f2ff42cf8b090b422bea2cfc59f0b522c9a321cdf51ca20c6471e4629a7e6423433c46238bb2177422690848c3f109433b4605a756188a1e6c057006a234c1e685128a931dd49c84543930624f400b89428a8322944ec8afb0b762c2a298c0171789129e8909125094d14968289059205d14565ee93e281cb145407380e5206d14567d080e91f9d0b7e30f8fa885b70b7c16d808a889f1e1c3dd844f0a5510464f88410894316545654449a7321c4a219c6c30d8e2a42216d09d24e20df2208c4431082269423643df9b6e36ac0ce8dc4869703c491d431b83d218e212ec25d2a510b261648a3e82d705ac51e42c99492544c78942bf8e8e5462155cfa31e2a063472e4065a6ca0192133c26714fd) (ReplayFast.packedGroup 6 0x477a5f6c09100160f5461f4be799ee5114b278a9094bb08ac52e4be582fe4d9487a47b780ea1eda5f0cbe119fe05346574be18296055c65c46498c921a1a291d0310a463c3a53bc6b30d761aac53b435b82ae0d6a527c8d30a1d28ae51585da93fb29343868a4e86b705340ad8eea86530d6c1948ede833327f45f08e2d03323b825f0c187030a381a2c4c0a70b1205f25efc07f10fe01aa03dc07b1f5d298e5ef8be114c63b8a5f1cfa7067a3e3a40cce7710323f121b0c08701120d825e8c3d500162f441614be1831e06247674bdf9f623c8c0c28f6494d31dc4534914897a314d402e4a2b91aa17724a9c425084628aa06dc14f01b6254c7d54bcf8c2e1eb42269312979b042c4cd4bcb810e26825d1c6df098e5472206d0d7081907ee501911d03f50a6614c8ba297931df49e3879e978f09649384bc189d61d24953854c977f21fc0964bbd8e9613acaff90f2853f1bcc14f4bbb9d66405418c8fdc977314d45b54bb58e924a522a8c4eb0aa10a661498298975f402c80e82951cd1046e27b83090235145623694ff0a2a54323a4c7430e92153a534c1010a5d28de2b6860c8a7314e48ec49d381e228da16fc9d305be0c5c534414f82b2053a51bc48b175d0ce619c8ee093cb2ed493e467b8cf63a9418a8eb485330a6472441cd93ca073451b4bb5a4ae530a3fcc4230ff12ece02680491c8d15a62118568975f10ac26e4bab89da143a5d1d3ff1ca5220e2ad92448aff0e64441857e937f1d9c4df45318a622f7a520ca4117c1181636186048a3b138428e4b71805626e24efc66713bd2db660c834d17852d5e026806c88e71b9c3338472808308ec0204ab985de589a555d405294a143a52cc1d7148f19b45554a41802e2f1a51ec7630f35284632e84a9148114c62988c1e941719443f381e90c2527e63be957a93db0b1ca8746138dbe184a4f4cb29278227aa4f1d4f52a1d072617d81c893bf56e4a7a881e93731b5c4dc495fa1ea257c41b49d1a9ea1c3a4e6d20b16512716277929293730fbc3ba94e6935f19b493049938cce27aa4acd3c1165124c638380768f2f1bdc3cb454b8f5e152a106c20d2705243e4d7880fa1022eaa14dc29905364002114c6af0d72128a112c80f04523fac112901a8b1b3d240ce8ee282a716340a98fc2913f07547a581a91d9108b63bc95cc845308b4114487f810e01fc26e4843aa161a62059c0b31ea23f040cd8eea8fe318543ba813a8fcb1f943f88f2d033239ca3f8c19b033e3842358c6b10c4a066c709468594160954a0f46838d0a1a0c045407980f23f0403c8f51033e38da25bc4b71eed1f967118f6f034a3b5a3e1cfd303124152358c19f0c4912de81c8deb1d8e412c8218843260a12da354c6a90d621caa2c6c1530b19189673a8f7103323cba2fed0551e7e066c7bb45338da226e2230cab92bf900b6147802d25a90ff673e81871eed0dc61fe818906e10ff67b881931c49054e0a98a451db2065c76841d5833a068c77241538312061479740b3a55e054a03cc0791ede061c73940798312064c711406590f637ea001c09120ea000c4ee81d5000602cc850890e80071fc40ea80b3000623bc6128b33161a2cc44778b1b22ca0d9c3798ad7073e1e1c3e1891d09c21ebc4ac8065280a078c09b899327123b647768db5199216040ac887f00f1019642c8549106e2ca444f8ac080071fc40ea80b300061de418090a329720ff4085812b11ae11641328099013e452c0328461117e2c3456b8a8f026e36d41db8bba88c31b7c1458b550a6611aa22cc8d3252600d21fec7790a1a20e42fe850f07d20fbc1ae835f12be234c0fa890b062302640a340038fe207540598931184a52e459980030622042ca0588d702fa4d9404f84590dbe45e49a043118a1a45741ea83ef24d22cc45868b1b06ce2b04594878709c21dac36492e90c1e248448f91cd236a0c4431240039262281404c87f1126252e447980b30f5e075428683fd07c600d408893890006116635688be80071ebc9c4850d07c60fa422c846104b249f486a80b921be51a400146ad8d5a2cc225fc2592875039617787e4818339d4797818d1f85000e59780030fc21c2c1d983b70e2a05247d680e50592291c12e89c50f3210940608a11097d24c60ea90a2921f273460785bd180921e648f88c712424734336880b0eba583a42dc66d1015075683a81d4903b1d9433686e5213e4cf4490834911a24f0c1e1480785ba032a0eac5d903aa426218dc6d9063507560ea85dd2ada1f822c3cb31103a2a3a27ec13709f914ce218890a89fb14cc0d941d58bb2161c0ea84fd0bba4ad43bc87ad0166497c949921b08c216747ff90d316662b5ca108aa9140e2caa27ec7790b0e0264287812902f507562c3880709fa07542ee46ad95820e2454741d582ee081403f80810f5a026490d8931113a07ec93483e308c2167401a90d303a913f640380b3040a01fc8718587243622741ea8b2f0b3617743f086ad134a19744f489e3073613f2403c7f10bba096448787e08fe302cc51e8b2e8d5b1fc43568389238d1fc65d78ba3070e2d5a356cb6d07062f9a27ec77d13d9095e3b582fd0fe1053e0a7825688bf08bca5f43c581ee0f1216aca970ab62a2a059d0750165095e0ad8ee081b7055c0a58f1c81672f0430082d513be4e4c4fc80b31782117c4e889df280a)) (q (ReplayFast.packedGroup 6 0x2d7c1434a4d8a9a1d242759601249d198e0d1819d1e4512ce52684b30cc526ae38489aa885710ac5bf4bf1845608bc3884bed81da31525f5cf9b1caa061c7ad4be79e4a06147db4b8b87422b5a4f1c1e3258e2e2a446d28d262e1e4c446453d93c614f494d47b5ac0a1ed25d6c5d100092ad686489b88d371a6c9f84ab382be192e963864b02792ac63a18bac93b7276c59385b716112abe0ac90948d0b074c5b98b790d091fae11787ea955b044494646298216027c314817c8cef19dc54d4aa9a0860c5c7634a7d94fa3ce24e8c6e90cce2744adc41cf8e0244fc35f913b039d06f60df81bd01152a9e09b8b6a954b15d42b988fa93c722348dd49b7846626da426c9e32b710b068b2926905ba0e9416092a884e71b345f0884d04e52a8e02991f2954337146dc81891bcd2a7e4468144953b11ec44c956a90df09341cb90ad10de4832498c3a7233114860fe82c71261034e2d6839b070a148432f890d123a420a051d2790146034a308c39707462bda1b3c22d156a2f9c55041c7a436071c2a4422d845a1f4c5598beb15521654ace8aa6845b08b4002939e845b2ac45f58aa9154a156c54f81371542287c3088aad0f220d9c11695851e5a04fc8a5931700f108b63e98ab317d62aa455285a70f562a843e6904b1e7e0e141168a9c86cf2fac55485a715420bfc3d3836720f22a9c0bf817519d6018a308cbeb15522a94558855b0b4e2a8454f82ff0f4e41e43088063254a2a9c26f8beb15522a942ad90790faa2abc922944315452fae55087d7156a2f9e54f801715612dd61818b74936f0f5c4db4be18d9a1ed25dccb4b116e2bc25d3cb9516321e045a74ba3a10e2e4e8e589ae971f28141bf462384b6188a2fcc5f9174d2e2e5c58e9f1be206847474b8b971637ec0c38e90971706540c58dee88b7116c22a86be96fb054c92683708ebf555c57b44a38cba28f2210c6fb094505b68db8b6a82a7054c210816c84631b4c3af420f89ee083c1184b7583ce05725b5c78325f9028e05186be84271974333821282c305848bd837a943b13acab048e9aaf223a244dc3a311350ae68f882b9056512262448a1c83f703c4908400b801607ea53bc00b14ed14e6005853894cf002c5dc454b8016152a4afc00b12bd0c8e0058322845b002c1164a6580165562528c00b16f90f1600583c4942b002c50a4a45801656b2234c00b08d1290e0058a668273002c09c4a4180162dd251dc00b16d50cc60058330941b002c50642b380160aca46cc00b11b122b600588ac933b002c4ce45478016151a517c00b2a111256005849490cb002c4324a21801654d250ec00b272d22ae00588aa93fb002c5c94877801621da34ec00b0d392756005913c9397002cab944f5801613d24cac00b20bd263e00590ca9317002ca7248af801622ba4b7c00b270d009e00580269277002ca56491b8016531a280c00b0a0123fe0058ffe906f002c41b409d80160272242c00b090904ee005813a8927002c249432180160c8244fc00b25f12236005938a9103002c9c448218016208202ec00b00b91fce0058a648f6f002c48d476f8016448a29fc00b0a7d14be005852e8ebf002c86a41838016060a35fc00b0d7d1d6e005875e88e71dfc23946b7869a26522c6c58d168d1ad610f943e8d63290c59146a581ce1fe21cac39513a919ae2dc8b1e8c331df43c48ade87cf0f9c0fa461787424f2230ac1931e31181e7308e4b067a382a2fcc76f150e0e1454144818f7e4b9498084808b1b2904610406580ca54522bfc51d163216cc593451d8b7216fc58545158f722d7495a8b8484bb097416489fd0e1a29444e5448f8b1a062c0c88ece82db054c0b6889f148a3b42240c787171510860cb889e86e310841b881a3032e06ac70b437188420dc47a9819f1c711086210848112de3d2a240c18b032a3872210c3711f851036379911f228a2872205c5c10b7e2be21fdca2115ed0fe637286f116050f662618514878f16c428e4257870a095a197c6f30afd0c960b986b085d30964517423185d223fa100d5e50e81075605c8ba2839b1d2c0e6416d831607520a5c2ff171d0406369875a812317e4247405ba426016a031c78f07f10186180898e807b1b5c4c5403b8d9a1202005c0630015003651d8b2e8017185c006805500ae1edc0058c3712d5002e00686150c2e002c4b289790cc225aa005c00d00a601843db805700aa002c1ea8ccf1b0e052c5f5832f0079003600583d5211e2fac07b8091086e2fb435a86a50c2e186400682011a2a10840808169187a022c28b942b0c42103468483c707b2220444683fb186e08c43f9816c801b002c1ea908f17d603dc048843717da1ad435286170c32181c0808169187a022c10d94590bce50ac310840d001a14dca05835d0815003630b86a50d6a186400583d50c0e2fb45f5810128260244847843702d203dc045821b28b250ac310840d001a00ec5f0803d19820614672403ba88210dc07b81690116086c0068325036e00ea303c00d00160f548478beb01ee024421b8bed020205a461e808b0436181c2f382011b2e24ec29b8d870cd6333a100c00b07aa0804847460780160f545f58bed0122423c0809413187a08048c08cf5163606142be8ccf0a6e365a205c00d001636142058d5e82db1adc352828700160f5430a8be680c702440b680630c0e) (q (ReplayFast.packedGroup 6 0x2c45868b990fae2c62058c4c1162e2e6458c8ae7016208b40e98af9080a1c1c58a8763131e49545458b0f070e2f8489382e083a70ea42ca9199161502c62608b1701622be40e984058b2a2c2a0e9c4c1162e2b9c58a8499157a1de45cc8b190e0a0a443b186c50e161eac2e9844d0e6a2c443c890dd076e2b4c48c84ed0b1e2a2c20281f10132074a39ac44d17322c642e98b1515ce199c56991b102e6163a397d0a30afd02c60588b1709831f4c46440b195ce1bd40588b190d8a103458580c3072e1f5c58684af0b56126455e8779162a2b9c12686f505222b4c4e884ed16221bfc40489630cba0fc438784c108f902c61cb803b09322a2c0588abc881b0e5c21f85b702ea22ec39d872f0e6a1cf445c4061a2aa0182058c7b9162a2e9c56980b1256a0c049d48367072a2c3c20688d78d86216a469c39b007523265cc8b18910b0f8c31148798fbe167a426c66d13d520762d992e0901f17249f6407580ea39e42f98e3688ab11a422a8532900713c4184875a841b0e9412f820c8f830f54332477787e223c219cc0b706711a2e407868a8e574bbc14046ef87362722375caa9209511d62d29111264246121cfc8db10a21bec3c286eb048e0e7c10186ef23c20a8c14e83f10cba02f416384750e551d6623780c30bbe537c70940c78b92102406347378846109c82e469d8d661aac07887f28d270e9495a81c585ba071444086848d171bccac8401fa13205e400f801c8d1325bc1b346838ef221e21b4c2ff06d108de0a08820803b007411b4405803a101233fc01d154919c600e8a0a837b00740de4623803a188a326c01d149d18f600e895e8c5b00743414459803a1162309c01d1495000e00e80028bef00745ad42e5803a0b9216dc01d05b517b600e8968854f007415345eb803a267a052c01d01490cc600e83308b870074506459d803a2672272c01d0c25040600e810089c700742ce4061803a018201ec01d0079134e00e84e2883f007420f44cb803a256a24fc01d0d39123600e898488cb00744be444b803a25d2224c01d1005103e00e877687e70074269435b803a119219dc01d11090ce600e8960855b00748b94285803a242a111c01d11f5070600e88f2836300744774199803a112a0bdc01d11c1050600e88d6819f007446940a1803a1a2201ac01d0069022e00e808a80eb17c42f78e3480e72e745c0407180e20cec5f1407186723b92037c06f20aa17d4828406f8bd617b2034cbc72691016650d8ae080af069476c4055832238c2029c6e5089101462fb88c92b25011e3be8692804744dc9f8402185f21ed200ec01d20ea260200ec059003a0ab402880530772078a00ec01d13120a144b886e500ea01641c787c11242214403880570046014c01083a512820d9c034806f008e25442e4894b25f624bc2b684eb258a193ca25404780b200844a083a506ce01a400e8989050a25c43728075071e1f0449088db00ae0144023894b098648544f88965291625aa023c0590042250409b838f074a0d9c034806f0bc200744c4828512e21b9403a87c1124620a4493805700aa011c02880530186380c0d88e0d03fe0ecc2ff8141019e039c1f993ca80df00744c4828512e21b9403a87c1124620a40b991e70b8a170c4a5910b12a101a600e82850f621f82010c023004205ec034895d0b2a42644aa4069803a262414289710dca01d402c838f0f8224744a3865f004600840bd8927008e0144029806f00e60edc1d985fb0bfe0284091819912f201a4115835b002e19c2037c3b900b301d400e898900e201bc011802100a2014c02c894702f60e6c1288bf50c4901d600e89890b7216fc2e0895512a241f44a5405980a2014c02c807501821934529407580a2014c02c8325003a262414289710dca01c403781b50382250441189510c122a8a02cc07100de2fd400e8989050a25c437286c500de015c02a802100a2014c03a825102e6479c24f895d00b212a426e848d128211bc2e789d50c2e0e844a880bb1242132c317813711a206e40db8e0b1dfa3ca46d987130446106c207449f80a2014c12891e7003a262414289710d8a17fc4bc881d0c590a163ef828500e201bc02880530382078c156d0a323cd0a1600e898900ae01543ef895d050a25ac33f86f70cba25e4345876312822544919932122210a163ef8285182e007451542858fbe166c00e8989230a248444c88510dd6008c010805102f6162446580590952305c4a58a2106ce030c1d1890f08fa1a7c3918a1505460dd431e8e7680e7015c02880530eb1007600e87d512e100763eb895d12f2300c4b586e30f620154028801d12660ea441e870705760b1449782c704be284c4c9401d92f21d8c601896b0cce01cc38580750d1e1b1402a80511282274442682850be60ee400e42858cce015402982032a220ab478142818dce139211bc117050205ea0b1c77d27be503a063d2f5087644fc11b87950e02552c275828502c6022c536849f018e1cda536c4eb050a058c97a87950e02552c21d913f046e131c0454235846a2d024b1c79114d910163ad8963060610124b1c77912c61d6a5fcd027204a17ac7cc4bf7812a227a5f9c59516452d7e5468ad513be2c7a54ec6f9004d243e2e086f101862a7235ac0c30dea4ac435a82a28ffb0bfc3c4890e892b1eac38383a90d2a095416e87fd092a) (ReplayFast.packedGroup 6 0xf6455e95b31242473404e8097242a2b0c7f88ac887b3027404b8009157e48545618167158e223456685c907b22b241ea85b90cc9147e04e80970ed2485456144a3911a19a4566409da0ea027456543958fbe1ffa0b3c16706ef1f7c04b4167872a02760b380098f5a002456483770ec6128c04b851f158e1bec83e8abd0ac2247c46391110cba1b44ab689a5013a2e5a2b0c88d159a128c04b800920fa2af42d292ed156d147e004907d0946025c564888d159a2af42ad85a52b42495456144b18fbe2b1a1bbcacb0fba20344468acd012e002483e8abd0b4a2b242ad95a106ed128e8468008872b1f6c565400980122b2c1ca84798fba025a1cacac900122b2c55d87db111a2b34152892111a22b1c1708377911e2b0a146c88d08f22b32004cabb00120a3455e8377088e28841b393d7012e22345668ac9054a247c4638921113221443be85a9213205cc1ca881b158a17c4251847e86ef223428f8acc851b2234146851706ed0a363ef800995762b1c4568ac9111a2b349eb8abd2252248446885bb0bc21b143788579276e165c56188c30b0e0a34332938f0daa15842af84b117e20022456cac7157622345668097115a2b0c56488b5854a449417048ad89da426490d93b10a91223656487d5158e1f5c04b87d31596223455e8595157e49541038ac305122aea446c7d30fae2234ace8abe911b1ffc565488b8fae1ffe2ca8096872b0d9c3788173156e0e543768203157a4f5c40d87ff108f17cc04b480d8fb62b1a404c7d7012d196e32d94a70ca91fce06886fb0fe5200e806902f052a39d23ffc0c322190f4e27c83d28a0717d428147eb8e4229423d4c8cb1489006695f80188c5b1dd431642a98ece0aa239bc7651819152e3d5888c89ff13fc2a5441988321cda34ec6bb0d390836171820c8b3b1ebc40144cb8c46132a031c7a500c506660a0859c80fb066403e44f5805213d23acc42914851d3e45683c4814b0f340524741959e2adc1c28ae08c5b0fb431695a48e7325fc5a74663955a198a344d27d213a4fdc00e467b87460e745eb42d18e960b42216c20b0859198e1bd83092519189633d89c68c0f030c30345bd8d0228fcb29419b8b7a3c947b5819b208d16f63318f6503523b3a2c3c3a1156d15de1f791610dae4fec1f944f7827a050c27b811311551246044856f09a512162b68a4c85671244159869d0909153e3a687550a9d15960768165257e04b401483092606032a281c15901ce1592263c1412aa912560b78576882b1eac3d444058872131c04543e780fe04ac5b880ba86db1b5c3ba83ef27f6482c8ba862108721a3a019c03307cd0dae45a884684830904156431f863e0dac0c881951b662204705436b818222046f3431f9f863b946df81a7110238c20f8d15d21c1009694b915302be009494641c58c4a04d609a81a1033a382a09ace1d034e3b4205fc07f16f9025e0e28aeb063e0d9c126800d026a1e4c3d58503080a02fc59686c520ea10541cb836b0b0e2b5c0a58873165e227cae5830506062cac37f880d03e2101c163809686d7105418f8367038a2bac1b6887306d62a3c8c889170a061254202436b91a221440e28aeb063e0d9c1cb8135080a02fc59686c50596239c97d81fd15fa44fc595950f165d0c7e09a85030ef207142029075063e2a3c2c3836b121a2f848ed8763165213ac4dd9218892b476c9d48b2886d7003409a84150f261eac28190a706d6227a18fc00d0dbe125209ac0bf165a071457584050d8a0c7c09a8a8e863f2c342de8b1b0b66138418f800d0f5607145758405165e2b5c3b1878105fe1ffc34445bd863e081c006431f838a16f40b9831e8b7b1b7c5868afd0b7a00340e28aeb092a2b5c50f836705fe04dc126906c801b2ccc0e2800c8a072b0420280bf165a071483a8503133224348538aeb15ae4a7420ac173038a0c7e84c89f4838b2b5c5978783080a02fc59686c5063e2a3c0e28301256a4a1493b93a906ce2ccc1c78b290dd2216c88f41c5863e2a3c2028b2f0ec602fc5968ad715820d340e283672a222cac20a8b330dfe1ab61d3927d27fa0c242e14415817e2cb4597841512b21d3a0e2c7af074a071218fcad7165e101405f8b2d20ea09a418f8367256a2b04356834d210e1ce448988c712b2584218fcad7165e1e0c20280bf165a1b1416589df16560c7c1ce873d16664e8c4ac84a68e7b1e4439dc3a70c7914ae79183b71e0d0c7e20280bf165a2cbc16586e904d241d456086ad23ea27a2130c65d04c104d6597876312322b5a05fd5bf17162cbc39d8aeb0f7202fc560813527f24c048a08afd114616fc59595bb161904d62028763123e247442e91b7118e1fb48438a8f10662b5c0eb82fb069a2dacb0889bf063e04d409b9366817f1cec57587b906024ad41b38ad70a560cb458687410b7e04dc05f85d90eb2269c57e40bf880a1ee405f452b95ae2cac101852a8e770d8c006452b965e23f432e8661139902fe56b878912ae2cbc0068763256a0cb40d88367072a2c340b986f3228a16fc3178137123e248c0da88a7118e20a4001861b0366155c05f8bc90a561e6c0dd87eb10610b6e16d82550dbe051c14380b903da022a39ac8c711161de4b07875d1381163e50c803b012913062e085bd1631101683a8b30845b1b8c9e741d3a4162cf2058cb99163202c43ea8b128163))))) (q (q (q (ReplayFast.packedGroup 6 0x1b44121909902e6111c85187ad098a1c5c50a85dd132a0914271801d14ee29a402e8bab0ef2024c0b386810d9a095a02ec53500b90f663ef82e886df43bc20c895314f90ba625087dd039a12849eb8243038e42640b990a30b360ba45d3836f07b2007c846926906ce2e141fb954716962c0c56e83f90f76030c27e43f786ce1b1c41d82cb07ee2cf45a78739138254da1fbc6c70f76248442892fb160a110457f43d9aca62e944d984770d8e11021b7c16707ee0e245a442e9839a128484c84a304860dbc9eb908d038e05cc851859b174e0f645a582e91691128e121836f211a428c2cd84a32a8e2d2c5a4878705d30fe417444a3803e0dbc9eb908d2146166c5d3926906ce20ec16584a305d20e8c9d18b4c89472d444268b4e86df071c851859b167a2cdc37286c706dd12860e682431445071e27687ad13621b5c0e3447795e60e1c5a644418efa1a0c84f43f78486428c2cd81670d1a17e41c486e5003e2d34435909f1676221c49043d98d8e1a041ec86e50c320ba41b743d996a22cf45718af70ed20bfc4ec43d1970a29fa1b7cb3b022a2ce2174c6cb14e9090e276959d1836025c121816705d21dc41e8836f000a2c4c002844116910dbe85185d32b3a13b460d80970486059c92a82e90ec21dc41e883f721320dbc0bc83d88883421c48988c7168e156c4df8adc87ef0f541f491fd24a20fdc48a844120ee23344509087162e2d0c5838b4d2bf62d22220cb0f16722bfc59b888316690fde1ea91cd11b641dc1fb8b0e87b3426422384ed17be22721b7c3d105d21dc4ace92550486059c2768c1b012e428c2e9909902e6024c2fc80b104920bf41b78873239a236c1fb850d113a4dec1ec43f787aa0fa48fe907724a22bfc59b8a2d12122cd21e8c2e90ee21d84ace92550486059c84c817329da2a741ea83e3048a138c04985f905fa0dbc4399191239a245c83b8be116750ba6851909905d21b44a7686f9153a0f8c27187c714810ba612183f52b3a49542768c1b2146174c2208bab137a0f441fb82e888830fd4ace92552146174c84c93b12816497c91f91fd05d10fd6ace925509da306c04b90a30ba6426438580051756497c91f90cf26f647f4928885f10fe28b44e743d990fe29aa121c77909da306cace90990486497c28982c3040a2d62121d59d24aa090c84c914b2146174c1f491fd0faa0ba656e8b0316262cdc92890b3026e2cfc3208f3684874264ace84ed22961de460d80972146174c38580052436497c91f83d523fa090c58a925121662c1456f8b41145a04dc79b4243800a1c2c92890b30fee090c51682e9161e2bfc59a855b07e90ba639384770ab612bc57c41cd839a2c941ec87d3164d0a36a01865a839b0f6459387ab16460ba45908a8d0ec60a3458584eb0f26110448a890d239a429c25084a302ce26bc0e68b1c894713ac41b889f15d20be450c93c489430e1c1c48ae9106e059a220d08717c2059c1c38bf6851b110414684a106cd0a3654682e916422c8c1ec8b27051a0e1c1c48ae902ce1cf45af428d8596091c3b18273109a0a32250ca8d05d22c8459183d9164e12841d590c9256a059c4dc838913322e4c58e44a196461d8c2508a8c88830ba45908b230ec60f645938a8d0dd21b8c3738367163e2bec3c884a30b9a025c22089010fda421c5f08167070e1cf457444a3a5b212862508ad487b32c8c1748b21151a0f6458584e9164a14743b186e50efa1b1c9f784a3070e2ba2274c7730fba059c04b876727b24c8422043d987b212c683a8b2487b32c8459187b90f621f8490b856d163a19b45d181670ef20f649278ae907aa0e1c45244a38ec61b943be86c70f764fbc49088870712234458e816724164ad432e881f06cd0ba63ea8b2716460ba4262844322c22c743c683f109f6166c2518409163e46148968bd889470ba43ef87b90bb213ea174cbe9151a1b3457d87d5164e1bc4174816707122c8c43c811485d32c8c57d87d5164e1bc4546858f0d9a1e8c368877d09462c2c2a09129022a248448f838715d21ebc95a94b906ce2b54b0c86ed163e1bdc8b88b1d1382194c32e843d0cae1afc8fe82e889472c9c1ec8ae914122b521ecd2b5065a0d9c56a8b1f140e19841ec44a1ac422ba2220d11104fe0f6632e8a28872b584457141cd8eea0fbc32881cd11550a360eb8a24849f1de44e286df0ef249bc127825b0c4604a4326424f8dbe49bc143828b03da02dc05c80cf09a5059e04e8ac88013059c004409d849e0a32004c09700122afc250809d158e025c55d888d159a2b2415288b5249224845618a8311a22e6c905424f9592092e0048abf20ea2b2c1258395158d092e04e8abb111a2b343be8009157e41d456587632a62247c4638921239a092c1b392690e961d74b0788c08497092c0048abf0946027455d843f111a2b343d19531124222641278a830ca62b0ca5c89b8849f0964a5c837f06124a7c43185c309520fc430988408497002455f817320ea2b2c2ca809706c6128c258888d159a002455f809d157616d421f86f10f4624d449c9143078e248448e8abd226e1fb490b858508822b0c27491db2b32194c1c5824f04961fa204ed281013a025c0b38ac7111a2b343728009157e1b1428f921515860f6455e87870b6256cc9f789210ac20f545ee8a83110e2b222b0c88d159a059c5638009157e) (ReplayFast.packedGroup 6 0x452c9b49393076e3f4c1fe8593268e12da1b6c5750ae60a12146c7190e4226520b6c91f031a05b2107c80f227e10242e4820e839f110c3d787750dae0db443281ce84db1dd4146426b84da135c6ea826b1b95135e138826f1fb909b67f6901d04da378a15cc04b029a28d2159c2b30571110659387fd15a905be11c83dc80434d8c0b78380803714bc5d540098bc2126400486c50b2a17841cb8ad5002a071c56c84410ed2008400d44418d8a1c2c1b1838709da2a1425a909727521b7c851817315b2166c00d82f9060a1a2c3d4899b09962b8c38280e48037428c2cd86df275213b43bc870b00362b8c2208ade80371eb43ad8447212e510c86087cf15a2571c1ad86870035098689f826125e90a3632892d105190d7e1af8ee11c5a06947d3422d8efe08b225fc6e511d21c3a116c66704590aa609b816d123d04ee463885d2c2253dc15440a1805e00a409d80a089770afc91282c8894717ec1274347852a0d1a241c8e5232e4fc2232c3c10149115e17d87670f4a1e0c09b84e116d6218489b869b11ed09f613e899688ab197433692c315b10c9617f8393064910de32f886116d50c9627090a9103a1384ada429985322eba0e5c6c9166d07160e5880280af0c940e280571c4910c6383911a881f064c0c48e18880b19e420281ab032e38aa202ce5b03263e821afca5f031a18521aec7b90b1a525c2984319832236a2189ce651bf60c64721429b81fe10148b04265862e502c76142638efa430a063c5c90812031cac1854d270218320fac7150e361afa092c7af23f203c4aeb87f280bf1f7c02f83bf186a20e202fc7df0faa049402f8002806700cc01a41e586be0d7404541258faa0c040f2837f21ea049402f87af256a45ec38b87230e3e1f7c1d98a1502ba0f5ca8d91030a9a120c23285da83cb1ca412c8301024a1aac13181e5053617dc040826503e90a6e044843908624b341894265824a022c1ae8129107107d63bc826304ca017c22c41e5824a17dc09280810976115a0e5c29b1c9e0a4c72d403380664b32092c35f024905be1328034824b0214180883902ba049438f87170f5e1d3c3918729097e05bc0fa92cd081e099422a416f8396009ca5c405f8602017c870816f066608ec2fb405f82d217dc18081690ef21ebc0f286bd04ca098c02f81290a0a17aa02fc4370a72017a0f2c30106fe042c3d7835d02ba28540f280a702f605f211fc23f135912860b4800287f72d741fd447989d622aa234d2c7252910ce385887e826b04d40d481ab034637f21fcc25505161a9c34243f787c6144a052c259014a0ee41be40a587b20ee493e874b0f5e0c043a987b7060e0c2404c80a487cf08ac110900087b309640a343d5869a2b84571949515b10d6e5169439168d0196a8a887b1bda0644032410d821a0dea174c0fb1a0d0b569fe898c84ff15c42b7822280df01bc7e085e91f85095e0858bcd116505660ac91a6848b2e141b38ae30c0e2c22121cf271cde06347dd421792f63cb2102cd9f1b6606346df416b86b620da07fd20b07de1b5c8b0846b08722dfa035c16b002a03fc03587d3153505ae03587d7153501ae00a85b900d62a540b58a991722081454b820ba416197432883ef0dca1df484f87631242247c46888c70e1e1e6c3f384a90aae13c48b0846d0a1a05041f381eb025908160358a9502d62a645c88a91152e1df484f86650cda568408483d50aae059c500880a839b165400a416b82d62a44102876d039908160358a9502d608142198a910ee21ec4372892d152e427c332866d2b424cf449083d502b62344927870f0e222fc416a80e928f223142cc42059522155cad08a9682d72a5c0b58767039b1dcc0b3416b80d62a5454b909f123e231c3be920b0cba1f9c3cd84eb05aa11e207fc7ff153101ae1bb80150b2a017683a8a98802b073485184472132166c0e38015152201742e3908d27ae2a6c5448a8b00d62a5426b955f0fb22a5c8718a990eca301c4d18921239a236c40a954d0dee2a4a035c015039a428c02e85c71536423454486f1038e2a442cd9099088e13b407f8a8702f22a5c361909f0cca19b4ad0892107aa155c468889d0e1e01fc254806a81ff00540e690a300ba171c54d81c71522166c1b1839b0fba2a643b485bd112d01760e681c7002a2a44851809700ba2a5407f8a9b02d6173c54488b5152d05ae00a80ff1536017454a809704862a2a07fc01500ba2a5404b81cd038e2a4485185d32b3a2a245458289152d017600a805d0faa2a6a02ec1cd29da0f8c36880152132428c3d687b900ba2a2437d956d20fa2654102816b003a2f4202ec7b9039a53b41f186d1012e005484c844721461eb423785dd2b8e03fc5438a21003e138c1b3805d08d22854061820b00e903fe0e686f1002a42640b980ff14ca091410b40ff86ce03fc5424243802a07340e38a9127b2247c463827f152d085e4818a84802b073417483d929da0f8c368909921461eb412b955d29e2081400e8bd1002905ae1058002802b426412b955d0416090c00a907d0005005684c82572aba081403f8243012e428c2ee917b2132557410590e3040a01fc04094ed07c61b44a78801d27c6111c3d683f702162f3400a8a21042e05ac1b343f7a132557410594ed07c6428c27687ad0a1e29a43bc864f21fa1bdc01384e30bf229aa12bd4ed07c6)) (q (ReplayFast.packedGroup 6 0x288c2f083b3075a1ebc07382c9057e12ec80c946b24760d2c1ba846f02ae12940408a7b0c1a06ec417883110ce224c0ad8f13097252f4aa7841d1e1a3c5478584930c4e4bc20adc15703220eec1eb900107ce0cf41ac40e7876608d43858a230bfe17ec06d80e714b640d4787818d1cae489424b85c90a462c52073c2350e16288c2fd85e101ce06ec418889302b63c440c2818d1ebe3964912849708de40cc20b84b882b708d43858a230bc2039c0dd882f236615aa000c235041209a4385818703b6288c2ff85fb0c060ecc1db85e12046409480980011f32039c0ad81bb105e219c8d985690a2e0514783813708b62f5c5bd81d906ad061e385818682a31c2c20282b7031e3e6c72a8a230bfe17ec963914b00921784815902d1d66145c96d8150830f288c80e89ff0782061c88090c70082298c2e48142830f3ec47349113030e45ec7b24209ac4a19ec5cf41db87720edc7cc8a73204e3d6424d81951ca5076612386e905961b1c843876b23ea2454139957510a223440ec81db0f0a0a7440f87130c3e0dac104428187120e0c27d423585020d9c16583910f220d8c56f847704690e46140836306ce091c16585210fae2cbc363853915be11dc58283910e560da229cd5850a710a061b385210fae0a04579818b2b0a152e597853997e61412140cb2f160a0b2c363828111d61fb42828af3210e062c31e8ac88a431eac1d383b70fae1f341dc8b2f06ce2bcc28282cb070e12640b38bf914e614763bc853c8a27062ca9c44a38bf6428a20cc4a32145103e91c936d246d01be4a9806f0832419218ccff503263e120c7cbeb081e3d145f5840f033e38aa0c5c7d7012e062c18c818e8317144c0c5855b15bd063e0c585a70ea648a43c987c70f9241541bd92ab1e7e063c0d28fd30dc239f218cc75309fa1e4c00285130faa165c18c45138ea613f42cb87c70faa062c3c9961b0a0a00142ad82af8f261d0c2d381371e7e1f242a5914b0f863dda0c5c7930ea6062c15787d716c213f61d3927c87bf16a4912838085c7020417195428317062c3c887930ef61d4c1d3927d0faa0abc5428b6716c62d94199922916a50cce33386c52b72274446d89070bde28f2157c793162a1e443c98b110f262b4c3ea82af0f260d9c4ef8b12855f1d4c914418b8f261d4c27e83a724fa062c2e382af0ece14e41ef87d506650f7e3c8879307be147427e877b0cce1b8c363951124824f3c29085128b8f1e4c3a983a724fa062c3c883df0a3a13f495a85130faa277c19945818eb6503492c8636872b0e545a7420f969e54145a5820f169e16041b382dd0dbe093c8ca855714b1160657186e915ee093430e8739169e1284364860f0f420bfc1c8873510e21a84884843d0b0205cc8428b26841f187439c8b4f061a09a425086c90ed2261c4c18363256a0c045718367008a1e0c374815d1382075c4768913148e1b7430287112c3e056c5f8842301d251541c540c7841e031a2dec3052c2504ee3ba813a834f1b3c250415182a200e43524055834e01522d4c25f24f116660bf8be5021620e22cbc1cd012d01861808060891f123c5f38f6a87ab41d41ea4477a0ea11da2c9d0752ca5163e83a85bc8b1b41d43a04059a0ea01622c3d0750d0115f683a85f88ac341d43464541a0ea2ec2090d075024114e683a8b6c8a6b41d45c84463a0ea118a298d0751741147e83a95248a3b41d45e14513a0ea2e32282d075169913f683a8c1889f741d45f744e9a0ea2b82271d075162d135e83a8af4899341d45a144c1a0ea2c1a250d07516a1116e83a8bd487bf41d46094333a0ea305218cd07517a50abe83a8ba8831741d45b441659f123fe42fa8ffa81930f7c064818b063103266da81851b7102fe184803480df10942138b8280830abc1b8815302ca01043bc820109ee1e4ca6d807f01921f42020c5a106e222040208aa1055e059495f8779061a054c96383fb1f863dc476180df13ce0544409882d037614f45384041855e05943bc85a106e2054c96380bf00de080429e908b11461834078848b099243cc199804121c10abe157845b032e068c7a4445b9f62062c7b2406f80de02fe1b88153017e0df4a8592ab29b649e205fc3710942116c38380bf01a1116e3e887d70f26116a250d4db0fae116e05885a7012d059683a85a106e222040a984a108b6222434c80d102ca17e222dc5a106e2220422d84a1a0ea45942fc82dd0d09116e1b88153025e41d41b38b8502ce222434c8bb10e82118c5b591b913f10abe250904680df0dc42d08153258e13040779183055e4f74421802907f604f48dd808700de183422d850c80df025c070806e89830dc40a985a1078648dc0148113019a0dec44480f107f61de429e860d00de025a250cf6b03123eda0b2d4db040205149c98ab90052201c1e140d781ae06340da809714e229fc2f891c31ce5035e04b85f11e5902b60b284a0811f023c06b8801015907ee79781fb09ae130404b44d78bca178c79582e91e5913060fd8f2f09ae1f5c3048f2d081615345da8a4d09d6203c83e83f1098216e43358b23264e0efc3cc8f1889833cbc593857d1da2532c31488412a19102e260857f211a102c58444d78c1607ee79781531dca06542f38e0b012e07ec7728f2f0bce025c306856d0fae1cba0fdc4c303f512de83a8bc487fb3cfc82a83b9280a) (q (ReplayFast.packedGroup 6 0x28c0ac809502cd061626b818515e2165484f8a8115d106161528ae509ae285c4e590a320fa166c5bb848082c7165426b401b8dbe024c26b859515d21eb484c90a304ae006a0acc4d701461b140b393a910b62bb20a5c57d0dbe059c0518af105e22e2209ccaf109ae1d8c058859515d2111c3d6855b0bc21df43dc801524aa272c57683670de6077c48f88c70f3e1cdc1a48aef0dee009c09c8167137e163209cc09502ba438409c81ed015a17dc9a441318172022a084c0fd012e028c0b38779021204c404a8ae515d223640588121800a0482098c109002a1b7c0518167275203f404b8387026205644c5959d06ce00140a583b7049d05663628ad5163a1e0c33682e10e6a23b20a5c4472132428cace95c7016200142ad959a8263028c0b3877915122bec4c584ed213256745558a1f15f2001456880ef255904263ff80fd81fa2b9456787830302028c0b380950d8a042457493d7016244a442d93b715d9042636280a302ce54c42da868315da4ea410540fd8fae24dc1c3806b0146059c38580fd02120bbc1e082dd05d60db4880836709a613ac27693690816177c10c844082134ea41fd824f0aae128c1ae8b2681fb0e1c03586c50146059c206836705ba093c2b9857505b503be28b81370ab6169c0028201176d028e186857d01460e140778aef01fa14c436f810915ca04c45748595001a4b3c2619215016245d457685b10f8104c6add84d124aa2ddca4a8aec82130c342be80a3070a03f4298877d0ece04c4006814b016244a42dd891f0212231c0a6c67115d9052e9eb8ae90b6a042490b8aec8263165445a8ae9038e2bb2090c59505122ba490d8aec81fb024c18687d7012e16541fa8ae8814703bc26484d701460e3c0908531075213a41b381c9049a21c40a581732132147a051c4d705fa03bc264830d0afa161c3d580a305ba0fe444086948147135c05184b10fae025c1b380fd29b605fc260851f072e030c70e84af23e23db207ec7a709c600143c0855b09c220141e480f58eea0fbc18d84e50a15028e3eb80970f221bfc86e87ab2b0a174426084e3000a134436f855b06ce028cacd40ef861a04c4186863b01de039c298857d0ece49040fe883d06ce080c2c640ef8cce1d9c1c280f501de1f5c04b814d109e241c468881715ca16548cc8ae881df03d41c2894512861b14186857d0ece14c407e8131248208b414982c706ce0954077414d861a04c61a6858c81fb1b143d0877f0cce1b8c3b380fc81eb0e144a289430d8a1e843bf86670dc61d9c1c780f50a6203f6a0788fd094e12fc36d8163123e087c2f780e906a60c3c28d87f881eb0e3c1d48acf0d6e0d9a077c6672482213c99e81fd120e0af446d88d10e1211cc57240e78992199c07780e709ae03f41b392b501ea059c26085c1267a0d3427440f581ce135c07a844d0cce4ad41d2870910ca059c3608077120e5844274407791b62344aa2950f03fa0b1c03b40f58cce1df437284b10b721eec49088db11a255140fe80f506ce03f650384e881eb0e9438482c100ee14d44f640ef8992199c3b381670f7213a42c38a072b79039e00b84e8816f197c48e838526664624841404b90ea20a443888a710a617c4025401381ce2b2456f82fb06ce02dc591839d00262cbc3eb93d7169e003c58a8ba70362247c49185bf026e05cc8db8829068e06ca009c013016e2c8c38585e1003e13f451140b78a0a1654009857929720b1c36f94c303ae09640a380b701ce2b2456f85050ed61b141b382cf059a1ba459787d7169e003c490891f239a229c06780ef06fe1d2c3a983090382184c27f83cc81df05cc597857912ee25cc0778a05162a15242b68b392c3a1432077c5b90f1204dc411885309c2056429640e795be0b1c00980e700020d9c93b838f250a2d3c9e4892111b64ea412c87af01de2ce4a458b41065a1b7c86985dc81df4a145a782cf24ee0e3c962817327520c341b193c9123e247449191b70fda20a43c4859b0bc2141459c91db071620d441680ef0c5e206c58a85c9160903be0dd813102ae06cc14a834481cf4b141ec80e709ce20e40f3810b119e112c50240e78602011206ac39d026e169cb23917e809704dc2d381ac80272a5c000c00105960d9a007d571169d000611a82090e160004025814d030a0ef451185e1001e03bc34c8476801f09a40078ac905024ff4073935f06be0c540c3400f84d227fc041830d136e192c128835f001e0bdc11c823f14aa061c1808271179a0812007c0d501fa03d42598191030e081401b800f00263b947c780af84420ae2007c15713ae06ec40c882d05a64d748d6883f04861874057841d001e0f6a0c8c271044e373c6d984351b7d061e7c08ef5031a39020c2c14d0096000411a820904d20544a35826b08ee0f0c11d946b27fa1a640f980f102b74d2487a414d8096000411a820904d21b1c38583c1077e405451186090c1606fc5a7850512e625dc23b842d205a40ac34c861907120a0c3f184a680970ee41db8235075a00041d9804b01cf4b1c41c8ac907121412025c2350e16288c2f083b30002039c7cb8edf029a056c2ff85fb1f3a3e7c211804b28d6048c56f8137067a15a47c588b107ae070c7bd404b829a012c2528dbb006e09c47bd83d71f16297487f415b9dbe0b24a358dbb04e23dec1eb8f8b067a2b7a073c2350e16) (ReplayFast.packedGroup 6 0xce17882f3076e0ef43928721030200243d793fd257e20e4180828d021600cc0ae418183021c8439283bd05e20bcc1db87af27fa4afc19d8839051a042c01993b883031f7c04b827f0e4a1f54394877900364a54173836704fe0bd41db83c10256088c3168401139e29fc1cc93cc82c720e41d641599cc63c6c0c68fa880cb22fc7d6831700c9054600d85410b1a005c231414d86c6163a0a5c23904f904fe312832b02cd04ee11981110ea607442bd89fb0a8a496a09ccb6f282104ce0a08a2082430c9c1ec40cb81da4a34014c029019504264c383a1127d03be2838a66811f0c4c04789f281ab1af4af140b5906e1e5c48d40b1870e27ba026c61b14dd002600480b080971b1436183c880932d3c250801b0ec6012454d859304922f8448690a715c60fec1b440498e160352004c0b50fbe025c02480090b4e2d3c2ad804b05e21b4c25087630a2e2e9c00d87a715c60fec09b8325086e2c9c0b387ad24de03bc1d983ad1276114c228804c81df08047978f2d0bba121c37d83c313c2125205ac0090092012c05a80d5841e4ea459e40b5809200245a58b4f0942012c00d81670a82078448980b50e721b6409d8ae2816b002402484a10036059c0f08913118e0e52028c6df24de0ce401a404d806a04a42f6404981aa012c00d80b506ce0e643c386f3223e247400485870cbe059c028891f118e46dc49088d110a2093428b8201075a16fc3ef81070d8a03bc16682cf00920a8c026812115be1154084892482430bfc09b834303f60d2430183c28213006c00b85430ec628f44d486da809302d41b3800900a2012c00d83990f0e1bcc88f891d0b0e197c0b380d5075a1f7c083892110a216fc07782cf059a1b1448f88c7236e234402482950fde2b7c49e876308aa28f436d89a9124903be991902f017a180c0a840d5803602d41b383990f0e1bcc88f80090b0e01444908851049a012c28b82c705e20f049918107017a1b143968139075a4ac412885bf126e05fc2e280c080a3002451180970f0e006c05a836707321bcc88f89231052247c8db891d0096002428b870b05e203bc32f859502ce08041d680d500a21ac206ac04b04d2006c2ad855d0ab22b7c4bb897305fe04dc1a18f092b160352028c01b016a0d9c1cc87870de6447c48e80ef0cbe025c2d289231052247c46388a7049a580c481868b0e7e2b7c49e893f0e6614a42938a3d0f3e04cc20d822f2bee1fd402880dd035d02d600480b50b0d02de9a38881098a03ca05ac04b003602d404b80090b2a288c4e586b0816b1f7c025801b16ba16fc05b81672ba6095416e8009020e042400b80b508322c8a084cadf0b062b62073c0e70a09012e0848121003604fc0258014827f01ac09f801b070e00245dc8014827f048400d86e511a504263ef81088243006c0048a9b15c612845a787632c41042604b81cd01df00242c340b38eca198423a4079812e0734250404b816a13a2004c8090096016402584e900f202cc025801b00120d9a025c0b300360bfc1c9804b0d8a04fc1b380ef02421d8c3da82070211048600d813f01de20241b385a7040e09340908b0481df012c077888b164503be00d80b305fe0e4c09b804b027e0d9c0a5843702ce1f5c077809682971b1428b80050fae025c2a587630ab61ed409c8f2c827f012c09b801b0726145c059800507521f5c04b80790a9610dc2ad816704023cb203cc57913160052025c13700360e4c28b80b3000a012c1d485050fae025c2d3855b1e5a41540a2914b262e050c0148f6f00f201fc13b851e809704dc00d83930a2e02cc002836700961f5c04b85a7027e174c1fe855b0a0904fe2d3804b049a1304090c0c32c062252025c24d07260bfc02540b381661f54b0d404b8962147c2d98483120a225421f804b017a130440880968167006c3d380b32b5e1e3c3ea8b4716421d8c19240b38faa2b74059836700361f545a387632c42262c54a40b3901202cc3ea8b03040e048209cc3850402059a059c01b0242030c23785e1072e0a4428b87d5168e156c85187cd01660b0c24380d12c5638c42f98e70816711bc148959b027e489498a80b282431f5447c40fd8d8a072a050c2fd291e1b242ca8b3d163a2a04197409382fe147c7a4401b89ae2bcc3b1801b012e0284578809315ca03f4b0f890d20e2048405891290301048626b80a115e22bcc3b1801b012e024c07e961f121a41c457293d715d216dc6038180812702845788af30036025c0498af7024202c410985c902722ba42dc909f12424b3c2d788db0eed04e600d93d7012d04860508af101262bdc3728af30efa135c36287630036025ca7585bf27de028c0b3809510b6485457640a180360dda049c809003704e400d8af702421eac049814b02c62ba42e9814d01621e4c84588770142263404a830a829b006c57b812102c62ba42e98af30f56024c28b855b0b4e001456782af026e2a7c79f414b888604865798ae509ae048450b413982962bc2090c4d700362bdc09c80b102960484578414b80361f5457b4139888e006c3238af680372bcc26b8595002a1df426b8763030a247c48e88c70fda006c8ed814c80371df40c281590272061c00d816315d2426408b814a80371df40c2815915e204e4178801a830f024c26b809527522bb42ca80e315d249945774159923a1fb426b87632c3e)))) (q (q (ReplayFast.packedGroup 6 0x1ac0398a6b00ea12cc13885ef063101668ad87d7256a059c04b80cf24520c243a583a72a16097c383930f1056027416283bd024e016427b885f027501661af81cd00b20d34282403f860e02fa002c7d7007e0e9c1e083bd021a0014148805b218e020c0bb93fd02f605e401a84f9126204e404390dd03161f44359837902de1a1c0b3809700ce0d6c96391bb043a0592043c3a7007e4ff402d808302f605dc0bc803509f224c43eb81390522431c1e0800b175a025c53f8075073a030c568405b807e0f041d38291213a0dec1be89ff06121acc09e805a8107001401f83bd021a0e9c9fe912f0106096427e801d01324d02041c03f0522431c00283a727fa0f044ff808326ba021c2bd813d2a56019a043c03f0522431c00283a727fa0f040c5830902220de4359857b0caa019e1ad80ac800b0e9c0c587af000a0c243f8837a800b00fc1de810d07820e9c148800b01c2021c041812d09fa4274033812701ca00141f682d080cf13f43a586d9074e427412c8089010e4ff43d7893102f205ec344818302c20f8437f9409144e019a070c03f074e0ef4086812f27fa1f5c07f893102f205ec0708035028a44643e58a32828b0e9c01f93fd02f200d41de810d21c605141bc874b25a1058635f86390c661bfc18e8240828b1aacaad412fa7fa42741bd837d00324d7c3a586ab220a18ca07fc3a7007e0ef408687d7031605f40538127293e03fa093d36506f21d2c9fe87cb033104361d3818b0a264afc0b58598815b1c7440c405b8f5e0df412886ab115d00fe005805b014a03f401f405b874e062c02d80ad0fa21acc1bc818b21ba527c3d7874b2bca14f49638bbc815b016c3d783c30a8e1d2c0b0405b801600fc02d82cb0fae02b40c5851321ba527c00583c306c257c491784dd04b902b63e586ad00d5016e005803f05960a440c5805b015a427403540ada44a174c987811709fa01aa02dc153293e489201fc7d70522002c08680ad0f9a00fc15b8329244a1754002812e807f1f343eb8291077e00fc0768698807f4a5c14893fd04221f1414c8127007e016c41c816680b7016c9bd403f861a0c5c9bd803e824f405478281a51ca102b63eb8127252e0e9c1df851327fa029405681f326f6099c0b34127821a0a440c582bf0592154c912410d8522049c0a283a7021a10120a2c7cd024e1f5c1488567021a063c8a5917b29b6025c43f886882632eec15881930c8504be04b947b10d1049e1d38662821b00a4a6d83df01a21d2c03f84f68053050c0a2807f0051041e25785ab08f503f6165806a81ef170444d403f8e8a00fa01ec22f0079033e3d7869280ab06a402a40bb89de0fda059c4f10b7902761d5843080cf11441e9406382ae562a01ec42700cd00ae2d980628017002c0598b4a8017586c015803d15ba1e241d085b90f722d1c08392ed0f5e248448f891d1132236c8db88a70fda033c07b8b1300160d9c34992b5152a421c04e400b80162cdc01594b301762cfc063832d0f2a2c0c04e886316d60fc4097855081ef2b7445380cf236e00ac2bc94b9168e586c0058b370ed2183c07e87a109c204dc55388f70a5a092c17c83f1256a58644e083670cba0d6c05d86570cb21acc4208b8f10b1033e01585570ada214c58940bb805612a4261929f160502ce3eb803d80561ffcb0d402b807a025c015800900162c84851803d168e00ac00a8b371626096436f80bb0bba2d2c5e780b3167d02ee5908015003e13f202dc18b0e7500f6590803d0fae0d8c5ed908d168e00ac56e8b13160604dc5a583a125da247c49191b710522dac12592b506ce06c40619540807b0024015cb212b3a4f5c511400b801600ac32881e909ca1522015c00b01360434328920b047a0fbc01582d70a1a15d431883f300b500ae2cb961a801700ac9058651047a00f43478701242a110c04d80bb082a002a05dc02b2416194411e803d03aa022c0b480f4807b00ac9058439242500ae905802b007a10ec07a403d8ca200ac0f4920b047a0fbc3ba80bb09ca142c0b48131007902ee9058651047a1a3c01581e9021a026c3ba80bb01ee033c32285c3001102ee9058651047a1a3c3c88a228057043404d8651241608f401580bb0d1e288c3c886ff04d902ee328920b047a026c5e5402b8ca2482c11e809b021a2f2c328920b047a0fbc347802b156205a44d0402b8ca2482c11e81f300560fbc136805b024e136405d40f78b3a0022067c65103d20fbc3098bbf098d026e32881eb241608f41f786d703021524286875509e2033c21d814122c211ac07b809b011618c42ba90d310fd060632881eb241608f43ba8129025605042bb829a821b485c511920b0ca21dd41f78181249e18c43ca87ab021906060c084eb0ca2482c11e868f063a12420c0c1810ca213ac3ca83230a91060690b8414821b13ac1f787750a9228ec92740238b7e424c41188270d2e008a072c7930fa21acc35194db0fae1eac072810d143a10ac3008096821b13ac086857107860a1c1908a78821b15c42b7828481cb1f5c3c994db0fa203945b940ad831648b2019c4e3026e13a2006c3bd076e00cc3ea827f05ce0f049df87df07a20032019c3c10faa00cc3ef8002806700241db80ad00660bc49fe935f02ce0bcc1e094f90cfe4efc176884712d902b600483b7015a042c08640ad80661f7c3ea80ad0259) (q (ReplayFast.packedGroup 6 0x5c2031c03d003a0edc007800b04b20dfc9bb874b061200fc03183090eba1d4c3a5800b04b21ebc36f85c3050e0f7422283e50b02191421781690105018e042812d017500f600e83b704b21ebc00f8881028d007e05483b704b20c4200ec00f213a49f4184801d0b12007c04c85ff16a9007e184801f02f9007693e83090eba4ff484e801d089605f200ec05b019e2e14823927d061242740058167013e119406280c104ca4102007c05b001e09643d784b702c1003e02d84b7001a029412c800b02ce016c0678367031a0f5c3d781ad110200740068b85012e0184037800f1c7238ac7178e290bb6177418b85171be2502c077892b1c6e0cf401e8e3b025e246a007c3670016059c13481b700c60d344b9800f169e25dc58289210c32214403a89110d6a080c2558b4101ee03fc21e81de80c706dc0dc84e915a224fc49e8adf15c6019c37a86192b26248448f88511132231c031829f00eb1a7c2f9890e80c758fc03188570ac612ac3cd845f08f901be0058167012e016c12c80cf170a0d9c006818d07ae1ebc0d68881003a01841b18269176639447168e651c8e397c45e81b9036e176c2ee829705b2215441a838d00ce01bc49e8adf15c645342b18bc880df002c033829702ce0964134820300de2d0407f891a80df06e416c8857036e01bc03a8b4501fe009a03ac7830372270c2c5865d155e06144b3406f92922c248a68563138501860618ad116122c141a6959302da010a00ec3b304b206b400680e5213a49f49fe89e501320c2400e83e50352170a01ac7af11020482005d2c501a605dc030875102f2096487a83b700b64ad418087790f5e09a402283b91072139c5ba8449258e0f5c01a80d501ca002c041805f035a06040f488810cfa29840918a330a7e14bc1b3809700de036c03a8869229a030c4a440d5a58a016c25b80d302ee01843a88301008a2dd422585fb02f21de422c40d384b243d41db8301258a44bc022883902160142062d23701620ecc06040318132096413d8bcd008e00c415340bda226031405e40ab81560c7a05ed0691dc502c631a8a52814301540cb81ab1bfd024e72a81a31c31011e00d816705fa028405880bd0ed60e1402380930ffd011e5918047164d024e0498082817b161c058c0930111028604980890036059c04980a3070a00249eb809701620d9c30881c7014102c600490a30126059c00d80a327ae025c069800d169e1dac3d6801b05fa0fec571865f2c421e0c1a6886112022a6c1a0879d02ca07f432e845301aa18ac0e040a38112161a023c39b008d024e00d816705fa002405180930ed602f404b80d303c22454104849911a20d9c0588b09102e197403c920b09a258ca058c7ad211625bc0b980b1153502f610380a28127002405193d70146024c0b3801b0012025c05e8107094102f60da85d10f264a2c412836709824ef42d5817310dd028e0498167003600240bf80bd0a3e12c428280a3116e12843eb809722a6069c2ea84c1038612bc7b340bd82ce006c004838509320d9c0a8809701a6165459387932516175405e4093812607240a8c7d70036059c17e815107f6161c3b586c5133222a448695570c324f420e4c2070127002404984f302ce006c1058107094217443c9928b0a0a0d9c3b380a3072e1ba447a887310e2236c4638a0f09920724274410782ce006c04b86ef123a41fc1cd800911aa05cc08392268417002404984f30036059c17e876b070a082484b86c5003605cc1fd88a88413059c00d849906ce2e1c0044093812e059c00d80090126069c069849906ce165431f8b26834f006c0bf809702ce147c25885a30a0a028c7b540938036059c0498385020f028c28240938b3605fc04b801b0012069c2ea8d1b14c614dc04980bd817a165a049c17f0036147c04985f11ed102f63d58999093224541b388990d2a1c1c2ca80bd15f61b9c410843d020d069e0d382fd01a6147c3484207a7ae0022036c8d10e26109442882a11096091c4c888e7112200040ff80dd009a33ec7cb88dd06a211c403641f586ce0b2c02e414b813a130c25b40598e160162002c70b0009026e385809a816b1c2c0a5400b816a002a099c133001502de05b800a83db408400541ebabea002a02fc05f001507a60fa800a824b049400541e7873e002a0efc23100150036006800a83b7108400541d98e1619220ead55d00150746385885e83971c2c4e941c38e1619ba0e0c6a9001506ce299800a8363133c00541af8fd6002a0d6d43b001506a651c800a834b0b940054193934a002a048c70b01210646310800a831f1c2c4ff41018202002a0c6c8330015062e510800a81d71c2c07541878e16554a0c2c47f0015060e40a800a8303127c005417b8f1a002a0b7c9cb001505aeab6800a82d31c2ca744027804e002a0b2c93b0015058647f800a828b4fd400541398e46002a097c7150015049e37e800a821b1bec00540ff8dee002a072c6d300150386368800a817f136c005409d898a002a044c7d50015021e266800a81071f7c005407389aa002a033c7630ed62b2202dc7d500090166511800580b200141b34059874e542c95a915b00b205e4033882b00b5019e444827680b74ad41d393fd019e097c383950b03160164ac282e303e648a40bc803f2b0e57948ad800b175a0c242c487d7012e1d7404e94010272) (ReplayFast.packedGroup 6 0x11c00d800906ca05d49eb854d264a12c41c383c1077e020c546815d0c16149490f8186805b007c0088609005a0ee42fe402d803e00b41d88011003e1824963802d0dd6013c0b3402d8022007c30480210fae41540cf8e7d004b00b41fd40218052007c01780130042159402380110fae0f04304819b0036093c0a64021807a00bc9f9801100521f5c00f8609004a0efc2bf89db264a1d242a6840309ea00848708046807b00a4017801300221f5c00f81bf1ee2210c1fd402f803e00a40178663008d00be017801e806b011c017c3bf156500b6065825f003900a61dc801e804b004400f87af0012011c1df86091566153a00fc011003e1ebc3ab85a1008e0ecc8708009258e15b42a7401f802200943eb860d003e278c08e837127e6457428684c308ba0fbc4ed83b707664384023800b26ee015c0354025803e00440f1856d2535007e012800b003e4b1c0258152804b002400f92c700220094306854d09161212012c56d0021007e012801f002215b402387792529007e01280110052007c0a9856d074a153424591f0803f00a4012801121f21f5c005801f06120c041aa813d246e059c245808523e2276c92c83a514ae3e1c0c489f6803f007ca6c828e803f007c1bf4029804a28dc008402591020094023802902a6032424783b7007a0afa014c02900224a6c3064029804a011c016801f005e00d41d28028806b0acc351801123f203c4023876f00d60edc1d282bf06ce03441658086805f4c240a94025802200943068009060200bc0a982b30d560dfa017c009256a00a2012c009258a1de4440853d008a054a008c025008e1de4008802f258e4a54004402f804a011c3bc8011006a14f2012c05b005e0094008929b000500be01280410766009402083b726ee016c00892c7107201541bf802f001602040218bc700d626e402bc1f90775015600880350e9614f4234402fa6ee45941088025002200d4963883900820edc02d837f001612dc35586b31406010c017812502720f140f682250776059c0478266805f00bc021d3f3114500be1bf86bd006a002c0128011258e00bc44083bb00d500be020838f03b6025c0b3836700c20c4a012c011004a0ee43314025a7e6004401a815f004a4a5c02380430782050c09e802f02264bcc10a804f057607141b3404f87622aca021c03f0ef24b1c4ee851d252900fe3bc84f6806b1ebc3aa8047007e00d419a85a1007e1eac3d793f301e20edc02191f1268e03342cf8291056a318c0468d4f19e634ec00d875f043e147c0ba93d515f61bc44694043807e1eac0a5403f8f561ae435787af00224fcc07989f519e633a44ee859f0a2e11bc114849d0a7633bc012850319a500d63bc91df05d204ac2874011806a004402383b9077e004c0768bed193a07c201ac011008e02cc0a983b70086078c44082bf02a600fc36f8b7916e60acc01a40438086078c008874d0eaa025c07981cb0aaa0022021c01100861aec0a981e301c202241db82bf091e025c05b80c9051609bc33b404381c2054c1db82bf03c6011c0598881056600fc5bc8b73006900fe0f188810086032201ac467110a1afa008c7af007e004401a800b03c6012e440804581920edc15f804380d609bc247403f80220ee401ac153002603b45f68c9d02362f04992802080231ebc8b28011076e00d40f182bf091e2204064803d87b209bc0354035a2ca0ee4008c0410026004434c400f806a51fc00791fc806b1444286400f840a00d42f0846f0986036425985fb0072003c21191af021d007e35986bd0b52097c34e849c801f38c400780d704a1003e71880390be205547058103023e204c4168e31003e003c2ff80f9096500e62308216806b1ef419f401f80aa382c0ca8ee4802704d402b401180fe050c07683cf0fca03ec00885ef012d003e05880c0801700d4005800f0b3611941db83d90766007ca6587af110200e42cd8012807301940b3401f8f5e00d4007859b076e0f64440846500b609640f1837f21224ddcaf2874b061214f401c84b70c1a11744ed801f00f900e6007859b212209641bf805b010604042cf403588ca00d4067805b0786003425b8b85213a49f4007859b146600fc053830927fa1d7422580cf00162ae491d80550786016c3d781fb2816452c25e89db027e0d54244860c806b033c84e800f0b36002c12c87af2be20ef420783bf24760f6405080aa803b2ab49b6928c8027428c471400f803a018c01a801d076e0f64031803d003a0edc02d80cf170a0d9c00785e10016059c12c80390102021410d90bd22f6433c1eb823b03de08f4530808300960ee403281490bfe048c16f804303760f544188973169e004c44993cb0c32014c25384ad2a9d00e6031803d003a0edc007806f008a0ee49eb914b00b62e9c0b980cf170a0d9c2f0800b02ce09643d7808300724ec4867908d01b601fc85e90a30dbe03d41eb85ff2bde07443ac8a61024619f41b7804307aa25cc5a78b052796206a021c04302b201ec386874680734f5c8a5817700b6033c5c2800b02ce01942c4800b02ce01942fd81710bfe048c0a4808300b6178412c86df01725704143806708520ab41eb841307d6013c33e82df279600e44b983d5146101161b9804480df52e4005801d076e0964007803d00c628140be81190dbe0a1c0fb80b9083d019e0de808b0bf6))) (q (ReplayFast.packedGroup 6 0x9409b8f1900d60edc1658f04804b430c49088d110a2212c374801f0d8a2b7c542876317920b2c123889125f609d40a7871301ba00b2003c00f0b7e0064010800909ce075c00585e1256a0d9c5ca90c312422344428884b0dd22e1400f86c5061a009449e8adf150a0b2c12388e71122207c13a871301ba19cc3cc80af000e113a012c0210012002c00c92b506ce04dc07e80210012006495a83670dd2007c362800f172a430c49088d117e2002c2f0891f118e21445c282010f420a84253852b0e2612a40128edf0f6601b40ab892914dd009600492b509ce0edc05a815a801f00640108009256a2e141b3820106021ebc58c8ae3026e00940058a9b059600ac87a92bf05aa0ed40fd8f090d561acc35e96190692180c4fe800f048900ae010800900324ad41b3802500162a6c165801f169e1d8c2f08ae3163204dc4c3898304021b141dc83b3076e3b7c2738f05196a075c1eb834f1df60cdc019802b1e22128c593403382ae091c16587990abe207c9e588eb01be212413a40258042002400580788043006425b93d70042006c04a87af00164ad45c28367297258640128b4f15c62a6c4ef92f3168900961b3856d27ae18648618921123e212c42888d1118e0094035802f80260d9c37485e1003e1b1400c89910596207c0008713054219d43b184a9009a183446f83b90b3100961b390c31242234442880190ef2172429f806b103e4bec000865d0cce4d2c5804021896e15b400c801f06c6012401286e5073600ec009859b0b9200841b387790cee13ac28789c502520b74028402180320d8c024839b2aca2484428801f0dca00ec25b856d049a19dc49b92b7049d007e017801f0fae161a00fc02f001200cc25080210f9a0ee4ace801e804300bc00480330942536c260803506ce025c00d801901860e5c2d58021096221b42e895b6804315e40ba8020806b00bc004801b0032094c1d495870982147c01040338f7212da017c035000a1284005802f03ea14d425b8505211a1df42588033095216e4029403380320014250800b006a12dc84694b90962039c38085050efa00bc0fa85350dca0c0406384e32b6616c42708921123e234445387110cba00ccb0c960b0a5900d600c800509420c0426085050efa00d484f88d701360f2201ac59b0b6a428c258402fa56a0066023800b0032059c01a8999121a41c40178367006e45145428037005e0d9c0b38019006a2664486907104c6000201bc02f06ce059c00c8035133224544688047000a2a6c40f865d23ea074a017c047000a00dc0b38a9b006a2d3c5d18b3d096e0e9400c80390dae00fc85193d72a16111c30195c7005d00fe023800502ce2a6c5a78ba3156a2cf201cc53502ce266448a8047074a00145a78a9b17462cf48468709219201dc5a2820d03e6194201bc6e502ce006401a8999122a14d40238005006e045425b859b214600e44ed859b21460e9438480770cd500e62cd90a3000a00e42bf92f51422031a01cc59b214600144ed4037806a059c00c8999121a41c430b8ade806b059c02e8505007e011c00284a10a0a039c02e803706ce01041b38167008e0014250877d123e46dc1d18039006a138a01bc047000a128401b80e6808345142744019803201640234019808e059c00c800b071201aa01ec00b00d5006602380050016158437287a302ce1414073805d0efa1d9c01e84e300320f24307888703ba26bc49086dd148e23343dd830f0a321fea01ec047000a15843be805d02ce00f401fc3c9275a13a201ec05d006e0d9c01cd0c307462484130885125f6130200cc047001600142b080e7006e07d4282877d0a6a059c00c838f22420aa42744019808e4ff400c8173007212c4851817902ee17fc24640398efa16c41e38053087a12a48b04037808e0e9493491650e064ff43a58117033100be004825f006e00bc00783812bca094201bc3a5001100d655384e8805f020c00480050bbe15e4004802980160052007c0830012002c2fd85ff001e097c1d2870913564ad413c8331058a0ef40b386d701d649a409d806b007202f41af80ad07121e64282400fa11a020c004800b0bf61f5c2ff85e10b36003c1d9914b01b600248a583b702460dcc1c7836708865274237800b0a6a1ebc5d3806b22c200041658247005228142368411108a14040ec802d0e720aaa014c3b702c6059c0fc8266801f0d9c846949d010600240078029258e4af497f8839010a059c0f9806b059604c2007d08d01061f5c2ff90e3077a063c208859925fe433c5c2800e805b00dc02984a7149219d43398b56805303f415b4025840e05fa00fc17f003d0086404800502fe004c3d585e1095e175c3c9889f143200947b68021086602448ef851d04a100963e6801280431e4c7b6843323be00fc2a881cb04a1007600e8505000a05fc00985cb17e62cba00ec0050011004e0088083003e0ee4009801f004200940d1819d006a07ea009c01f078200440108025034242443eb8029213a00b40498013003a097c1b382cb153616e4546402d8052004400f81bf1085009600f83b9003e0044305802f258e00b401085e1004a3b0c8288423291a145c98b4025803e004430587d7005e0f04963802d0042067c1df80251cb639ec0748e651bf608ac0828109295500be014819b003e00a400980ed005a155c01080111086) (q (ReplayFast.packedGroup 5 0x1bc421f8007012e176c4da80131242247c48e8173293a231c89b85850012137c39880e10fce0f243298367031604cc0888a4d0aae15bc2b8879b034a06c432e81250381002600284b1098210fc00b84a10b72138c2ef800f27e1000e00280170942000c1d084e8800700040028017094212c42dc80110f5e000c0b98013000e1764980892102c24734000810d00221ebc002800b00ba1af400683c90d961d940b5809d001100360e78010800700443d7800b0002000c006817b032202740b0806903260ffc20483ef26c1000e0018167000a005c25084b10b72138c22b84e8800700142588011002e1284000801909c6138495a84e906ce008c37981b5075e155c04180028033001400b84a1096216e4008800b00ba000495a805f065a13a41b384c922ae079c490401780020222005c0010112001400585868023000400280a2801f05cc0094009835e060a002c0050012002c0038596800b003c00080050106025a002c0050b5a1784000800d0f72004456a87ad09e6005c023801b16ba1de430c87bf123a1e2c33b80e5088e41f443e84b5049e42ec26581170a5d005e00b800b1509005e00285ad0002005c0b394a306ce049c12f8026802f0d8c0028779012a4ad428a861915be49941b3957b15b6038c0e38ad8802300142d692ed123a41fc0088029003500460028017270a2a5c59184f3000200140b783672bf21ff2002c00101120014593800f8002020c3ff4005800a4f5c2bc8001001a003c2238015028a002c64e824f008d003e223800509e61eb42bc8001001a1644008800f002a07540f580310172530451780ff0a1100462bc8001001a005403980bf001605bc02381e50795003e00284f30b2215e4000800d01c200540d981eb29e2002c5e680b907d20f8c02381e50bd9001e0008082800b00240058001010601e2000c001000a00243eb80970f56007c00c8779000e1f2c23c8303060a003c11b81cc801f0064000800500121de400385d108f20c0c18281410f5600743e587d7012e007c1b38595002a2b5436f87830d7e0ccc12d8407163d001e00080050fae001c0bf8010800f000400290bb0011000625b80210012006495a8367001e2e54861891f118e2484468885110961ba45c2801f0d8a178401282cb1322207c00082a10e2619d43b1804d11be001c3018609214600ba012c03d0011001e01080090016178400c92b506ce003c5ca90c3123e231c49088d110a21ba45c28201003e1b143d084e707ae001c58a894f1516253456987630596239c40f871300da07fc02683b700e1001e00c80210012139c0eb800b0bc2003c5ca92b5170a0d9c10085bf000e) (ReplayFast.packedGroup 1 0x42bc800b002900060028505000a005c25084b10b7200443d1800b00ba00043be80030982)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37002 : (runProg 6 (evenMask 217) (s37002,get4 s37002 0) p37002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h91 h94 h96 h102 h106 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37002 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3373,Z7575,(R u1 Z7 1)⟩,⟨Z926,Z4394,Z926,Z926⟩,⟨Z1799,Z5731,Z1799,Z1799⟩,⟨Z2489,Z6903,Z2489,Z2489⟩⟩,⟨⟨(R u68 Z169 68),Z3632,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,(R (R Z4751 u14 14) u78 78),Z1118,Z1118⟩,⟨Z2004,Z6074,Z2004,Z2004⟩,⟨Z2699,Z7034,Z2699,Z2699⟩⟩,⟨⟨Z387,Z3859,Z387,Z387⟩,⟨(R u121 Z1268 121),(R (R Z4854 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2171 106),(R Z6310 u94 94),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u117 Z2844 117),Z7224,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4044 u14 14) u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1499,Z5262,Z1499,Z1499⟩,⟨(R u46 Z2304 46),Z6630,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u57 Z3002 57),Z7402,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3425,(R Z7645 u94 94),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z4546,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z5834,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2581,Z6926,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z213 65),Z3692,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1154,(R (R Z4770 u14 14) u78 78),Z1154,Z1154⟩,⟨Z2026,Z6138,Z2026,Z2026⟩,⟨(R u53 Z2736 53),Z7080,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3884,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1316,(R (R Z4879 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2196,Z6374,Z2196,Z2196⟩,⟨(R u128 Z2900 128),Z7246,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z720 15),Z4174,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u15 Z1572 15),Z5312,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2404,Z6725,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7431,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3500,Z7702,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4638 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),Z5868,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2635,Z6950,Z2635,Z2635⟩⟩,⟨⟨(R u15 Z290 15),Z3742,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1179,(R (R Z4792 u14 14) u78 78),Z1179,Z1179⟩,⟨(R Z2056 u38 38),Z6206,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2753,(R Z7135 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z3992 u14 14) u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1363,Z1363⟩,⟨Z2230,(R Z6454 u94 94),Z2230,Z2230⟩,⟨(R u57 Z2929 57),Z7285,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4238,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5476 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u15 Z2421 15),Z6787,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R Z3235 u64 64),Z7456,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3574,Z7825,(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z4688,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u102 Z1969 102),Z6018,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2668,Z6983,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z346 4),Z3803,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1212,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1212,Z1212⟩,⟨(R u57 Z2095 57),Z6260,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,Z7191,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4026 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5158,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2252,Z6524,Z2252,Z2252⟩,⟨Z2946,Z7340,Z2946,Z2946⟩⟩,⟨⟨Z887,(R Z4302 u124 124),Z887,Z887⟩,⟨Z1741,Z5562,Z1741,Z1741⟩,⟨Z2454,Z6836,Z2454,Z2454⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7510,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,Z7586,(R u1 Z11 1)⟩,⟨Z941,Z4414,Z941,Z941⟩,⟨Z1808,Z5789,Z1808,Z1808⟩,⟨(R u128 Z2499 128),(R Z6907 u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3639,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R (R Z4757 u14 14) u78 78),Z1125,Z1125⟩,⟨Z2009,Z6090,Z2009,Z2009⟩,⟨(R Z2714 u124 124),Z7044,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z4858 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2182 106),Z6322,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u117 Z2848 117),Z7229,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4048 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1518,Z5267,Z1518,Z1518⟩,⟨Z2336,Z6654,Z2336,Z2336⟩,⟨(R u57 Z3012 57),Z7409,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,(R Z7650 u94 94),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4594,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z5839,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2599,Z6933,Z2599,Z2599⟩⟩,⟨⟨Z225,Z3722,Z225,Z225⟩,⟨Z1160,(R (R Z4777 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2030,Z6160,Z2030,Z2030⟩,⟨(R u117 Z2740 117),Z7093,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z3977 u14 14) u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1334,(R (R Z4883 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2212,Z6394,Z2212,Z2212⟩,⟨(R u128 Z2905 128),Z7258,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u15 Z724 15),Z4182,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1588 96),Z5388,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2409,Z6748,Z2409,Z2409⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7438,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3528,(R Z7754 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z4650,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5966,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2647,(R Z6961 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z323,Z3758,Z323,Z323⟩,⟨Z1185,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1185,Z1185⟩,⟨Z2061,Z6221,Z2061,Z2061⟩,⟨(R u53 Z2758 53),Z7173,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4005 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R (R Z4899 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2235,Z6470,Z2235,Z2235⟩,⟨(R u121 Z2933 121),(R Z7297 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4250,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1668 1),(R Z5488 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2432,Z6795,Z2432,Z2432⟩,⟨(R u128 Z3244 128),Z7471,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3585,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,Z4695,Z1076,Z1076⟩,⟨(R (R u102 Z1974 102) u110 110),Z6034,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2673,(R Z6992 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z353 4),Z3826,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1218,(R (R Z4818 u14 14) u78 78),Z1218,Z1218⟩,⟨(R u57 Z2102 57),Z6272,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2810 53),Z7196,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4031 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,Z5163,Z1469,Z1469⟩,⟨Z2267,(R Z6546 u94 94),Z2267,Z2267⟩,⟨(R u57 Z2951 57),(R Z7357 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z897,Z4310,Z897,Z897⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5571,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2459,Z6869,Z2459,Z2459⟩,⟨Z3325,Z7516,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3412,Z7618,(R u1 Z15 1)⟩,⟨(R Z964 u91 91),Z4525,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1816,Z5802,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6912,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3645,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R (R Z4762 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2013,Z6106,Z2013,Z2013⟩,⟨(R Z2718 u124 124),Z7065,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1293,(R (R Z4871 u14 14) u78 78),Z1293,Z1293⟩,⟨(R u106 Z2186 106),Z6338,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2881 u64 64),Z7233,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4130 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1564,Z5293,Z1564,Z1564⟩,⟨(R Z2346 u110 110),Z6678,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z3036 121),Z7417,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,Z7667,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z4618,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z5852,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2607,Z6937,Z2607,Z2607⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3729,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1167,(R (R (R Z4781 u14 14) u78 78) u124 124),Z1167,Z1167⟩,⟨Z2040,Z6178,Z2040,Z2040⟩,⟨(R u117 Z2744 117),(R Z7108 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z3982 u14 14) u78 78),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1338,(R (R Z4887 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2217,Z6414,Z2217,Z2217⟩,⟨(R u57 Z2917 57),Z7263,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4194 u91 91),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1638 96),Z5406,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2413,Z6753,Z2413,Z2413⟩,⟨Z3158,(R Z7444 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3540,Z7784,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),Z4660,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1914 117),Z5982,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2659,Z6971,Z2659,Z2659⟩⟩,⟨⟨(R Z332 u79 79),Z3778,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1203 u32 32),(R (R (R Z4802 u14 14) u78 78) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2066,Z6234,Z2066,Z2066⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7179,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4016 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1404,(R (R Z4903 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2239,Z6486,Z2239,Z2239⟩,⟨(R u121 Z2937 121),Z7302,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5502 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2439,Z6818,Z2439,Z2439⟩,⟨Z3263,Z7477,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3593,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1093,Z4708,Z1093,Z1093⟩,⟨Z1981,Z6044,Z1981,Z1981⟩,⟨Z2680,Z7003,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z367 68),Z3830,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1223 96),(R (R Z4822 u14 14) u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6282,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2820 53),Z7204,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z595,(R (R Z4036 u14 14) u78 78),Z595,Z595⟩,⟨Z1473,Z5186,Z1473,Z1473⟩,⟨(R u106 Z2272 106),Z6582,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7367,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z908,(R Z4328 u91 91),Z908,Z908⟩,⟨Z1765,(R Z5585 u124 124),Z1765,Z1765⟩,⟨(R u46 Z2467 46),Z6886,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3341,(R Z7528 u94 94),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3418,Z7640,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),Z4534,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5814 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6920,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3684,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1137,(R (R Z4766 u14 14) u78 78),Z1137,Z1137⟩,⟨Z2022,Z6122,Z2022,Z2022⟩,⟨(R u53 Z2729 53),(R Z7072 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,(R (R Z4875 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2190,Z6354,Z2190,Z2190⟩,⟨(R u128 Z2894 128),Z7239,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4166,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1568,Z5306,Z1568,Z1568⟩,⟨(R u46 (R (R (R Z2374 u14 14) u38 38) u42 42) 46),Z6714,(R u46 (R (R (R Z2374 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2374 u14 14) u38 38) u42 42) 46)⟩,⟨Z3072,(R Z7424 u94 94),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3491,Z7679,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z4628,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R Z5861 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2611,Z6943,Z2611,Z2611⟩⟩,⟨⟨(R u102 Z270 102),Z3737,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1175,(R (R Z4785 u14 14) u78 78),Z1175,Z1175⟩,⟨(R Z2052 u38 38),Z6190,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2749 117),Z7126,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z517,(R (R Z3987 u14 14) u78 78),Z517,Z517⟩,⟨Z1346,(R (R (R Z4891 u14 14) u78 78) u124 124),Z1346,Z1346⟩,⟨Z2223,Z6430,Z2223,Z2223⟩,⟨(R u57 Z2922 57),Z7278,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z767 15),Z4224,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5416 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u15 Z2417 15),Z6776,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3211,(R Z7451 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3548,Z7794,(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),Z4676,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1957 102),Z5998,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2663,Z6977,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z339 4),Z3787,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z4807 u14 14) u78 78) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u102 Z2071 102),Z6246,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2786 117),Z7185,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4022 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1419 u32 32),(R Z5085 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2247,Z6510,Z2247,Z2247⟩,⟨(R u121 Z2942 121),(R Z7333 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z869,Z4286,Z869,Z869⟩,⟨(R (R Z1734 u38 38) u42 42),Z5534,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2450 u79 79),Z6826,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 Z3304 128),Z7501,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3599,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1105,(R Z4722 u124 124),Z1105,Z1105⟩,⟨Z1995,Z6058,Z1995,Z1995⟩,⟨Z2691,Z7022,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z377 68),Z3837,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1235,(R (R Z4850 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6298,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2834 117),Z7213,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z645,(R (R (R Z4040 u14 14) u78 78) u124 124),Z645,Z645⟩,⟨(R Z1495 u94 94),Z5207,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2295,Z6602,Z2295,Z2295⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7395,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z915,(R Z4362 u91 91),Z915,Z915⟩,⟨Z1788,Z5721,Z1788,Z1788⟩,⟨Z2485,Z6892,Z2485,Z2485⟩,⟨Z3355,Z7555,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,Z7576,(R u1 Z8 1)⟩,⟨Z935,Z4398,Z935,Z935⟩,⟨Z1802,Z5734,Z1802,Z1802⟩,⟨(R u128 Z2490 128),Z6904,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u68 Z170 68),Z3633,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,(R (R Z4752 u14 14) u78 78),Z1121,Z1121⟩,⟨Z2005,Z6078,Z2005,Z2005⟩,⟨Z2704,Z7037,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z389 1),Z3860,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R Z4855 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2176 106),Z6314,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2845 117),Z7225,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4045 u14 14) u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1505,Z5263,Z1505,Z1505⟩,⟨Z2313,Z6634,Z2313,Z2313⟩,⟨(R u57 Z3003 57),Z7405,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3427,(R Z7646 u94 94),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z4548,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),(R Z5836 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2582,Z6927,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z214 65),Z3694,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R (R Z4773 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2027,Z6142,Z2027,Z2027⟩,⟨(R u117 Z2737 117),Z7083,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3885,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1322,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1322,Z1322⟩,⟨Z2198,Z6378,Z2198,Z2198⟩,⟨(R u128 Z2902 128),(R Z7248 u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u15 Z721 15),Z4175,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1573 15),Z5333,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2405 15),Z6728,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7432,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3501,Z7724,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4640 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5954,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2639,Z6956,Z2639,Z2639⟩⟩,⟨⟨(R u15 Z301 15),Z3745,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1180,(R (R Z4793 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u102 Z2058 102),Z6210,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u53 Z2754 53),Z7142,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z3993 u14 14) u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1364,(R (R Z4896 u14 14) u78 78),Z1364,Z1364⟩,⟨Z2232,(R Z6456 u94 94),Z2232,Z2232⟩,⟨(R u121 Z2930 121),Z7290,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z811,(R Z4242 u124 124),Z811,Z811⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5479 u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2428,Z6788,Z2428,Z2428⟩,⟨Z3237,Z7458,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3575,Z7834,(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z4690,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6020,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2669,Z6986,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z347 4),Z3805,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1213 96),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2097 57),Z6262,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2807 53),(R Z7192 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4027 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,Z5160,Z1447,Z1447⟩,⟨Z2259,Z6526,Z2259,Z2259⟩,⟨(R u57 Z2947 57),Z7350,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z888,Z4305,Z888,Z888⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5566,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u46 Z2455 46),(R Z6839 u94 94),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3317,(R Z7512 u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,(R Z7588 u94 94),(R u1 Z12 1)⟩,⟨Z942,Z4518,Z942,Z942⟩,⟨Z1813,Z5795,Z1813,Z1813⟩,⟨(R u128 Z2500 128),Z6908,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3641,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1126 u94 94),(R (R Z4759 u14 14) u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2010,Z6092,Z2010,Z2010⟩,⟨Z2715,Z7050,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),(R (R Z4868 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6326,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2859,Z7230,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z709 15),Z4122,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5282 u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2342 u110 110),Z6662,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3013 57),Z7411,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,Z7654,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4596,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z5842,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2600,Z6934,Z2600,Z2600⟩⟩,⟨⟨Z228,Z3725,Z228,Z228⟩,⟨Z1161,(R (R Z4778 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2035,Z6162,Z2035,Z2035⟩,⟨(R u117 Z2741 117),Z7095,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z3978 u14 14) u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1335 u94 94),(R (R Z4884 u14 14) u78 78),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2214,Z6402,Z2214,Z2214⟩,⟨Z2908,Z7259,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z725 15),Z4186,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1594,Z5396,Z1594,Z1594⟩,⟨(R u15 Z2410 15),Z6749,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7439,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3531,(R Z7760 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1036 53),Z4652,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1909 117),Z5970,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2648,Z6962,Z2648,Z2648⟩⟩,⟨⟨(R Z328 u79 79),Z3763,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1186,(R (R Z4797 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2062,Z6222,Z2062,Z2062⟩,⟨(R u53 Z2760 53),Z7176,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4008 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1396,(R (R Z4900 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2236,Z6474,Z2236,Z2236⟩,⟨(R u121 Z2934 121),Z7298,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4252,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z5494 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2433,Z6797,Z2433,Z2433⟩,⟨(R u128 Z3245 128),Z7472,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3586,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,Z4702,Z1087,Z1087⟩,⟨(R (R u102 Z1975 102) u110 110),Z6038,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2675,(R Z6998 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z361 68),Z3827,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),(R (R Z4819 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6273,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2817 53),Z7197,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4032 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,Z5167,Z1470,Z1470⟩,⟨(R Z2268 u42 42),(R Z6560 u94 94),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2953 57),(R Z7359 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z899,Z4311,Z899,Z899⟩,⟨(R u102 Z1750 102),Z5576,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2461,Z6875,Z2461,Z2461⟩,⟨Z3327,Z7520,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R Z7633 u94 94),(R u1 Z16 1)⟩,⟨Z966,Z4526,Z966,Z966⟩,⟨Z1818,Z5809,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6914,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3647,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,(R (R Z4763 u14 14) u78 78),Z1134,Z1134⟩,⟨Z2016,Z6110,Z2016,Z2016⟩,⟨(R u53 Z2721 53),Z7068,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R (R Z4872 u14 14) u78 78),Z1296,Z1296⟩,⟨(R (R u106 Z2187 106) u110 110),Z6340,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z2883 u64 64),Z7235,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4134,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1565 15),Z5297,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2347,Z6680,Z2347,Z2347⟩,⟨(R u121 Z3037 121),Z7418,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3475,Z7668,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z4622,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R Z5854 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2608,Z6939,Z2608,Z2608⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3730,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1169,(R (R Z4782 u14 14) u78 78),Z1169,Z1169⟩,⟨Z2047,Z6182,Z2047,Z2047⟩,⟨(R u117 Z2745 117),Z7109,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z3984 u14 14) u78 78),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1339 u94 94),(R (R Z4888 u14 14) u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2220,Z6418,Z2220,Z2220⟩,⟨(R u57 Z2918 57),Z7269,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4196 u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5407,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u15 Z2414 15),Z6755,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u46 Z3177 46),(R Z7447 u94 94),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3542,Z7785,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),Z4666,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1917 117),Z5986,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2660,(R Z6972 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R Z333 u79 79),Z3780,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1205,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1205,Z1205⟩,⟨(R u102 Z2067 102),Z6236,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2783 117),Z7181,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4018 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1410,Z5064,Z1410,Z1410⟩,⟨Z2240,(R Z6494 u94 94),Z2240,Z2240⟩,⟨(R u121 Z2938 121),Z7304,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4272,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z5504 u91 91),Z1706,Z1706⟩,⟨Z2441,(R Z6819 u94 94),Z2441,Z2441⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7480,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3594,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1098,Z4714,Z1098,Z1098⟩,⟨Z1982,Z6046,Z1982,Z1982⟩,⟨Z2683,Z7004,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z371 68),Z3831,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2121 121),Z6284,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2821 53),(R Z7205 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z599,(R (R (R Z4037 u14 14) u78 78) u124 124),Z599,Z599⟩,⟨Z1485,Z5192,Z1485,Z1485⟩,⟨(R u106 Z2279 106),Z6590,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2979 121),Z7368,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z911,(R Z4344 u91 91),Z911,Z911⟩,⟨Z1770,Z5586,Z1770,Z1770⟩,⟨(R u46 Z2469 46),Z6888,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3351,(R Z7529 u94 94),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,Z7641,(R u65 Z21 65)⟩,⟨Z970,Z4538,Z970,Z970⟩,⟨(R u4 Z1828 4),Z5821,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6921,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3686,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R (R Z4767 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2023,Z6126,Z2023,Z2023⟩,⟨(R u53 Z2731 53),Z7073,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,⟨Z1305,(R (R Z4876 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2191,Z6358,Z2191,Z2191⟩,⟨(R u128 Z2896 128),Z7242,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u15 Z717 15),Z4167,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1569 15),Z5308,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2401,Z6716,Z2401,Z2401⟩,⟨(R Z3073 u64 64),Z7425,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3493,(R Z7688 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z4630,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z5862,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2613,Z6944,Z2613,Z2613⟩⟩,⟨⟨(R Z275 u78 78),Z3738,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1176,(R (R Z4788 u14 14) u78 78),Z1176,Z1176⟩,⟨(R Z2053 u38 38),(R Z6194 u94 94),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2750 117),(R Z7128 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z523,(R (R Z3988 u14 14) u78 78),Z523,Z523⟩,⟨Z1347,(R (R Z4892 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2224,Z6440,Z2224,Z2224⟩,⟨(R u57 Z2926 57),Z7280,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4228,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1649 96),Z5417,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2418,Z6781,Z2418,Z2418⟩,⟨(R Z3232 u64 64),Z7453,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3550,Z7818,(R u4 Z146 4)⟩,⟨(R u117 Z1059 117),Z4678,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1962 102),Z6002,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2665,Z6979,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z340 4),Z3789,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1209,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1209,Z1209⟩,⟨(R u102 Z2072 102),Z6250,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7186,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4023 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1420 u32 32),Z5087,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2248,Z6514,Z2248,Z2248⟩,⟨(R u121 Z2943 121),Z7334,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z875,Z4290,Z875,Z875⟩,⟨(R Z1736 u42 42),Z5538,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2451 u79 79),Z6827,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7502 u94 94),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3603,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1108,(R Z4724 u124 124),Z1108,Z1108⟩,⟨Z2001,(R Z6062 u94 94),Z2001,Z2001⟩,⟨Z2692,Z7024,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z378 68),Z3840,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1239 57),(R (R Z4851 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6301,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2835 117),Z7215,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4041 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1496 u94 94),(R (R Z5219 u91 91) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u46 Z2296 46),Z6610,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z2999,Z7399,Z2999,Z2999⟩⟩,⟨⟨Z916,(R Z4366 u91 91),Z916,Z916⟩,⟨Z1789,Z5724,Z1789,Z1789⟩,⟨(R u128 Z2486 128),Z6898,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3357,Z7559,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R Z7578 u94 94),(R u1 Z9 1)⟩,⟨Z938,Z4406,Z938,Z938⟩,⟨Z1803,Z5737,Z1803,Z1803⟩,⟨(R u128 Z2497 128),Z6905,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u68 Z171 68),Z3635,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1123 u94 94),(R (R (R Z4753 u14 14) u78 78) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2007,Z6080,Z2007,Z2007⟩,⟨Z2705,Z7038,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z392 1),Z3861,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2177 106),Z6316,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u117 Z2846 117),Z7227,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4046 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1507,Z5264,Z1507,Z1507⟩,⟨Z2321,Z6642,Z2321,Z2321⟩,⟨(R u57 Z3010 57),Z7406,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3430,(R Z7647 u94 94),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z4550,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z5837,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2585,Z6929,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z218 65),Z3696,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R (R Z4775 u14 14) u78 78),Z1156,Z1156⟩,⟨Z2028,Z6146,Z2028,Z2028⟩,⟨(R u117 Z2738 117),Z7086,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,⟨Z1328,(R (R Z4881 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2207,Z6382,Z2207,Z2207⟩,⟨(R u128 Z2903 128),(R Z7254 u94 94),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4178 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1581 96),Z5336,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2407,Z6733,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7434 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3505,Z7730,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z4642,Z1023,Z1023⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5958,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2645,Z6957,Z2645,Z2645⟩⟩,⟨⟨Z304,Z3746,Z304,Z304⟩,⟨Z1181,(R (R Z4794 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u102 Z2059 102),Z6212,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u53 Z2755 53),Z7143,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z3995 u14 14) u78 78),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1366,(R (R Z4897 u14 14) u78 78),Z1366,Z1366⟩,⟨Z2233,Z6458,Z2233,Z2233⟩,⟨(R u121 Z2931 121),Z7295,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4246,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5482 u91 91),Z1659,Z1659⟩,⟨Z2429,Z6790,Z2429,Z2429⟩,⟨(R u128 Z3242 128),Z7459,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3577,Z7835,(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z4692,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6022,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2670,Z6989,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z351 4),Z3806,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1215,(R (R Z4815 u14 14) u78 78),Z1215,Z1215⟩,⟨(R u57 Z2099 57),Z6266,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2808 53),Z7193,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4028 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1450,Z5161,Z1450,Z1450⟩,⟨(R Z2264 u42 42),(R Z6534 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2948 57),(R Z7353 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z892,Z4306,Z892,Z892⟩,⟨(R u102 Z1744 102),Z5568,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u46 Z2456 46),(R Z6845 u94 94),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3319,Z7513,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,Z7602,(R u1 Z13 1)⟩,⟨Z950,Z4522,Z950,Z950⟩,⟨Z1814,Z5798,Z1814,Z1814⟩,⟨(R Z2502 u110 110),Z6910,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z175,Z3642,Z175,Z175⟩,⟨(R Z1127 u94 94),(R (R Z4760 u14 14) u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2011,Z6094,Z2011,Z2011⟩,⟨(R Z2716 u124 124),Z7051,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z421 65),Z3873,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R (R Z4869 u14 14) u78 78),Z1288,Z1288⟩,⟨(R (R u106 Z2184 106) u110 110),Z6328,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2878,Z7231,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z710 15),Z4124,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5283,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R Z2344 u110 110),Z6664,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3014 57),Z7412,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,Z7655,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z4606,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z5843,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2601,Z6935,Z2601,Z2601⟩⟩,⟨⟨(R Z249 u14 14),Z3726,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1163,(R (R Z4779 u14 14) u78 78),Z1163,Z1163⟩,⟨Z2036,Z6170,Z2036,Z2036⟩,⟨(R u117 Z2742 117),Z7098,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z3979 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1336 u94 94),(R (R Z4885 u14 14) u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2215,Z6406,Z2215,Z2215⟩,⟨(R u57 Z2914 57),Z7260,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z728 15),Z4187,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5398,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u15 Z2411 15),Z6750,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7441,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3534,Z7779,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4654,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1911 117),Z5974,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2649,Z6965,Z2649,Z2649⟩⟩,⟨⟨(R Z329 u79 79),Z3775,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1189,(R (R Z4798 u14 14) u78 78),Z1189,Z1189⟩,⟨Z2064,Z6224,Z2064,Z2064⟩,⟨(R u53 Z2762 53),Z7177,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4013 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1398,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1398,Z1398⟩,⟨Z2237,Z6482,Z2237,Z2237⟩,⟨(R u121 Z2935 121),Z7300,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4254 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5498 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2435,Z6803,Z2435,Z2435⟩,⟨(R u128 Z3247 128),Z7474,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3589,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨(R (R u102 Z1976 102) u110 110),Z6040,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2677,(R Z6999 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z365 68),Z3828,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1221,(R (R Z4820 u14 14) u78 78),Z1221,Z1221⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6274,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2818 53),Z7199,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4034 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,Z5176,Z1471,Z1471⟩,⟨(R u106 Z2269 106),(R Z6562 u94 94),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2955 57),Z7364,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z901,(R Z4314 u91 91),Z901,Z901⟩,⟨(R u106 Z1752 106),Z5583,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,⟨Z3331,(R Z7522 u94 94),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3415,Z7634,(R u1 Z17 1)⟩,⟨(R Z967 u91 91),Z4528,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),Z5812,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6915,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z188 1),Z3649,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1135,(R (R Z4764 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2018,Z6114,Z2018,Z2018⟩,⟨(R u53 Z2725 53),Z7070,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1299,Z1299⟩,⟨(R (R u106 Z2188 106) u110 110),Z6342,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u128 Z2890 128),Z7236,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4158,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1566,Z5302,Z1566,Z1566⟩,⟨(R u46 Z2351 46),Z6682,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 Z3039 121),Z7421,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3481,Z7673,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z4624,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z5856,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2609,Z6940,Z2609,Z2609⟩⟩,⟨⟨Z257,Z3732,Z257,Z257⟩,⟨Z1172,(R (R Z4783 u14 14) u78 78),Z1172,Z1172⟩,⟨Z2050,Z6185,Z2050,Z2050⟩,⟨(R u117 Z2747 117),Z7119,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z3985 u14 14) u78 78),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1340 u94 94),(R (R Z4889 u14 14) u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2221,Z6422,Z2221,Z2221⟩,⟨(R u57 Z2920 57),Z7275,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z758,Z4198,Z758,Z758⟩,⟨(R u96 Z1640 96),Z5411,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2415,Z6761,Z2415,Z2415⟩,⟨(R Z3180 u64 64),(R Z7448 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3546,Z7788,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),Z4670,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1951 102),(R Z5990 u94 94),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2661,Z6973,Z2661,Z2661⟩⟩,⟨⟨Z334,Z3784,Z334,Z334⟩,⟨(R Z1206 u32 32),(R (R (R Z4805 u14 14) u78 78) u91 91),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u102 Z2068 102),Z6238,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 Z2784 117),Z7182,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4020 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1415 u32 32),Z5071,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2241,Z6498,Z2241,Z2241⟩,⟨(R u121 Z2940 121),Z7305,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z859,Z4278,Z859,Z859⟩,⟨Z1712,(R (R Z5506 u91 91) u124 124),Z1712,Z1712⟩,⟨Z2444,Z6820,Z2444,Z2444⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7481,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3595,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1099,Z4716,Z1099,Z1099⟩,⟨Z1984,Z6050,Z1984,Z1984⟩,⟨Z2684,Z7006,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z372 68),Z3833,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),(R (R Z4824 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),Z6286,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2822 53),Z7206,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1487,Z5202,Z1487,Z1487⟩,⟨(R u106 Z2281 106),Z6592,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7385,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z913,(R Z4346 u91 91),Z913,Z913⟩,⟨Z1782,Z5717,Z1782,Z1782⟩,⟨Z2472,Z6889,Z2472,Z2472⟩,⟨Z3352,Z7534,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R Z7643 u94 94),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z4540,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),Z5822,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2560,Z6923,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z208 65),Z3690,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R (R Z4768 u14 14) u78 78),Z1151,Z1151⟩,⟨Z2024,(R Z6130 u94 94),Z2024,Z2024⟩,⟨(R u53 Z2732 53),Z7076,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z440,Z3882,Z440,Z440⟩,⟨Z1310,(R (R Z4877 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2193,(R Z6362 u94 94),Z2193,Z2193⟩,⟨Z2898,Z7243,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z718 15),Z4170,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u15 Z1570 15),Z5309,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2402,Z6719,Z2402,Z2402⟩,⟨(R Z3074 u64 64),Z7428,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3495,(R Z7691 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z4632,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨Z2623,Z6947,Z2623,Z2623⟩⟩,⟨⟨Z281,Z3739,Z281,Z281⟩,⟨Z1177,(R (R Z4790 u14 14) u78 78),Z1177,Z1177⟩,⟨(R Z2054 u38 38),Z6198,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u117 Z2751 117),(R Z7131 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z3989 u14 14) u78 78) u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1349,(R (R Z4893 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2225,Z6442,Z2225,Z2225⟩,⟨(R u57 Z2927 57),Z7281,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4230,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5429 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u15 Z2419 15),Z6782,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R Z3233 u64 64),Z7454,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3566,Z7821,(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),Z4679,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u102 Z1963 102),Z6006,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2666,Z6980,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z341 4),Z3799,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1210 96),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2081,(R Z6254 u94 94),Z2081,Z2081⟩,⟨(R u117 Z2788 117),Z7189,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4024 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1431 96),Z5108,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2249,Z6521,Z2249,Z2249⟩,⟨(R u121 Z2944 121),Z7337,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z882,Z4294,Z882,Z882⟩,⟨(R (R Z1737 u38 38) u42 42),Z5555,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2452 u79 79),Z6831,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7503,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3613,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R Z4726 u124 124),Z1114,Z1114⟩,⟨Z2002,Z6066,Z2002,Z2002⟩,⟨Z2693,Z7028,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z379 68),Z3854,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),(R (R Z4852 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2164 106),Z6302,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2836 117),Z7218,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4042 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1497 u94 94),Z5234,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u46 Z2299 46),Z6618,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z3000 57),Z7400,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z917,(R Z4368 u91 91),Z917,Z917⟩,⟨Z1790,Z5725,Z1790,Z1790⟩,⟨Z2487,Z6901,Z2487,Z2487⟩,⟨Z3359,Z7567,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3378,Z7579,(R u1 Z10 1)⟩,⟨Z940,(R Z4410 u124 124),Z940,Z940⟩,⟨Z1805,Z5749,Z1805,Z1805⟩,⟨Z2498,Z6906,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z172 68),Z3637,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1124 u94 94),(R (R Z4754 u14 14) u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2008,Z6082,Z2008,Z2008⟩,⟨(R Z2713 u124 124),Z7042,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u1 Z402 1),Z3862,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1279 121),(R (R Z4857 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2178 106),Z6318,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u117 Z2847 117),(R Z7228 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4047 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1509,Z5266,Z1509,Z1509⟩,⟨Z2334,Z6646,Z2334,Z2334⟩,⟨(R u57 Z3011 57),Z7408,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3462,(R Z7649 u94 94),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z4590,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z5838,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2598,Z6930,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z219 65),Z3719,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1158,(R (R Z4776 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2029,Z6158,Z2029,Z2029⟩,⟨(R u117 Z2739 117),Z7089,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z3894 u14 14) u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1329,(R (R Z4882 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2210,Z6392,Z2210,Z2210⟩,⟨Z2904,Z7257,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z723 15),(R Z4179 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1583 96),Z5339,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2408 15),Z6745,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7435,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z7738 u94 94),Z88⟩,⟨(R u53 Z1027 53),Z4646,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5962,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2646,Z6960,Z2646,Z2646⟩⟩,⟨⟨Z317,Z3756,Z317,Z317⟩,⟨Z1182,(R (R Z4795 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u102 Z2060 102),Z6214,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u53 Z2757 53),Z7164,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z546,(R (R Z3996 u14 14) u78 78),Z546,Z546⟩,⟨Z1367,(R (R (R Z4898 u14 14) u78 78) u124 124),Z1367,Z1367⟩,⟨Z2234,Z6466,Z2234,Z2234⟩,⟨(R u121 Z2932 121),Z7296,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z833,Z4248,Z833,Z833⟩,⟨(R u1 Z1663 1),(R Z5484 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z6791,Z2430,Z2430⟩,⟨(R u128 Z3243 128),Z7469,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3583,Z7840,(R u4 Z155 4)⟩,⟨Z1070,Z4694,Z1070,Z1070⟩,⟨(R u102 Z1973 102),Z6030,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2671,Z6990,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z352 4),Z3823,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1217 96),(R (R Z4817 u14 14) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2100 57),Z6270,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2809 53),Z7195,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4029 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1453,(R Z5162 u124 124),Z1453,Z1453⟩,⟨(R Z2266 u42 42),(R Z6542 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2950 57),(R Z7356 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z895,Z4309,Z895,Z895⟩,⟨(R u106 Z1746 106),Z5570,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u46 Z2458 46),Z6853,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3321,Z7514,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3388,Z7603,(R u1 Z14 1)⟩,⟨Z956,Z4524,Z956,Z956⟩,⟨Z1815,Z5801,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6911,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3644,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1128 u94 94),(R (R Z4761 u14 14) u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2012,Z6102,Z2012,Z2012⟩,⟨(R Z2717 u124 124),Z7053,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1289,(R (R Z4870 u14 14) u78 78),Z1289,Z1289⟩,⟨(R (R u106 Z2185 106) u110 110),Z6330,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z2880 u64 64),Z7232,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4126,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1553,Z5290,Z1553,Z1553⟩,⟨(R Z2345 u110 110),Z6666,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3015 57),Z7414,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,Z7657,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z4614,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z5849,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2602,(R Z6936 u94 94),Z2602,Z2602⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3727,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1165,(R (R Z4780 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2038,Z6174,Z2038,Z2038⟩,⟨(R u117 Z2743 117),Z7107,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,(R (R Z3980 u14 14) u78 78),Z493,Z493⟩,⟨(R Z1337 u94 94),(R (R (R Z4886 u14 14) u78 78) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2216,(R Z6410 u94 94),Z2216,Z2216⟩,⟨(R u57 Z2916 57),Z7262,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4190,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 Z1637 96),Z5401,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2412,Z6752,Z2412,Z2412⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7442,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3536,Z7782,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1039 53),Z4656,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1913 117),Z5978,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2658,Z6968,Z2658,Z2658⟩⟩,⟨⟨Z330,Z3776,Z330,Z330⟩,⟨Z1192,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1192,Z1192⟩,⟨Z2065,Z6226,Z2065,Z2065⟩,⟨(R u117 Z2780 117),(R Z7178 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4015 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1403,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1403,Z1403⟩,⟨Z2238,Z6484,Z2238,Z2238⟩,⟨(R u121 Z2936 121),Z7301,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4258,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R (R Z5500 u91 91) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2438,Z6809,Z2438,Z2438⟩,⟨Z3256,Z7476,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3591,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1090,Z4706,Z1090,Z1090⟩,⟨Z1977,Z6042,Z1977,Z1977⟩,⟨Z2679,Z7001,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z366 68),Z3829,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),(R (R Z4821 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6276,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2819 53),Z7200,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4035 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,Z5181,Z1472,Z1472⟩,⟨(R u106 Z2270 106),Z6578,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2977 121),Z7365,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z903,(R Z4326 u91 91),Z903,Z903⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5584 u124 124),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u46 Z2465 46),Z6885,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3337,(R Z7525 u94 94),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z7635,(R u1 Z18 1)⟩,⟨(R Z968 u91 91),Z4532,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),Z5813,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6917,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3651,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1136,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1136,Z1136⟩,⟨Z2021,Z6118,Z2021,Z2021⟩,⟨(R u53 Z2728 53),Z7071,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3879,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,(R (R Z4874 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨(R u128 Z2893 128),(R Z7238 u94 94),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u15 Z715 15),Z4162,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1567 15),Z5305,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),Z6702,(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7423,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,Z7675,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z4626,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),Z5859,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2610,Z6941,Z2610,Z2610⟩⟩,⟨⟨(R u102 Z264 102),Z3735,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1174,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1174,Z1174⟩,⟨(R Z2051 u38 38),Z6186,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u117 Z2748 117),Z7122,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z3986 u14 14) u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1343,(R (R Z4890 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2222,Z6426,Z2222,Z2222⟩,⟨(R u57 Z2921 57),Z7276,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z765 15),Z4218,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5413,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u15 Z2416 15),Z6764,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7450 u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3547,Z7789,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),Z4674,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1954 102),Z5994,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2662,Z6976,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z335 4),Z3786,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z4806 u14 14) u78 78) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u102 Z2070 102),Z6242,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7183,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4021 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1417 u32 32),Z5081,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2242,Z6506,Z2242,Z2242⟩,⟨(R u121 Z2941 121),Z7317,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z864,Z4282,Z864,Z864⟩,⟨Z1715,(R (R Z5507 u91 91) u124 124),Z1715,Z1715⟩,⟨(R Z2449 u79 79),Z6823,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7486,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3596,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1103,Z4719,Z1103,Z1103⟩,⟨Z1986,Z6054,Z1986,Z1986⟩,⟨Z2690,Z7007,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z373 68),Z3835,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1231,(R (R Z4825 u14 14) u78 78),Z1231,Z1231⟩,⟨(R u121 Z2125 121),Z6294,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2833 117),Z7212,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z644,(R (R (R Z4039 u14 14) u78 78) u124 124),Z644,Z644⟩,⟨Z1490,(R Z5205 u124 124),Z1490,Z1490⟩,⟨(R Z2293 u124 124),Z6594,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2981 121),Z7389,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z914,(R Z4354 u91 91),Z914,Z914⟩,⟨Z1787,Z5718,Z1787,Z1787⟩,⟨(R Z2479 u64 64),Z6890,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3353,Z7536,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R Z7644 u94 94),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4544 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z5825 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2576,Z6925,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z212 65),Z3691,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1153,Z1153⟩,⟨Z2025,Z6134,Z2025,Z2025⟩,⟨(R u53 Z2735 53),Z7079,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3883,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1312,(R (R Z4878 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2194,Z6366,Z2194,Z2194⟩,⟨(R u128 Z2899 128),Z7245,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z719 15),Z4171,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1571,(R Z5311 u124 124),Z1571,Z1571⟩,⟨Z2403,Z6722,Z2403,Z2403⟩,⟨(R Z3075 u64 64),Z7429,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3498,(R Z7695 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z4636,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z5867 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2634,Z6948,Z2634,Z2634⟩⟩,⟨⟨(R u15 Z289 15),Z3741,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1178,(R (R Z4791 u14 14) u78 78),Z1178,Z1178⟩,⟨Z2055,Z6202,Z2055,Z2055⟩,⟨(R u117 Z2752 117),(R Z7134 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z3991 u14 14) u78 78) u91 91),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1358,(R (R Z4894 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2226,Z6450,Z2226,Z2226⟩,⟨(R u57 Z2928 57),Z7284,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4236,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5456 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u15 Z2420 15),Z6784,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3234 u64 64),Z7455,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3568,Z7824,(R u4 Z151 4)⟩,⟨(R u117 Z1064 117),Z4686,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1966 102),Z6010,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2667,(R Z6982 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z345 4),Z3800,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1211,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1211,Z1211⟩,⟨Z2083,Z6258,Z2083,Z2083⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7190,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4025 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1432 96),Z5114,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2250,Z6522,Z2250,Z2250⟩,⟨(R u121 Z2945 121),Z7338,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z885,Z4298,Z885,Z885⟩,⟨(R (R Z1738 u38 38) u42 42),Z5560,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R Z2453 u79 79),Z6833,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7509,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3620,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,Z4730,Z1115,Z1115⟩,⟨Z2003,Z6070,Z2003,Z2003⟩,⟨Z2698,Z7029,Z2698,Z2698⟩⟩,⟨⟨Z384,Z3858,Z384,Z384⟩,⟨(R u57 Z1248 57),(R (R Z4853 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2166 106),Z6306,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u117 Z2843 117),Z7220,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4043 u14 14) u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1498 u94 94),Z5261,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2302 46),Z6622,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u57 Z3001 57),(R Z7401 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z922,Z4390,Z922,Z922⟩,⟨Z1796,(R Z5729 u124 124),Z1796,Z1796⟩,⟨(R u128 Z2488 128),Z6902,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3372,(R Z7568 u94 94),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37002 ok37002)
