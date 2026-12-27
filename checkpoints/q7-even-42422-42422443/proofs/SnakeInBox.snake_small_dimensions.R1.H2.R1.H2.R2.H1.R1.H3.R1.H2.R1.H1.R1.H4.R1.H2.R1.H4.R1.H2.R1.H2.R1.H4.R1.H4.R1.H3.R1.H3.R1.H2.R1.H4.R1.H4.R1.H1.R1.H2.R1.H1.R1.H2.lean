import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s31437 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 11611234443) (lf 981880382318624814) (lf 11611234443) (lf 11611234443)) (node (lf 1728659) (lf 16845586458) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 114359544709146) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7379454317793767374980) (lf 1144009971924451374) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702701) (lf 1117010363385823286) (lf 11879702701) (lf 11879702701)) (node (lf 9150593986187843141784) (lf 124809468690524) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783975) (lf 118758396592166) (lf 17114783975) (lf 17114783975))) (node (node (lf 83573018345606) (lf 1144031962157006934) (lf 83573018345606) (lf 83573018345606)) (node (lf 8389107757) (lf 9150566962934502342742) (lf 8389107757) (lf 8389107757)) (node (lf 811043) (lf 8191075022739054264334) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 122059750096976) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 1144052852877934716) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 9372063014101892137072) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052578913616040) (lf 5903651740395191353366) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342661))) (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 9371783754641110941742) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106587159) (lf 1022425978070679588) (lf 48934106587159) (lf 48934106587159)) (node (lf 974931) (lf 936836688792485920) (lf 974931) (lf 974931))) (node (node (lf 11611021453) (lf 131950321729590) (lf 11611021453) (lf 11611021453)) (node (lf 12550824099) (lf 1135032458745249846) (lf 12550824099) (lf 12550824099)) (node (lf 1567320846489067610) (lf 9395404812) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1121531563521933528) (lf 114361021104176) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416393367) (lf 1026943869269082208) (lf 12416393367) (lf 12416393367)) (node (lf 12349472928) (lf 8486511200076538052698) (lf 12349472928) (lf 12349472928)) (node (lf 9003074083391570215076) (lf 9529950222) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359007)) (node (node (lf 1368103) (lf 1080958476085542956) (lf 1368103) (lf 1368103)) (node (lf 13960249484) (lf 15234859020) (lf 13960249484) (lf 13960249484)) (node (lf 1958115) (lf 8191093041535610290198) (lf 1958115) (lf 1958115)) (lf 3227993))) (node (node (node (lf 122887) (lf 1035922481221517356) (lf 122887) (lf 122887)) (node (lf 11142328842871013425166) (lf 8855446057362144362542) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 118211661586583) (lf 1022431476434206768) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 792723700545093668) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 1008908577555300357) (lf 3288473613) (lf 3288473613)) (node (lf 11437512781245968695318) (lf 9150548933142830039098) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 140202833862871) (lf 9395732492) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020088513050675347548) (lf 12751437884) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10738679948) (lf 1080989263820882020) (lf 10738679948) (lf 10738679948)) (node (lf 1646789) (lf 9372081016405773746266) (lf 1646789) (lf 1646789)) (node (lf 62129454243941) (lf 747680004065902612) (lf 62129454243941) (lf 62129454243941)) (lf 3522861)) (node (node (lf 1035923583015338118) (lf 8855401020266358947884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122059750949006) (lf 124805710135316) (lf 122059750949006) (lf 122059750949006)) (node (lf 16175177901) (lf 972881983183716374) (lf 16175177901) (lf 16175177901)) (lf 3473761))) (node (node (node (lf 79791760605869320014184452) (lf 981880382318559237) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 9298276001523035996206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691900403601495359512) (lf 2056252) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072821) (lf 6789194543922755797030) (lf 2072821) (lf 2072821))) (node (node (lf 1204243) (lf 1144016568994218042) (lf 1204243) (lf 1204243)) (node (lf 11585104750433446281242) (lf 8855464078357723643962) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332287299617) (lf 6493929531958414721038) (lf 53332287299617) (lf 53332287299617)) (node (lf 140203773386943) (lf 14899724382) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1288081172622163982) (lf 1117024657909678192) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 127008023044291) (lf 9150621013826612281444) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 11140382740) (lf 132506789404901) (lf 132506789404901)) (lf 3522871)) (node (node (lf 11879653541) (lf 8855464070661142249516) (lf 11879653541) (lf 11879653541)) (node (lf 16174948553) (lf 124807321665558) (lf 16174948553) (lf 16174948553)) (node (lf 1974511) (lf 8191075029336124031002) (lf 1974511) (lf 1974511)) (lf 3309929)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 12550758539) (lf 1080959575597170734) (lf 12550758539) (lf 12550758539)) (node (lf 14698569923) (lf 1022425977802244128) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 8560289133987883630618) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5033271307) (lf 117656804573238) (lf 5033271307) (lf 5033271307)) (node (lf 16174686383) (lf 1080983764853276726) (lf 16174686383) (lf 16174686383)) (node (lf 104576584825608357357961290) (lf 1044959923018727518) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2039929) (lf 127554489745446) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 1026940570868416602) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 9150593984532266614870) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 738668408241160206) (lf 1859747) (lf 1859747)) (node (lf 3244301) (lf 122060286967896) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 8043564137036567134252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 124803965157388) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 8191048005539336503318) (lf 892971) (lf 892971)) (lf 3260743))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 9150548926545760272430) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 16845668388) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 12751994912) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1171471) (lf 136347495350279) (lf 1171471) (lf 1171471)) (node (lf 4094058533) (lf 1135033558256894006) (lf 4094058533) (lf 4094058533)) (node (lf 69825498701915) (lf 6789140486433576091660) (lf 69825498701915) (lf 69825498701915)) (node (lf 1121531562716496056) (lf 127555160834096) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139161) (lf 1080987064797626464) (lf 14564139161) (lf 14564139161)) (node (lf 5033746499) (lf 9371954915616207143002) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 107761669537806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522847)) (node (node (lf 56628003266595) (lf 7896044227642150830124) (lf 56628003266595) (lf 56628003266595)) (node (lf 129756332327052) (lf 1022408384407977998) (lf 129756332327052) (lf 129756332327052)) (node (lf 2056363) (lf 7305658333195195957270) (lf 2056363) (lf 2056363)) (lf 3391835))) (node (node (node (lf 1171591) (lf 1116987274514333740) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 8486529190285791756334) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804116066455) (lf 124806918275128) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056518695862450) (lf 828752495416639524) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 1026922978682372154) (lf 5436219409) (lf 5436219409)) (node (lf 3825655833) (lf 8486484160886587736122) (lf 3825655833) (lf 3825655833)) (node (lf 17114587355) (lf 114358605185036) (lf 17114587355) (lf 17114587355)) (node (lf 114852565098911132447113276) (lf 13288128572) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1310860) (lf 1135032459349426276) (lf 1310860) (lf 1310860)) (node (lf 1630279) (lf 9298185957018279116896) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 10334978068) (lf 62129454243913) (lf 62129454243913)) (lf 3457327)) (node (node (lf 3825541159) (lf 8265123224305089069100) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 124807857881108) (lf 1712209) (lf 1712209)) (node (lf 2072813) (lf 107762206408726) (lf 2072813) (lf 2072813)) (lf 3391845))) (node (node (node (lf 1384583) (lf 1008901982968873006) (lf 1384583) (lf 1384583)) (node (lf 8781505959233624260750) (lf 981886979388424246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711885015) (lf 16845930564) (lf 16711885015) (lf 16711885015)) (node (lf 8121147495) (lf 7305739406784581795878) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1008923973335646294) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 8855473085556978401338) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738332016672) (lf 8191029986742780477454) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1148555359906676926) (lf 122058944790596) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6509830169) (lf 1135039056419192944) (lf 6509830169) (lf 6509830169)) (node (lf 4899528773) (lf 9298240002412830916708) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 12348489748) (lf 136904835915977) (lf 136904835915977)) (lf 3391803)) (node (node (lf 15637815465) (lf 8855473077860397006892) (lf 15637815465) (lf 15637815465)) (node (lf 15101206729) (lf 1022439171270885398) (lf 15101206729) (lf 15101206729)) (node (lf 16040911023) (lf 747682204565684250) (lf 16040911023) (lf 16040911023)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 7896044228741662457902) (lf 26941055082509) (lf 26941055082509)) (node (lf 134154915823812) (lf 15235022880) (lf 134154915823812) (lf 134154915823812)) (node (lf 8892402629997261095088) (lf 792721499374354464) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476787339) (lf 123151745204231) (lf 11476787339) (lf 11476787339)) (node (lf 16174686377) (lf 1026943867054456886) (lf 16174686377) (lf 16174686377)) (node (lf 104576584825607806998102042) (lf 15571116136) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466164312) (lf 101166881374256) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893719) (lf 1080983766396960858) (lf 5972893719) (lf 5972893719)) (node (lf 12819308705) (lf 8855473100950141190230) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076773038304280612) (lf 91268994875406) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 127558247841886) (lf 3178773) (lf 3178773))) (node (node (lf 88255274378863047984037892) (lf 9150368781461153497132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107521091) (lf 1022407284762116108) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 6789122477532624715798) (lf 811083) (lf 811083)) (lf 3260753))) (node (node (node (lf 106501) (lf 94566925910060) (lf 106501) (lf 106501)) (node (lf 1062946280693907596) (lf 8412697177994545545262) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038389123694614) (lf 124805710577702) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007251) (lf 10738171936) (lf 2007251) (lf 2007251))) (node (node (lf 11745239183) (lf 138546787041287) (lf 11745239183) (lf 11745239183)) (node (lf 4093943829) (lf 1144046255204073526) (lf 4093943829) (lf 4093943829)) (node (lf 8523620447) (lf 90169349013516) (lf 8523620447) (lf 8523620447)) (node (lf 1007707) (lf 107764488110136) (lf 1007707) (lf 1007707))) (node (node (lf 12550627475) (lf 1117015860944044039) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 8855473103149164445786) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 999877188910809102) (lf 131407143297191) (lf 131407143297191)) (lf 3522851)) (node (node (lf 88859811084653856798556166) (lf 8486340038001930223660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845521) (lf 1022439170734014478) (lf 16040845521) (lf 16040845521)) (node (lf 8389533805) (lf 96767089967126) (lf 8389533805) (lf 8389533805)) (lf 3195229))) (node (node (node (lf 139271) (lf 1144008872278605868) (lf 139271) (lf 139271)) (node (lf 105015240155279) (lf 9371972905825460846638) (lf 105015240155279) (lf 105015240155279)) (node (lf 9076770979996205891734) (lf 124806918537272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991349) (lf 999889283538452516) (lf 991349) (lf 991349))) (node (node (lf 14026940559) (lf 1035930177937129530) (lf 14026940559) (lf 14026940559)) (node (lf 8120639529) (lf 9371927876426256826426) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051161) (lf 127552744914956) (lf 53332690051161) (lf 53332690051161)) (node (lf 139105000128748) (lf 14496235580) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 2214780943) (lf 1080990363332509798) (lf 2214780943) (lf 2214780943)) (node (lf 12027736542807803314182) (lf 9298194964217533874272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642341) (lf 10737680404) (lf 66528037642341) (lf 66528037642341)) (lf 3260721)) (node (node (lf 7046766629) (lf 9298140892434703007788) (lf 7046766629) (lf 7046766629)) (node (lf 1513271053890756624) (lf 1859604) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584211047) (lf 999881586957320214) (lf 7584211047) (lf 7584211047)) (lf 3359079))) (node (node (node (lf 1384581) (lf 1035923580733145134) (lf 1384581) (lf 1384581)) (node (lf 62125695688749) (lf 1080966172666970166) (lf 62125695688749) (lf 62125695688749)) (node (lf 136903762043033) (lf 1044959921408114758) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 104464745201702) (lf 8523800663) (lf 8523800663))) (node (node (lf 945853788618670227) (lf 1080981567239487574) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1126004372998078634) (lf 9150666026733141884986) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709622460577) (lf 6493947546356924235790) (lf 123709622460577) (lf 123709622460577)) (node (lf 3416479) (lf 999907975236386886) (lf 3416479) (lf 3416479))) (node (node (lf 1319057) (lf 1144046255808168048) (lf 1319057) (lf 1319057)) (node (lf 5436416069) (lf 9372081021903331885156) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899561) (lf 1044942872669356052) (lf 136904835899561) (lf 136904835899561)) (lf 3522875)) (node (node (lf 3154485291) (lf 9150666019036560490540) (lf 3154485291) (lf 3154485291)) (node (lf 6107619411) (lf 1022413882771505178) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 8560081968405024210970) (lf 1974385) (lf 1974385)) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 90673421184014633310388236) (lf 8486340039101441851438) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16376283332) (lf 1022413883442593828) (lf 16376283332) (lf 16376283332)) (node (lf 974965) (lf 96767761055776) (lf 974965) (lf 974965))) (node (node (lf 1206973497100812292) (lf 126450682740741) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 450611) (lf 1144037459110920246) (lf 450611) (lf 450611)) (node (lf 137453652033690) (lf 639588116927201292) (lf 137453652033690) (lf 137453652033690)) (node (lf 136905775325369) (lf 11811651632) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825475609) (lf 1135026961925505114) (lf 3825475609) (lf 3825475609)) (node (lf 12752191664) (lf 9372026971011221946454) (lf 12752191664) (lf 12752191664)) (node (lf 9003074085041039229124) (lf 855785093800067086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293461)) (node (node (lf 8412490009117514285188) (lf 963864884029079596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027366541) (lf 1022425976460066828) (lf 14027366541) (lf 14027366541)) (node (lf 1958125) (lf 8560009908611962896406) (lf 1958125) (lf 1958125)) (lf 3490135))) (node (node (node (lf 1155205) (lf 981879285827190828) (lf 1155205) (lf 1155205)) (node (lf 26941189349415) (lf 9298140893534214635566) (lf 26941189349415) (lf 26941189349415)) (node (lf 122610110881943) (lf 1022418282294476848) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 747687702123823140) (lf 2023635) (lf 2023635))) (node (node (lf 2214731791) (lf 963872583764852794) (lf 2214731791) (lf 2214731791)) (node (lf 11363716799950563344404) (lf 8043744288718243676218) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 8523604055) (lf 96766418878476) (lf 8523604055) (lf 8523604055)) (node (lf 2056411) (lf 12348784696) (lf 2056411) (lf 2056411))) (node (node (lf 14698373275) (lf 1144037459580928096) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 9298239996915272777818) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8781695141208057757862) (lf 122055320911886) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260711)) (node (node (lf 783718705347707014) (lf 9371783753541599313964) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14966907023) (lf 124804636262420) (lf 14966907023) (lf 14966907023)) (node (lf 8389500973) (lf 101165136543766) (lf 8389500973) (lf 8389500973)) (lf 3342685))) (node (node (node (lf 335889) (lf 837765197128482862) (lf 335889) (lf 335889)) (node (lf 105015105904783) (lf 9371981913024715604014) (lf 105015105904783) (lf 105015105904783)) (node (lf 66526963769431) (lf 124807857881148) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980582645) (lf 118758262374436) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879587985) (lf 1116994971229945914) (lf 11879587985) (lf 11879587985)) (node (lf 16711622809) (lf 9150593969139103825978) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 747675606019375118) (lf 53332689952801) (lf 53332689952801)) (node (lf 1720444884832141406) (lf 13289111622) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 6375563287) (lf 1135033558995271782) (lf 6375563287) (lf 6375563287)) (node (lf 14430052551) (lf 9298276029010826690656) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642313) (lf 11006148628) (lf 66528037642313) (lf 66528037642313)) (lf 3473717)) (node (node (lf 11342766245) (lf 9150593961442522431532) (lf 11342766245) (lf 11342766245)) (node (lf 1843409) (lf 1022408384944848918) (lf 1843409) (lf 1843409)) (node (lf 7449927727) (lf 122055857782806) (lf 7449927727) (lf 7449927727)) (lf 3539303))) (node (node (node (lf 1646737) (lf 1116988374160179246) (lf 1646737) (lf 1646737)) (node (lf 62125695672337) (lf 1008923970718318646) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711885001) (lf 15235416144) (lf 16711885001) (lf 16711885001)) (node (lf 7986667575) (lf 999903582021730342) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 1117010364392734806) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 9372062984415078187066) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709957996704) (lf 6125039686479826386958) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178761) (lf 127556637229126) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 1135043454599921784) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 9298276032309361573990) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063144) (lf 14496235540) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178821)) (node (node (lf 3959775243) (lf 9372062976718496792620) (lf 3959775243) (lf 3959775243)) (node (lf 6107586579) (lf 124804905271322) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510992432) (lf 10335256602) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539315))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 11745452195) (lf 1008901980485500974) (lf 11745452195) (lf 11745452195)) (node (lf 14698602707) (lf 1022408385615937568) (lf 14698602707) (lf 14698602707)) (node (lf 132507191877809) (lf 118757591285786) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1138699) (lf 102263507337270) (lf 1138699) (lf 1138699)) (node (lf 132503030849709) (lf 1135024762163740726) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 127558583386204) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 1044926379995136038) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 1008926172224684122) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1423205656064114732) (lf 9298140915524447191126) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1876195) (lf 8560009904213916385294) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 127557308317776) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 783720896786710572) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 9372081028500401651824) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 6493947550754970746902) (lf 909421) (lf 909421)) (lf 3162439))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 8265105211006091182126) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 1022431475628900388) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 87967104729120) (lf 974899) (lf 974899))) (node (node (lf 1187981) (lf 131948911968263) (lf 1187981) (lf 1187981)) (node (lf 12550824083) (lf 1144039658134208566) (lf 12550824083) (lf 12550824083)) (node (lf 191323345518685) (lf 6051207673089068548108) (lf 191323345518685) (lf 191323345518685)) (node (lf 1121531563521933496) (lf 118759067680816) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563877015) (lf 1026943869403299936) (lf 14563877015) (lf 14563877015)) (node (lf 1597507) (lf 8855446081551400173658) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 104463134851086) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 30239724216359) (lf 1116987273641377836) (lf 30239724216359) (lf 30239724216359)) (node (lf 129756332327052) (lf 124804099375118) (lf 129756332327052) (lf 129756332327052)) (node (lf 2056431) (lf 90170020102166) (lf 2056431) (lf 2056431)) (lf 3277145))) (node (node (node (lf 188423) (lf 1035922481355735084) (lf 188423) (lf 188423)) (node (lf 11142328842320922066958) (lf 9150593962542034059310) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 135804653068487) (lf 1044959919931719728) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859795) (lf 8191147092427720228900) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1008908580038639674) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 9298122885732774887482) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114603743) (lf 8191237151226128269324) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050675347516) (lf 1556540) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1310874) (lf 1080989263955099748) (lf 1310874) (lf 1310874)) (node (lf 15369576645) (lf 8486529217773582450784) (lf 15369576645) (lf 15369576645)) (node (lf 66527500755045) (lf 828744798566531092) (lf 66527500755045) (lf 66527500755045)) (lf 3359023)) (node (node (lf 1384489) (lf 9150548925446248644652) (lf 1384489) (lf 1384489)) (node (lf 130855843971214) (lf 124806918242324) (lf 130855843971214) (lf 130855843971214)) (node (lf 16980484325) (lf 104463671722006) (lf 16980484325) (lf 16980484325)) (lf 3490145))) (node (node (node (lf 1106053) (lf 981880385204600878) (lf 1106053) (lf 1106053)) (node (lf 8781442908838841073806) (lf 9372062977818008420398) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691900407449987383320) (lf 124807858864198) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2007269) (lf 8560081975002093977638) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 981902375437156438) (lf 1543675923) (lf 1543675923)) (node (lf 11585104750433446215706) (lf 9150611983537613340730) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12986944728738600517712) (lf 855766402102116366) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678942) (lf 15570813032) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1288081172622131214) (lf 1117024657037197319) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 15503909063) (lf 9298194966416557129828) (lf 15503909063) (lf 15503909063)) (node (lf 136904835916005) (lf 11811553300) (lf 136904835916005) (lf 136904835916005)) (lf 3211577)) (node (node (lf 12416524453) (lf 9150611975841031946284) (lf 12416524453) (lf 12416524453)) (node (lf 16175079633) (lf 1022425977131155478) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 8560009910810986151962) (lf 16175194287) (lf 16175194287)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 6862972516324592599178) (lf 1116988373153005614) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 1022431475360464928) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 122056126218266) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9597722763) (lf 119855693643830) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 1117012562409111606) (lf 11879686313) (lf 11879686313)) (node (lf 104576584825608357357961242) (lf 15235530846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440295481) (lf 828759092486406192) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1677910037) (lf 1035947769988956250) (lf 1677910037) (lf 1677910037)) (node (lf 140200551866543) (lf 9298167937122211463254) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 8191093037137563779086) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 127557845188696) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 8264925065921484406828) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 1022399588180606988) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 8559982887014198624278) (lf 909411) (lf 909411)) (lf 3342663))) (node (node (node (lf 1597603) (lf 8925921287) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 9298122879135705120814) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 1022413883576811558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 108862389141536) (lf 2023669) (lf 2023669))) (node (node (lf 3154255887) (lf 136348502523958) (lf 3154255887) (lf 3154255887)) (node (lf 4094107685) (lf 1144040757645852726) (lf 4094107685) (lf 4094107685)) (node (lf 6510338139) (lf 7231862344203410636812) (lf 6510338139) (lf 6510338139)) (node (lf 1121530463204868280) (lf 12348522552) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1269787) (lf 1080987064931844192) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 8855464095949909688410) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563297027211302) (lf 108861181181966) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211553)) (node (node (lf 56628540137507) (lf 8043618180232095678508) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966988999) (lf 1022418280012775438) (lf 14966988999) (lf 14966988999)) (node (lf 1126030764565872810) (lf 8191102048734865047574) (lf 1126030764565872810) (lf 1126030764565872810)) (lf 3440987))) (node (node (node (lf 1237127) (lf 1135001672419213317) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 8855464071760653877294) (lf 105015240155303) (lf 105015240155303)) (node (lf 9076798002144061571270) (lf 124807321944120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 7231952429390097743908) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 1035930175722176517) (lf 9731956877) (lf 9731956877)) (node (lf 8120639543) (lf 8855419042361449857082) (lf 8120639543) (lf 8120639543)) (node (lf 17114587351) (lf 118756651761676) (lf 17114587351) (lf 17114587351)) (node (lf 139105000128748) (lf 114355383959612) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 2214813719) (lf 1135032459483644004) (lf 2214813719) (lf 2214813719)) (node (lf 56630687899719) (lf 9371972933313251541088) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 747685501624123412) (lf 62129454243881) (lf 62129454243881)) (lf 3522863)) (node (node (lf 7046766631) (lf 8412697176895033917484) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192777) (lf 15234465812) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484269) (lf 108861718052886) (lf 16980484269) (lf 16980484269)) (lf 3424613))) (node (node (node (lf 1646727) (lf 1008901983103090734) (lf 1646727) (lf 1646727)) (node (lf 1450033) (lf 1008908577555300406) (lf 1450033) (lf 1450033)) (node (lf 136904298930391) (lf 1022431477910601798) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 7674674288259443916838) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1026938371710943318) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 9150620990736868098106) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179345) (lf 8559964868217642598414) (lf 123710025179345) (lf 123710025179345)) (node (lf 9408965512754617893054) (lf 127556503011396) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509830161) (lf 1135039055815114759) (lf 6509830161) (lf 6509830161)) (node (lf 5436416071) (lf 9372026978707803340900) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 491540) (lf 136904835915945) (lf 136904835915945)) (lf 3440955)) (node (node (lf 15637881001) (lf 9150620983040286703660) (lf 15637881001) (lf 15637881001)) (node (lf 16175079633) (lf 1044959918186889238) (lf 16175079633) (lf 16175079633)) (node (lf 2089199) (lf 8191102050933888303130) (lf 2089199) (lf 2089199)) (lf 3441009)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 33538393350157) (lf 8043618181331607306286) (lf 33538393350157) (lf 33538393350157)) (node (lf 14497235140) (lf 16845635616) (lf 14497235140) (lf 14497235140)) (node (lf 1085498367919390896) (lf 855780696961450016) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11476885643) (lf 123154362794038) (lf 11476885643) (lf 11476885643)) (node (lf 16174686353) (lf 1080987063388209206) (lf 16174686353) (lf 16174686353)) (node (lf 122610245066907) (lf 16846225512) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466164280) (lf 96763197751344) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797333) (lf 1117012563281772634) (lf 2214797333) (lf 2214797333)) (node (lf 12819243169) (lf 9298194958719975735382) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076771388835266596) (lf 792711603769704462) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195157)) (node (node (lf 125905692565667) (lf 9297942734051098345516) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107521035) (lf 1022408384273760268) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 855771900197208086) (lf 811051) (lf 811051)) (lf 3408215))) (node (node (node (lf 172037) (lf 94567060127788) (lf 172037) (lf 172037)) (node (lf 1062944631225090188) (lf 8486484154289517969454) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110882003) (lf 1044959919260631078) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 8560289137286418513952) (lf 2007219) (lf 2007219))) (node (node (lf 783705509597364358) (lf 138547525812278) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11363716799950966112292) (lf 1135043453861691446) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 69825364451415) (lf 6789194529629104635916) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007675) (lf 108863999754296) (lf 1007675) (lf 1007675))) (node (node (lf 14698111123) (lf 1117015861950873696) (lf 14698111123) (lf 14698111123)) (node (lf 1017928977795809475) (lf 9298194960918998990938) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 135805189808295) (lf 1044913185855602702) (lf 135805189808295) (lf 135805189808295)) (lf 3309861)) (node (node (lf 96218610196643) (lf 8855274919476792344620) (lf 96218610196643) (lf 96218610196643)) (node (lf 14966988943) (lf 1044959917650018318) (lf 14966988943) (lf 14966988943)) (node (lf 7584194605) (lf 828744798835245078) (lf 7584194605) (lf 7584194605)) (lf 3244381))) (node (node (node (lf 204807) (lf 1144008872412823596) (lf 204807) (lf 204807)) (node (lf 131404458762415) (lf 8855473078959908634670) (lf 131404458762415) (lf 131404458762415)) (node (lf 9076798002144061472918) (lf 1044959920468590648) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 11006345252) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715085) (lf 1080966174076698682) (lf 10805715085) (lf 10805715085)) (node (lf 8120639513) (lf 8412724206189379584058) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051153) (lf 675618010907705358) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089087) (lf 753724) (lf 2089087) (lf 2089087))) (node (node (lf 6375612439) (lf 1117019160351539302) (lf 6375612439) (lf 6375612439)) (node (lf 98531217821732469624815622) (lf 9150666047623862812768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 828752495148040212) (lf 62129454227529) (lf 62129454227529)) (lf 3309873)) (node (node (lf 3825606697) (lf 9371927868729675431980) (lf 3825606697) (lf 3825606697)) (node (lf 12396716473473078722576) (lf 2056212) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523751535) (lf 1044917583902113814) (lf 8523751535) (lf 8523751535)) (lf 3408231))) (node (node (node (lf 1646725) (lf 1080959577006932014) (lf 1646725) (lf 1646725)) (node (lf 62125695688745) (lf 1116994970222805046) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101272265) (lf 15235334214) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 91265639612454) (lf 8523800631) (lf 8523800631))) (node (node (lf 1243006692703223812) (lf 1080981567373705302) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1126004372998078618) (lf 9298239979323086733370) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709958062288) (lf 7231817309306648477710) (lf 123709958062288) (lf 123709958062288)) (node (lf 3514795) (lf 1044943972181180486) (lf 3514795) (lf 3514795))) (node (node (lf 1843361) (lf 1135043453861691397) (lf 1843361) (lf 1843361)) (node (lf 5973286981) (lf 9150666050922397696102) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803273) (lf 13153894420) (lf 136905372803273) (lf 136905372803273)) (lf 3309885)) (node (node (lf 3959791659) (lf 9298239971626505338924) (lf 3959791659) (lf 3959791659)) (node (lf 5839151171) (lf 124804905009178) (lf 5839151171) (lf 5839151171)) (node (lf 62129856716849) (lf 96767358402586) (lf 62129856716849) (lf 62129856716849)) (lf 3391859)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 8855274920576303972398) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16376332484) (lf 1022418281489170468) (lf 16376332484) (lf 16376332484)) (node (lf 958547) (lf 855785095008026656) (lf 958547) (lf 958547))) (node (node (lf 1206988890464952324) (lf 126452763508790) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 483379) (lf 1035953265466703926) (lf 483379) (lf 483379)) (node (lf 1126021967331868826) (lf 78074720927756) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 136905641238745) (lf 12752126000) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5972959257) (lf 1144034161046044762) (lf 5972959257) (lf 5972959257)) (node (lf 12752191648) (lf 9298276023513268551766) (lf 12752191648) (lf 12752191648)) (node (lf 9003074085041039229092) (lf 101164599672846) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326229)) (node (node (lf 1026913085091496068) (lf 981879282806997036) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906513037) (lf 124803965747212) (lf 15906513037) (lf 15906513037)) (node (lf 1941731) (lf 87970996813846) (lf 1941731) (lf 1941731)) (lf 3539287))) (node (node (node (lf 1351813) (lf 1008900883591462956) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 9371927869829187059758) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 124806381404208) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 855775199671664676) (lf 2023603) (lf 2023603))) (node (node (lf 3288473615) (lf 963872583899070522) (lf 3288473615) (lf 3288473615)) (node (lf 31339772796967) (lf 8265105217603160948794) (lf 31339772796967) (lf 31339772796967)) (node (lf 123710025195735) (lf 7231952416195958210572) (lf 123710025195735) (lf 123710025195735)) (node (lf 2056379) (lf 122058139484216) (lf 2056379) (lf 2056379))) (node (node (lf 981886983751221386) (lf 1144037459715145824) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1459221259681832964) (lf 9372026973210245202010) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 9076843046387410583718) (lf 127552879132686) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309863)) (node (node (lf 8486285992611741450374) (lf 8043744281021662281772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040648847) (lf 124804904730644) (lf 16040648847) (lf 16040648847)) (node (lf 16175177957) (lf 104463671459862) (lf 16175177957) (lf 16175177957)) (lf 3318163))) (node (node (node (lf 598033) (lf 837765197262700590) (lf 598033) (lf 598033)) (node (lf 105015105872015) (lf 9150666020136072118318) (lf 105015105872015) (lf 105015105872015)) (node (lf 53332287348761) (lf 127558583386172) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712114405) (lf 11006607396) (lf 16712114405) (lf 16712114405))) (node (node (lf 14027071633) (lf 1135009369605242938) (lf 14027071633) (lf 14027071633)) (node (lf 136351858360472) (lf 9298167921729048674362) (lf 136351858360472) (lf 136351858360472)) (node (lf 53332555800657) (lf 9529622542) (lf 53332555800657) (lf 53332555800657)) (node (lf 1720444884832075870) (lf 13960200272) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 6375563279) (lf 1144040758115811430) (lf 6375563279) (lf 6375563279)) (node (lf 15503794375) (lf 9372063005305799114848) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 828753594659684372) (lf 66528037642281) (lf 66528037642281)) (lf 3408183)) (node (node (lf 11879653543) (lf 9298167914032467279916) (lf 11879653543) (lf 11879653543)) (node (lf 1974481) (lf 1022413882503069718) (lf 1974481) (lf 1974481)) (node (lf 8523735087) (lf 127553416003606) (lf 8523735087) (lf 8523735087)) (lf 3178857))) (node (node (node (lf 1384601) (lf 1135002772535476270) (lf 1384601) (lf 1384601)) (node (lf 11215841098488869093392) (lf 1026938369496236086) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711884953) (lf 16846028880) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 12752044070) (lf 17114800375) (lf 17114800375))) (node (node (lf 5838659603) (lf 1135024762768031830) (lf 5838659603) (lf 5838659603)) (node (lf 4094124077) (lf 9372080998813587701818) (lf 4094124077) (lf 4094124077)) (node (lf 123709555343520) (lf 6493974567954688507918) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211529) (lf 118761215164496) (lf 3211529) (lf 3211529))) (node (node (lf 87650737709102135901454371) (lf 1144050653720461432) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047159881) (lf 9372063008604333998182) (lf 7047159881) (lf 7047159881)) (node (lf 8855486620552901755048) (lf 753684) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195205)) (node (node (lf 11745468587) (lf 9372080991117006307372) (lf 11745468587) (lf 11745468587)) (node (lf 1761491) (lf 1022439171539320858) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510795824) (lf 104463940157466) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3473785) (lf 90119) (lf 90119)) (node (lf 12550791339) (lf 1026916379263418414) (lf 12550791339) (lf 12550791339)) (node (lf 14430134467) (lf 1022413883174158368) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 999883785980575770) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1006739467) (lf 102263641554998) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 1008926169741606966) (lf 11879702697) (lf 11879702697)) (node (lf 52233044189211) (lf 1859676) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781975) (lf 11140825126) (lf 16577781975) (lf 16577781975))) (node (node (lf 117657945956486) (lf 1008926172358901850) (lf 117657945956486) (lf 117657945956486)) (node (lf 12819325103) (lf 9371927891819419615318) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 87970459942926) (lf 1892579) (lf 1892579)) (node (lf 3178765) (lf 999917870841036888) (lf 3178765) (lf 3178765))) (node (node (lf 12013854883) (lf 6862972516317008347180) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 9372081032898448162936) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 855768601662275606) (lf 893027) (lf 893027)) (lf 3211591))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 8486466139891008454702) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 1044959919126413348) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 10737909792) (lf 811059) (lf 811059))) (node (node (lf 11611021453) (lf 131950455947318) (lf 11611021453) (lf 11611021453)) (node (lf 102266595197074) (lf 1080990361923141686) (lf 102266595197074) (lf 102266595197074)) (node (lf 1826911) (lf 6789077436038792790028) (lf 1826911) (lf 1826911)) (node (lf 1121531563521802424) (lf 11811913776) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416458905) (lf 1035951068523839584) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 9150593986731289870426) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 999903580411117582) (lf 57731273252903) (lf 57731273252903)) (lf 3440927)) (node (node (lf 56628003282983) (lf 1135001672419295276) (lf 56628003282983) (lf 56628003282983)) (node (lf 15839395980) (lf 1022399588314824718) (lf 15839395980) (lf 15839395980)) (node (lf 1958059) (lf 6494001593950499291158) (lf 1958059) (lf 1958059)) (lf 3342681))) (node (node (node (lf 319495) (lf 1080958477495304236) (lf 319495) (lf 319495)) (node (lf 97318524510375) (lf 9298167915131978907694) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609976533143) (lf 15235153968) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 8560081973902582349860) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 1008908580172857402) (lf 3288604689) (lf 3288604689)) (node (lf 1515577) (lf 8265123232001670463546) (lf 1515577) (lf 1515577)) (node (lf 14967070935) (lf 107761535320076) (lf 14967070935) (lf 14967070935)) (node (lf 14020088513050675216444) (lf 13153894460) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10738679948) (lf 1117018060839911524) (lf 10738679948) (lf 10738679948)) (node (lf 15369576645) (lf 8855464099248444571744) (lf 15369576645) (lf 15369576645)) (node (lf 57731273498697) (lf 10066509844) (lf 57731273498697) (lf 57731273498697)) (lf 3408175)) (node (node (lf 2751782949) (lf 9298122878036193493036) (lf 2751782949) (lf 2751782949)) (node (lf 130856783577230) (lf 15234203668) (lf 130856783577230) (lf 130856783577230)) (node (lf 1941733) (lf 999903580947988502) (lf 1941733) (lf 1941733)) (lf 3514795))) (node (node (node (lf 1187975) (lf 981880382318559239) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651726) (lf 9372080992216517935150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101272279) (lf 1556579) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 96768163708966) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 981902375571374166) (lf 1812111379) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 9298185936127558189114) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12986944728738600517664) (lf 7231799294908138962958) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1148555360443678910) (lf 108864805060676) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1288081172219478030) (lf 1117024658043895920) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 8486466154191170060422) (lf 9371981942711529554020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 972878680487821332) (lf 136905372803303) (lf 136905372803303)) (lf 3277113)) (node (node (lf 15637749925) (lf 9298185928430976794668) (lf 15637749925) (lf 15637749925)) (node (lf 15101206673) (lf 1022431474689376278) (lf 15101206673) (lf 15101206673)) (node (lf 17114718439) (lf 87971265249306) (lf 17114718439) (lf 17114718439)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 1135002771930923054) (lf 1417261) (lf 1417261)) (node (lf 14564352197) (lf 1022439171941974048) (lf 14564352197) (lf 14564352197)) (node (lf 1085498367919587536) (lf 127553684439066) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403029131) (lf 119855827861558) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 1135026961187029046) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357895706) (lf 16846143582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528305946681) (lf 7231952435987167510576) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2214797335) (lf 1035947770123173978) (lf 2214797335) (lf 2214797335)) (node (lf 139650796044462) (lf 9371954913417183887446) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 90169483231246) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 14898937948) (lf 3326221) (lf 3326221))) (node (node (lf 3020234789) (lf 8412499018511429255212) (lf 3020234789) (lf 3020234789)) (node (lf 15638077641) (lf 1022401787203895308) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 84672461881366) (lf 909387) (lf 909387)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 139647037456389) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 9371909855430677545006) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 124805710315558) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056437) (lf 114359947362336) (lf 2056437) (lf 2056437))) (node (node (lf 3154239499) (lf 138546787041285) (lf 3154239499) (lf 3154239499)) (node (lf 4094107669) (lf 1117024657037197366) (lf 4094107669) (lf 4094107669)) (node (lf 69825498701911) (lf 7305649320498383061004) (lf 69825498701911) (lf 69825498701911)) (node (lf 1024123) (lf 999903583229689912) (lf 1024123) (lf 1024123))) (node (node (lf 3959644171) (lf 1117015860944044037) (lf 3959644171) (lf 3959644171)) (node (lf 5570650179) (lf 9298185953719744233562) (lf 5570650179) (lf 5570650179)) (node (lf 131407277777063) (lf 114358739402766) (lf 131407277777063) (lf 131407277777063)) (lf 3244321)) (node (node (lf 56628540203047) (lf 8264979109117012951084) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040730823) (lf 1022425976594284558) (lf 16040730823) (lf 16040730823)) (node (lf 1941613) (lf 91269531746326) (lf 1941613) (lf 1941613)) (lf 3490139))) (node (node (node (lf 1368199) (lf 1135001673023848492) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 9150611976940543574062) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191327264458147414166) (lf 1022425979412856888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389599349) (lf 101166076067876) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715087) (lf 1035930177802911802) (lf 10805715087) (lf 10805715087)) (node (lf 66524279136297) (lf 9150566947541339553850) (lf 66524279136297) (lf 66524279136297)) (node (lf 1144037465621479638) (lf 9395994636) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 16980590836) (lf 13959299132) (lf 16980590836) (lf 16980590836))) (node (node (lf 2214813711) (lf 1144039658604183652) (lf 2214813711) (lf 2214813711)) (node (lf 56630687883331) (lf 8855473106447699329120) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755017) (lf 828750296124751892) (lf 66527500755017) (lf 66527500755017)) (lf 3211569)) (node (node (lf 3288670245) (lf 8855419034664868462636) (lf 3288670245) (lf 3288670245)) (node (lf 1513271053890756680) (lf 124809468690452) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1941677) (lf 114359276273686) (lf 1941677) (lf 1941677)) (lf 3457381))) (node (node (node (lf 1187973) (lf 1026916381478387758) (lf 1187973) (lf 1187973)) (node (lf 26941189365801) (lf 1026922976333217846) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709622509721) (lf 124807858061382) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 8560118003799113007142) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1035945570965700694) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 9298194943326812946490) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179297) (lf 82472901722126) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162371) (lf 114362497499206) (lf 3162371) (lf 3162371))) (node (node (lf 1297089471455625232) (lf 1135039056553410672) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286983) (lf 9298276031209849946212) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803301) (lf 1556500) (lf 136905372803301) (lf 136905372803301)) (lf 3473723)) (node (node (lf 8560118009301034123428) (lf 9298194935630231552044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15101206673) (lf 15234940950) (lf 15101206673) (lf 15101206673)) (node (lf 17114718383) (lf 91269800181786) (lf 17114718383) (lf 17114718383)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 8264979110216524578862) (lf 33538124849165) (lf 33538124849165)) (node (lf 16376332498) (lf 1022408385884373028) (lf 16376332498) (lf 16376332498)) (node (lf 1085498367650955440) (lf 792721501521838112) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1155085) (lf 125353251864630) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 1117015860944044086) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 137453853434066) (lf 6051171644292049518604) (lf 137453853434066) (lf 137453853434066)) (node (lf 13872496543863466033208) (lf 999895880608219184) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410069) (lf 1117012563415990362) (lf 3825410069) (lf 3825410069)) (node (lf 12416589985) (lf 9150666042126304673878) (lf 12416589985) (lf 12416589985)) (node (lf 134705812644005) (lf 8560081961807954444302) (lf 134705812644005) (lf 134705812644005)) (lf 3227925)) (node (node (lf 125905692598437) (lf 9371729710346070769708) (lf 125905692598437) (lf 125905692598437)) (node (lf 1486237360089219082) (lf 1022413881831981068) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 614443) (lf 7231844335302459260950) (lf 614443) (lf 614443)) (lf 3424599))) (node (node (node (lf 303109) (lf 837764097616855084) (lf 303109) (lf 303109)) (node (lf 1062946280693858444) (lf 8855419035764380090414) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881991) (lf 15235072038) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 122056528871456) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 139646903238710) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966112276) (lf 1144050653250650166) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 6376087639) (lf 792710506405560332) (lf 6376087639) (lf 6376087639)) (node (lf 2072827) (lf 114361557975096) (lf 2072827) (lf 2072827))) (node (node (lf 12550627467) (lf 1135030260326170720) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 9371981937213971415130) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 9530212366) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162407)) (node (node (lf 127004935774371) (lf 9150422824656682041388) (lf 127004935774371) (lf 127004935774371)) (node (lf 16040730767) (lf 15234875406) (lf 16040730767) (lf 16040730767)) (node (lf 8389501029) (lf 855785094336938006) (lf 8389501029) (lf 8389501029)) (lf 3277149))) (node (node (node (lf 335879) (lf 95666437537838) (lf 335879) (lf 335879)) (node (lf 131403519221903) (lf 9150620984139798331438) (lf 131403519221903) (lf 131403519221903)) (node (lf 9076798001593970114710) (lf 15235219512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024117) (lf 999903581887512612) (lf 1024117) (lf 1024117))) (node (node (lf 11879456909) (lf 1080966174210916410) (lf 11879456909) (lf 11879456909)) (node (lf 11511308765289750265880) (lf 8486511182484352008250) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690051105) (lf 693632409685622798) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093884496544902529118) (lf 14898937916) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375612431) (lf 1117019160485757030) (lf 6375612431) (lf 6375612431)) (node (lf 12027736550504451858438) (lf 9298240000213807661152) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129454227497) (lf 999889283538255892) (lf 62129454227497) (lf 62129454227497)) (lf 3375413)) (node (node (lf 7046832169) (lf 8412724198492798189612) (lf 7046832169) (lf 7046832169)) (node (lf 12396716473473078722576) (lf 1022405086409916438) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584210991) (lf 10067083286) (lf 7584210991) (lf 7584210991)) (lf 3424615))) (node (node (node (lf 1253521) (lf 1080959577141149742) (lf 1253521) (lf 1253521)) (node (lf 62125695688721) (lf 1135009369000722486) (lf 62125695688721) (lf 62125695688721)) (node (lf 16711950553) (lf 16845946950) (lf 16711950553) (lf 16711950553)) (node (lf 7986798679) (lf 11140562982) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1117010363385823237) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 9372026955618059157562) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1013431976446263456) (lf 8191048001141289992206) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3547567) (lf 13288308806) (lf 3547567) (lf 3547567))) (node (node (lf 15100813465) (lf 1135043454465704056) (lf 15100813465) (lf 15100813465)) (node (lf 7047028805) (lf 9298240003512342544486) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803241) (lf 13288128532) (lf 136905372803241) (lf 136905372803241)) (lf 3350935)) (node (node (lf 3959808043) (lf 9372026947921477763116) (lf 3959808043) (lf 3959808043)) (node (lf 5839151123) (lf 1022425977399590938) (lf 5839151123) (lf 5839151123)) (node (lf 62129454063665) (lf 8191183115727181119514) (lf 62129454063665) (lf 62129454063665)) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 9150422825756193669166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761367) (lf 124805576097828) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 7969822190140798730272) (lf 958515) (lf 958515))) (node (node (lf 11610988683) (lf 126452897726518) (lf 11610988683) (lf 11610988683)) (node (lf 3959873587) (lf 1080989262411497526) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057755) (lf 738667307118788620) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641107641) (lf 108863462883376) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5973155865) (lf 1144034160575987719) (lf 5973155865) (lf 5973155865)) (node (lf 12752126112) (lf 9372062999808240975958) (lf 12752126112) (lf 12752126112)) (node (lf 8707908163813707907236) (lf 936826793187835918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162391)) (node (node (lf 1026915284114751620) (lf 1008900880973873196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15906414733) (lf 1022439170599796748) (lf 15906414733) (lf 15906414733)) (node (lf 2056429) (lf 6789140491931134230550) (lf 2056429) (lf 2056429)) (lf 3178841))) (node (node (node (lf 1613957) (lf 1026915281966759980) (lf 1613957) (lf 1613957)) (node (lf 11142328842871013457958) (lf 8412724199592309817390) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 135804250415255) (lf 124807321878576) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056419) (lf 91270471270436) (lf 2056419) (lf 2056419))) (node (node (lf 5435957263) (lf 981886982274367546) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 8486466146488078221370) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101321435) (lf 101164465455116) (lf 15101321435) (lf 15101321435)) (node (lf 2072701) (lf 127555697705016) (lf 2072701) (lf 2072701))) (node (node (lf 10805797005) (lf 1035953267547095140) (lf 10805797005) (lf 10805797005)) (node (lf 1614019) (lf 9298276025712291807322) (lf 1614019) (lf 1614019)) (node (lf 9076870067985174806694) (lf 693636807732150292) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375405)) (node (node (lf 1035920284480454790) (lf 8265105209906579554348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16040845455) (lf 124805307432980) (lf 16040845455) (lf 16040845455)) (node (lf 16980517101) (lf 82469546590230) (lf 16980517101) (lf 16980517101)) (lf 3375457))) (node (node (node (lf 335897) (lf 963865986695086126) (lf 335897) (lf 335897)) (node (lf 131404458746023) (lf 9298239972726016966702) (lf 131404458746023) (lf 131404458746023)) (node (lf 66526426882073) (lf 811068) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040053) (lf 122056797306916) (lf 2040053) (lf 2040053))) (node (node (lf 14027202705) (lf 1135009369739460666) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 9371954898024021098554) (lf 1531963) (lf 1531963)) (node (lf 53332555800609) (lf 5682272792713718054926) (lf 53332555800609) (lf 53332555800609)) (node (lf 14093884496544902529118) (lf 14497071192) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375530511) (lf 1144040758250029158) (lf 6375530511) (lf 6375530511)) (node (lf 14430036163) (lf 9372081019704308629600) (lf 14430036163) (lf 14430036163)) (node (lf 108807751456828358694338600) (lf 104464745021460) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424567)) (node (node (lf 12416524455) (lf 9371954890327439704108) (lf 12416524455) (lf 12416524455)) (node (lf 1712273) (lf 1022418280549646358) (lf 1712273) (lf 1712273)) (node (lf 16175194343) (lf 6493974574551758274586) (lf 16175194343) (lf 16175194343)) (lf 3228009))) (node (node (node (lf 1646745) (lf 1135002772669693998) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795094032) (lf 1035945568885194806) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930377) (lf 15235481688) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130791) (lf 108862791794726) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 1135024762902249558) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 8265123247394833252438) (lf 8389107771) (lf 8389107771)) (node (lf 827491) (lf 855771899660337166) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 1044949469739319376) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 1144050653854679160) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 9372081023002843512934) (lf 13490512069) (lf 13490512069)) (node (lf 9150634525732254580904) (lf 14898937876) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227973)) (node (node (lf 11611234467) (lf 837765192095285294) (lf 11611234467) (lf 11611234467)) (node (lf 1794259) (lf 1044959918455324698) (lf 1794259) (lf 1794259)) (node (lf 13577312604388730732592) (lf 999903581216423962) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3375481))))) (node (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 12550758563) (lf 1035923578652377134) (lf 12550758563) (lf 12550758563)) (node (lf 14430134419) (lf 1022418281220735008) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 10335518746) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812045835) (lf 117656670355510) (lf 1812045835) (lf 1812045835)) (node (lf 11879702673) (lf 1026940568519524406) (lf 11879702673) (lf 11879702673)) (node (lf 51133398278171) (lf 2056284) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144050661371723990) (lf 122056931524646) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 117657878806662) (lf 1026940570734198874) (lf 117657878806662) (lf 117657878806662)) (node (lf 17114325179) (lf 8855446079352376918102) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 6493992582353198022670) (lf 1859779) (lf 1859779)) (node (lf 3195149) (lf 14496268376) (lf 3195149) (lf 3195149))) (node (node (lf 12013887651) (lf 7895990184446622285868) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 1022395190134030348) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 7231817313704694988822) (lf 893003) (lf 893003)) (lf 3227975))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 8855401021365870575662) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 15235055652) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 999903581619077152) (lf 679987) (lf 679987))) (node (node (lf 1417357) (lf 136347495350277) (lf 1417357) (lf 1417357)) (node (lf 4094107699) (lf 1117019159478976566) (lf 4094107699) (lf 4094107699)) (node (lf 53332690034775) (lf 82472767504396) (lf 53332690034775) (lf 53332690034775)) (node (lf 9187586568371679461560) (lf 122057602613296) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563942553) (lf 1035951068658057312) (lf 14563942553) (lf 14563942553)) (node (lf 5570601027) (lf 9298167939321234718810) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798918) (lf 12751847438) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490079)) (node (node (lf 30239724199971) (lf 1144008871808253996) (lf 30239724199971) (lf 30239724199971)) (node (lf 15839297676) (lf 1022407284896333838) (lf 15839297676) (lf 15839297676)) (node (lf 1859755) (lf 6789149499130388987926) (lf 1859755) (lf 1859755)) (lf 3359067))) (node (node (node (lf 581639) (lf 1080958477629521964) (lf 581639) (lf 581639)) (node (lf 105015240155307) (lf 9371954891426951331886) (lf 105015240155307) (lf 105015240155307)) (node (lf 135804653068439) (lf 16845766704) (lf 135804653068439) (lf 135804653068439)) (node (lf 1728691) (lf 96768029491236) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 1026922978548154426) (lf 5436088337) (lf 5436088337)) (node (lf 3825655849) (lf 8412697184591615311930) (lf 3825655849) (lf 3825655849)) (node (lf 140202699612375) (lf 108861046964236) (lf 140202699612375) (lf 140202699612375)) (node (lf 14020088513050138345532) (lf 108857825738812) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1261708) (lf 1117018060974129252) (lf 1261708) (lf 1261708)) (node (lf 1876165) (lf 9150612004428334268512) (lf 1876165) (lf 1876165)) (node (lf 66528037642343) (lf 720660604922314772) (lf 66528037642343) (lf 66528037642343)) (lf 3440943)) (node (node (lf 3288670247) (lf 9371909854331165917228) (lf 3288670247) (lf 3288670247)) (node (lf 130856783495310) (lf 15235268628) (lf 130856783495310) (lf 130856783495310)) (node (lf 15906676909) (lf 12751912982) (lf 15906676909) (lf 15906676909)) (lf 3375461))) (node (node (node (lf 1253511) (lf 981880385338818606) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715618958) (lf 963872580610506806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384969) (lf 1859774) (lf 14564384969) (lf 14564384969)) (node (lf 8523817079) (lf 855785095410679846) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 1008923973201428566) (lf 10403111059) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 9371972912422530613306) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738600452128) (lf 7305586271203111387150) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1148555360443547838) (lf 13154091076) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1318945) (lf 1135039055815114757) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 9150666049822886068324) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 1044936275599491092) (lf 132506789404841) (lf 132506789404841)) (lf 3359035)) (node (node (lf 12416589993) (lf 9371972904725949218860) (lf 12416589993) (lf 12416589993)) (node (lf 16174948497) (lf 124804636835862) (lf 16174948497) (lf 16174948497)) (node (lf 1958119) (lf 90170288537626) (lf 1958119) (lf 1958119)) (lf 3375473)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 33538393350181) (lf 1144009971319881774) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443449541) (lf 1044959918857977888) (lf 16443449541) (lf 16443449541)) (node (lf 1085498367919587504) (lf 91270202834976) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403045515) (lf 123154228576310) (lf 10403045515) (lf 10403045515)) (node (lf 16174686381) (lf 1144034160575987766) (lf 16174686381) (lf 16174686381)) (node (lf 104576584816600607743361050) (lf 15570108515) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66527500640313) (lf 8560118009296671146032) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410071) (lf 1080983766262743130) (lf 3825410071) (lf 3825410071)) (node (lf 12819308721) (lf 9298185951520720978006) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076773038304280644) (lf 8191102044336818536462) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 15570108508) (lf 3162383) (lf 3162383))) (node (node (lf 6778363941) (lf 8855220876281263800364) (lf 6778363941) (lf 6778363941)) (node (lf 15638143177) (lf 1022405085738827788) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 6493974572352735019030) (lf 909355) (lf 909355)) (lf 3244369))) (node (node (node (lf 1089541) (lf 783720902088310828) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 8265123225404600696878) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215052822) (lf 1022431475763118118) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007267) (lf 118757993938976) (lf 2007267) (lf 2007267))) (node (node (lf 9961448974183116652550) (lf 138547391594550) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3825508373) (lf 1135039055815114806) (lf 3825508373) (lf 3825508373)) (node (lf 6510338135) (lf 8191093036038052151308) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 12752191544) (lf 1040507) (lf 1040507))) (node (node (lf 6107389979) (lf 1117015861816655968) (lf 6107389979) (lf 6107389979)) (node (lf 13356277955) (lf 9371972930014716657754) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 118756785979406) (lf 128108608413863) (lf 128108608413863)) (lf 3277089)) (node (node (lf 88858040197222780681601030) (lf 8412553061706957799468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027382927) (lf 124804099964942) (lf 14027382927) (lf 14027382927)) (node (lf 7584194661) (lf 8560081966206000955414) (lf 7584194661) (lf 7584194661)) (lf 3539291))) (node (node (node (lf 1630343) (lf 1135001673158066220) (lf 1630343) (lf 1630343)) (node (lf 131403519221927) (lf 9298185929530488422446) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798002144061571222) (lf 1022431476971077688) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 104464610983972) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456911) (lf 1035930175722176519) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136281) (lf 9298140900131284402234) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 122055186694156) (lf 1843297) (lf 1843297)) (node (lf 16980590828) (lf 118753430536252) (lf 16980590828) (lf 16980590828))) (node (node (lf 6375612443) (lf 1144039658738401380) (lf 6375612443) (lf 6375612443)) (node (lf 12027664485213765386246) (lf 9150621011627589025888) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500754985) (lf 972865486348091412) (lf 66527500754985) (lf 66527500754985)) (lf 3244337)) (node (node (lf 3825541157) (lf 9150566939844758159404) (lf 3825541157) (lf 3825541157)) (node (lf 1513262256791027728) (lf 127558583386132) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1957999) (lf 118757322850326) (lf 1957999) (lf 1957999)) (lf 3506533))) (node (node (node (lf 1253509) (lf 1026916381612605486) (lf 1253509) (lf 1253509)) (node (lf 26941189365777) (lf 1035930175722176566) (lf 26941189365777) (lf 26941189365777)) (node (lf 136903762043081) (lf 1022439174492110918) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800679) (lf 101166210285606) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 9371981919621785370682) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025113761) (lf 5903651735997144842254) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293443) (lf 118760544075846) (lf 3293443) (lf 3293443))) (node (node (lf 1319065) (lf 1144046255673950320) (lf 1319065) (lf 1319065)) (node (lf 7047028807) (lf 9372063007504822370404) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 891820483057057812) (lf 136904835899593) (lf 136904835899593)) (lf 3506491)) (node (node (lf 1400875) (lf 9371981911925203976236) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 16845553686) (lf 1728595) (lf 1728595)) (node (lf 1958063) (lf 8191147086930162090010) (lf 1958063) (lf 1958063)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 8412553062806469427246) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134154915823812) (lf 747687706351681572) (lf 134154915823812) (lf 134154915823812)) (node (lf 1085497268139327664) (lf 8560081971703559094304) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9887652990688889487364) (lf 125353386082358) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 1135030259721961526) (lf 1466419) (lf 1466419)) (node (lf 137453853434010) (lf 6493893502061884063756) (lf 137453853434010) (lf 137453853434010)) (node (lf 136905775456473) (lf 1044931877553012784) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893717) (lf 1135026961791287386) (lf 5972893717) (lf 5972893717)) (node (lf 104465954111648) (lf 9298239994716249522262) (lf 104465954111648) (lf 104465954111648)) (node (lf 128108474179749) (lf 96766553096206) (lf 128108474179749) (lf 128108474179749)) (lf 3277077)) (node (node (lf 774711505958748292) (lf 837764092583657516) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15906513093) (lf 1022418279878557708) (lf 15906513093) (lf 15906513093)) (node (lf 109412288176133264657432618) (lf 8191075027137100775446) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473751))) (node (node (node (lf 565253) (lf 963864887317676076) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 9150566940944269787182) (lf 1433647) (lf 1433647)) (node (lf 135804653084887) (lf 16845684774) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 127554087092256) (lf 2023651) (lf 2023651))) (node (node (lf 1140973581) (lf 139647037456438) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751540088852) (lf 1144052852273938486) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 8523604059) (lf 8191147079233580695564) (lf 8523604059) (lf 8523604059)) (node (lf 2089211) (lf 118759604551736) (lf 2089211) (lf 2089211))) (node (node (lf 14698111115) (lf 1135030260460388448) (lf 14698111115) (lf 14698111115)) (node (lf 1459205866317692932) (lf 9150666044325327929434) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 9076870068535266394278) (lf 8560289127390813863950) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227943)) (node (node (lf 127005338443943) (lf 9297996777246626889772) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040845511) (lf 16845488142) (lf 16040845511) (lf 16040845511)) (node (lf 7315693613) (lf 7969822184643240591382) (lf 7315693613) (lf 7315693613)) (lf 3293533))) (node (node (node (lf 598023) (lf 95666571755566) (lf 598023) (lf 598023)) (node (lf 96218744414351) (lf 9298194936729743179822) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 16845832248) (lf 1777753) (lf 1777753)) (node (lf 958565) (lf 12752027684) (lf 958565) (lf 958565))) (node (node (lf 14026940557) (lf 1116994971095728186) (lf 14026940557) (lf 14026940557)) (node (lf 16711622825) (lf 8855446063959214129210) (lf 16711622825) (lf 16711622825)) (node (lf 53332690018337) (lf 720654007852498958) (lf 53332690018337) (lf 53332690018337)) (node (lf 1720444884832141422) (lf 15570108476) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1812127759) (lf 1135033558861054054) (lf 1812127759) (lf 1812127759)) (node (lf 13490512067) (lf 9372026976508780085344) (lf 13490512067) (lf 13490512067)) (node (lf 66527500738633) (lf 1044925280483049492) (lf 66527500738633) (lf 66527500738633)) (lf 3424565)) (node (node (lf 7046897705) (lf 8855446056262632734764) (lf 7046897705) (lf 7046897705)) (node (lf 1712329) (lf 1022407285433204758) (lf 1712329) (lf 1712329)) (node (lf 8523735143) (lf 8560289131788860375062) (lf 8523735143) (lf 8523735143)) (lf 3457383))) (node (node (node (lf 1384593) (lf 1116988374025961518) (lf 1384593) (lf 1384593)) (node (lf 62125695672361) (lf 1144016568389681206) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272217) (lf 1044959922079203408) (lf 15101272217) (lf 15101272217)) (node (lf 7986798647) (lf 104464745463846) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691192343) (lf 1117010363385823239) (lf 3691192343) (lf 3691192343)) (node (lf 1126002723126591642) (lf 9298276008120105762874) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709958062240) (lf 84671925010446) (lf 123709958062240) (lf 123709958062240)) (node (lf 3383707) (lf 122059079008326) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 1135043453861691399) (lf 15100813457) (lf 15100813457)) (node (lf 5973352521) (lf 9372026979807314968678) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063176) (lf 13959299092) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3547567)) (node (node (lf 3959775267) (lf 9298276000423524368428) (lf 3959775267) (lf 3959775267)) (node (lf 6107586627) (lf 1022431474957811738) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992464) (lf 101165404979226) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 9297996778346138517550) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106587207) (lf 124807321780260) (lf 48934106587207) (lf 48934106587207)) (node (lf 974947) (lf 101165807632416) (lf 974947) (lf 974947))) (node (node (lf 1155211) (lf 131948911968261) (lf 1155211) (lf 1155211)) (node (lf 3959840803) (lf 1117018059967332406) (lf 3959840803) (lf 3959840803)) (node (lf 191321466445914) (lf 792710503452540940) (lf 191321466445914) (lf 191321466445914)) (node (lf 136904835801273) (lf 936845485690978352) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805780631) (lf 1144034161180262490) (lf 10805780631) (lf 10805780631)) (node (lf 104465954111648) (lf 9372081014206750490710) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003056068993060733092) (lf 78071500079118) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277079)) (node (node (lf 1026915284316102788) (lf 1026915279751790636) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15839396036) (lf 1044959917515800588) (lf 15839396036) (lf 15839396036)) (node (lf 1941675) (lf 738672806287671318) (lf 1941675) (lf 1941675)) (lf 3211609))) (node (node (node (lf 1105927) (lf 1026915282100977708) (lf 1105927) (lf 1105927)) (node (lf 11142328842871013457934) (lf 8486511175887282241582) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 122609976631447) (lf 1022425978875985968) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056403) (lf 6789194542823244169252) (lf 2056403) (lf 2056403))) (node (node (lf 2214731789) (lf 981886982408585274) (lf 2214731789) (lf 2214731789)) (node (lf 11437512781245968695334) (lf 8855401027962940342330) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 15101321431) (lf 999876089398919180) (lf 15101321431) (lf 15101321431)) (node (lf 68727329235005) (lf 118760007204924) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10738679948) (lf 1035953267681312868) (lf 10738679948) (lf 10738679948)) (node (lf 15369543875) (lf 9372063002007264231514) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 720658405899026452) (lf 1908841) (lf 1908841)) (lf 3457325)) (node (node (lf 1035923583082487942) (lf 8412679162496524402732) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130856783577286) (lf 124805575901204) (lf 130856783577286) (lf 130856783577286)) (node (lf 1974509) (lf 10066821142) (lf 1974509) (lf 1974509)) (lf 3408225))) (node (node (node (lf 598057) (lf 963865986829303854) (lf 598057) (lf 598057)) (node (lf 7010555477762724118670) (lf 9372026949020989390894) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12691792317210438467608) (lf 1859644) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980549861) (lf 127554355527716) (lf 16980549861) (lf 16980549861))) (node (node (lf 7674638256168252850316) (lf 1144016568860000314) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104750433446281258) (lf 8486529196882861523002) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332555735073) (lf 5903633721598635327502) (lf 53332555735073) (lf 53332555735073)) (node (lf 140204310257855) (lf 1556572) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1288081172622163990) (lf 1117024657037197317) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 15503777987) (lf 8855473108646722584676) (lf 15503777987) (lf 15503777987)) (node (lf 108807751488355205487591464) (lf 882796790993436692) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473719)) (node (node (lf 15637749927) (lf 8486529189186280128556) (lf 15637749927) (lf 15637749927)) (node (lf 15101206729) (lf 124804636573718) (lf 15101206729) (lf 15101206729)) (node (lf 17114734831) (lf 7231844337501482516506) (lf 17114734831) (lf 17114734831)) (lf 3260777))) (node (node (node (lf 1646761) (lf 1144009971790233646) (lf 1646761) (lf 1646761)) (node (lf 11216124826914660876304) (lf 1080981565829988406) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136904298930329) (lf 16846094424) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130775) (lf 114360350015526) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546404981246148614) (lf 1144031962022789206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860077) (lf 8855419057754612645974) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 7231844330904412749838) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 13959397456) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 1144052852743716988) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 9298276037806919712880) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579047833768) (lf 15570108436) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260741)) (node (node (lf 12550774955) (lf 963865983540707374) (lf 12550774955) (lf 12550774955)) (node (lf 1728707) (lf 15234973722) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 12751945754) (lf 132507192074449) (lf 132507192074449)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p31437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x405e07e8dd8a02b1a0c37150138d76125a378c6f110211bde37b880f0d85404635d8205060a0bd2807c2050b5540361a3839e8f4f1ac43e187a71fb5402e1ec84f49feb3fd43ca50058b9a4012804c4570829401e0ff9005814e08c23d3c7a70daa1bdc30c880f0d81400e40f87a69fb71ac4246848b0b1a3f6a7fec6b10f5220447fe50018bb63dc236dc6af0db53c6e35d8f1a8da31aec3684fff8bbe1ba23e1c6ad103a208437b86f1101e1ea47fe46f38de61f0a7fec48d0916161c30d86c09fd3039c08344538b723fa436a43ff87fe1004016444d88a618e42264ffb8bb63fe635786730dad3fde2f085aa9feb200c4114ff38d5e1b047f8c74b1fdf1abc33785d70dad3fb627f852a9fd714142f383630d0a14f27f4c74b0d8d3f9e0ef81d90a353f96282850903751eb637987ac9fc711dc0404fe190261ea27efc5410a513f767e388229fb7188436a4fd98a0e14240164fd78bf23f5640888130fd13f4e78f87e68e8716cc7e185f90e86207c3f34f9b8b9a3e6a7e8c3f101fa10c27e7c5d31f9b1abc36b4fcb8a06171c7cd474b9f6e207237ac6f50e953f2629487471f8f200c3ea4fc583ea08f27e1c1f104e208f23cbc7d70fde1e5a7e0c6dd1f6208f27dfc0a704653ef614e82de9f7707d414e82e69f73100c24a46d58d5e1b527dbc81f101d3ed635786dd1f6209027d9c7ef0e913ec63a487ef10493ebe16a80610eca14b63f286fe849f0134296824f03753eb601d81d902fa066a7d5c04d03b6092c0dc4fa9901a1caa7d3c63b0c8e112a219c433086e1922298c5050a6216aa7d2c17d03313e8e17f8f3c9f43076c0ec822c9f3f17142df857a9f3b3e741b283ab065e0e7a7cec37d06fe0e7a7cdc6bb03fe16aa7ccc5e70b553e4e0268f929f2f01340ee80809f2b07ec2e685aa9f2706f401583649f23013c1c180809f1f38dc2fa8e2c9f1b0c3c70c4f8b8a0a1adc34086489f130c4418a8e9a9f0301347c04f8583b23e127c3c3111cf53e16026817d03793e0e1258f7e9f0306f400b80809eff01340ed81be9efb01841a786f90f07202c3c14f7b8d6e19ec7bb43e987d202023b4c2e702ca1da440987229ef31ab43b3876f0dee1bcc40787ad0916123430d85870d913dde2f683090dc93dd635a85c30cbe1b2a7b9c2d705b202027b8c6af0ce61b727b7c38d01013db67b686c9101e1bdc3b387f105be164c3144f6d8b0a162431482df1ed71fd4401876a9ed311d427b4f6787fa3d9635c84bd09293d8e2f783c69ec3207c3b34f5f8d5e0a7433982e71ea21b5a7aecf4109c515e62bc849a9e631aec7984f4389fa195c2db8f429eb7167c1784f598a061462368c2f305ea18cc2cf86d09eaf04ac0a14f298d7212620a2cf2916e62ddc0a2865916e93d2609782e69e833c7c3de4f1981fa057a32cc65916bf1ad4366414589621abc0a28ae91e321bdc407865505fa2d7a797c6b90806131424a4f198d5e1d9c40e86d90db6188c338858f16220b9c095812f166227a635c8403098a126a0a2c4b10d5e051440786f7103a3c620a2cf2f0d5e05144f44f1d8a060d1c29049e98d5e27a47a4812b1eae186430d86d9104204e43788b310f52122a4f4c6bb05ee07fc4f48f1d093a3d027abc6af02563d2436085830b0e1b6c41081390de22cc43d4848c828b0bac17486551e6e27a47ab86c10b5a029c118831302893d5e35d849d1e2a2cc279bc6550b723cda797c6af1e5e08140ff8a5313d2176c2dc86db103a1bdc40786551e6f0c043614f2f8d761abc17a8f191042195437887a91e923cbc79b8b309e9312747a44b5f8d8616b42da85b916be27a47aac0a71ea70d1c1d34f4d8d5e3d4a79ec6af1e9a1bdc4078f3d0ed21bc44108f538db21b6c30c85830d853cf6170861d1e793d464108f4f90261da27a6c6af0ece207417086230db13d1e14d82de9e533ca45ba8f470c9e2d7c2e1864b1e971ad43684f4796ee12c433386af0db2207437b87fd1e522dd47a3869505962a927a4c13916613d1e40e86f70f8e1ad422b8459162219841fd86d1082216b42e185cb066a2d7c4f48f4589fa3d0e0c785129e832cc479fc3fd09313ca65bb866709621abc3268f29093a2cc435c83fd093204ac09c8ae90db2207441086f70de2203c3b482fd1e7b0b8c2c486c29e532ddc33384b10d5e3ca440786f7103a1b6279dc6bb05e13ca63268b770d5e1b0436285b913d23ca417e8ae89e730e242bf4f298d763ca40ff8b3102723c5279bc6bb02720bd279ac6af1e693ca63268b770cce12c43578f29093a3cbc79ac7a70f521bdc378880f10421b042c186d49e5f1aec3578f2f103a1bdc40786c10b0e16e424689e902563cc60ff82f49e5f1abc78c4f2996ee1abc25886670db2208437887690f523cbc7948a531e4e2ba4552881d0dee203c3fe8f2b16ea19343608f310b5a16d4319864516be0d1c16585190a7e1a4a793c12f03ea3c9c2454f338d6a1b3a798c6bb0c9a3c7436089e90b0e07fc246812b05ed3cbe24e8f2d96ea3cae35a8f1a9e532ddc25886670d5e1b6441086f10f521da41828ae9025e123424585951e4f189c1734f1b8b923c6a792c40309353c8e15081bc9e431ac409782e29e3f207c40e4f1d8b7219543604f1b8cc21b4278ccaa51e2f19cc36c4f158932191c17b4f13893215e6204840b005915de2bb807f0af1) (ReplayFast.packedGroup 6 0xbb479250cd80c601c400b81b9007621fc4a688b510a2256c180818f035a38e2859c5052165432e14781ff045d432633d8d6ea18f19e4862c0fd10061d7416050c389fa1f1c39e8511042e430629f826b0c1d1d663ac90bf8fde1cfa85ece531ad60abc75550bb88ea104a1d4c039007a0fac1d450b580762f1460e82af18911b1635686c49e8f07d47a350b38aca19f48394fb79f6e0684855c26b047941a62f083e30c253ede2b285dd0c1d1b5e3618fb70dad305e25986d48fe700e40a446f78dee1d9a34bc03d186e252427e90690a7e15944ab86970b4e168432b90b305060a247bd884d12fe16dc0c7866f0bae14443e3881f0ece1f4485a85290342098234bd0690aca255c29f803d186e252434b85e3050621341448f7b12fe063c2eb866f0d5e16dc27e86570a221f1c40f87670fa242d429481a104c207bc10288db05360bec16f4697a0d215944ab853f007a30dc4a484fd00c6005c01d807101b221ec0dd85d9215622bc33b81ad182e14a43e887d3103e204c3e387f30aca255c45786770a7e00f461b894909fa00e400a80170076195c14c85110c5216dc1f7884d051e08bc32e841703fe1a5c1528648a1731acc0fa82dea16f0a3c11a50b5860a22bc46d81f305f63ef23e6c2b30f9a1fbc3ac4283807200ec14181fb045d42ce834856500c6005c038887b037642ac834856512ae176429f803d186e252427e803b0cae22bc33b81ad0532305c29487d310261fcc858c62907de42be32e8418a15b06b471e50ab807a30dc4a4818f109a0a3c01d8039046942a67d9876c9ed73dac3144fc98bb219dc0d68fc90481429e0c78c1c9ae307146194d6f8bbe1b926afc03d1abe35bc2928d70a14b207c3b382dea143178483ec3e30c1941ce2ee8536a0d317841ed860ca0c3245c63ac3fd083131a62f182890c1d30de281865b0ada146206cc3db01b130a63f787cc88a7127422940d981b200e401e83a288a712a42294c1388ea105a5e9c5d70a4d215e3fd86fd00c118f61e9906100c106261a483c281b318b431a9073185215d42d188570c2641a483e80d90aca142c320863d0b5217c43448c7b1826031c850869f05260204238812317a600cc6348c7506d60a3c144819f186e3dfc0c450a38f96200c40a4c6997a600cc063836500560cbc6348371051230de5f7804318ae04640dd8c37057a07247d750a198f618b431a80d91826031c3448c7f06ee046c27083d30f1e1e863fd87a108c5427e0908080a13b092c0dd40d9a0ea0364352471d90161c7284dc47f0101036609280d8a133204c3f9862890af30a483983e70c6a18b442b86a50c1642647b946ff8dfe018284ccc7f188e18fc31a85a90b46012c024804d009e2fbc5db8c3704c631d4228823b084e217a84bc79f212b2034389509385fa26b2848c2fd1371423e3d087fb211b1cb40b6485787ce1a7c305857508f602042d180490b520134131804b18ae311c5f78bb7186e0af411d8856a117048c0804fa9964e12cc58547079f521c1a844c8030eb9421e32b908590061fd431450818ff61e82387c80b0e1d113e33785d708a2420422750838cde175c1e283c3210312941a486dd1fba149a83fd0450ed91e5e33a842b0f2e149a83ec5a320dd41ee4068706a0f302f47d75075824e036606c8080a0df0124835c04f078530a683490730c7a18d42d1862d0c1e1834351906b03ce037483a8c2901023e5c027853720de256283bc2fb109d41d683a8c29807600f46498c290a1a31a283ac0dd0c5a18d435181e720d618f42d186bb01023e5c00f804f0a6e0a3c187906d20de2344421818f05fa393a837cc93186e149463a5069a0e618f431a85a30c5a41bc834856d0c1e183428c86a30a36079c06e803d0102007c836c1e7051e065a834d0730b4641b483481e70aea183a839c6350b4618b42b9860d07161a82834d06d20de41a483986bb18c20a4c83b5069a0da41bc2d485a30d76184c83a8c6120ee035c11882fd20d141de83b8f7305fa231a83bc2fd119141d64a4894b07ce0202839c9491296415a838c167064141b662b906d18c141be63082d918ae41b61568bd2a0d718d431686a102521a8a834c301135d419e23d86a4921324244838080a0cb248449180808dff1bfc07987e50e2d14b6030852d0f45418683086fca0c71e84830c7fb0f1d417e4a6894f010141760688080a0b704a4040505988d6113a82bc29305220202828c1f305fe0b8a20dc2e320a21242209c4130c62106a24bc6b9092d4156198832f0821414e358829d025e3d2424590518ee21ddc3d7504f8d6e1a042f286e4a09b1acc78b50318cf240c280ed01d0dc9412e4018794a0931ddc3b8504785020982132c28104c941163f787d69f7b1acc7de504386c614d236bc81d0ece1abc36b862305bd410633884b90da940fe1fe8494a07b3d84407503b87e2129c24450398d6604bc255848ca06f04e480850358cde175c36a5033867a1062818c0fd05853f6e3e18fdaa05f18cc1508411205b0cf40164f5b8bde16aa365c5bd0d953c561ed83c29e270e2404046cf8d763c4c78a46cd8d761b3436786331eb540ae29680609e271aec10382091e2540a60f2857ea04f0fc4216502582e6408e23284f6a04305cc27b501f8b7e18323d3c5d30f4d407631d82f0a037174c36a50198fc6165a809c1392025)) (q (ReplayFast.packedGroup 6 0x1b0e32686ad0cd21a443ff881310220ab4361471380ea1c4c138823b1a76433c05989990122022c11847139e16376c4ff90cf08b2054450181751f1d17ce0df90d9020a020405a85f31cca3aa47488db1008a156c2ac8547021e226453e806101f61bec406871301e6358a2f9d0d91a2a17cc2a385f5140e08ec6478d2c8be704142f98a0721aa29f22f9c5f321bb08ec69d8c8f819a0c822f9c6691e0617cc0828ddb191e19344ff90dd08ae120434888050ffa1fbc40f87d7103a149c2148f112036130c50750dd93fe376c8678f0b02a211647c781771405436670b90bb020a048c85885f51d6a1a3c77d50bba17643067328e91057a36c285dcd150bea3ad415e8dcc9c2f3a2475e82bd1bb63fa4082811f020e01d46f8d0df1c6d2aa60df857f217601d45548b7514ba2abc86c81ad1fd2047c0838021016636be6f68e0f029a3442554caa914c22acc5bc81ad1cca345674485f51cfd2aa603a90c12162049c09190dd1552151c6d78e17029605446f88d152197023c05950c1a182283455485471d1208ec8708aa90a8e2a0c8678127064143068608b1301fa432c870c11f0641432e1908175024e432a860c0750a8e43047f4811f020e3e3c86fc0210166433669d814d1c1942ee0df857f020a020486c90cd2176437455485471d51437686d8547162603f46d850db9cc63a3c15e8daea1b32dd452e8aaf21ae2c5a866c105219a298458d8ab316f2435e0d680fd1b59433608290cd141a2aa454185471d12435611d90cf21a312040bb8320a19f376c7858d3b084a109c78883b91df143368608b1301fa0c840bb848121972d44861c4591b9d43062a38e89035a28ac07e8ddaa177298458d8ab316f2369607e81ad1b4942c67548ea30d1e3a42856c3650a0e0cc432450a5880a101c016509b9c4a3b342708ed0a0cf175c29450598092013413150438d621acc5674fb19f62090a7f8c56d0d413c8e2db818f042d39c625884b7164d38f635886af168138ee33f85e10a0a15948214e39809e113236ec5d90cde1b72117c5090b4e066c1174ddf89fa13fc5b14d958cba419a6afcd27047639ea6aec67f0cba11a43524d5b8bb6175c52b4c1387f6105a355c65d18251aa6354862b0d55352e27d8cff88fa426a44dc12302421a92420c5e1078920ae32e83fd0c911fd6034801f03351cf667f8d9502ae377a34bc5e107b6184a178c65d08f21a82031c5e10ae60f84306402f81b201c40318697005e31a42b282f10e7a1fd237bc6ad0ded1fd606c807100c600bc634856505e23dec34b803d186e1fd42dc882b118e24f44a681f30caa2102415c07118d2159403182f10ca616e463485650a7e0a242f186131ef61ab441583e30ca613f42dc88cd11be230c0c784b10a2240d4438cf1f0f8d21062eb86d6905707cc0c7829b214a430a3fac02f18d215941418697007a30dc420883d0b6a19547bd88510d5a3fc436142f18512178c102830504c23c8c178475d89fe176433b882a805f018c038801701b21a5c3ae873d005e06e485986ad007a30dc44d87f510da231c49e81f11e8e13fc0d686770bb21db43f787490fae178411e90c10a511fd634b80d90eba1cf4017889b053219540318071002e06e485986ad007a13f46a5885910e207cc16f86770ed6200c3fa90b09a97036434b875d0e7a00bc44d818f002e16e432a806300e206e435681f11a963d1c3b3881f0bc2430a6a5c18f216600ec85688cc905706b4294473d807200ec85b82fd060220d2017c75d005e226a36bc6ad0dad00be2dc86ad007a30dc01786890caa220c44a882b10aa07d414d8f4709fa063c3b3881f0f8e1cf43aa85110a26085c15982b903aa0dd413781151f5d336601e90ba91371d7401c803b216e1954356803d186e20bc41a883d1e8e16d437b475d80c601c400b81b9216600ec01c90cb007a30dc3ae8cd911360c0401d882f108206b471d82b11ab9226e0318071002e06e46a5806300e2005c0dc889b10da350449e4d4b905e21046a0c1ad1ce1336601d803921962254418889b831e00ec72b475d80c601c400b806f037242cc01d8039219600f461b80150202226c3ae8301002601b403180b3007620bc42081ad1c7a0aac1588d5b19b2350418881511a951d7601e8c3700e2005c031803b0072432c0dc90b3060e43343568d5f10da20f449e81f1053206b479b85db0ce6205c40a880f0fde200c40f87490eba207412190cf0585357e01e8c3700e2005c031806f007600e486581b921660c1c86680150202357c339803b0532063c71c90d110e2176c82c867f21aa23b282cc6530b6a13f4356865d21a6207c3f8881d0c521b741f784a5097212c447690591249434614c86730076175c0d690d10cfe217486ac0fd1b3d434632985b509fa1ab432e90d3103e1fc440e86290dba0fbc25284b921a1434e27e87c70eaa1444159853f058a1a8a868c4b110ba41644344d5f8ca616d433990b30d5a00ec41788410bb606b471c86c3053213f440b88150fde200c3eb875d0a5614a415f83490a7e14341578d5e9e4b194c2da8bd78d5a1b0a44dc03b0072432c18390cd002a01bc0318101002601b405986ad112a2154418889b0b6a194c2ed830103e2063c33785e10076430c792881f17ae2e9c40e90cf82ba1b72792d0c3103e207436e84a5097212dc2d588871116) (ReplayFast.packedGroup 6 0x227c24c8fa1019239fa05aca0915623fbc41287ef0fae12e434486750bb213fc451889f0a4e419c1a581a5016a3a446d88ea701f20ef42a7cd170a3302ac7d740b5913e228c3448a09156213fc7f788250fde1f5c33a9067034a1764293834b0faa12e4450823b11322a742b88081016a126662383bd1a363154676427f8b422a9453f86751412176427f88a3113e0414556864d0bd62ac47f7881d104a207c3f787fd0fae09fc29386910d26419c08e842708b2069418fcdcd0ece36c213fcaa514122ac47f788270f8a1c9c41188030f2a207440f880f14fe12e455688a1020a09fc18f81bf114e020218fcaad154a150c54e853f0a320c7a13fcaad154a150c54e854f0a9a14fc53f86751142068429286c304760c7c0408c7b0d1e10ac21783ef07e203e4544849904fd0c7e35681ed032a2aa211ccaa5155e08e418f8161020a227c4518a7f0d12282455884ff0cea3fbc41287ef0fae419c0d285d90a4e0d2c3ea86ad1142226454e8571010213fc6479082988f376462a8eba95533cdc4d048999fde207440f87c709fe16d4329850f0fc70cd41cf47d59e063af47548da51bb5058653f81050d6e19ec37184c3099205845498a89093a3a920b0c6b70cf61b8c2528aa50cea28242ec84ff098613245498a89093a058411d85290fa6204c7fe81571b5a2fb43f141618d6e19ec37184c315261324544849d094a1b941838a71025e3ff4409872320e2058219fc4b90db90c7e11c8aa514fe19d450485d909fe2abc35688a1020a2ab418f864d00ee2aa42bb8503188e226429487d10faa207c40187fd10461a447f7845915620cfc5494c47954a13fc62387131be20cfc8418ab09be32ab453f8481152611647514899955a2a9453f86751412176427f8105047622646f88ab109721b7440e8825103e1fbc3fe87d70d22109c2934df1955a29fc35b833f0e26120454984591a5d2aa633a85d909fe324c6488ea91bb61c4c69d823b1d1214a40e087d10056207c1b287fd1df2109c348433f8d6e130c37183c50c6e1c4a11ccaaf04720cfc5548e65188e31143f14aa98d1229fc451889f020a07545548077016a06fc73f8e6f1b5a0de462a4aa983aa1a2429f8aa514fe19d450485d909fe1ab4451889f020a2aa42cb8ab109721b7441287ef0fae14ac1a4836f1b4e070401180b30785369e73f8dad1b4b032462ac0f91f5d2aa662b8e6f18aa1f8e0e081830b551bb637680108ecf032431e433f847214fc53f8aa51142228c44f8105155a0c7c2a1854f153a140c3b3833f0cc61f8a3b3caa50a862a7428187670d1e146474047678a0639bc28cc6631fcd0cfe28184810cc6133c28c8fe70ece0cfc73f8dad021e0d94064863d1cf91f8e7f386c28ecf140c33185191fce0cfc7358da706ca032407c863d1cd108e629f8a7f154a2abc451889f020a072c29282390d121cfc2cb8ab109723a9c7488ea11b623a740878379077241e468b473f8a7e1aa422b8aa50a4a29fc33a8a090d5a08ec2cb8ab109721b74411882710061f143ca872708560fbc1f88a890dfb0c8424cc6b902ce058409584988b2f19ec191c65d0d4508e65528a09035214940e581a10a7e176427f8aaf0d5a29fc45088a3113e0414556831f0d86150c2a6807703da08ec11c8a9d031606544d083010b7209bc44c86fd1e6e043c07d8817101e01843f7881f0df21cfc3f18767103a202c10e85971e8e3fbc376808914e22ac4008830706460d9476c489999da2fb45f7871284ff09fc06280c91c591bf668d8eb30be702cc0128364863f15fc55485f3037e0414040831f11321bf4754489996e62ab452d8da516291bf608281bf0afe4304361caa50a862a742818e650a4a226474e431f820a06fc18f8b73155a296c86b8b14863f20440ea80b5020a06fc361889f11462a9453f8a090a9a0c7c6d68e7f1cde03e434780611d021bf424087fb099e1e3c1e9431f954a153453f81d5016a149411d8c7b0d1e0c7c13f811901f2366a13fc8a3113e018437e87fb0e9e09fa18fc0cd1a5e120427683c484ff1ab413f831f1e6e0c04407881f0ece20747a38fef14e20c1c5584c7b9b72346c75980cd1c3e0ee40a98eba8d87204408281bf114e31ec36182cb1b7131ee0d6823b162203f46478cec914f39bc34790d11d0122663318365065e1462408c1bf0afe204450490dd1d1118f61b5863c902306fc2bf8e168d8703f451345f3837e17cc408807502121b0c5058aa7114e22a463d8ea90a92152c0df8e651d42149474e8365004a00a405981071a2e02f444c4c7b9a2a09d4139823b18f617d42a48faf1d6931ee7818ebd1a763ebc059836b004a0d9477c46c380ea1b0c7f4811f020e00a40108365016631ec70c8df3029a345a63dcd151f1e43342fa8eed1a5a149411d8a54902317cc0df8105010202d43618a0b154e229c45488111d5215242a588999d2222646d84811820a1b0c45488a7154e02d468a8273047620442fa85491d6a373444cc10f1f5d204669d80cb07491b0e36190bb21b51b0e68a90bb1d7a0af46ed45f3837e17cc03a86c32162049c0918e191b6205440a58d17219637ca361c07521b2345440886c31fd2047c6f881069023151c2fa8a0718f631e411d8d2d0e2702cc04885aa8d8701d42d88ebd1bb61c4c22b81271c6e35fc3618a070476052c69d90cb1c19))) (q (q (ReplayFast.packedGroup 6 0x19d42ec84ff114a22842948527035206941a4834b069a3a247908f37010207a46498c910e2632c279bcab109fe033c6584f2194fe0414504889f11460ef47908ddb1e0634ec07c80fb017a02b46d24f219042228445281e901021bc41468f178d862682744ca0915622a9436e88251f6617641e08e8184d6229445080a9019e08fc04081f10516268273fca931cd73d9c5444e699d0214947774e3d9d761a3c7844e17865e0d926f8c5eb0dc502d64528f2b0169369e07c80fb1b4b1bb43774d6f8cae434a227c6af089d32c63579082991f0a8c817463d808e18f220dc6b3083531ee3578fc08ed31acc3b44c558d5a3db222ec1f308b91c4e0248712845f140c117479789fe1e5a229c6ad08a51d0e138874297a7176c7da45798d7215e2415c4ff1f91207e01d906c90271adc80e480d809e3e72405c6b31e91200e27f90668dbb1abc36e48018d7220aa3fdc6b31e8d1fe627f8bd28fef170485b47f1809a42723f7c6b320a11fb6358903a8fcb17547e147e18b9a3efa3efc6af1e2d1f761888f8c8a1f13f4287452789fe149a0c8c03503210cde01b8336867300dc19c40978062025a04cc0310131026e018809a81ff010c07f40af808202ba0d8c045036106be02281ae867700dc19d40f3806603ca1a8c04706a10d4e0238352869f011c1a74355808e0d5236cc6af0db114a627f85288f93204c3e44701903e1c023e8c81f0fa11c8640f87208eff1f943bf47398fca1ce2385c7e50e151f163f287de8ea31f943a847918fca1e423c4c7e50f111e1e3fd87dc8efb1fec3be47378ff61cda38ac7fb0e291dde3fd878682f71ddc0bd47618eee1d823a0c7770e811ca63bb87288f331f143cc47278f8a1c9a3e5c7ef20311eee3f787ec8f73200c400475790061d5a3d8c8030f951dd63ba87b88f031dd43c047a58eea1e923c5c7750f151e363dd87e08ee71eec3b947538f761d4a39dc7bb0e751cce3dd8732872b20341ca477b901a1ec239ac80d0ef51bb640586ec8e63202c39a46298ff218a2381c7f70c511c063f88628872b1e341ca417b8e6205ea030c70300c11bee38080608df31bec03046ef8df20182008c6ef0021311e0c585128ee31dc43bb88290da91ea62e884ff1fbd0b8e25b812f05c2189c35782e30b2a188c2c786d51042204c3d4849085bf1acc16f42e78d660b9a170c6b305c10b9635982e48d831ab436046c98d5a1b22363c6ad0d8d1236358848c89231ac424844898d621222245c6b10915123e358848e8a2313f4288451389fa144a61bc04b21152aa635b90c8914f1adc6b748418a0a41ca40ec3db10811a5e2df86969023173480343a98b7e0ea206cc6b501b11fd635c8fb88faf1adc7ff46cb8d6a1b2a3eac6b72029093e0ed824e8f2b140c7f3476780963fa23a4c1d91f491cfe35b8f76837301340dc41bb809a06ea0dec04d0379070602681c086cb013c1b246e78d6e1b9a372c6b70dc91ba635b86e88dc71adc37146eb8d6e1baa0dfc04d037d066601d819885f31aec17c449b8d72126a24ac6b909291bf635c903e8667141c199453d8a0a14f2081c04b0205041e0258106820b012c08240b3809202ca080c04b0201146e281851a8a3f140c28f453b8a0a14ea29cc5050a7114de28285368a6b141429a41978076065a0cfc03b033d066e01d819a833b00ec0ce42f38d760bca17ac6bb05e90bde35d82f68d871ab479b451d8a061472290c5030a4117ce35690428a9f1ab471e452b8d723cfa24cc03b0fe90c7e2dd8c36850717041414239809a3f9205acaaf154a02d411c831f0a7e165c24c431f847214ac18f8aad0b32282453f833f09022a4c25784591e12146476e431f80ee0c7c2bf8ea88a5716742cc8a090cf61b8c3728519894a130c2648a93151212742e689a103e211741838a7088bb0bfc0978f791e410cfe26183c50be60efa18fc077102108e65528a7f0d5a28240828ab1067e08e418f845d09332ab42a185c5153911765528525039614fc53f8a090d5a2ac419f882310061e5425c86751146227c34486a908ae1cfc2178e911d423a9c74e80f906f20ee42a7431f904a1fbc3eb87490b3219d42ec84ff0a560d241e180a9048607c42e689a084732a9450486ad15620cfc41287ef0fae207440f87fd0cea176427f88a3113e149c83381a504722ab4326869108ba109c22c831e8473227c4518aa50cea28242ec86ad15620cfc41287ef0fae13fc293834b20ce069434487d50b32420c40e881f0f8e16b411c80771f3d09fe109820f196108e64508081016615c40458a9d0ca6143c19a83a0816b2a9453f86751412176427f8aaf020a08e413f85eb156212e47f788251046209c3f788030f8a1f5c3ca8727016a14fc3548457093214ac21583ef07e22a2428c8ea7076e3a7228cca0904761bf224cc105154a29fc13f85eb016a28245588fef104a1fbc3a486890bb2228c44f836f0a4a12647488db10482075c07c8518893304145528a7f04fe17ac05a852506de1a24451889f03aa126403b81bf1b4e39ba24cc105154a29fc13f85eb016a0754292836f069228245588fef104a1fbc3a486890bb222840408499015202ec1e0836f0a7e1aa43448a7f1146227c36184cd0ece36e47d781151a891d9e07c81571f5e3abc6fb813906191b0e276832089332ac425c8a09048607c44d085a51146) (ReplayFast.packedGroup 6 0x3e347bb8ab11aba323425b87f4991b3ddc5588aa5191a322c81a81611d121fd63fa8a889d133dd455785ef10423d3c2e285ab040a3a241718a709fcb0d1c1fd84650cc610427bbc5ed1f723f943718a7f0c723ddc7f4c1611f3f0f647fe4f8d9eda12f42528f6d015a2a945448fe91562175c81a8825104641143dc8f9f020a29fc7c68fff155e3dd4803caad154a2a742bb864f0a86324a7ffcaad154a40d441187b9104a41142eb864d07b23dfc64985771ffb17148064f8d87e2129481a8fc90692165c2f788251852229445084750d5214fc1ec865d07861a940588639010210442b88335153a194c7c64fe989863db27f3c3d9077d3f962f6867b0dc53f7e23a86a89f9319d44128fc910453f2e143828501013f26822904b0ff210ac29f84570d513e7e25f8f6d95263d247cf8fc91e2e05841fd8f75155e3f047b64fc99f3e165c5498fc11f871bf45444fc19e923efe24e8f0c9f7317b43ea4fb586123e862f686e89f3f2a4c0568f9f14fe3e84556848108b23ed42408a7f15262ab479f8faf88b231f463f85ef0b8a3ebc2d54fb5955a2a9454e85770a863c2a7d7ce891da13e867cf80ad1f42165a7d2c29b05cd3e862f78f7b15623e842664e8983f6081474489a09f432a4c7a48aa5206a2084378852b1f4216b42e685c513422a743298bd705fe04e45384fa182563d24552903510423d3c35c88a5114204e409b813314e23f642d587ef03f626827cfc0ad0bde2a4c7a48aa5099613145588a89206a357455683b71f3b2084378864d093a1f0c360812f0b6a16e45388a9d1f9626827c6c5b50a1d3dfe29f8543153a3c762e28f1c81f31a0c39f40ad815a03e47a483d915253dde25a8f6d892a2a227a4c4a5096212bc7a3cab11e6e29fa07cc0ad07b203e279fcf75155d05865568aa5153a15dc2a18f1081f303e40568aa51526058478b83fb076e3c3424a849d15113cde2f587d49e2f2a4c5568a7f09021d8e22c8f0882c30f2450483b3076e2a4c556816115621b7441386f30ec6041453f848108b234bc6e7815109d11d8e41386f3098a2a2424e87c31a6a15160a684e682c32a4c55684cb0992041453f8481151211641f8849d1a5e373c27181570f7e3f8424540fb886a120207cc0ad07b22a940b0834d14122ac436e88251f663aec34485d91aba041453f8dd901f203ec2a28ea703a60b543b1909501e635f20b0c1610b2f19645574161815a0eac1d98a93079228245528d5d020a29fc0b08ab1099a1b7441386f307fa3ca409c830d1b8e349c76c8151084e13a20b0c0ad0762282445288a10cf6165c372853f0a32058406e81e901010cfe2f584c30dc502b6056833f1e071a0c2658df09d5307840cf4e7f83d215ea145c28d0516020244cc4030936192422a80ed186d0cfe558833f096e12c473f463d81ce040219fcaa5067e22643cb83b7155a282455886dd10421bc441187b9104a4114326863d0a862a743318f171dd918f6558866f1412176444f8ebd1e0614a42938ee30d220694189811d1c6e031c270863c91330cfc5568a0915622a9436e88210de2209461488990b32166c2d685c9155e19345eb8ea91e2f171c78b4ea9955a2a942bb8a9d0a8614447718ea9041e0c347cd89a091332264740cf33155d226619f8aad15622a9474088991e432a7478ec6631ddb0d1c7ac48998a862262740c5770afe0794316c6631e39101e226844b080e040219fcd5d015902d632d857a815b02d419f80ad076f3cac557433f94fe229425284b9095e2ac454985eb078a033c19f40ad816a02b43cb8aad0c9a04145528a090bb20edc7408543153a17143164e8985fe29c2316caa5155a150c54e87971efe3a247768797155a29fc2f584c31526120422c8eef06ca385c015862c9ddb2ab41a485251cde1a3c26184811cd13a267bf8aa51be23a1c31585251eb2385c77b4e81955a29fc7888ddb1d02109c78584c309013a065528a7f0cea149c82284c3100a2a4c6d3c4590d212f4e0fa82e6876f19347bf8aa514fe19d40828a090bb22ac436e882510462f4c7d990450f72151464985430a4a2a746d383b706ca385c01585c50c5b140c7ac851d0c5a07842d5821f032d369e5048ed91b963a041898d2b196305447154c938cea149c34884271bb51e5e0f4857e8a8b28247708dd91d020c4c69c81511c6902b653f80ad094a12e4558834d8cf637c2056c0b5015a0d342cb81e91f3d0d360568689016a3dfc5528a7f0cea041450485d915621b7441288231f664114825834d0a7e1aa422b8bd30a4a0694217842b01f20fbc6588e17215d0d3650485990cea176429383491d020f0a056c0b5154a29fc50485d9114a2284056867b1be217ac2cb84c90a7e07a42bd8a890102196c1f880cf0d4a115c0c487968353412c21540ad8d1202d47bf826b154a29fc33a81051412176455886dd104a208c7d9904b069a14fc354845719262f4c29281a9034a10ac21783f301f232c470b853f0d522ac436e88251f6629fc2ec889f114611d4266865d0d721a8c31b83b70b563d640f78a9d047e151405680ab1b4d32c6504889f11463bb47598ed906f20c4c7408e2b1f5e02e46954bd384d639ec5e98dad062605447074c939412227c4518ebb1dc23c046ec81d706260de407c8e811c6a3ebc05c8d38869b28245588aa50dba209482280b514fe)) (q (ReplayFast.packedGroup 6 0x129432e8aad1dda2ac428c81a915113bb6325862b0bce129426584c914fe2a241f8866b08b2127477687930ffe410a735c3051e4105862528161098612f425f8ab1151229fc7358a091fd32ab433886af07b21b641f88fe908ae3a22833c5cd205b029c1d24fe990421bc441187b90c9a1a4434a853f0a9a2a7427e85b5210a0a9c5eb4f9d9e6a12242c3858d0d821d2c36a4e6b82c2029433e847d88fa11d473586a482c3058450481a989922ac41fe86b9014a179c2528505114a2284794812b027204cc09b8a711f4626842e680a70b560e9c0fe902c82c32a4c05285e7094a2a240d48ab1099a05847c5caad0a3228265af8aae8a33199c7ce86d882c30fec052868506c605842348d5d0d7611445388121025e04040738c0083530edc2658a7f07e2413c35b85e7094a141424e8f8b0a322ab433584590c9a16ac78385ad0b8a3fa43608fc9102a0d240d44519a09e1adc2f385051ef6282428c85aa9f17229445081ef20ce29c4097845d091626843d7820103fa41241ff880b052e3e2a833c2e9040e08241ff8f8a9feb3fd421650518f7e1ef43788f1f0d82160c36a5043a0861a420b0c67d0a0a0d8c1fd8d5d08d20582821c42b0a7e0d2429a50158ac6405281fceb3084e36e280ac5350a7616642f48795202a06e281dc4570d2140be3a58bd6a03b06040cb501982721b3a80ac17d0a35401e1fe8fff868e1062381c7990e053fa62f2868107020e3c29a4fc98bca1a0429e853503be160223ec47d0ad21a827a3c14b1b8d3bb637886c10b6a198c54e4e8183be06e244fc8190d811df60c281b882c3192422880e9192502967408f67113e2a247a380a51d020f7c267889f1e023bb40b0850b06ce0f341a1878f1dd21df419d4f47896a12dc7a34e819d02227c37e4e819526227c5448fc91e9205847e08e810b862aba7e4ca891526227c2cb4e819f823a02646c3370f02018244fc89f076d2a96327850e913f1294052807d154a227c6468a7f020a3f2426183df1562175c81a8825104641143dc9007068617141cf4fc9913e02947d7c47d0682104a646c4bf113f12945528a93113e2ab4334864d191a29fc22c8faf156240d441187b91ffd3ebe6468a7f113e2ab454980a500fe01f403c88a10d6e17ac2648fc9071a15dc7c8838f0a063ebc2e28fc38e260f0a79fc7d10ff9323644f8aad152612940528aa5099613145588a89206a3e74646859907620e241cf489f814a2a9479f8a7f0cea197423c889f099a0ff47bfc3410821227e549867b0bd613243728a8907e2227a715ce2f1c56109c6cd4f3f814a3c5e33f846f0cba0fec1788389082d3a260b984fa8feb023c05940ad8cba11e435240a5814a3a240568ab10d6b12e425b87f514fd02b674480ad1e2e1ad279bc6f10ffd3c5e0528f369d133a2405680a51fd13a2674480ac9ddb11d48104e3d81ce324e0908100815b02940568a931e92324c5568e3d15623cdc53f8f1708b204a47844c93952602947e185979f82165a052c0ad058a2a9425280a51dda2ab433484c3156240d441187b919253bb60528e89815a39ae45288a108ea0f6427d817782ee3dca451c1eb0af5029625280ad154a228c558903510421bc471e80a50b2d38f6552903510461ee433782c5155a324e62a8a9d1e7e19347bf869298ab193c2a186928ea707fc17b40a5914222947b986c30caa268405285cd0ea60e9c5eb83470b6a2a72451c4c9015a228c7e481eb0afd228e45184c91511228e54984cb14fe0edc33d85eb0dca0fc45528675113f12741838a710caa0bf414d8c548ea7229445082d91ee60a2c05282fd046207fc53846878af61a822a6c5c51dd902b67448687015a153435aca7f096a39aa2a6cf37156212dc735446d9c6e38bc3478e1e815b1a1c056810900ea01ec552889f11463aec2368aad0afe3c4471e81d70a9a049c0918e351bb2052c0a88e0b1a723b8404780b304a208dc75380c508ff1bec3a9827c88db2a940568e890d0e11b453f867508fe0d343548f09156214fc2eb9035104a411429384271bb2047c27b446d80f602d42368aad0afe38f478846879d1202b403d8aa5094a130c25f8ab114fe175c81a8825104641143dc9015155a15fc3438c93155e1ad47ba8a9d200e150c0838c9101d203ac3308648992712942618ab1206a208c3dc8825208a175c25f8a7f0c9a0f6423b8f7f09f6047c64950159d1202b423f83d902ea13ea7bbcdc7084e3b72790c2051e753a26056807b15263a24790857f0dfa3f22790c07b08f61aa42bd8f75155e3f047bb8a889d132a947448a7f0cea2a4c7a480ad00f63c84556857f08b23f242648ab10bae40d44128823208a1ee41fe9015155e3dd47948767200d40563268fff9efe1a427e4ca93155a2a9454483b7093a3dfc7874f219d1202b47908f7709993e3623d86a89eef01ec32e847b0d5215ec7b6c3fd068e1042790c0ad0cf63652744ca931e9202b4084807b154a227c451841d016a2ab42bf8e891d763c4471e81d70a9a049c0918e351afa37640b580e301fe1c743774e8995263d2455280ad00f602d4556857f1e062ac481a84c515120edc646c8210de2193424e86c10b5a16d479040b58cfe01ec23886a9016a1a92056caa5015a3db47c68f77156232340828a7f09723fa46ec8e6b206a0fc47e4842708ea3c22646c0ad1eda) (ReplayFast.packedGroup 6 0x34420c2c18505493e4e0228d110cba198c230d1691f5a346c2308d0c8883011468880471a562edc5da91e3037a009c0c291df08823e4c08151df808a34447c28d0d0cba45a48ef51478246451a8f1c0451a223e1468680451a2207748efcd1b08c30abc66d405380a6015c08f81231a0a34bc8ef84628893011c695805300ae107421d84611a5d110622084490c913e4e03e807b1f2547860ee81bca3bf011c69584e109ae34b41d58d38a3bb05f40cb4fe985423fa28e6c53d1d0214d27acc52103ca3d628c8c5cd04653a5632791909ca319ec8e64cbf997e39441088e948c1303343fa46038c12180c2d551db8c8e126a2bcc207041215e28ecc3f10921434e86988228faf0c1c3eb51d781fa37422bacf73010215d435451d5851e183a8e9c5dd0aca18328e8c67107e2185a8e7d02f0da9185e24e8f9c8c2b185c2cc8614a0fb16fc83e51cd860e1b928e5c66b093a11643608f370d21472614c86790e01112e29386910692115c22551c786c644548e084550a7a30dc0ef8027037147160908104a3871f444074189831210c28e0c3630d0a112a60bc671182d423642b908ca37f154434851bd855614427ccc5051f3146ee19a850ea373208c3dc8690a36f3c7c81a51b5a09220a47e6518fa31e14423a6c0c104f6025c83d874ca367463c34851b19f9a163c16f51af8d261ee43f547d58bbe1f528d6d12f1f9946ae26181a8a35307940cf51a785321c028d2c12f01fa36328d1c61d0c32186c325908920960b0421682c508ae1a928d0c1f305bd467e29f8f1ca33b05f40dc51818ba6199c2a891811f990586323916f02c20bda8c5d18b1049466e3e487e8a33344dc41151978aa214448cad18f0d2515361a3854d082610641c7919387f612028c8c5510a1d463e3e487fe8adf17141cf83a71eb2035c2b8856f010146362a0850ea3171eec2fc51898caa0bf45eb51879fa61b52623c335188d461609c852aa307149478751819fa617da8bfc145169945f63ae81ad0fb21d84161477d8ad61df429e517b8aea00bc04051799f320d928bbc1210d3a1a648bac10322e703ac0748648a2e317bc7ca516f8542081c17b516d86d20c940799157066d45ae29281b0a2d304840ee82daa2cf02fc018804301c61bfa847c59f0749017630285ff0b55016602f805d00b2423c22f5165864a0cda375c5e50dd51c3619b87810e19458e2bf916180f612028afc075090139a67348f0aa2bb17ac1e2515b8c5618e420a51598b320e928abc7810e3545560938480a2a717d478851518d3e15fa7ebc5b11fad453e1b78856a29b0e6c2d5440d881a103c324514b81da19228a4c0e301e5451e21d8102a28b1a7c16d473381ca03ca38cc7330e31450e04280ae8c3f187c31291419f9a44fe7a882dea27b07840cd4fd79fae1b0289dc49d09524372789c03d1e2544e681580610e3e1e2c07f800d069d44de3dc86928b2f12cc2cb51358c9e199c34988050ffa30a478f850f0b063f32311c7010ff90f4631182de879b0f3402d83d0a26719bc7f78fdd0ff144c60fa823e9c2f0df470b512f8f72208a896c225033144ae1dc853ca253047c08251278eae0ad2892c30705e60bd431d85a50dc9448e3858716a243199c36c511f81ce040a88ec62109131634244511b85320b0288cc6db0db2160c30c86c0a20f1ebc3d69049104e441a88bc5cb1e9531ee2ed8c7aa22b179c34283630a69444e1c78580a223063c32b8510a21f0a64842510d8b2a0b9a885c8211e9e202a884c12f220f1b6c36c858f0c460b9a882c2fd0ff5440e2ed86daa20319a484250ff83ea202a87ec0bf013543ee09782e4a1f3063c15950f78b6a16e44f050f58bda0c2c37550f387920f0a878c5eb0dd143be0d69030a1db1b043a586d8a1d7141434286489e93196c7a450e98b22122286fc6550b72437a873c53f0eb943960d68daaa1c719f429e4f359e6a3f6a870cfdd0eb9437e18086c8a1bb1f0c36c50db84120bd286cc53f0a6d435e09782e70b2a40e286ac1f305fe3ef2869c7b90d29434605385cd03f60a0411850cf820e1d9c07482f2a1971c0440750c984d62042860c29d206142ee33d90b78bd61b92381c703085942c60d0853ca15f03f4813509d81fa19e481342e1853a0b82845cf7905c1420e0918104a0f30fc40fa9052a0e707740df507187f6105280ac33d08213fa61038f3a9ddb029c0a44a7f823e0402504c5c70a41226609c8f288d6b106409383870901165e333864d1f39146641086f10d8111f62da86530d81058610483fe814b02940b081a915621ad423e8519014a05840d48ab108fa18c431585971dda29fc1b1901488fb02940b081a91562226423e8a891ece165a23eca09014a05840d48ab108fa165c7f48a7f20db1a141b183fb202b11942254fc1824a020244cc4b709722a2453f86b911313e2e2b586a29e9319f480a447d814a19f423e859782c22a4c2cb8f49151218c424a4f499f82146244cc6851131165e0b086fd15263d24052816103522ac454485e71f1605842cb8a92a087158c2a648998a0a100c1b18899089506a634085e50dc5058625281610352130c25f8ab114fe1464776c6710c960f643319067153a26842da8301031e1b0c40b880f185242fc78f85130daa0cd42c783a1012a08720d4c161035214663308aae83532a4c05281610bce)))) (q (q (q (ReplayFast.packedGroup 6 0x16641cf52cf866a3a52966c5d50bf14b2e2b192c98cfa14da68fcd1f1c4605446de52c78a7e062c28d523f86f248fa962c551257d0d86027836100594b0e0ee81baa58315045be47d18fa21f9a7e1c5a50b4e3f0a95fc54716c94af67d38c3708a93cfe33485d10a8e14a479f8692a57714847ac8196a57307d414e81ad057e08f47d9875ea51b462c94692aa8a2330a43dd8511041e17e295bc53f0bf14ad60a68d20a56716d432985108813102423084968813102424a52b1814e0fb62e683a687d30fb41f452af97ae40f47de52ad8b8207fc11652ab8aa24aa68cc8448a317174c2d784490aa2462a941c5430eb942ce407858f25053ede7db90b2a54f07ec2e085aa883712dc09786db0db2163c2c6862108354a961ec9066a5472f5c3a587dea5431b0c3a59102a53f195c2a89286a27b17348c8913d046146be8d785f8a53b154494d47d38b5e15043e9928ea5374a1c94cd12f08914a5e18081f104e21b0c79187418e82206a94ad02f1f994a4e2d886550cce11242a888251046208461487b90de2144434982ab17ad4a468c4903d22094a3e2a0875ca3430a6c17d91a0a51b09ac1628318a50f0b2c3368692a413044c904517b8ae645ea2b7c65b0add00060218000889f13fc2274c8f8c8e323a28cc5b10a3149462d892868007011c001477d8c761df22a6c6630a9942b602790ac9e4f1acc79351b58ce646d28e7c667239d110625c925080af110402b4f1989723c628b3c10d22cd458e1c79162a2fb19dc8be461f8b16187a803c663200d02d603e80b4845f166c11747438baa1d0a944c5e525114a2e2e98ff8a4e30dec938515f83ce457a93bc11301e545ae0e5916aa2a307ac8a84c5589621f7a280c66918a905ee280817aa4cb079493b5235871a499290ec127243945160f59144a3df077c91a50a18d0642823c6c59b0f193a562d78e948467166c1195143816e450a896c1e12259410e32d9042a1ef16c487b4f6d8cc63db2401c66f10051fe633787f88fe3076c3f84fbb8d663eea8cec0cb23dd1bae0ec919c80a70104029459d8d021baa06cc59d01b11d2601d8748a36b46d47de52898d02473228cc5191ff14a1e8178ff8a50b412440d86c4a5073d8416f481383fe0c1c40952818b0616248a0505b83ce416a93fc5e90a7149f60f08196a27307a42c0471f8cc6147a29dc6850a75000689c800300021c7c07f527b8cb6146a93cc5ef078549de28b819aa4eb039408b80f2a4e7047442b5271823a1a3c231526f819e1fd2383c70702d949b67e48576a4d7049c06d8f129edf07a47b75269812616aa933c0dd03d2182c14a52658c161e5a931c5e124c316fc2d5525f826a04c47ec525d8b7e207492dc24924b3033c38952578c6218e4352515f83c608aa2dec5bd1e65099e03c915e84bf099c2d2825ea4ab175411f525390521b6a928cf190e52493e4148f70a49312e4924524da036492e7a084e8a4931f7c78c8727104d491e2df81e90c163c4c1cf52458b6246228e7c64d239d490e0fa8f5ea293042c8a4524181c203ca91fc6fb0ab9452e907836481df03bc8a5462d8b8a18b291ec03706e240aa918c38101011c363869230846b0e342e386050b0108ae115859f046948ee02386fea4731e0c1a75237824e48028a2c129228948d629781bca4670c941a7523181860262917c087013148b634184cb0dcd48ae1b5834ea45307ac040522781e61c5c3859225810a02dc04c52238ada16ec307522182523e5a90fc72b02d948761c584f10901486e023914ea433005400e8080a42f060415252158026006c04052138cfe19f41b252119c2e483e2f38536a41b044c399520b88724812904c03302da1cac3969095000f215c00380f2a3bb07648ee46ff80661bfa903c033022e0ddc37f52058246447a901c3fb08a9480601c80d301011cd61b48325069e0cdc39a8784a3ff0f041df915923df17bc8f750f58c9a2f5a850c4cb21e90eee2dd90a084ab0eec2d54249849209542d551fd81ca45b28fdc07b00fa14bc2bf51f981ca425e08b80f3212e117a8fbc0e7186d1e261fd84690cba105a001c7892056000c1a751f58b7e0e9a7b7c0dd1edd1f4e28887c90fa547ce0478fd88467169c1194c1b977e306c62482b1178508ce1198bc5046147a63178f4a9ae347a46b88c24a3e3032c8f7c08b016547b601d8039046547ae0438096978b140c284913c977f47ac5e282ab177d47ae15682af183947a60e881cb1829479e6158c43038e30ca615c1d5039630aa63ec38118f9479630588a2a3c708ec5d951818b5e46028efc5030a1214ca5a1d1df168615445a651df8a86151c5a251778b2a123a8b4c5030a1207940cd5147894e0fc4245478d80da01dc06b80dd045d1bee3c686fa98fb1414283843506c91e0663e8c7909c2304219dc0610f020cea7c9c5030a0a01ac034857a8f8b41647ec453383c6066a296c1130396459a230c137026600b2224c5d30cce3f32220c4b309522aea02bcab9095a2b12029c04300a633b202ac52d08bd014e5db8bb5008e01146958d11088214bc2998f9300a61a84351843b22ed014e5da8bb7008a34440238d2b088214cc7c9917300a6451c697405388c2142c0228d1122d2346c5da8bb7008e34ac22085331f2645cc2978d3b0a46015c02a868f0aba1f143d1844900a6040a230c04508c2) (ReplayFast.packedGroup 6 0x1acc84283f907ee004416592870e764bec15f855b03614a9e022804305851e2e1388a4e86a31e2c1a84fe38cc6106420a83451fc54a161dd92850b62112441086f123114a161dd92a502e63cac7ab844910423d3c14e82e703e63d9c4e8510d86de4232885d10d09210eee1dd87f385fa4e4a25dc6b91eb63ca40998fd8884307d49c843bb9e560a741dd8b551ece2ce40b9842114ba4eac4108f4f274a43444f944219eae490a1ddcf2b09761fcc210910b07751fce79584bb07760a744ed81f30fe5442e09792428fe7442c24186d3250a413225dc3bb09061b4c16e84bb05121fca811c53f0a6d12ee25d81731e561b4c16e938110423d3c811830d267d408e14e90ff132512ee14e93ac87773cac9d183bb164e19b44ed83fd276210868688a4487773cac33684210a0616ec1dd8823211212ec9db89d0897705cc79586d30cda0a7416e86b926fe0b1416084bb273a4cfc953830c897712ec81144219e5619b414e86b302e64ee441190890f723d9c59689d109fa193c147908506420b1415f82c10a021a5434981a11666108429f92e116050eee2dd8fcd07760a2483453a383e63cac33693a327222c9a9d1c1f3053a05cc9dc88211e9e4e8a9dcc173270341342529380a76f0a3c83453b5851e4d021ddc3bb1ab54ece1bd845ea76307d49ad53af853a07cc40553ad83e6202c8248829275712dc82653a989624132646c651250d0c9e35981f30b661f2a166c449104a30a4411866d053a1acc27e864f23164aac8c08e95210a032416782cd07960c9c64651bf8c9e46fa9d3c38708314e960f993a39eae0b9a3f9c17307c61fcc27d847326fe04a42f0831d20d21854186859f03d64164040933b0162009c93c91ef04c54e868d089d0a73f0a741738fbb03e6264a9cec0fd13894e6e07e8b02a7330cd420c441b83f608b2171c41b05c54e5e25c8b0288374124414841a877715841dd5395a09220a43b787ad07e212cc36a858d09214e4e336864d26f14e461fe935aa71f402434a538d86c611529bcc29d25022f5c9bc937aa7170fac27d538983f6098a29bc6850bd214da9c3c07700ea0b6a9c2c1730639087e10f82270b554e0e1908fab06354e061f584f8a6ff0c8418d82890619490e2ed9242a0db12fc83644f58d2217dc22b84f4a6fb1bc487b52f782724bda88dc2cb22354dee9409294a6f3203c2c78f611f794dde2a381ad0e854dd607e8dcea6e707c41388218a5cb1a14972532b853a0b9a92ec5e124b945de342932a891f0a74358812f0f56123c8bb52d989924b6499053418bba4d028cdc551233549462e992508817041c3b3840aa6e307f4932536f8eae0aca9b6c6c3135909962f68264a6d716c436053698d2e0f6c93783c2a6cf01d414a5365851e2042865c4fd219611f29b1c35d06654d8601e8039074d449e8938814a6874d0c224535b853a125479484a502564d6c36c51b583e646d29afc1ad0ed6422415f50e9902a203c842900321d14d762a3907f9f7641fc3ae535986024a529a0c5bb268114662e985188807100c262935913d145de8bb82e6a36715448d98e94a6b73d4417353598d0a0d8c8e091f708a906fe0ef81bea6af06b429453558b2a16447b5880a8f570a7409787aaa6a7199c80d535185121a5a9a7c36308994d362828577192145062ed81f522814d2e3c883cea6930b949a3cf610f8d4d1609786b321fe1eac3b592f109214d0e4108f4f23414d062b0860ea67f0a3c18e4fed8bb6473a511c4b91445311e2eb8fec8fef0e9c62387f69f633ec47e647fb85fa1fea99ec5b925214cee0a18149011a04ea99cc1db052943de87b86c0a66f3b4476b868f1d554cd606887f4a667131c3ea5331827227a2373c4c90dcd4cbe1b18685265b179c8e6532b86c64732994c5db25294c9e2b09114a20f04bc25b910709152bf625c8afc8c3f1abc30f46258d663d3c31253258bb63f32991cf1f089146c67178dcf0296380a314c5d30b624a5230fc61f0c52421482488232361187e2c9861ea50b39c45ae47fba50a1fea807c5e3201d4a9e2f192a6a4bb497434b53178b7e00f401c9316a64313246f8531f9daa34840ae8dbe8c4b189484c531da63613248f8881ca63716fc1ed83a4a633028c04f80b307854c5e1ed83a2a62b07ec802531387b6419a988c16702810c2e1858f20a34f19b48d3530f8bca14d2986c03d00761482985c53f2229102e2058f28a20313fc88046258b26189416f44f5879213d2984c379079d4c1e4f3854113dd4c161af93038cfa14d2120c04500820902698c1571a614c06026804f0a794b7e2e892dea5ff06b43f252fd9c2e0efa294c5d10a8e19a429452fb8a8e19a434952f99422445450c52ef89fe4bba97bc4bd092d423e053908f20094bd62f783bea5e701f403d8580a3373a548cd85f684bf077412f448f8ed6123c978c59121094bbe33a9084a1b33ecc3dd823d0bf2068486c52ed8bca1a0429b52eb8bd6476a3d5c6b30f561ebc84290490b260b9a974c4c30dcd340e7198d0302ba3662973c03b007208aa972c1a10a6d4b8e077813aa21f19b488752e18d0a210279fc1ad1e7d4b7e2a385f8a3b70f641e245798af2476c17b52dd96fe2da42a18b74a5b715445bc52d98c72126a96bc39d0b554b560b38148a32f16bc8cb52d38b5e154474a919b0bf11c0638087c6a5a3)) (q (ReplayFast.packedGroup 6 0x2bbe357829d1ed63ef2576d0d113852bae2e986da95d307c456fc27124a92af619f8abc95ab1cfc52d4ac983e60bfc95747038d660a7407e86790e051da607e8768957b4c8459247f78a821fda537c67326f12866264849a9363178c8e848d18bce471a303c6070b55233e2df900e8a5316c429491c30d812336333919926a5232e2a3854116d9227e23a88078cba1a922abc3bf098f0e041b2447f8cfe1a9a09bc89f15924ec456a88cf119604dc32586630cba198456f8aeb15da16d437e84a5098e2bbc3338f2f157a116440392b11362063c36183012542205c40a91cf185242fc3dc858f0ba6444410e8695042e155c06082d308fd201e9d88ad5026e1974575889f15923cbc55e8459098e2bbc333852b0cc62b7c325862f0d7223344688335067a385c8d9846115d2498c98d83db0bc2080c98c44c7913e2b2409b86fd094a198457693b115aa1974575864b098e2af422c866b14321ffc40386f10de61b0c4d89067014e0f2496a84e894331a541658a6e826f227c56483fd119a234450c89b1026e07f479484611e8b0cf49584137943226c444f8ac90d72233446886fd0a56419c2e68133026e3f649434a1994322ba42d98f2b15da227c56483fd0caa1b0c40b8c291e8a106250cc89f15921ae446688d10a5604cc09b8fd91432498a802c28f2009286644f8ac90a5623344688a19256207f419e84609433227c56485bd15da4b8c57790330dfa129450c92a113614b8e44f8ac9263a40ce44f8ac9119a23442f183fd0a5604cc09b8fd923a2080c819846088ff11fc0e981d50d2549a693492e2a77b448c8a4489fa7622b542558f2b15da1274786889f09962af49de8dd51dbe2af49d88ad50dbe47140828d9502462bac9dfc4591e0d227e9d88ad51e562bb424e93bf1c6212ac786848315de13349e18d35029a1f0e3e18fdb22761b6c3d686190b06227a9e1c41d07720ecc77a8eff06d613841aa8f070f0a10e484a8dd5229235ea9dfd3b115aa12ac7958aed093a3c3424193bf15de133476f83110626357434b8aeb15d24f06326866721db16c487653bf82de29bc7818abd020a03f46ea53bd81fa29ba9dcc0e726754ede047813aa7634ec49db8aef275612949dd8abd0ce24ee436c53bb897e4eaa9dcd3ab094a208c8258173276e2bbc33883d909f6115c8578a6ea76f130c9d54f45866a0d1c7a28adea4530e3491453b19ece2b229d6cd3902a237629d5c17320154ea625693a58ce2406a9d1c47509f53fc6331867f08d23fc29c0c5bb068e4e029d0c49d08f90fde10183f6a73f0e344515393899a0efa9c8c1db030609140dc538f870e00f402480cf20b54e3615182f8a7030f6c1cf536fa1be0c040c7936f1029407e1ed85e1203d3d6e1028f5aa5674acc851847ca69b038c37f52618a064d32807c6bb201d3e5635c8f94a3a31ae4930515189524742623c66f188d44462db91108a670e3c8a84181830214ca9afc2810641106e140841aa6b701dc2c047cd8b6e44440c787cca64b16fc307530f82261bfa946c54316d544c614e935f0fa9442e2e58f32a1731a04987502385f627ea805c3d909f13d4e26484949ab7053489847ed9fc21fb2425c29d02960b9a2e1c5c326191fde2e885f68fe711f48e192828deb1bd412147d5853a42e2311c4bf201514de27e8623237d130626087d48a031a149c64487834214da166cf4f1fc2442a008cf2b0022133c3f982cd0fee0a744108f4f0a0207cc16684870fe63cac40588211e9e4e823e2c5e1078514064108f4f059a121c3f98f2b13a21404097939e8a03121c3f98f2b059a2744411866d053a1acc3e289e509fa193c84283f1138a0b2c32787b9211219b428082bf0d2627b40d090228f8b208c3dc8f1d084314fc64642cd8cda0b340f99390859b1fcc7958487059a19b42108992859b00449d486b3053a208c6ad84fd0cda193c84283ef21124a9c35c82cd0bc60a24794935b262e04dc09981ef0f8a4982166c3ef090e1fcc0088f2b0cda4d6c0f9884b059a27ca6adc6b9090e1fcc795866d0d124e440f781f313ca140c2e2862d1eda3c742d581e5071e178c2f4857e8b0b174c2fb44878ca2121c3f980111e5619b48688d5b0b0a3d4a943c3b10b553d4e79587f30cda00446ad88230f724a1c29f9089053a0b2c15f81a10d2a116421082cb149e28ac94f85011ea5356e7e6904d264a356c25684031455161624388230cda0b2c1fe86630b09121e32884869ea729749708a568fef39c482645858f724e3a243c48721a21b4c16e830d1dbd121e05384870b9a3d4a243c66d1e5600443f990d1270220847a78823053a1acc3fb85890b0a0b9c8428487165a07dc9898b388fef19b479580110fe643449c08825185220842e680a7251a2cb40fb87f716714e068269325095228e2946cf4f21a24c4c3f98f2b0cda0a7436982dd21fe0c3452e928d149d4dfe308839f237714fc8dd533f9e5e120281dc7b90823198c78e83470a7e40ec208528589521274876473b8256164e053814687ef1ae47ad43bb868e4ac20fbc44910461ee48c084db237d004679583bb0892208c41087b90de20044328929f250e14fc9228f1d16910046942812f254a0a741dd844910423d3c1738589250a1bc48c48651053a11244108f4f05ce07cc795884b03ee07e42c992430cda208c84492a70f72) (ReplayFast.packedGroup 6 0x4b62090c121223d09be8268aac847f08fc3308b5f047f01842558b7f04de27c411f8b8100c2127452188210de211f41dd8b66847f0d4417e823e86a30d4411fcaf103fe0c1c79d8645047d0d46030849d053604bc845426f96fe018424e830104de124432a8061093a437c1a888148923018424e90df101e3d84801830104de16347938af1060e12422c6cf61200648b41838f2715e1124658a83f1091604ac55690cf0da10d463588ad50d061a045568b1516e60a641f892ee84df2e04521874b0d8908fe2f58f9a80c3018455641a385fa0b8a030c24300c22c540b9824303131194311406184863d9c59b806114b60624095812f20222bc20c4c0fd04863d9c59b83f1168e12dc0c481650f5e1ca42c6924e8313090c7b38b3707e22d1c25b80a9031212443d68827148506260308a5b0bde03f41218f67166e0fc45a38673096e16347b8882307b2412c0c4406181fa090c7b38b3707e22d1c33984b712c6257c2ed86d910462084413904b1fc21c9c857843106da2d3c0d681a3047e110424881650172046c1c8835100c108fe1218f67166e2d1c25b867307e203f436c8823209610c41a48b4f035a2dcc2f381a10a7a18ec0d190af06da209c39388251f66176c4b1895f025604bc578875313e207c45a980a902c608fc08d826f21192d4e12183d907852d3e5a3867304863d9c59b84b70db2208c84480fd05320b0a5a3c2431ece2cdc5c08b4715e204bc556829d09863c0c8d58fb5162a2dcc52d83f1096a06b4166875b21812d1e5c08243164b0c1c584c4c321e10cae2ec832a95b3079c14a4ac98b724d62362c6550d892af605987f521b51b4658a80fd1b0a04bc5788f3113e236ec368830116fd2a562f583c694871f7c55649d989660fc49ca82cd05ce24ce410858f0da924be7f78fdd1005187e30e8bd68abf0ff47a942438c3e2c941218ad90abe2d648858f7513b22d1c2db86572342063c3b68c290a260cd43308c748abf157c30f892f164924c631c84930dc524be7a98639157924b62dc8ac88c3f187c98548418ed643ea30fc84121a2187c521484184862b64097824315b22a5414e89d90b720bfc0f982e52092206c42046f78dee0b923f0c5050a0615f230fc24315b244143b69045152a4a442d685b116a60a3c80285a50c3e183c8738b4e8fab0284115461f8b6a16e45a393b513b1157e2af85b913b216d45a385ad1ea9157e1218ad905fa1f845a98b5b04862b643ea858f0bae4a045a78a95053a19cc7de861f2092194c40d8829168e3d34993855e8fab2d6c420880f1e3e1f547e648418486462456c46d78dae210430e913e90833f3430c86d68fc32d6c54a85d304862b643398fcd10421bc492247d58ce62a5237dc5b117ad157e25c8b0886571f540d690a9047909b60fd8f98848724cc49787e113b240bc808916f14862a541218b5b060e3c6c5ac8e4f27920c046a04243a05e40445218a950abe2d3c0d684ff0ce6176c35787e113b207c4498892d05321bec325937b104a208c7d9904521124214121823d0eba311c16182bf20620cac055826d06de043c7be46fba05e2a5414c90111486157c5a781ad22de070433985db0fc227640f8884121120b0c9bd88251f66090c3f2815716a61bec6f44841a05e404452185db10464dea37dc6cb06022d622b0c1e50331157e81790111486176c9bd88251852208c3f089d90ac22d1c27e8a950ce61abc499892f0532195c88890850a7e157c907868516120fc43678b248abf15845a386570fc227642db902f2022290c2ed937b104a30a40c7851322220dd454a8299104642247d985230ce645bc498892d034206e47d887e505860afc0e180ab0abe043c37d4561a05e404452185db26f620948bb856104d64d022b0c5bb0ac23ecc85f87e113b240bc8088a4303e208f40d088410c561b2c28d8b59031616e41808216a2ef40bc54a82992022290c2ed937b1046422441287bb1f66142c29186730fc227640f8916f126224b45a985b304e21f9411f81a30156179c8bb8b0901fa0b0416485fb247e17e29e4d16f05e60bd4319863b0546167c2d2820925764734197802c9f6340bc54a86732022290c2ed87e113b207c40d08fb0a6f740bc54a8f71097212dc58489e9164940be81781391649411e6df81511a4135065a781c11a8140be8178b5b1e362d641838933125e04c409a8fe9005a3fa4499892f07fe0cf420c86631c9d40be25b8f2b0fc227645ac85b90602195481790469c9f2d1c7f487e113b20674180818f1c9d4c2e7958b58a08f1f7c54a47e18fc20eec5a34f998bda411a3f0c5cd03fe1f840c586570d764d948688a9516a6290c3e98f99169d1dc6046802c8e87068498587428c43189c310877117a54a06313861b0b1e160c37b82dea1674a049bd90b317ad4f1e183922ca78b346c6dc81511c3d4f0e09790fb0c4e122a9d8c3f1025e12423d7c7af09214de617f87ef263340f479247af8f5e1ca40b252e3901e3c926d3c66b1b4d112e334844aa3ab16fc1cf50f58b82475279bcf3721e94a663339298a52b0bfc94a52d5959e00445465299a53246fa10ec21d0182085a557caaf00222bca92ac457079213ea8e3c30d0639470e3a8827aa3331164217512f8cce4d4c89791bea067445409b500f8962440a7b5c74b0db50f4636d86d90b1e0f42453c307114d))) (q (q (ReplayFast.packedGroup 6 0x2d4a017c7590f020b142d386450a0a09ac1878f3b005e2ddc5588af50cee176495c402f83ce31cc09482db0c8a169c1878f3b04d618bc2cd8f4b0aea0b142d085030c1a0a3c149802f0716415c82f898110a60c047b247598f02259432285a7061e3cec0f3826b0c5e166c7a58c7302520b142818bc50f9a0b6c5b38b6b14be2bd414082fd0eb227d25b3c62f0b363d2c63985750b4218346348293005e0e2c4408f7292cb1e04317859b1e9615d42d085a70a0614243078c471f42297c16b8d8503362bd411682fd16a630723c0c62f0b363d2c2d385030a1217c45b382d7033625946a08d850f0208b46198b6e8f0318bc2cd8f4b0f020a047c9496596ce142428182d7033618bc2cd8f4b0f02169c322850518760c3c79d8c5f05fa25945734f939ea6317a61dc5a70b3608b45b78f93060230ea7d0c78117053e4e1388b6e9a83140c2828a5914be15045284c738aea18dc31786a11a8231ca6c2c6451cd535062ba901e98e7311c6484c67981a2f345ce916717d1309e6138c08988f2d9c281850500c24a345bb4c279806149460748a3914632425c0c5050a124782451cc350a4a31ca3c6c8b712ba06b444047818a0614146a045758aea45a428185050f02228c7c985a70b3618bc7a5822d17021e3462f4b5396a62daa3c6c5030f192e060398b4f8b4e19146c245758f023e84281850511460e342ba869f062a13ea3e6c50314ca2bec1408c468f033e842cd862f0f022e043e682d905262d3a3e6c5a120dd1e062ba859b20d115d63e685030f022d2c2ba853f0b4e166c187830522d22b741168f7d13b91f362d085750b4e141428481eb037a09843c08a990a062d2c29f82c50c8a166c31782811e963cec4ee82990cae2d747a987cc9703140c2828b808f031e042ba4b81871a47923c0cfa10d3e141428481eb037a16842d385030b3618bc16c8b81061e0c4482c82631e961e04068838d22f6228a5c0c5050a1207ac0de85a10b4e140c1308b8105124e7a2bac57518cd2d3e7a5917a8aeb14fc16285a70a06166c317830f22d23d2c1168b4f0aea2d2c54c8b5d13ba0a6432b83010f9915d67d0916906220b6434f85050a1207ac0de85031f621e0461a8c27071a06b44518a5110fe15d27d8c5031546169c2cd830f22d208b4613818f134d2d3e281850516ca2d3c4f74b819f4245a434f85a70c8a140c2cd862f0f020c547a58f3b045a317c3c6cb81184d15d6440818f0aea1e344ca4fa18a0a07ac281857d1f3301f416d4f7da2224d1c8d04f658eb223823f0c1e90fc13d56281850916b12e065c08f53860242427a8c5030a0a07ac1c4857c9e6f21fc440925e85070a0c4284f3184620662793cf370d25058e11d81629e37077c0dd4f15902a1b0a77fc36b0dfd30ce2818eff15f62e046194eff8a061b0c180880f183a3d840c791a115cd393e282850708760d926f4c301214d361692f82f69a834b045b84c47970227ec619c2fb18392e065b8818f13f52dfe14d82fd05652dee6138c4504222e825b9c1df04712d9e2828b6696df140c282930696cf2d9c2a8854116f52d9e2818505257e2dba5adc5f518892d660f0819896a7063c4fa4b4f831e309a3acc29b0cae07cc0c78f230eb20aca5a3c00924ed2cde2a19260962b1a941c78e7e95e3039c8f94ad5a3c630ca556c299057d296e1c687e094870e2c82e49f1a26e205226cce311dfe1364786495f9c623c1c2708efe8fc7137c26e8efa8b2f11a4350450f87e2165a244c50f118a1224027804907b20f02287c50f1e562372287c50f117e122437e450f8912013c024850f09522a54470450f893a1224027804908ae0f041e483c709c617ac2f387bd13e22382244c45712be23143f188dd0a1e122445f47c1a06a04da244c49d094a013c02487c911aa16c452d83c30792138c3e087bf0f763f8437886c10c3612245214a5b893a12942cc85eb0bce0ec44708137206a2084378847d201a2322287c7e311ba129426284c91176238433887c911aa16c480d85d3104a20843dd8a430b32179c1d8839f026e0d1c46485410a1d290e3e488d5009e013402483c3079217dc29f8f1d0a72259446449f1a36e04da3f1c7e312be01ac033865909011f8e2de88d51eea2324252845709962384897846911b11f262f0804f00923c52287c5b50ca61f243f1850e92cb150409b49638bca1a04980495f89da13ac00e801b097a04ec23a895f026e0124034806b11b241bc2f088d50afe151c4b0d0cd1c6d257e02780491263179c1e147538612130c7d045658aca4c0a3a5c1dd037109be3a993310e961d4c1378931097212c45834931a5ee1d4a137c4a512e225bc13747af8c764af23b4c3d907411d4e3a58af51e5e12e455f474b8e961d4c56b84af1e5e2afa3a9c5eb25b224c47b2474b860e129487846d184921c4a362c6d91ea22f4a211c423084e37622c6c04f246115e62cf936086a30cf49b1406180c22bc411f8b3712ca258480c426f827215e2030c23f166e3cbc1378b7f00c220847a7823f166e0ff479985cb1e5227c409581f305ce0a74556426f80c2208437882fd047e2cdc792900716cd01861a88b8100c22c54256826e89230a743b44351847e2cdc1a88a5b09923e841a8830914b50d4678183510ed6422411f8b37162a4c843408aad16e606b48604351955a08fc59b8fbb0256) (ReplayFast.packedGroup 6 0x183c636852d16de2fe2307c78d12ca2d1c2cd83a5070e0ebc63e8e4f175e32040ae8be68a5b02bc3c68965168e18bc5cd80bf070e166c1d2860b19062d6c089803306de14b45d792250e1241ec90d860f03ae30c45c08c508a5b1e344b283870b362d1c1d2860b0c5e320c5cd8b5b015e00f402481db15e230c42968be68c5f1e344b283870b362d1c1d2860b015e059c01e84d50fe201241d781db178a35c431783b315e23224637836f18cd18be3c68965070e166c5a383a50c161fc40ed8bc51ae20ebc05784d516b6044c1d98c8917f62e7463780bf06de18ba3f8cb650fe22d9a5b9c0bf16df48345b5d123245d2d9e5a39311015d2d9605784d516b61e344b28b47070e16845d88b9d244a1c241e387151c9e45245f447f196b61e344b283870b362d1c1d2860b01ba02bc01e8c7d24161fc45c38bb3175a2e941b7916703ae072c5d5922117511fc65ad80af0172044c019878d12ca0e1c2cd8b47074a182c282850902a22e2c0788beb17c248943f8907b0c1e2f625adc59b12ca2d1c1d280af179613545e683b3174605440a68bb924162eea5a3c0d50f1a0e644b28387007a16845a3938f20d6416a5a9cad522912d1e2848503225a306a59bc36b20552cd61b7902a962b09440594ad5a12a487a55ac15117451f86281850923ce44b46b846458b4e140c2cd85091e6230621a9c0cf06a5190e5a380988c6f039437f462f81ca48ea283c1eb1e2512ee1bb83cf20c6117a22ac0c5017e2e52078cbeb06de2f8a057c0af01e230421dfcb5b192103c63c6803d12ca0e1c25d80f101b60efc31b862f0d463dcc0248bb4877f03c41cc803d0c6e190c90e8bb5075e0ecc024845515e2051a078c4bb070e00f42d0859b0a0a0e943f080f109da119497e40f18b42190c32285090a0e45545da8049011600b409e80f11c9e10e41df47e18b360e940698387007a18dc2d085050c5e11a43518e17078601247b944bb870e00f42d086430b4e166c2828ab50fc20e9423a846901a6385c1e18049011602cc25d8f7b27252ad63c083870a0614141ed857b03ca306a3f0c5a10a06166c28285770fc2184a3a6c5d50b5e466a0ddc1c7042608ec3a640af8f1a190c31780af156a30241be81bb075630340ae8bd51c9e10520ddc0a903752ad63c68ab515aa2f246318311189a0ab462c4ad5870a0eac321862f082a393c5f6815d19152ad605485a1078606ee2d086430c5e0f1463e8414815f1e3455a80af162a06ec1a48b34837706ec56a8b370626311259bcc3d178e312c5e282af183d2b5618a8311187906ee59b92250e0a1c3c8a1823720f602dc018804101521414284823b16a62b540dd81dd03b2314c61282af179d2d4e1cc83490c861414284862f06de075437c8b531686045420a814716ca2f649618bdc96cb168490583c696a7141428481c117812d3e08f863c9687042c9a64b3787322e8259ac0a916692c5628183490152190c2d3859b0a1218bc58a8b350732105411887810ac2306a59ac5a107852c561c485a10786182e28185050c151dde1b69272815f140c2828c0b070a0e645c78031010a02dc04c87090e0a1c3c05782370eee2dcc601823b180a182e3058e7e8eef1c543bb8041181e0dbc5de914917aa2c54603811503ae215a58acb81181e0dbc1a48c2706aa10748e24ab5869202a42d090f2956332445ad8c7894b7047c88f42398096039c11c49658c8618bc20a47398e72090a4adc90d124e12744ac47718716120239cc5030a0a2d0a0d7c10f057a06bc16a87390ec908e6284850700721dc20edc1db049a08e245bc1d524350d4e12887f4801f45ac292800f06a51e36321862f08311e060f5869f14b5183e02281cb0df106be0e482bd035d08ce32b865513c908b62a1854100c106662fc8fd50df500be11981990c1e18dc317802f0d461a941c788b70a062a8c2d3859b0a0a3d2c1908ab7024e1e04116857a8f0316842cd861301b645ea307c1990a0608cc55185a10b4e166c3178f4b156e1e04307861314b608b60f2822d1bd2269a0ccc233005e18dc28185090c5e1e3435186a703d20a3c0cc8c1a8f1b18bc2cd8f4b156e317c3c0828f0602269a3c0c5051556140c5518b3715691a9e31b85030a0a18bc58a86a28c1b16c42da8b6a8aeb04bc255849d211508ce3c68233005e31242ba860d216a2d3a306c02f0a0a18346168f85183518360178c490596140c28482bd17be1834080807b03362efa306c02f189218dc28185050a12141c31780e7177e2fcc8b4819b18b601fc2928c5906ca393c4f486a7167e04bc57c4575809601343c042338aea18344ad80a70465256e2d386450f9a39ac79b82f68f9b3d4c8118afa8f1b14143068b7d0aea29643c687cd0a0a27bc2818b650a12067485347cd8a0a00bc62486451cd604dc4ad895d0b42169c281859b0a12141c140822d04623e146168263057a022c5ef802d01ce2fcc0cd812f00f62cd44f481048f1b14143228e6b05fa04da306c59b23d115d62828509046e070461a8575035a14144ad82370f1a2d3a2bac60d0a0a142411b81c10aea30d23c0cbdf057a30b2306c59b0a0a18bc30681ad1e96317c17e8b7c8eb30c3418c460d8a0a142411b81c1186915d609b81ad144100be2ba8c91170215d42d085a70a06166c28287810eb200bc3078b77156206b48ef8c15045a)) (q (ReplayFast.packedGroup 6 0x1cc31685811cbe35fc795802f0cce0ea44b489410b6a0a0a1d4c03b1cbe35fc795860b07aa0ea2305c02f0cce16c414143a980de01c416d8ebc8507193415882af1e4d00be01d807100e6190c305897b005e25bc141862d129a160432783a91e5625fc6bf8e5f05620abc4f88f248ed300e401e87688af301bc01e80730f190ea6321860b12f619b445a428380de01b401d803d00e201cc29f85510e3e417a017c6430bc61e3c330897f050600bc2bc83a91236127449c478f8c1601bc01e8073082610641d491928f1b104c8c984188507190c305897b0f1a25343278283116a0a64165936e8f1b00ec01e86630b7614822bcc57923a11e06037803d00e64cfc2094739807200f42e483a68e0f13f4843460b99b2190c3058f2b12fe190c01e878911fe24e4257801500de040c48d84cd093a475c45a46c78426390a322c06f007a01cc31586448cbf16c436346458c721a0c24084168c87184439f4595a07216549e1462f82b6055c6cb46139a02056466f4611807a183e31586390831182e01e865d18e9170e19f88c28b43196c504456182323592296c4c902751426463823911b5141644a8239115d115632691ca87ab22bc1658974878b05cc0a443bf85024b9a13dc5b11fe508e632f85c283b7033c99c40f1847609ea057c5b92529020e2a885d30b6a199c80d8825239e233461491bc801319cc14e89d8800f0e3430540058f1a02bc002800708aa0e640784007990a02bc4b28083000e2f4400284d5047200245d08b7303b6070c0ea81d10c8908e60418bd112ca02bc11c8b73173a31f45cc4239815e020c2cd83a515e205443c68965070e08e46378e4f17d108e663e8be324162fd2004c0af000e13544b2808300122f440898033008e1be41b78ba116e6076e0ed87090e2a45246458bed24162ffa0edc0af0b360e940038ba109aa00142818509244a43f410681db0ac22dea0edcbb307663222041cc850f1a0e6400380af09be31e2004c78d17a202bc84a920d000e020c8a480090732076c11c8be509be2f9a0edc007015e2fdc26f8bf88013001c4b280af17362e345c584d524162e72003c0af17a2044c01980050f1a001c1cc8455077e00240ed872b0e5a020c5ca88b71731076e057878d000e0e64002845503b500261df80070f1a25942828008877f02bc3c680070732001422a8bd102260f141df921f015e001422a8bd101062e5c157916917210efe057878d000e0e64002845517a2044c1df43c5815e1e344b280070732001422a8bd102261e041dfcb9f243e020e83d90950c85001e002859b074a03c42968007010631dc62183bf03a6314a041c007000a020c1ea81d703aa30e2041c37906de0f14635872d009e020a1eac0f117a2482405740078b3614b407883a50c1e168400383bf87aa011c1b583be8b4300142828509038606f48f343bf815e2f44089863716862ff411c8bea800f183c1df836b008e2594094859b000a14b4078878d074a02bc5e88113070e00f40518f970fc218dc5a1800717e208e45ed43bf8c1e0efc4b281290b42166c002852d0c2203c43c683a5015e2f440898387007a14141ea80a31f2e1ce4615800708ca385c61f43d58f1a25941c380af18e231f47278706800f00cc1bc85f507aa1e3c38a80068c1f0efc4b281290b42166c002852d0c221e341d28387007a14146208c7703aa028c7cb8c2f008a183c1b78c6b1c2e119439c460f815e03c42cd83a517a2044c31b8b4317ee08e45f243bf98f214143c6896508d2385c2cd847502521684002852d0c220e941c3803d077e2d340518f97114514b64b2878d0a5a1a7c7a8452d81e21e344b283870a06141430785770af611a40e181e51c2e184c0578bd124120dac296461397a2313c1578c228c1f00142d0859b0c2514b65e88c21055e31321e2c0f1015e076e5e8811302d903c600280af018e031462040838e2a166c3c68965074a02bc5e88113007a168463e83c5011649047ec40058f1a25941c3803d0b362d1c1d280dd0c1600145e78083179203c40eb81cb178648845e04083968e00142cd83a5015e0ebc55a808281e302bc002878d12ca03c45e18119168e2e2405f8031070e166c1d2860b179e14b4023910c81e302bc5a3878d12ca00145c480bf00620e1c2cd83a50c162f3c06e803d271e416c5d1804b007e013c9128bb917921c24086914e800b1e344b28b47015e001405f80b9170e4e3c5e28b97055e2e42002c0050c1e02ba041c52d0f1a25941c3859b168e0e9430585051c2e393c1ed83d908d21ce45f540058a5a166c3c68965168e0e9428287f10c5e00145cc80099c2e0f6c1ec84690e7100163f8862f03b602bc089878d12ca0e1c2cd8b47074a182c01e8b73244a0264041800500121bfc578815301e2012c7278fd901ce2fd2078c0f1075e2e92578c96515e22eb463e8bb095e30ebc1d98c6e8fe31e344b283870b362d1c1d2860b015e00f45cf8b73244a2ff45d9804907662bc4383cc8902a62faa317c047015e044c2cd878d12ca2d1c1d280dd070e00f41b781db16861bfc004809917162f140258b9120b60abc5cb41db8b361e344b28b47074a03741c3803d03ae07440e581db172e48845c941db8f1a25941c3859b168e0e9430580af244a43f41068f551ae2076c5d3460f82261c1c296cb47015e2d6c3178b9b017e) (q (ReplayFast.packedGroup 6 0x196442442398aaa4c5c28283bf0472063c3c445099c8e148465c450580da4c5c0178071052a00ec7238d6305623a6211cc06d005e01c414a82390076250441e82711c8e213474c4277877e08e498b8555005e01bc0368039007601c4344850505b609dc14a8509128220f413882cb1d1638fc10a8cb28a134c5c3278509253a01c4037868905b600e401d8845031e0b2c7248213195114260369317005e01c414a85551ff6208c3dc806f0d120b6c333918b108a0b2c2bc42778a0a00441df82770b964b9c8f6826b03fe16848c585088a0b0efc28e85050b9623fa282c60b077e01c498b807304721a242c086670aaa176c13b802f00da0a5446686ab0a09213601c82150562327a355c03b0c9e16bc2a88e45235e0aac74b460ba62e228413592e70aaa09c4418451d80e24c5c03983bf04721a242c086670aaa09dc01d85a10a3a09ac13892e70d5620d432785510c164aa415582ad1aad168633383bf262e1554469860b05f6442c422451d877e442c13b851d23161aaa28ec27723164d0c28443bf877e00ec28e85a11ab1147613b806d262e00bc038851d052a155445786730c16114c46d45a18a3a0efc01d82ad0c220c3c72b451d8a3a0efc01d8e468a3b09dc98b89690a3a15521dfc277262e25a42aa83bf0a3b09ac43643bf84ee4c5c4b4851d0b4221341df89490b5e00f447187e70b1614346b982b11d89238e2aa82771e3e3fec45745a18a3a09dc0c789490cb6168228ec277007225d428e8cb925ce2134290c2151d31147613b931712d214748c589488a3b01b498b802f00e20a5413b8969007600f42e385210a3a192c29f929b115d22d62fd83c90b9a0e8a436c2710fe34b9c42647e98cc600ec01e930d0a3e16b495b47898f1200ec7294789807200ec13f476980761c7e15582ad1ab1184601d8e4d056235a2305c29b228115e6327803b0fe238fc28686928aab00bc13b8f2b10f5143e01d803d0e3d114e01c803b03fe464213bc76911e2174c2f8806f00da00e401d803d00e201cc31683a1079209dc25286fd116a1e242bc85810c96114c305850f0aa24192229c5b1007617dc6bf8e5f0fd20ac437886fa84ef01cc47885f10ed200f401c83a1007618b4209845700de01c413b865d0902160420e84531e223bac1d587351df1114e01d862d0ed223c4037806d00e201cc305850f225e419213bc03d00720e841e4803b0c5a1da447885b10af210643c483fd04ee161429f845284ef23c42f887e90fce1bc478f93a504ee239c9d088e288a700f420c83fd0ed215e43c4806d11e217c4017807100720e841d385cd052a166401d862d0c2201bc00a845310da194c2a985410aaa23b429a83ab075e32bc7218d551a1603040208b4302063682436c06d0be200bc038829500762484483886d107a12741388e4088a701b447885f1005e01c414a803908a623ac490890710da20f424e8271196923ae4788039007a194c2a0850d11da330c1d5853488a723c422986530a8214344768535075623aa476c92511da454448548eb807a3ba2229c8f10ba624844758907107a19c410a845291e34c5c47845658bba1592478c8f10076211431685cd128216d401788732522234c47fc1ff23d91b5e17f86d691e316e401788cd0ce64c5c43985db0caa4d62466d317114122de017801711e24cbc4a8489585321c1a443cf611e3e12c41e847e1904a1eec2c246ab909a08e441e45a1807600f42e285208b17174c2fc43bf807600f42d04283860a0c7213bc941274a23aa017c88704ee1ce40174277807618b444a402f80de005401e82830f12040c32e8887005e01b400c803b00e201cc1df88fb12921c7c18f85210a7e158c4b485990b3e16b42e38f8106ca174c426827711b60c14130826b0bf21f9c78f8c170fc2245a13bc5d3251646d441287bb04ee17e21dfc8870b160efc01d862c8b1709e4410802f119a162c339803d05061e2435786c30532195440a908507de1aac45b48cd9ff200ba13cc6f10d8509de01c803b007a09dc13c820f042632ac6518c9d195a230e1b4888f80862d0a445c3010caa4942443c88719b20a0a443c283005e00f43c4865d1186221c4478671095a10641f783fd11161ce445786530c2d230e01e82830f12230c4668821116d233601e82830cba10641f7802f0ce613f43578739126a194c46348c3805e19cc141865d0d5e12c446188231042412c46686590506197401e9061007a0a0c3c488fb005e19cc01e841308ae42ba466c4fd007a194c20c83ef118f0a6484c48c3807a0a0c3c488b7805e22dc25c84b111cd22d645a88e70952238a45bc7df005d22d625684b31205228e3398aee8fe300e401d803d1c9632ec1088e8c8fc300f463a43bf877e20f2141c76905051e3616582990565190e254935285073cac01d862d050614fc305878d1292154432189688f1b0a0c305853f007618b43c689210aa2190c494478d805e143c14146438b7e31a2287c60b0a7e00ec31686d3007200f48fa87810c861274287878d11d6250488a878f8a8e24f23c6c53f0aa2150c478911522fd190e4878551120d182e29f803b0c5a01bc01c803d00e625148fa822d12a644542408412850700e401e91f505050ea618091ce850701c4039803b0c5a1604795806f007a0a0c121897508263c3c240849d1e5e244a141c03b00e2) (ReplayFast.packedGroup 6 0x1ea6799887d248622ca30ec5b10cde0e7c19a918d1ffa14ac8338139107e02bc464451b8f020864000804f00920f0426683c30bce173c47786711e56256429590670272210c05781368433013c02483c30bce1bbc32582190a363d2c4ac451b8ca63ff449f42198c32013c02483c1094a1e0480d88250f7642fc3258001099a0f0c2e792790dde0e9404a8b5f20ce187443e884f0b6607c413882190bf2062c29f85410a36252a30ec6530a56129409581391ffa187430c886f0d8a23223c7cdd51a6a054471847699baa055c69a4611829637520d2c685260100067fe8769009e01241e185e70b9e1bbc1cf833524f21f247978781078212941fd8611083a00040d2887910de08fe9a988711d2906961fd861100d601a42be9103104a30a40d2893f1d2a25520d2d103104a1eec8228c2907f61844024866f047e06944a3423f8b5e15043d485f9047634ca0d2ce9526ae225a000c06b00d215f4027804d0092012c488887522fe250c11f85431de634cc77e8e831ba644d41b580bd035a069408780008ed3013c02483c30bce1bbc1cf833524f21f243c083c1094a1da4495886b124e1b744128c2900ce0194034806b07f63ff430890651d2a090a3b4c04f00920f0c2f387c91e5e1e043b4895b0cde0fec7fe861100ce0194034806b0f1e1274488890903ee24523c7c94b12da07dc4bc478987f611a411c478192761e04797891f0f1212742e14789a0de17844b885ef11020194034906710a60a541388ea48f03012402783c1099a1da44c090671ffa14ac8c28853129e04ac9bc88e08ed3012402786ef1e651ce6027804b0cfe11a41fd84508ddf16641e146e992da11f44a146ab81c6042c8b646458c5618c4228463785fa3cf2308c04f009611a433f84508bfb046c08c86948b873cac4c045a187b23f9c1e0919d22b1165e1de85aa8aeb10e4841451f877a4962287c0131ee5123e009922888a716bc2d88aa086730c941b4833887ab00c405b86ee877f02fc0638cc8856701e403b857e84ef004c31c86a124ae07ac7e042398cba1052039c66b08b246fa038c67f0cba165a037c5b303e209c410b406d85f607cc14d818f0cae16dc40b8815101e30a485f87571ec23d0c10b821d16fe0ae4172837503a6045431b403d840a098201dc22b046205fc0cd40398026020482d81e90d4500be2dd856d24f50066009804b213d005e98c82de802b19549b54013a62e1ce411c801312fe25bc00a88df248a08e4009931712de00bc43f801710a209c400a88df03ea1ce44bf82fd0baa205c85f87bb1e461fa44a64017802e09ac97340178472004c00a88df262e25bc39c823912fe16c4017887f0baa00e401e9189102e1eec45a401584724c5c009896f002a005c2298850802f1ce411c897f0b6200bc43f85d50d864a5c40b894d0f7617e429f850e802b08e4017887f04d609c4973885080271ce40178013002a21ec43b86550e7200bc43d85eb00e61aaa00ac01307aa0064135873904e21fc42d880150bd609dc35540158b6217ac00a929111ad005672892e71091004e1ea8019002609ac39c802f077d004e01d801904d600bc037801500260c1c973922d105e040c42e83010d8620543ab86510d1200bc037803900e20b6c42a8299059603f415982111949004e1ea8013005e01b4059803b003209ac138830725ce1a24017806f002e01c40dc82db10620b2c247451d8b624a4201dc3d5003209ac39c802f00760efe436887a80770f542d88651003209ac017851d0076216417e92af25ce0efa01dc5b104d600e401d8271252208ac41a451d805e2154948888287ab4c5c1ea80610e7225a40178873003201bc0368013002e01c405981b911420b6c14c82cb0cda123c18388d305fa4414898876b218a22da247cd190476399a1eac5eb0d564c5c2bc89290cf61ce44b483071142234c14c932105fa15d44874019a62e00bc1ea85a1003221cc18388a111a60a6417e832b12a21a0419f89290aea4c84487401987aa19542d0801900e616c413bd2910cf6195435685eb060e3c0c37193210b86220c45c84a5117a0a6433c849d07e243a436040738af219ec0178869060e3c0c990885510b221744318679093a0fc4247401987aa16c42d0802f003201cc13b833f060e21a442a885905320bf42ba878110c509de2d8865525221754017801700e20c1c0dc8883059619b479f91af026e14fc9764073805e21dc948830711ad006601d803d0c5601cc98b80710d0215fc28f806f05b6006434183650b421b7c1ea85b10caa00bc03680130a3a2f5c40b87bb04ee0f2405983c08b4317ac2d084c30dd116862d0867b0c8909de01785fb0bfa175413b88768b4317ac974922d00de01cc3558481007a104a1eac5eb0e72168430883d50d5719ec37246118e7200bc43d8307115e0f5446d82990cf60d340fa93211e06129448b88fb07e2202c33c80fd0b974d148d1876a8b431ce498b89690e7201bc00a85a10992132c47d81030b9622bc305c0fd1b8d172e39c8917002a004c18388af11b604ec8d245a18e7200bc43d85d50bd61ba418388af11b616840d489568b4319dc95c45798cf60cfa2aad1a1031e3d846b74521875606a228ec7690c210cae0fa832a84ef09dc3c745058cae43e21dfc02f03ea07cc41742778aa2150c4a84239877e442c1df82770472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244e01082a4921f0a64535490b86923d2247fc04d03be020247dcf5d15d5155614d82fb0aa923b60f9932a913312cc4de4859896e2bf2363ccbf0d8e083c10a8cb68d8f1b1c657483f80f201fc14a48059be638042fa8e0c84232164684821119311f5e25884af09562c122c7c673057d1596014802b054909666c4815119e908ce14c8a7681eb09642d540718aca272c2c780f5046626bc4cf87d713ce0c144c685db096e3dc4411904b100a01c481089d4900b01c44ea845708ca21344df46e9800a49722c7c07113aa12fc3eb89e7046626bc07a8305131a176c4cf8565139612dc7b88823209601c44ea89bf109a115c1ec8e8880e301c44e5856587fa08cc44c89ae80e308cc4d788ed01ea1f5c4f3844f10421bc44119089104a3ecc2548305131a267c2ed86731e56279489d812b0aca26fc32a8299250a163c87b8f9d0b5a1ba44f18fb700e11f0e32a82fd14dd08ce3eb89e70f86279411982fd14de267a3e1c5bd0fae279c3e189e30022267a3e1c9e10f86208432c80af13c91f0e3eb89e70ba641044df87c3096e3cbc4e547c38fae2bac4f3471989622baa366c4b1025e1f0a07ac80501ea272c38c89af0fae279c29586fd0256129431b40f59dbe1b3441f849d01ea275238cc71913aa1b3441f80f582e603d418d47199dbe23b447f407180e2277a374c7d713ce00444d79011131a23ec7fd46cd933e1f5c4f389e3002226bc47f89e3133e1f5c4f38011135e1b344f286af096e31943ef88fb0dd2208a0c8c179038a064438c914891ff46144e548ed893a201679589e48faf1f5c4c6873f06123dec34089e313be20149a885771dc5201629f8547203e27823ebc99f0fae129440289df035a23fc4e58f03137e0fc447689af120f0a74860812f120d23b6476899e920744a46e348ff89921f5a402c681209e0c1c4d78805069223fc99089ca91ff267c14e81f50fae1294405876b20963c0c4df86791fa120164cf89af053a07d42f286810a7a068499089cb11fe202a3ebc99f0fae0d344f147d78352277c40287d7135e240c48548059f6a26340d489df13c2151c9ab9045100a3232485c55f1395241e166875a92073ed44c6899f035a0a7487f88ff8ed642248608f03137d23ee1f889bf0c4e208437888230f724224333864d11f6127425490f721ba04ac808899f131a0b2c646853f057e06840d692e113bd23ee1f889bf27762752478c1d500a915961f880fd0cf212bc844904b109a10c422c834913c60a6487789df1e5615944f2823313c21274418936a91db26fc07e8307219e371a475c5412221149e3358fc70f724404293841f0d21239e165866d0d29237e46f81b891c7223c6d148df83ba077c351470785361c1a46dc4ad09662c9a46bd3a7082921162348465048502be17e80ae8f9f12dc24545038a06196c324444f8952160c36c86db0f5a447212fc88104bd03d623a8faf02ed01c6339867f08d235741fd8071058a14fc16080f5089d160e25488270db212a44138aeb0f9e160c33980a48f9f209c40c84a9093a44622c1c7cf0b0616f441384a911ad1f3e46d88df0b0616f42548827206a1f3c52b8137040a178c182828904c2488c7d68b63108a27b4888853f2649235e36c87df0ce2235a46fc4a9104e1dbc88448db8952209c88145838b7a12a441391210b06236c55945838952209c8908819093a160a178c67d0ad20bc22c1c6d90db61f7c30c85830d822aca46dc4a9104e1f7a46bce3b1505234e40e91f12635234613892cc919b0bf446048a18b662282463c65d08ea22f633d86a49173329c6658427198d22be25c80fd1fea22ba45bc0d5052922d62878d5c915f12e47b8417785b20b5c0bb83e909f5144e01a80370cae144a450c031006a4dca009c01314851636009858c9107004c7f1436180260d821f4c01307d1102600984089103004c82d487f80264062230c01308c121ee0098f6e82c3004c0b0456f802615ba43cc013214921de0098fca82ef004c0bb422f802608ba145c013051521ce0098d4a90e3004c67f486f802641d2436c01320ad21a60098c8e8d9f004c36743ff80260ffa431c0131f2d21760098f90805b004c01640818026020242cc213041e32523feccc10422394a3c0cc8d0f021ff242ac4fd0cae231a2c7c5890b1e3dac3604219808e0862078c0bb01e11dde0238776835f07240d748358ce227623d7c6470f5d20be32988348b5316a441748518d763d6a310c5db0c41213625a909c8a531934294461d8c9e1872202c369246509360678b1483b709340ed4351880a0d42424c4c9152909b6184826c84cb0c241324845851e4ab2421c5bf26fd20f62f093688a2316bc28841f78cce07da41ac6ad219520c635890e8905f167c7e147fb8ca24a6a3f8c68511a11fa632791b28f5319543fd47818ca2469a374c651221d1b7632791968d7f199c954461d8cce4aaa30bc4a90c2d09960fd82648a37004c1c781e920e908660638b36815f1bc47a7829b2312162416f40018092013c1e084a50dde1e0400084cd078649e42e785e10bce086443a88f322fe1b7441086f1015e3ccc4b640af815e3c947fe8942815f19c405786bd1ffa1ba2057c6bf20ce461442380af11a90866024804f0dde1e041e08001099a49e41e185cf0432146c2529035104a30a430e852b025604e43d48f3311b9) (ReplayFast.packedGroup 6 0xc3c183822f045603bc90b84010c9100e603d80df08f604f4046869b0d3e0e3c33d86b70be2098c183832101aa07a401c840112c6140a131c13d0d3e0c6a06fc67b00f61adc85d830716f61324076850c811b19ec32e86a301be01ec04686b721760c1c1878ab101de14b206fc65d04c6132433d86a305ae01ec35b90b70bd60c1c187856515622dfc06f45658d4604a42c683c306a64edc55880ee8a932c1471644859a5a3324042894c84c742ec33d865d06221a8a03dc4c300f5088e70f8d9b057a383a105c1830371061e08581151b7101ee35b85f10bd6051c04f80a70146061c5c7912521062e44131921d07560ecc1cc839b000a2d0c4ef860f0b5642dc39f820b04462eac0c1862d0a7a01ec4ba84850e7a24a458a8961018a152419d88e284c7420c0c382630dbe2e9c31c862b11ae2e82131c5f1030e3ff403d9083171e051c05180a70bd642dc39f8bab23e22d6c1e183811741061e0a380a30bd6129435b84570cf6197423c847b216e44947bd91f1210615941e1814307323dec892865d0cf6028c053809f0a563cac35b89f106260014351914d0a7e23fc105853d003e15bc0c38b5f04c62ee46ef87030f1609c47be8a1e97730c045da4565809e16342b2850f1f151c0e03889a5136e27444e286570e052ed617e89ad093a26aa5d9d2d10c1e1b925d8c5cd04612ebe6ed8db10bea37325d6c5f51dc51d663ac850284c73ae41568d7a830f34846df81571bf106160c282a5030e098a5d5c30905292ea61f893448ed31da4703403981aa00e25adcb8d100a052c4f18b5b0bea376a5d3cba31c512e9665c8cd10bea33225d1cf471bfd2e7e5cf8d62974313b48aa4b9f9afe17d46bb4b77847606ba39ec73d16ee05340a58ce4973b079480e4b9b962a2e6467b81511b192e660a6814b19d924a64948b99029a052c6704b9999f6055c6c74b97819e00e2308c6111c6125366e68d77129a33225adcb5b1be518463088e068a07020490c857b003e0a942814b958ad602025c6cf8f1c312dee0028b8c96c7174409b49cb93962dea4a4c94916c52e4e6cc8e3302b2378a4efc04313bd2e4609482da971f01fc8b045a79c2e183a114c1e910b1066e011819a8443088411485aa8b37166c2d382309687244c5a14b8d881a0e825c5c5af0c9e463c8df4b37a4322cda2f6c5ed04c52e264fb82fd13692d8e01683ff06652b5656a920c8f171e2c03848cb91964b6c5b14b878caa1bea5c0c38f2051277e02389de96872d0c69f810f1a9901ee1c7858124da01ec07d4b7f81de4eda5bdcd3702a633aa5b0cb610296053c6eb4b619b16054c70440fb870203ea2a9c129090201fc16d45498aa615642a48b60968f2d1c105440188020ff499d4b67a2922d9a5bbccf302a2361a5b9c15519b92cd6063837921192bf60218b72928b031c4a24a959c2e2a52489c11315f91436489813a867700d4286837506750f5659a83d496e7011c0228da896cf2d9c6ce82b11b652dbe5b78d6703a2354a5b7c1cf03ae355a5b3c2ad055e367a5b2c3b91d392d7e68b8df302ae36c25adce19029636c24f2cd271c5205446e34485890a27922b0c7310ac12d360118b47804e04ea577c0c715dd2d0e08a81130216364259bd215027521660248858966b1c3c8a14485890a05340a58cd2890b34fc0ab8cd686df121424f400f86de003a58acde51a0a055c6cd4b059a5a05446e64afd823204346a14af18092032c0404aef817234b24dfc9bf1aa11c0e1f88702956b0e3c2404a7d89be3a820ccc5b10c9a0662521cd171c3205446d84a098b6216cc42749f1862242da4f6c10f1a891d664bd89630eb1279e6dc8df702ae346a4f1ce0113c638b24bdc321024e25ea4f2ccd51a8e054469e437d809e0df404049e3829637324f0c2130135277e0208ce681ff038c07f49d986de223a198c331083127566ed81511a75272e0aa81511bad26fe6a2815119b526f60a489bb8732104a4d7c0471669267e12d86ea931b1114083497f870210ec091848092f705c4040470d8d6e1ae4266432586e20c94386497592ea25ec0ea81c71cd925ee4ba8e6103963a3a4bac1c903ae074c731496f9cde071c748417d82fa3eaa19cd157067125a63158639082d256e112927c92af008408348af8ce222ba4aac45910991ebe15187ae92a71a1422842cf859e0b04088869492a315447be462f8c2618bc0a5814f19d1184e4a8862f0c2525466778d8102ba3782108c2111a26325c10a8d06929b4ef404b47fd822a1bfa284c50904ff09fc3fe4949867a00b24a2c0b91a39187e06a8ad885bf0bfc0f985b90c3e0b7a225c547089500260978008891f049406d848e89170fc425a848a8daf07cc36b406d902e30a40369110928743847fd494187f6119c20b40138092004a111c223127f05fc0cb474983ae00cc08a921a8e63045c08d811d1a99093e01080b2801f1cc43c1800e843f05f41278517043e1d2249ec5e9259524e605282cb00c118be0a6862e926b01ec9b3492999e237740a88d82922f009c010820a91d7245c2d5470189fa0a6c35986750e0223aa489c02312251596856856506c92266369892511322722492c925095212b44dd492593a6129c4e349218ce619bc3388a7c921f0a6c487432b84e20caa42cc0cf01011f5e3eb8859161a12d4594491b8a2e46a248bc1870416)) (q (ReplayFast.packedGroup 6 0x6ea24fc1c903a6399205dc1d301761ff2236c38323f623fa049c093168d11866918dc302ae37ea200cd251bfa055c6e243f7a2de0bd41048948879b094418642eb851249ba084c9651e560422172c3ff202a00b2084c10902850a0e1448282840f0c044ee42039a4a37140a88e268213080c0a4813502621aec08484130732028c1a0839d067a00b4103917923fd080e0a18eed05d604ac4de812104062eec2d3829b03e60b94824881b079a1b0c5ae43cd8d863ea2101c9bd1dda04ac200865d04050bae37e810982120bac36784cc8213042433084008213133424d887f021226f4776876702423b3c7118dbd1d82347c08d830d07660ee41a9825b0f163b2c7638e931ce605b41bb8427038e000c39741098212183a1bec397250d04260848148840704841218b9717262b72084c109099904860908301212504864ed82fb15b5042635c848313760bac4de84010826456c5e3866304860424090906701460e7419e834108c20fdc3fa91c722723aa430f89350e7e4cdc88f873108da2bbc0b6872b0e5a42543bd8b67094235d46b48b6f119a1dda090cefb1c5e3b446bc80c702260ab40b68eb70e56048484a91491b9d04264de8bc704860bac8ad84130d72120c4dd84a50be2178405380a3073a4b5c19e849f08c21ed43bd820303061e4439587f50b520f3440692110ace0df40848bcf1c4225140b64bcf8f9a2e5e3338b968def195414d86f6979b08947544bcb823204346db4bc99e0e37542138ef48803100420a43dd87ba0f5c2874bc787fa08e23f0c7e115d52f1603c935a97870c044d94bbfa73a26924dec9bd0fc52ac60fe8f4508c1248649086d886ff0e141bf8332936316e4558495f87fa1052383c6b30e0d1f8e3f1895e89ab13545df4203840626c25e0cf4f0de20b7a31cc6310c721a825dfce311e0e135c786449b87fa183c24d4bbd9dba137471447e38fc638bc26d8e2c89ab135471a84dd1e11135626884d51c5d2eee02b8adc96bf2d7c56d4b5b8bc20f6c5ad869697732d2c569801115212d7e5af8b5c95272d5c56b801115252ece9cc8f42975b37446988e049757372c6ed85251b592e8677b8f110a4a3a1a5c9cb5d172627725cbc6d910423d3c3788b97015e46844ed4b97a6da2b6a5c9c64d0b720a6c0f986f696ff33b411d8dac96f72cf496a8b4096e70e3c1c5861481bf0e1c06f4b6b9dce1cd477a4b618cce194462a82cb21a52d7e0088a9696b7496c1e14b43a092494a58acef523063a12429c1f310a52c1627286f30b052ac62da80708aab16dc2aa4a9580922e5a4efc35d00592756129824b0a79136626c89d51c5a135478049d589a6137c71a47a78b621e9a4e5cd271b8e055c6ff462f8022280a309c36312610d861b0920284b318bc309825902a62dca475cc0102962fba320c64111d515962b2803980724eb24bac64d1fad25367dc90828ac3044c2b0462f825618ba119c29b04651b3624e86cc91a316cc46840f1838e03c2494c4c325d503fe08580fe924b175486c45378c9e14da2cac4ab0b29020e328808291c7383c6d681511a2122665d68eda8f1703140638e9e8eb3168c1e347039afa1c0c75d473fa2f2060c8a5473d9afa45246ec4703855e3972371c0c316d51a9e78091531d4d1a764ee8271148d183e29584cc865f484c197860e8d370de42ae45a7913224944ee459f809e00b41ff832f083116363318ffe8aaf3f3c7e9858a84c316642cf826085d704e4266426785d60c320cdd1870bf503be2d785b300e10096012819b0296053c6ec40259bca366c0ac8e34800f420c133802501aa001c0d485571be100e60aa815319d900961338007004a16346f84025800e099c0778025035217c427c916300723ed48f845578aae16361cc860e8aaf169c8ff4267800e009480580250b1a03bc0038fb504ce155a2cdc0bf0131163600381a90bd61b8c54a860e804b001c7da80ef035200922abc7f5028100962f5921d22ba033405980250aad15c64e58d028acb366c71a815d1a0914b607a87128a1b2d845c945038bea3ad2117c22f1cf9124e08981191ad1066e6c681531c1503be003834c81bf0e2c1d0407ba08e3892003c07b000e037c07784c3171e47c406586b70be2001409e917103362e441904263927e16aa0cdcbab17220c6a077c4c301be001c2f88267171e03bc1c5921d073212042f5860f0252029c0cd86e481df03bc3708007171e099c06f85f107860e0407d8ba10252029c0cdcbab064103be003807b24162ecc1c38ba113c9037e00380df243a052206fc00702922e841c383a0811b275471b40078986001a01ccb8d13aa290c2fa8548800f19ec03d86b70072001c2f584c90dca037c34e80050119037e03d8039000e04f42f884c90cf617ac1cd86b71ca20c84353865d24d102361cd914d05da49a2003c4c900f619ec01c865d011a1a7c1c590b7060e001c7bd92670d6e115c00280ef0276037c8d483070cb212940cd422f857a372a0cdc50900e213f438190bd176a396c1558eb881bf006c34f857112f5023632e867b0d4642ec1888148800f197401c867b00f61adc04680df000e17342f584c91ca249a206fc69f1ef611ec32e838b0cf61adc2f883190dc20c1c115859b0642079406d80df09261d6206fc0ef24d204ec2e3819a811b197433d807b0d6e1a8c16b90b70622) (ReplayFast.packedGroup 6 0x28440038a1508b246c2161c1ad0a463e0c189826b17c602a41a9882b1be214fc1dc8e0f1756052c6f642a586120c1c189804b009201344b182a5026e216c5f18884854b0c3c1848313054a0b0c174865905fa22ca174c96305862274024804b00d201ac45582e911663dd42be88970a860232174c8ab113a0124025806b05fe20cc5fd88a50f2e151c04642c392c60bf4032806906ca0b0c174887c86cb0194034895905d31984365911705290b0e0fa829d0cee06b42ec8c170e8e1d148448f4f05862f4c02680491096055c67c42a580960c4c024807a80c73654056886c8057474c2ef806315521adc1b290ad0b5600a401582e90549226e44d8bf89833115c4a249ab98320c0417e89aa98332b3c17d89d08e830c0428242178b7213cc3a08216982f42ac1904c15809638e2609c17304852fae5f6810694a717ac7284a4d87b616fc8e986e916b647542628e1694933c0c0034a2581920b4c5cb45638cb619fc2b18f49086a1a824b2c347182524a623a82388fd319cc994479989620bf444380af101e20847a64595893a16523c0d03522fd169633f865d07f619222d1c7ad0de61e648a384e50296409a2d0c31513c9166632a86c30602449a279c5b917ad10ae4e6800713a50f1619a87e886830d041e243eb8d86428c35143a987d608b4529855114a90d060ba8f9f1ece0f648f88929075216642d185a525a2179c1a0833d0856129425f817309f6115c23a8577144a259471b8d3b029a38340a892051bb510ae1ec85a109e611945f543a9a3e224a495281731ece3cac2a783d923e20f0c1a491db097e12940ba8f9f09f6115c23a8a2514920ea43c0842b00c228a42e983f1115e282a215c667225e289c1f8842b014a412c525c8230fbd1e0627e8a5f14c628b42a883f10f02283a1d4c9b114a2292c0388a4d0ba60ea2524ca4f14ba29848978a64944b28c451a8a37225e28ea4b2c3eb045a29645298a5512ca28921f5ca4d1492292a0bac17507d5264e795899282eb16fc2f087c920d241f406a924708ee05d49c54ab1956214aa608c3970b55303e0a68d38981b0c6c1a9832097fb2ff40124be197c212dc25c8afe98173b8471481531b8d302609586f68efb0d8c3be49df860a40447358fe9026204d44ef87ae980f19b488d47a782561e9a602c53f0a8e40ca601c9ff265e281a5ffd3230fcd2ff63fa856497f70a3c190496fa66a159201ec5ef00790016002896e80bb001402e4601800a1802386c0050e19098e002826286fb00141be4b5b800a2d6a110c00504412fe600291748c830014320452d800a14b2368c0050da103d600280f4843f001410f451f800a147a5fbc00525ad165e002859690a3001442848cf800a233a5fac0051f292fce002917097e300149314249800a092212ac00504a9180e002860297db00148b94beb800a45e2206c00508192fa6002914c8e2700143894801800a20025f3c0051f3510ce00284328b5700142d54649800a19225f2c1f51f4921fe43f806097c706b44714bdd8ba6175c5ba46c990621b2230cc61926d52a265ee8a8897c32cec25a8b1891e32f8459e42cf859e4eca349c69311e21a52544cb1f096a2d0243fcb3b1512004456545298c9a4dac40a87b90d5a17442a3887f0a51112e22581368f4f12dc3d34be195ee2c6c559907914c12f7e08d81111b352f7625b93968e9718cc3a546f785fa1bda3b1c4ad0ec5097e03f825e8efb1df49814187858a061a2b4c6670ad12f2e08d8bca836f17a40db42cf8cda0b3a380c6570e01097e034825e84ef18c413b46d78b721b5a440c0dd071622025edc12900252f66222810492bf090c4918543124d1ad61fe86b512bd181e76d84e11db9180630086068233278c1bb91b0821f043c08c8d9a8e1b1c347fb4bd58aee2f142c0885d071a24c25acc5bb16b12f461ff841492df1ae42d5449f893e25ba5e7ced31da2136c7664bbb84564dc41184b958cce46b434a4aab839626ba4f6c1eb1f3216022b4c66d0ad1061e0c389ec806f00cc01b8d728e6f3af46bf82af1cbd06c64e78271146d03c60e3823b01e206c439b874e954f357c74d489986da0dcc772433b8a5e3c6a0e8c1d1067510661fd84188e63299444c8a1e88db199c339846c8ad319a4555446d8cde2a9a159c46d0a5e0aca2b0c5610e6215a21b0c68506c115a670e81150232353a238c569259111be238846f010115a62b48b949493151c2a88a48972f0ddc02a403b8b9a00ea131d1a903ca171413148e788b2239a3f6cda708aa1ffc2c387ec86572bdc4fb806114c22acc1958b788ad714fc2b54b9387e2129c4184b8b8ca2239a5b7cf1d00e12d9e21384e2968f09c40384aef80560d92466c671119926f633c88948ad73c742b543eb87d616fc1d248cd8ce623324ddc5b304e207c410d498f83e607d44c748cb8aa22e2a2b5c8cb25b906d633e856b036a483a0dbc1b70ad64b224b2c4b3225d25163268690919b199c5404899941a004453046c582561b123e8c7d125bd21fe97d82bb0a4d1cfe2e2873e901b1f442fb478b8eda1794492477b8bce4b223a5c63b0d491cfe1a3866325751a8e2a89110884b3b446df84251da9187e29f901e8b4f19e414e90848adf0d1c2b743d588f611e443b404180820f522b3c63b0d45131e44c8e9a8663131c70b833089431d2c9c141bb810a))) (q (q (ReplayFast.packedGroup 6 0x17ac795809314722c0c59e939b05d219e47ab8fbb0ed6422487781e916660d240d491ab094a466459341e9853a430487781a116661a0429e40939e56157c10d800500520a74184830706261adc135812f03d20d945158b0b163643fc3b68fb3077e001c58b828f17e2024c0a143bf8bd613543f186df07560f6c58b85d526ba3f148588b1286cb04bc14e867901fa12d41f882cd0e461d6c3c9815f058221341b2824309ba23c21b2c3f1096a1a3422c9345148907a601483090626130c0f4822d235613dc52e8b1716ea3e0c84180fd096a439219fc2cd0f250ba601482c381fa1e6c3b08c06846b0b04346842c845f03f4603421b800a0bf478183090626389404a83531bf2052c6df80cf12ae02ca04ace25256a37e43b3807a80e712d45d44029800a0c24039855f0052025410d828f045e1274255845d0f52260a117ca01267a266a10dc0a504361474500421b825e147424e8a0b0c9a4dac4078f032006451c4ff40958abe01cc0028309062609ac117828f03d22a14501899d025e07d417f85b90fde1db485f821b012a4c6a117c073000a0c2405285b1045e4a44501422f814a0c4c116411997da30da014c2a5061e00a411780a480e70c241898073046a4ccc1498118846b01cc2de800506122834039828f134a2a340fa826b053643fc17d876d217e3c8c9c08aa080e70c3c0528073045f19ec1174073814a0c4c039822d9e06130c116407380e608867958a9680e70c4c1878005014a3c0c0038f2b15662a0c22c84af1e1238bc2648a8d025e380c60687671a5e05448614005861e0c24183831304d600144fe822114d608d453a86591eea29cc53685bd14e217542d785510bf21fac3dc80731e06299a11ac221046a29ac1618143181a12843c742c3893a4c74534423594d627f41358a710baa08d453982c3093a157c53442c392ea3ae429f85470d1e04dc78381a90a1a42e211ac67b14d608d49908a68846b12740a18c0d0f1e35743b3422183d208842bc8a72844329c47958a7513fa17541358689044229b47f28f1d0b8a001c27d923506ca499a110c55125a6066419a8220845b001c27b422186024ac44cb41e987c6130c27c4005861e0c1c00281e9044208d42bc8f03069a1324252822d13662b5c55f829915960c042dc86790caa0fc424e86c8845b19ec116423583d2001432c867b061e0c1c579822f9e0608b2110c005054a0c3c33d8220845b001c40342218646201c1c78d95051507a61528005061e00a633d8062800b0c3c184830706261adc00285df051e00a409b81a90d020ba40f492ed0442132430080931736245c08342218d02177c29e81a905d24ccc222833e83d34e0c781802703521a042ef82e9020e132419f4029800a0a4c1848313005213042618bfd210613da014c005051e0c3c184830706263c0c0148f030a463e0c0028293051e08b41878309060e0c4c0f481ad059639ba0f4ca15130a28442dc81191426187c22a411989924b643b38bfc805328744da8ac1035a17640f88c170e8e422414c90ee800b08b41878309060e0c4c13580051f0604dc01481190cee07a40d68a1d1436151c2d885d10bf21fac27b87b9183107a67078e87029e05546f68c0d1a21046613581191e0607a450d8abf035a12bc74341e9800e135208ccad7048628542d882c280533c0c183822d06260c2418780051f0600a441f84c30f2e24d4082848104462f2c0f4835323e20ecc1dc885913c646c408c83bf15fa070c27088c1211907a609b81e9046900a62618313060e0c24187822d000a3e0c37086df04420a3409b86b71e0600a41a980b30a3e0ee401085c7020e15dc1118bab01fa052c50881ad1bd900a609b82350aea04143b3810700fa00a43cb914b045e39a211ac8e3044615240d68a1d142a286c50884df0a5108be6d789610a4a06b4759868f1439088609b86b7246a0ecc0f485750ac20eac78185751cd21d9c6d78961039614940d6837b044234ac0208cc683d304dc1d593c511c60234292822e800b0c4c1838309061e06a42f2868105d2001485c92ed2706009c4c68b9b26422d32002c313060e0c24187822d0d0217940d482e903d220fc49a9267046a14849c19391004e04045cd80051699148634085e503521af429e8bd9098603ec03d93c511c6088c2a48121057a13846e742358b8a44e20f4c1e906121a042f281a905d20a3429085c7046a4bcc42e86ee8a430c241b2902c8a1b10d400343658bca1adc290928903fa16aa161c7d126ad08b618382c30d0204dc34186650c560c3c1848313045a0a3c36589b715ee287c56181f1035a176407e8c170e8e422488d422d860e0b0c34081371f061b7c187830906260d9429a8f750aee1434116853115c114362868c0d0ae114d61358af7143e2bcc5f18547015220aa1b2c2c30d060c4c1b245318a8e150457142c385860c4c0a184a19e061d9a1b2c76702850b0e18382c306b73cac57b42c3860e0c24161813706ca12847ba81a90bca0ba4298807d00fe0d6c5ea85348a633dd435b91391f924bb49c885c90a6112865798f03000e2b0c07e90c323562b6a1b2c313060e0c241618137035217941749321067f2e6c14786b7169a024c250860125d90ba606780b30772008c8e642c386120c1c18985230586287c50e8f75142e150c2de8a1b0aee02341a98f03067e) (ReplayFast.packedGroup 6 0x13de25684a911c913be2f384ee89e31f0c45586550536199c85944ef809e013487144c38f32249a25ec4b709622412214c04f009612e46e88ef1084e3c12211c3d900010b6e1dd873e815b2824211842905b6249c449886b015a090a214c959116621f4056897885b7127416d4423921a223443380ad12290b6e27387bf034b1bc400a403f834a00fc0b9804f003a006c024804b09862c2442483070276096202cc91507e223e201fc03f034a0004024804b051e016416d84eb1b9e054471742db807e0164024804b0ac90166024828f034a000402584ef09e2373c0ae8f08807f069400083e3034a115c025817300b22f7c01f405989ee0124147804f009602e47158570807f06942678173084625f42148457105a019c027803f009601a402c8e2b211a0b4416d903e80b325c40d284cf02e6108c4be842908ae20b401f806900d6158402a85230a8e01642bf8e3688530124147804f00960db46588dca8847069422b8001099e05cc024828f009e012c3448739120238ac08d80b902da1cac396907b2102489423188b9073222620d2c1a512c61adc034806b084617ac78187c91e5625644b688fd000e14a4214894a88473c0c21188e912c6249c35b806900d617ac3e4892b0a52001c49184298af615042df44239e06108c214896311de013c024806900d621243e488e50afe150c215c49d1e1d10a632e867b0846258c35b806900d61f2447985eb0a52001c34344238002013c02484231092012c6ea804f1dea10a41e4842709c61efc378847d1fc21074033823b0ee210ac4b18049051e0194026806900d614ec25e890d121215b458a44bd89c61efc7f084bc8a77244425ec157228d108e20e800100ce1274211877108560d3426484818f922442211c49d009e012c25e8dcb1b9e137421184590902366a25ec49d097a10a42138f0912c61adc027804d00d201ac2f584c9121a1f2473485290af512f6027804b1dde134426e84591dee38ac240c4c9122a19ec32e89f1117908ee027804b1791069649d823b123e3cac4c08001034a120424e804f068e2daa240c0010476247c7958981034a24ec24e8c87094e3c341d88528834b24ec24e804f1dea012c6ea83c9129e11f440c86f3034a1ce448084a716cd069649d806700d625f40d2890109024efa0d2c06900d612f42c0857d0bfe069225ec04f009a14ec58a895c847700041ed86fd00020ec435c89710b8608ec0f791850a42214c470423b8b6246142958c0911c100062c884bd000205cc032804f009a01240258069051e238c93c92a510ea0a5411d8074800316e400044bd8b7212f400045338b9221f225ec049009605cc5cd856513ca007400d8533060a12f409d45338b22012c02481730a9201940278069254a24c414a84fb00ea0c8429985f5011917264ac81ad116516fe027804d00963be47348427175516e62f5906e8b2f09c403a4591809e01243e24571897e24022b0c04f0096257448083fb12a5150e479854711f114f67f584cc8a03119460a41df85fa41da091c33507921d3208cc66723721122009d115071e3fac0ef86850bce4c041fd85010246020400983c101621fc2009c3fb0a02048c88a84690d0a179c980838f1fd6077c04083e70026444c3ac86630231095e31f8631222a3fac2f392f30b8a0f1c2d58257012514c629881368a6b168c40c452f8a7e018a294c3bb1e3a098c31645218b9a16aa28fc6790a2f12745c9450d95e60bec4f945078dfa1ae4958906715620df2015c5bf0cba19ec35b83db00562d6a260c4af202d128670f8df7029e3aea24cc6071c5111fe048859688bb3fac88a8bc511fd11565b080608233046421e9082885711a400343bf80da46221b2c81523110cee82a8450867316448ec42a58cba11e446b84130c72141c92b428f9a420a3c68282a5027a086c68d804b0622272a152cc9b051e341410d8d1b19b60ac4686833909320a940608f8886730ac468684991a52012c676810b01c6013c69582e98a160ce4079428f82ce0a3c0a442a5809a344428b8d3b03960a92147c28f1a1a1264034801f032e0134688822500ea071c0628cdb009633b40278d2b054a230c69442a5809e34ac0258ced0a2e276469d428f8562336a10dccdb055a348203ac07504363862145c383067614bc577421b9d36358c0b387dd1d220ab474c420b8e5a0b443d0410583ae26ba03ac16700ea290c6d881531d4e0ecc75081050516082c7528a7d02da4d2c397410586d62d9203ac0751d4e05540a78d171be6059c0738c93181901d603a816719260c8203ac21b1d46008407080e71be6053468b8e9b05160ecc1dc8ea11d3a1384023828f238a04146b18ea300ea02cc12d849f240d0a3e75183771ac6038420e9096843715d410d428b818e0ecc750421b82463a9c0a7863d1be5082e0898d6283ff07fc7f4881106263bb20ffc1ff014e0eec89e41e983e209c449240ad8baa151c4069356812b209441187bb0f7217dc92a86908127179c7f585ab0f2a082a031c46908fd00a668882bd19d900160148005054a0c3c18483130da6024c33d8659118e357432e8d95015a018c45e8a950516001c4c7834d264212940f48095085627044eb83f1093a414a04ac2ff012907a614e89f3162e297459c93af0cf203f41f885ca81273c0c2af821b000a00a414e83090626)) (q (ReplayFast.packedGroup 6 0x287c24e844d101e400c8a3812b06221842226c579142a10cc5098a1f0bd61adc9d08529142d10ce264834c885b0f2484740d181a214b2214d1070c4e435a211d0890e49106618087e8881f221c97142f18ca2199c564401386c6004a0bbc4750cfa0bc40bb889e8813127432687ec8003000428342a580020a92200c00113bd0ffe00088b487ef000444043e98002123a1eec00117a10f560008470878f0004237436180020f52177c0010add0b9e00083f685cb000417242db80020f72084c00102110a7e0008948851f00044bd4177800205da13bc00104ed096600092368477000428d41e98002220a0efc00107d1066e0008408832f00049354161800248020a2c00110f504ee0008160815b000443c4081800221da035c00110e501a6000887080cf00044374065800221b202cc00110d1013e00086ce809b00041ff402d800200b2025c00101010126000850e807f373c6cd84e11b99007e2d981e8803b054c67e401b8ba6066a000c423003600fc00f804f09ee0164024804b0036007c01f86d3099a000403482dd00ce01ac0328b37080209641888313009e007432c8689009a1b3409788fd19ea20d46f58d891bde37d414f8b7680b300fc000801f003a19642778919121a40d441086f1248a1202000c00100b200fc027801f003a196444688b300bb19548a8405980362222000c01b003e00fc36984cd009e007432c8049009619cc00088fd11ca44ec24e812b1759000601f86730036007c36984cd009e007432c800109de0f24024804b01fa33a402c890d12b2160c89d849d0de6151202cc01b003e00fc36984cd009603f46e2804d1b5606b402c88bf060a219a02cc03f206a208c825804b0036007c36984cd01fa01346d581ad1b8a0124027801d0cb2019c032806900d6213422b8059060a237459b849d1759016600d801f007e1b4c266804f003a196443e849d0851013e00f801d09de006c01f86d3009a012c4748927120a12cc449804f118a133407e8dab1b8a06b4182886a809f224c00d88e9007e007c48284b307e20074277892709fe19c432c89370d5e0a7481a8823104242147a7865321aa248c1dd883a803f016401f8001003a13bc056804f07b6017441287bb0a5604e41e4801f05b604ec2d88145026e1fdc46441458f3200fa09dc79911a9017625686d327521e02027c01d09de19644ac80ad0d7214ac095813911ba196401f804b009e08ec459924901fa13746e7404f80920a3c01f84ad206a209c37988211e9e208c82586710cb200041e4804f009a012c22b84e902ce05444718dcb175610b4292869f0c4e1884173887d03de16240f9935f00ba1f8442340ad8dfa00fc00d801d000213bc47784a5076240d44108f4f0a5600fc00d865911fa0134024812b027222ec7d1883711123eec42f82812711007600d803f1e56007447e88e9015a0ff479481390f3222ea056c03f0036007447c86671e5623f432688e90da600041e488e5095212748288f3509ce04ac0b384cd0ac1007601f801d0486016448284b31e5624dc01f801f0f9224ac04182db124501667958937007e1b4c00d86fd094a183c09581390c6e231200ec01d015a00747958979007e19c400d806700b2245430b86530a9a251a056c01b007e1b4c37e860f027223643cc8f2b12f1007601f801b00ce00043b886d3009e0134034806b08b202b437e83b10c1e04e43e48f2b003a401c2c085391cd2130c09b40ad88b200fc256867100020f2405684e30f7a3c7c36c40ad815a116401f84ad0036019c000877100ca01a403587c9122231fc3b1912f076214a448440ad8002127479583db003b116401f84ad0036019c000877112da31fc3b1912f076214a44a5401b815a1bf40cb81451e5624dc01f891909521ce40cb81451e5624dc027804b015a113422b803f00020f24026801d0036007c024920306c218ec2b88e6b10fa14cc09d8dab02a2343a0cbc04b015a01240b98564828b02b428080ad0dfa00fc25e8145007e065c3ef8892832f0514027804b015a113422b803f003a006c00f88230f721ce41fd884506c2199c32689450822257a0a2c6bd009e012c056844d08ae00fc00083c9009a012425887c91fd60f1c2e781450cde14ec21980392499051601f84b10da600041e48145121a127447d40ad8f9202b209dc4e91e82403a056c13b1e560004032801f00d20ec4177863303be2f9c7358197052a02b4207813d0a12213a207c13b00020ec4032817303be2f9c03482ef0c6639ac14a801f032e3cbc056813d0af6142441c849d1075077e027804b05de1914795803f09121ce420792b10ae2077c27842ef827605cc7978f2b007e1294177841908662bac4108543126e02bc4624543827605cc795803f00023cbc17784a5083210cc57588270de60fec0b383c9201213a2219c92b122212744b64419809201a4033806b00ca3cbc59b804b0ed10bbe17780ad8276012402589cb0622150c808813b00020ec40b98be7009a3fac7978f2b02ce12941e48739015a24e2177c6bb00020fec20a841908660bbc1be457b80920a3c09e804d199a3b4c7428edf03760c4c03a413b80020ec42bd801b1e5e007409d86bb0092012c4f282ed17d205222bdc04900962e6a2b8c8b311ba00444bc45618092012c12c454380920a3c0258df702ae36e229dcf5d0da9) (q (ReplayFast.packedGroup 6 0xee403a8eab01863b240e98efe80cf02ec76680031b7e35ac071810b008603a40668df902ae348476183130622096c03a849f01921bfc079836700ce1c5a066c0e9027a33040018dbf1ad6038c08580f30e2e1dfc05d8ecd0186049c02192271a4203341dc8ec906d6459437f8ec503860e1c02540e981763b34001807b000636fc6b58e25018e08dc071810b008603cc38b90950ea21cac761816d04a2096c03a8e75038e4c3c1e5827c80cf000c6df8d6b021600cc0218eab217a019c03a80c903a640ac91e83791d8a05fc76b40bb817603a46fc40bb81d6040c762813d198202ec1cb838b01b6049c02581c3000636fc6b5810b006603d4690931f016e489421a8ec30e123b24188921b09023b5a07acc610c120ed407a8ec2820702ec6b580031b7e1aac7648435075e4c7a075ce25000636fc03d815308e102ee1c580031b7e35ac071810b0066010c07580bb024e455406d813d009633040818049038603cc2268ec90e2e26bc247810482070e2c093915501b6012c32e832f06620eb40da83d5036e237a075ced5000636fc0238ed50716455437e834d0fad03a60018dbf02b2055c1cf8ed481cb05646fc40e1827a37e2069c3b900f502ee1d9800300f5011e0a98e24801b054c76a4003801a3b540238e25029e37e400187668017031c1ec8ecc8007000c766800d1daa011c71280bb1da2135c08d80c7083a12ea001c0031d92011c712800d1daa0ebc0aa8d208007011c71280bb1da2046c0068ed509ae10741b6845f0f3a1e7c3c1907b080a0d3c762800b00063b3471283990b363302001c41d01763b441b680471c4a046c0068ed509ae117c3ce878306aa148c2028ec50f461e441a48fa718c2031c00183d30386152c2f88ed70b4a3ce205dc0471c4a003476a814f23ee37e2023c00d169e011c6b58df91da23b5476984d124ea1c6c3ba836e808f05cc6308047083a10ec21e8ec914fe0384074840d1ad63b1425e8eab022a021e07987110f061012023c11f0206296c6fc800d1daa03ac02380cd049e2534029c4950fad011e0ad8d20801b15d4023800d089a3302006c04700a60034764405387723484028c0bd032d00360068ec509863aac21c8df91ad63b4408e91fc801b00342618eab0872011c6fc8d6b01ca3b440288e9924ea1c6c3d2811f07323b345e780bd24e2348476b8389045101466b5805100b602ec0648408808f3b440438cc1087237e46b580e509863aac08e80531d92011c1b686ff03a6073c10f8e991ca63b141748bcc80a710e46fc80e5001a034c2618eab023a047c1dc848900a61bfc0e181d710ba3b5a043c4c31d563b4408e84391bf2021c7648d6b07560964766408789863aac768811d06da00c4023808720561c5c21c8df90e6635aa043c4391bf2021c2618eab001a047c0e981d7043e3a6476b8325028a3b32261c00d097b0c4476144b3862a3a6221ccb4f00190c961928ec484170ecc5e7400d801a1d9c712820b0aea426c6fc814d073d082e00691c508723b241dc84391d9212cc76884891c4a112c029820a896710e4764920b1bf238940a684a78772348221cc5751da20db47128047001a112c8e2820b9ad6082c768421f9d56073c10f420b9c4a00cc08d908d1d56389408d820b02d9087e10f8e52801b35ac21c8ed1088a3b241b68e2502361074253845f212e1e740069238894f10e47688e2509ba3b4a247c1451dad12261bb819787563b32082ceab198200c403a80c103a604148158ed706d20db47628ed1032e12060f290bc88e30ecc76a421f9d5631840e481d303ae39d474c821f1dad11be1dc8ec8889b030c05b84088897031c05c84099d9a0e7e1d98d2084770de41bb8ed704763b4212cc6e30e65035e2e28663068e3d6478e9381074e0e7c06b838d0afe012c23d841280cf07840334183875a0e5c8f781830b55022e045824c82ff0e1c11d9265123607940bf825917610e4e40b88250c32406a001c0c70005077e1828173063a0c6c142828705b2077c035439187220e4c3764407896a4ec2201c5e7003d0d8e1388556863f12dc2588b2285eb082409a82f484af2d0c8d040d98256059c0a68ba31a4e420c1d98498805f187c204402b8056284c06c855f144100ae0178a1100560d0450a84590cd63cac50f84090a7e095c78e8a1684af12742538535274103660158341142a00bc508845916c227f2017c02f1e56287a032c68509960d8c00987f104ae101a017c065142a00bc50d85b1005619341fd8f2f142612743608817102a203c82287b91e3e190c51084cb01b21fc45b140d98d06132c3f8844a80cb00ac032802f14363d9c50984b71fca020c50b402f805e285425f802f204a2852017c02f00cb3c0c510402f80561934333802f142612a430b83ef01b2285c032903b10450366015802f142612a420e93a1102a203c3dc8f1f206a4be429f8c8d13f9019699387c0805f00bc41086f10d864c4c4c2402f880604dc258903480570d0450e8659143e00ac5108a15005e286c38c88210de21b0c00a8985093a0004509402f943a00ac1868a1d142a178406c8659143e00ac51084b11dc227f43ef88210de200bc50b93a1149a284a017c5bb005e0c7c2b68ff1068a488c386817f00ca207c7c6402b9e0619ec2f586e50056286c0038433142615e450a8a110d6e1974403889b1e56) (ReplayFast.packedGroup 6 0x19342d8802f133a174c15293a505de01c40b9919f01290bbe79589a51346020c152c05d0972266202ec02f27762672017c05d1e0600ba02ec05d054a266a02ecf2b134a12744d382ef101e11f403886cd132e0174049899885df3cac4d286cd132e12a424e90031e3e3f6c807812b2022260a049c6bb0cc6171406b88510125017679589a7134a0a9402e899a854b3cac4d389a5200e46140d1899700ce103a017cf2b134a266401789a10abe266c15289a3093a17ac1778f2b002a2692177cf2b134a12744079003091604bc7288996854b1274257864d0cd6116429a936a805f00bc2af899a805f26641528f2b005e2692174c121095626aa16fcf2b01fa2ada168c5eb0a410ace25784ab1601045608a860c854b02dc4d141258cde04920d3c7431fd505ee2ed81f1031e16dc27e86af053219cc36a8825104620a461487cb2112225428991111e860cb495383f906ea0cdc3bc8391034e05ea14fc7b1176508e635882388517201c35491bb12d1098e2e98bff0bed097e3dc8757191a4b1c07142598c3a462c8c0929905a22892127c2990ca21ac433680fd07e2301c3ad8fe106724262124c66b07e24bc420340738cd601ca112c225116d01ce328829b00e5055e0ab814683d301340f44245955e2e0a0a9cdb51c36054c756423b810249ba0c1c551030508e614e83f126aa101c1f887aa845b0cf4016422983ce0f6c1cd80a704920a52080c10101ce050a10fc1290d3e2ad210cc6670fd61f9c3dc8f1f0d2213449a9420b85361a8c0f982fb2691074e4ee81cf8486267400889ac839b393472c868f1cbd06d6015862f148d068e0e78aa1039a068c0da8aa28347068c54e9313039e2a840e98a6d00e2077e17f800283a7068c54e85df102601c41808002839f068c2de8a9c839b2a440d181751539068e0d18aa31492068c55181cd06122814002807504e201c41838a6d22162a842299290839b073454881a3154617c48278a9b039e2a7c2bb85471e1611647818a7a839f068c85d8aa2839b068c55181c382e608b20d1cf2b1542070c54384b7039a01c40ff81a314d907362e986d714da16c40da8a9106024a848e78a0503be2a7a0e1c1b51ece2a420dac1b514da070c8c28a86838712740da8a6d0386403c50288cf20221e9c05241c390421bc40ff81b78d8601c20dac6cd150e12c47978a7b0ce21b644108f4f0de20b7c0008070832f0f8c2664183a32a2a920bfc26f17c105866be8159855a3aea0abcb4f0291053e06480c1199105163eb84a5275504962a08556823f3de440790030b29047622788211e9e160c3d684288237410c06b411787e2241a08ac2ef08f63db2085c2fd000504162f0871282072e8409b40ff89623dc207ac29d03ea17640d6875d20fe45f43ec81570de902de05b869681e718cc2b340eb8d66169a03cc079054903a608b845e81cb0c3c2d040d1877a0342071c6510f1901de03b825e81c3004c8e040d38632014418d40d1819e1b42014c0291a3502de1498291016e033623c847b009502de05b9257047102ee09a802c816f0a4c024857308f218e432e8f7e80cf019c18082fd132d021e2cf829e80cf269417d8a7480a30144033807b855a000a033c31506263aba02fca650602265202dc345128101461898d6c80671bac14091dc801b0ed4068400b871e23fa001c0031b7e00cc0058e2508960032005c00b1da2000c6df805b084a109c76484a700163b440018dbf00b6109c764842500a200ca02dc033000636fc02d8d21016e055c0708cc080b700cc02d800b1da2000c6df8d6b01c6017c09e8cc11da6030c76690970766134476a405f8066016c0058ed11ad6000c6df8df902b23b541d98bcf23f100ce0058033179e019c001800b1da236fc05d8ec9084e35ac066807b01b6038c08580430dfe017c0438ec48177019c00180ba819b019c0058ed100060db476480bb87564c7a033c00b1da200cc0338ed509a23b4a02fc38500bd019e019800b0415017e0e1821f024a012a019c03300163b440018dbf1ad6038c0858c61212e03cc1bb837306f60db43888ecd1d8a3b5c76483970e3a0eb407f81831cea0af47618eab01a20fa403d403380163b440018dbf1ad6038c0218425084e3b240199207032d00ce0018dbf1ad6038c08580f30e361e940058ed1084e3b24212841d18c2017c2318689006638940338eab266e074c0e48e991cea0a2c15982450c01019e0e180671dae07542594067824a000c6df8d6b01c6042c1c183b902c203d2019c16700163b440018dbf084e3b2406984248017011c0338e250016133c0018dbf1ad6042c019804300f6052c6fc8ec306a601d405d908d00ce38940018dbf01d63b340a98ed500f60dac23740bb838e073473a899f1ca5019e0b9804780ce3b540018dbf01ca019c76a80031b7e011c06680671daa02ec76680031b7e35ac071810b18c2182409e8cc10bde030c0798ed30e2e134c3c8870b01360f3c984820d04763b5c1318508819b019c001931e80cf000c6df8d6b01c6042c03380cd01d2182409e80f59a42489c66040e9819a019c05d8ecd000636fc6b580e3021600cc712807b24de01d41dc80f31d921c5c10c81c7039a39d43758e52819b000c6df8df9019a052c71240cd9bf2019c05d8ecd000636fc6b580e30216010c0ab8d211d8647c418983111982))))) (q (q (q (ReplayFast.packedGroup 6 0x2a9c1e491151e5e03c40ee812703260fdc06d838b10c60c44025803d08ae01248aa8047012a0ebc553897f03c606548af850900be262c5b08990807b011c0f183f700ee098401e841b076612f409084b11dc1025604a807483bb283c50183d3140212c423685d7093a14ea078ca0714aa29645b08a3e812b078c1f480db1dc63b647c38e570a4a083c0bc80f11a4e0ecc8f88abd1e5e3b848af809483a313343eb86a68327064c2a982d702e203320cac13d23e2272a0c9c21d032a0144188845702e207a416b804703263c0c30a84c700c2029452f8b611481064e0ee81e30c2a059c553852d23e22af44f4922d22be14240908501097a131c0e88192843b05c407c819500a21854188845703d2078c0ee82d704c200f4001841b00ce12f409084c708a907a61e38b90832b07ac0b8838e832712a458240a182160e6a04ec28103f6171c20d823103260654050809d03d1072e1fa821d039509e6792807084c717f459a41df897a004403341c7883a03f4481411989624f02064c5b10d5a19a42a385d10ca21124497827b0aae098c35f81191046071c26d80c905a60a9c2938b9683af02bc41082fd07a240f47a641cb831e1ec43ab91111e86141415c81d706ea1ff201cc76f0e4e1eb43b5904b109a451c26e80388363432400a416381fa12bc0b19030807303f4257815e802b007c4c885d5087600e40d881cb136a077c4fc84b70db6208c41086f1002a1274121817308761ab40c48f9f00de01c41f889bd005d077e21d8b25060e00bc121849d0caa0a6400a922d0a3e01ba0e5c51d087500e600f843b1322461428e89b4803f007c01c827114c6282c445839e82030c3c03a40c384f22082055d185099900e6106803900ea034c2f8938715b100e629a801f061a000c10685b30be201d449a830f0202461418083ad092a123c1cf839b081e07c43398ffb096e155c4128c7b0036072c7d981a1035a2b7c11183b5015200e44898b35099e14f204cd26f0285022618082fb06b5007e0ef801f013202ac28e808881570bec00f4099803e0bec340801f05ba077c10685b30be24a441954089803e0b740ef81f104e216cc10685f1075a0cac3c58fbc803f02ac00f922d0111007e0ef8a730872205c2f58fb325fe04dc340801e811302ac04381df03e217541388b09048616cc28b86ad0d8619541809297102e206410b8c5d217e3ecc3dd8035031a1f2c4dd88d10bf60224061809906f21c243c3869b00de19d437382b325fe22a45458857093a116c2d1451780de0eb4867860a88731b0c1ad41df8156282c0ef802b010e0e7c58482430dce48b451b828380de127433c865526d60a6428b41df94160e7c088c2ff03e63ef4824881b170d02ae002830700ea09c41cf81df005501be0378ac1021610e2037c54f08720a0c58e8087114e2a040308007060e3fa447b88f5219e01bc51490111cd604d4098863305c901be36188170f763ecc85f83010b6207c42ea82710fca4a5c03788d115be4bfc75f8dbb0bf607140558111247d0a0e540854f050610e42a186c28507152c1218b25163a10e46098655119a158414180608ac310e4314830115d9152e514854b0a9f07fc4e1454b84862c9458e854b254210e22a5d2f70289151603a80051611150e4078f1f18a914d602880748a6738f49c68c92841325bc0124087860e18ec3158f3b1fd20bcc1048131010d14b618e8609154d14a632a8bd68a4312a424e90ec8a37196c0314513a2aa01445b944f5980a13d2287c53f16dd05d657c8af502ea29da1f6c003066b0d1417e830115a207fc4e942df89562d5a158c2df071107464e689d7093a0c620c1c1d11cb900760ae801c82eb0b2c14c82b102ea0e0c2d8866d0caa029c1f683bb066a060a158c66d05960e0c287845717161ffc3788b87097a0ac436e83bb15cd143e1c185b10cda0b2c32a8413066a0d1c0c1c18315cd0e3e1c78129009514361a7829d076d0916795824480bf3cac02f40679e56019a283cf2b0a19140679589aa89ef3cac55744f19e562f72277cf2b1511138e7958b7a89c33cac39844d79e5615aa195cf2b065513467958b5e89973cac5df41219e560482264cf2b1711130e79588da897b3cac3e644bb9e5639c2259cf2b0be5129e795854e892b3cac4b9448f9e5625da244cf2b16911206795896688fb3cac5b844719e5622c2237cf2b1159118e7958a7488bf3cac54644539e5628e2226cf2b14ad112e7958a2a887b3cac5b6443b9e5627da21ccf2b163510a67958b54884f3cac59344259e562b0a207cf2b167910267958ace880f3cac58144059e562cca1fccf2b16a10f567958b5c87a73cac50643cf9e562ada1e5cf2b15b50ef67958b0a876b3cac5bc43ad9e562aca1cfcf2b14c10e6e7958b84872f3cac52243919e5629921c4cf2b163d0e0e7958afa86f73cac5be43779e562c5a1b9cf2b16d10dbe7958a5c86cf3cac5c143559e5627ea1a7cf2b15e50d167958b40867b3cac59c43399e5625aa19bcf2b13a10cc679589c4865b3cac4ed43259e5626da18ccf2b13e50c567958b2c86273cac52742ef9e562c3a174cf2b15c90a96151802c82eb3cac57d85991371025679582e880bb02a4424402f80ba2684017817513390176017899d00ba05cc1ec93a280bb01744d3802f0386267202ecf2b00ba26644d1866b134a) (ReplayFast.packedGroup 6 0xce0208429069e00cc0228060809b04ac24d400980d60ddc25c86d301fa19e424083390532002479684f1206a208c410908920963d3c160903121de0b2416381ab06de01a47b38429206e0d3c02e8bc70256115c9958441115e10bc0fc816b07e60fd41a58da480130ddc03584b90da619e4004836f0db2013441083f11e9e0cf47b38429230a01741a7812b17c9002603583770bd2002403d92c9127a14fc1b980810f6244445fa8318810312e4525407b853212e40d090312112292a035c377097201841179089104603c2034c377067a0fc4026800906dd013614c84b90d5e03f433c86d91046422482589bd21de10c41b9890b1e5900261bb833d00120d3c25c86d301fa0c148088fe9219e04ac09a824f009a3714030892909990176267849a808b029414e82dd06ee11640228245067a0ff402e812b1431017614e80fd0cf201a4217834900d60dbc0fa805c80d70d24035831903e6017602e849080d703f4132826d015206840b28423218101a625780fd0f261e6c7a787290ec22f4c99588ed02ca43041b781ef063202a40d082810bd9011625783f112aa04bc19f4041814a0ddc5848b2523560d3c7968f67067a12d408b81ad06120dba019c377217619ec1a780a50a1a10a4990833d025e00e41848bd306dd00c616c81e7000a01441438f21010201ac03486330c760e343504019812e0144002829305220bac00c80e50635006600c807d0c79009e0aa8d928033006418d4023977a3b7a010c0890991003e2358622800b00c40428005001e0d4c1268023004202441e681070d760bdc93e822708fe09543d7400f80a202140078005061a009c8b7895b027d009e0138085006620740d9403382ae00c2013c03101ce02144c68157107a06ca007c08500620a040078027186d003e04281e1061e0a04018819f0a160a2411b804102fa00cc02880451aa235846bc814d02aa07246a48d7d0c7a1d9c222844700fa10746ba89d506da02d42bf8d7f0a4a1a3c00787db0ab9011603d8032804f009c93e4041843600ca018c04102da05440188bb706a623aa018c05100620a341408bfd010a089c019800301a206fa020c03303b2000a018c08503c2010405c8bef020a00cc05c80e91b5a072402280511b36022c65380bf0062043c67680dd0df241ec91240dd808200141868051173602e4020808505da03740f4854881bb03745f781e1052a07a43018dcc820b033c14a80b3020a008c5ac40e9810a010437540b9810a3aa40208051006602140f08003017224d441f8859037d02e62dd816d008201440198003055a26fc149835302963004082404181160144019808500060c3c11b830504a6091c125825101d201040ee80b900cd01060878ced194e36b40e4856500822fbc1d58dcb18220da46e440e980a2022c128824b046e00cc087808501d233b46538dad1b9a072402081e986f20dc4046891b1b9103a6028825104960c140198003061e03a40eec1510052019a0ecc2ad1a89022e0458033000601440dfc2ad137d05b6019800300a203a61568d50817305f4111409f813e04fa04bc05102850216019871f000500ce1878033197a014470f8085012e022c68d814d1bee482c1878eb700a2387c2498097010a0d4c68d80b91d7213740b6872d2102039c3b3898d083a35a4759836d01d100ce18780511c3e00cc04280970aea3adc26e8eb8812f387c75d84a102aa06fa019c30f00a200cc042cdb91c3e4f140a583531bed00ce187800300a2387c05f849302da1cac83d8085042a39340f0820d0e5e00c40cf803324fa40747378023004e093468d809702aa3aea04bc10718ae263421f84471d66192455585151d7902168f580971bee02140dfc3531a3506ce0f08224833706fc8398322832b3ddc76c40138fae004c9a74193808a3a1a0c3c9b10d8103c6575912100c1037e568849d0705033618f82df167502ae06089e0808f12c4090400b801600f601e80d28017037c07886e1019a02dc894867b06121adc00580ab02e614ac0c3800706124ac40a391f1008e1da40908501093a141a0c3c40d028e0e742c9864081e303341a680df801605cc02380df0c1e0ab424b87d71af9037e0058173007a03c2066c0df00a205cc00581270ee22ad40668513127103c630784970fae3aea06fc17322aa0e041c3803d225236e47588eb30d5635a2066c00709360742005c173027a037c344800b14b605cc09e817100a200f403a804701e6084c07880cd00ea011c079849f030e39bc0dd8d1b262a1fd20c3c2130182061c1568d6103760af466d82d50fea1d9411b91c281e732841568cbc81e305cc02380ab007a296c03b806701fa03366a282ad1b7101de19882fd1351002e0b98127027a02ac0b88051007a059c00580f10612096c12e8077032603cc4008479019a19f419781d9036608ac0cd84a507860f240ca41b9884a0bec198419588ae011c25e8121249624820c9c173032501de078830902e61f5c266803d00ed03c60b88127001605cc055803d061a03c42af8b4c832704f406fc0df22a903c60dc81c1171e19f419140ab82e60c1c06d803d0156058402340ab860e05cc05540db894a404c3eb40958962288a03bc161000500f60b9819301b60e2c02491551e06049c0c983f701b60e2c431831107d2012c01e8457009245540238095075e)) (q (ReplayFast.packedGroup 6 0x1eec2c581b10b4a0a8432a80b48083002420e86bb008207fc05c8a3113121694041801e817714fc04a8009083a018435d8f1d017214fc2d29115075102e62d882a10caa02d450092a3060207fc4c440b5893a148428c866f1805025600480950a7e3c741898541016902561e98c5510461ee44128c290d7632341cf85a5054207fc4c9873f22220c4a030c09500c212dc05c84a5202502e62588a2e80c300240308095096e1294809886510c2114c8368a330caa05cc7b48a01146e0324928409580b20d042528a4709561bf451d406180b2018451684af148e025497b8a3a812b12dc05c406180c24bdc04a40b9896a28b205ad1150899029600f899080b3029418382f505e60024916800700b10296183922d1fd20bd40048007014902a615082a4814b104c098822c812f04d40988fe9045a104a044c31100161a92042c2dd03bd02062d7812480fb0354114407b8cc6259203cc07d00f101a635b82d080c31b4c0a2405d83d60e3a004c00300120bf400480850172018402e800900f61274592808880bb002403d8061093a2b5c952805c80c3002405a80bb00d20184868805c80c3002405a80bb00d21adc0308081157e019485d85a5000a06a478b85631aba0ffc0c087d500b90206052807b00120fc433c8081053220ba030c0a500561adc09b81ad012e107407e80a900c219ec32e889b033636b2054c0090fe60202034c00914a60184326807b014a19b49e3806906160a5c42885ad0d8220c41f881ff06022702034c307278e433c7f48a5300c22c94034859d25120ee41af80a908c101a605280090c9a3fa403d8089017e25543c9806903fe4df205fca271622029429181ad038239da05dc009010a02e657a830103fe27d205ac07b090602d406693bb17c102d603d84b5095602d456b93c7160d02d659280979e062afa042c09702e6062404240a9826202ea04bc0a500f612dc00487df10421bc404b8069168a3c9404481d715ad022600481ff0111025e052800900f612dc3ef88210de24e84339913b0256025c331849d104e1bcc042814302ce139422b9070812f00242c981b6810b021403d84830da6133425b80091f7e01ec25b80a50fbe208c042806900121ab45838b4507e226f2044c30113ad02160528089254a021403d84b70fbe2084378800900ba14a2044c1ff00d20294339807b096e00243ef88210de202241f880918de21ab442a81b68113002436189c0810f05cc74483e507be01240354085801201a44d8408180d22b8203dc0a9010e01ec0488085010201840458a92810b01ec2af8097014a021c03d852b0ece020403486fd01220184042845901fa02246ea8dcf061a00145c79113001608dc03a8ddb1b3607540b584df04fa37343a783b30ee20eac0948d451b961d249e240a98abe01ea04bd18500f70244591808715fe020403080a50012193404b807b102a1ee447340978012025c17e8008812300247b38091159602a417f92a5139902a67b380a50102024443f8acb16120c2451a81f51f7a412440d807a81233d9c5928b3b014a021c57f808100c20b740bf87df1046422411740858102018404380a5157e004458c4081810a4614040408b8272126a042c08508660202042c0851ece0202044c0fd095e071c6e38ee11c521d9c06c8dfe810b0204042826f15ea02943ef88270e4e021c55f80fd093604ac3b38f1902ca059c0548089061a2792044c08104de2bd405287df10421bc400486c321a226ca042c0a50102021c004849b0256021417e82e0810b02040048085022a412440d9188810302940448acb0116020459d4089814a022c59d808717c22bfc07e867901120a6416090890122208c81a8b308113002432a82c5014a022c59d808717c20224591847515fe03f433c80090d5a227c7ef874b0cfa14fc59884ff206a209441090450eba1fe44018a3505760814182909905f2107c3b38dc0812302240bb8b22811702242bc8b228113021c57f84af0012022403d808b1676024404bcacb060207fc4e6409183ae0022045c00914a60bf456540898cba021c57f80a5102a203c8448f1f1ec21c8462a8b3b0d6e19ec5f58a5321763dec5658005146a130414e90c11f7601d487786e102c606845cc912b1661021e7978087011228d418290111cd63fa407681350c660244045846905c90246232907081173cbc0458061014a2cec0438089146a39ac80880ed060a3fa409a802d0c7618cc10283fb16462d8406984570a660cea045c0871e5e02248508a348113021c7978089278e2cea044cf2f014a002432a808700d207fc4d884191399021e7818f2f15963cbc59d8085814a02063e1800880f700247928069165501ae190800501a501a63168f1d03ca0d1c2e280d707763ff41d3858d0bce24fc31f8be880bb0bf45e140418d760fec78e862d0cc625941dd846917022e74875400980120174020806909ee0182034c7890011010600493c700120edc020830520223fa4098813506a200b2020c36700d610a41b785db01fe208c3dc8041067a1aec034800903fe0c6403d817b05420dcc2d28f1d0842018203dc06900820cf418c817b0e7e0dca035c009097e4084232800880d3010419e8009096e0176781836680833cbc004403385361acc328824880130edc1bb800906ce010421484af006601160438307216d) (ReplayFast.packedGroup 6 0xc1403580291c7a2ff42b280cb029100a671a813f1c1647c46074013803a0c4401880290e0605cc01b8139003a0014014802d03fe00dc09e8031060a18240018075169e06fc18880450d761f5c00981450126016c0294037803a000c0028075005200c4182814723e200dc1078e5d1bce056c68640378062007401483110e0600b40ff803102de011400e8311005205cc182854d00e245bc00280750d76036c997814501b201540294029803a000c0028075060a0c44375803103fe00dc5a78609027a0584079821302f600bc030802902ba2dfa01bc1ff22de1cfc0ce4031803a1aec01882ed024a00741828311008a00c40b98139099a05bc0b8802d03fe04f43048b4f05da001435d800300ea014c01b827f007a01fc02783b10b5617140be805b80e2036402ac5510e6d013e03a814f04fe133424285f50c5a184c06c81131cbe0abc75e403d80960d641eb86ef074900de03a84cd0dd6127c29e8569009e00f41d885ab0756062c0f285c506fa00dc02a8ca1198e33143558ca680ab0304109809b00e21c242a886dd11961ddc77c404f80ea00f40f28d15174a044c0dd82ad1a3500f60cf804b0cc6016a018c04f003a0c140ff803102e60114375853d22de035c0ce4031803a45bc01681ff000a0c1402280311d0205cc8c2853d0e7e036408a4031803a00140228031007a0344027817e807b00c4894800b003a0c44016800500ea000c02981cd0556279c75e83b30a0500c600e831102de05c4018916f000a0c1409d803d0c5618ec3428443082e0bdc0e085a903da0e14025403d803a04ec018831122de0014182817102de44540e081ed00960d642288a7f05460bdc1eb85a880630074188916f005a001418284ed024e03ec21b803103da4cb40e04031803a0c440028467051d00b600e831102e2357403c865d001609dc20a401d80620c740048fe9011e006401e80bf008a0bd409c8131005a007426680ad0cfe07fc03e80b8803b023c02a8019003a02fa047c0551fd200f473582850c8e0a8c17a80a9040a17bc13480f923de3d8c088833280ab3fa400c80bf01d20554067926f24fa02fc0478e6b01520a8c32382371fd200f43448009008a0154200876701b6371473c8e5502f206bc059815280ab17bc1dc8333023e052201ec0bf03fe00f400c80511fd2034c7148e3d01ca079c6058dc702aa0ecc021810d1cf60ee476d8ed924fa2e44063836b1cae3b7424c8195006a071402a403d863a00c601e8097017d00269c281ff017e00c4937800902e601f44f2403180624e1200ec01d03fe01f671e863d02ae0c5a018c05100d600c4028806b050a081435d8b9109f6039c03e8148823f081435d8bf6816701241bf80b2822317bc10286bb06fa0f0a07cc02d260a06f207ac4bb036501be162828a80d317d403a4065896a04bc1f8866b053a08e407e82cd0eb61e4c11a40399e0600e403281c3048601a424e806f0b62040c40790030e76122a034c0390b6201645668069252228da034d0d100cb00e402c806500d226d407a824316121514184801481eb04bc24e82fd023d01a6032803900b2007c034875304860a0c53940698b6204bc0f986f680cb273c01c8059159a0444545403980b20d6c20780f901ea1adc8d5806917e6019412181ef00de0eb40978039265503e607a840f00b20d6c0d5843b235603e4121806f025e0eb401c93ae81eb03d4868805906b6103c21d83b501ea03e406b806f087a0fc438040f5873e01641ad83b502ca03d41d6416394c64a4457c401d803a080a081c6550d81014e18281b0804f1294029401d803a009c67140e9850249ba073d38501a6014429989e481ab41b403740bba772050a023c0a70292029c0288bb103fa080405d402595ba2a6449689dc801b0f6400680050622009437e82db0aca082400183af060a2d3498a873f02da011a006c0e901ce012418881b70c6a071c0068003020e058c1d780d50412011e182830904b649fc01084bd010a011c08141c7862215920dfc20f04261b1c0df8210836f0c440db8564837f057465141b79be20c4407380e9009203541d792030aa60422089cb9f01a10036089800c83670f542558344823f12ac08f865e8357007c21d41a98cfa14fc907419b8d3a01d20cbd1b5044106261aa8271072106060b9800e8193197429740b3805a0d5c1e092f5016500260648008808317c402040618be2018202cc5f100b103c62f880f08033006400441758be205d20bfc197001102de05b800880cb17c4032417d8be211720bdc8d3001105de386800882db17c44f641658be2135a0b1d0f50011055e2f8893482ab17c40ed4151a70200220a6c8430011052e9b28008828b1ba40044135a6260022092cbf10011045e71d8008822b1a5c00441138c0a0022087c5e30011041e2f08008820b177400440ff8b820022076c5bb001103a61f3800881cf0f8400440dd87b6002206cc5f10aed03561f1800881a3185400440c5899e13ec5c6847708ca01d40628b9f0226035408980d081ab2ebc88f8ad5100903460628b52819b197483840c980324e1205fc2f3054618cc17a8fe90b3e0b9a05dc65d0f12002c1ee40b988d20d7422840b5893a113a04ac18f14a10106004806100820e5c57588210de21b0c0ff898a8083461404a8061017600242d8841d0d76010424e93c10726))) (q (q (ReplayFast.packedGroup 6 0x94035829910aa0b141f8858f077a06b408b83f880ab001c00b805515ba0f2c026802500b2001c00b805515ba174c1e58027004a26b409086c307d6205c40a880f048629ac4878c290eae3c7c32e86730a0a444436a82c50a7e018c02b4059808e090c25b808280ab015402c801d000a00b44088007033501660098059048600fc42280cc807f001c01f4059a5260092026c007002e009c0128b29158a00b45428a2f009a4a2c4129045251e2c8400980590d0a00fa02cc007004e005c5628a85004a01340168a2f16524a2c4129045251e2c8400e80051022100c4e4404d800e009c5948017158a00b451785db150a19cc01284270b6a194c0a59359139100fe0058108802f001c013804d002e109c3e18b28802f001c026829d004a00fc00b804721a2090c52381f510161dac3dc929f0269005e003803f13ba001c01f83d505fe07cc012804d053a005a01fc03f0f86013201fc04d0022090c023804d0022090c32e82dd004e0094285832d0242155433f803e809b0884026802700d101360038a98804f009401380590b6e01341108891077d0136013805903e6000416e8121004a01341fe865d053e1dac7de4059800e000401382dd0242009432b832d13ba29bc017404d800e019401382dd0002074c17f80250b6e090c3278f2f0536063c02c87b10eae444407185050a521a2c53c8891009901662db8364809b063c0f985b70536205c40a90bf03961c1a018cf2f0091009e79780070062461456e83fd00ca090c012804d004e020a026c04d0062016437e8007021203fc00c918502ee07ec1868553062d016602c86fc809b001c8c28abb14d62b740b3804d249101662528059021e001c2528019006246145358add004a01942da82430c9a1f7c4128c2900e703740a64059800e00c48c28add004a01942da8243036a04847f64031a30a001c01283cb15ba29ac32980b724a2011c0904025800e00c402c8243004a2ee45a5802d03fe28f403885db05e10096018805907760092014c299059619b43ab908901c60ad41608191057d009603980290486001c326802480e7090c333864d00e60bf414d90b280e7001c331824300e600a453585c50776097c78a81d28053024c01440738052090c326830100f200b40ff898b005e176c1658b9508ae01ea014c02900e601e61dd812080e700a4487807301da198c121864d00f201f4535825f102a13cc1dd81ce80fb199c32690b280f300a4121864d000e2c3454c867915ba08e41178b290eb63d3c02682e08053001c8c284cd01b600a2039c00700e601e40ff8207000501e6003810b15b901ce121806f0006243c17e8a6b15760b2c3338fcf218e208a037c0070016004c084405982360162034c2fd05c62a1202cc1a3016e001c5a580310caa49443e1830115a607fc03840318912001c0a880310486134402ac02d03fe0e5c1968271003a001403a4031800e0f54110867302a2174c02c832d0b6601540168fcf072e2094018827103e23ecc29f823d25fe06843bd83f880ab001c1ea83cb0242015202cc1ff21a2001c1e583d5044219cc0a88fcf10423d3c14c839721fe0164213404980922f1a032c007048646142684059800e0f5429580590d8900fe2138221053612241de803f0ce613f432b83f10c4a24cc45140618de22f0413c4059800e129437e80f4807f0ef425286fd0985001e003803980320452003c0030abe001c781803f007201649528427079601841de403980b200fc78184b3000e0194212840907e2011c1dd803905d2116433585370552232a032c065080e011c1dd8039062a4ac422c866b07890196868812f00c2112c14d8bd30eda30a4023803907760bbc96792b080c34344023803900ca01cc1e9403f800e00fc0238038807f070c781800700b201840b38051007e0bf486883bb211e4ac4015812315a500fe17e803f00d2127486883bb211e4ac40158123158d01a62d8810310321bcc21684e680c33bb4003403f895e12ac55c40079e0601a402c800d00c2001c010845900de102c05d400780b2003403380fd217619ec03080070d6e197444d808900de130401f8d9b076613743c7406180b20182037c059001a001c9ba806680d301640b98121001a001c894806701fa430c010867b21761974044400d801a06e2030c1c30241003618080768017420c037807d025201840058c0b000a01a400684f880df01f409480610092002c00384750cba11e434c869f05ae420c2b28bdb152a0742034c049000e2ad43b881d080c3002c0309205028501860248007099a13ac005847708e601f40308069174e05040028af103d60312034c47300c211dc11d9145018901868a2806080933d9c0058049043e01aa024c0071ece126c09986b900d219741fe8479011601bc1b0807d0d32012432480b100f101f6005806a80f317bc0c2406f9ece001c045806f061a034a037c0071ece01a432e908308f211ec045800b0d320c340378a9513c901be16b800b13ca2f6c26340699ece002c2a9806a80c302342a480e500d1016e18a82e305d101560cb832c80a713f435691c905321f1c3aa806f0e81013e10c858509b6134c89740459ece13ba01ed29f00e100de33384ad08b24ea441188270f721bcc3488695058a034c035800502ce01d42fa84e8806319cc1b1402d860a0072014c013003a) (ReplayFast.packedGroup 6 0xec00a85570a7e006c97b89cf1e3a01c4048808107e203544f5401b815a26d47098d5b1f75006601781ff05fa29ca008c00d00024a2c5758449096e3d9c545400d80224344008802d018a000400680070caa02fc37d8815101e3d8400c801b01c900663dc8018803743540f990fb1ece020a00cc01b005d004600081730022006404b81b10012040403540198002006400481ff000e1954019805f000500ce00280070b6200040b984cf0baa00cc0f882710d860c0408082170332384440b88151d1600d40c68fb30f761ee4345824104c617ea019c02f05963cfc01380330ec22024646929f0a1d00ce117906d009900660728011800e19542d882dd01da001c2d8929105fa462405780b1102a1ffc496801a801b028404b4007801a001c01690d100c601a403e807f017e46844a8876b0166198c2e2825e800f000400893bb000d004600092a5001a006402c807900fa018c03f937700ca00443af81a700fa08bc0394011801a01f403f937700ca19b47d987bb0fca23440d0853f034e179c03980df0a720fc41a482c308610036000800d00220d6c01e80f1006620841cf8f4f006e04bc5f2403d896e00da019d0d1006500de7b3840e80670034008835b0ba610ec0f98019081e04bc7af83ac80333d9c00040118002003401b80191ece11244108f4f1fc2208c00884cf019e0a6c238846f006643fc12c80cd013a068a00cc0370032004401740378002003401b935310461ee48448463045e32346028424806f12dc06940198002003400c8449104642242e9803704ae10941178462806f00040068019089200042d98667001a174c3288257097e208c3dc88250f7605cc27a402984ae102200cc4b71ece4d0c204400d805a46140ff81ab0892209441187bb2112003422f8453066e4ddc46884050a7e44541178406801b07fc01681ab0002002400282dd096e112441187b9211220943dd8fb30cce133c00684a30f661edc3da90810ee61e44014801907a619445c5822f05320b3c64640298f7200bc181801ba53e194401440198b6609c457488d1003602f4984400d896e11244108fe110461ee43338173028604ac3e7848d07de186c2c384110682003401e802e801b112441187b9104a1eec7d990bf0cce174c0b984cf114209c4468801b1c2a09042ad8262800300ec0258001098a005c006802d00260074049806b00060b140b68101222a06c400c80db01ce038c2154019805a010430e8b46801b012c00084c5094a005c006803700f6028c02780dd0032023c24e807c8033194402d849d0df602e402a806d0031016e059806300b204bc105404f814603bc027871905c620847a780610116103a027c04f159a12741ad404f8ba619448e78c05009e016a051c0ef0a02008405f849d0c8619444108f4f0116301402782e8811707dc8d08070806f131400b84570006140401080bf0c86199c41187b9010a30143288690801b012c00084c5083a129400b800d086a3bd400187350a02008405f8ee7047e047408c834705d100360258001098a005c03d80030a02008405f811d0c8619442e98119180a0ba4192851110490006025800b011a00040659185002e1ad432580030042003401b80be80bb14fc88a84048097022c02e8f0d0096333c0a4816f00a2004c00180750156084c38487150146447c39e40a382de00ec79783fb0a9a2ed407080d902ca3c42045c05d0096125c705808b02823c3420e8ccf00a2004c03a80c1245e1c1438783fb0146038477480d701b21cd47888ef702ca14c41d08ccf074e16b41d79291228634e2051c01707f60d1c07080d91e220594298849d03ae038c047408b80ba005c0058f0909aa004c00b803b0006003422c802080bb1bf400b84b109560342025c017009612ac258805d000600fc79780da80bb005c02584b10956004c09e8003092e03a417e808a8097005c0798e3502d205ac03584d5002e1364051805d1e2204a41cc83d71dd2012c43181e30326060a079c0031afa05641888ee081a73d9c204403b814e07fc01d915f21a202b4069403b814e00ec07981490b9a029c0b8804b06860e9a079c16f029100ee053803b00a20522022c65d07b9001e003804481db001c0b140e9800e03d2073c00703110396003817481c7001c9624095800e025206fc0070561028600380a081bb001c06f40db800e0cd2068c00707d90216003808480bf001c02f40cf800e138a066c00709c1032e0038108818f001c13340c5800e08ca05fc007097902e6003891c816f001c4dc40b3800e11f2058c007141d02b6003830c8153001c52c409b800e28b204bc00715f1023e0038b3e811b001c266408b800e2b42044c0071475020e0038a8e80ff001c1e7407d800e0e6a03cc007072101ce003838880d3001c1c14065800e0dea031c00706a90166003834480af001c4ca4055800e274a026c007138d009e00389ee804b001c5284019800e2cba00bc055002e004c00e86bb024a0bb40a14017800e009401385b50ca6015400c804d002e2b7425b8a6b0fbe2094614810700e5009e0038017079600b41cb822107aa01540268025096e40044128823185241148448027048607fc941832d07f244440828299059608bc29f858f25ca0ef2013c00707aa005c1e5802d072e088402684b72002208c8448821002619cc02a8027094e)) (q (ReplayFast.packedGroup 5 0x3a4c0028ec08027002401d800700ae147405b40038002006c00a8f670076001c00e80130005007600b8009230a02b40114015801200ec003808900aa09c4007801700ea00140288022801300b401d8007000702fc00140078076002400a871910421bc40038021003a14045c3401d803e001c01d8337003a005400584b10ba600a4009802a803f007400f402b899e032a00ec01d26620074003802b03fe0cda015c01d005a001c229845f002a1c6441287bb1f66234497f805c803b001c797801d0b5e16cc18a83bb066d007679780150e3220943dd80070ba600c41e4801d0bf209ac0158033066e029c2e68bbb074500ce2e980151e5e12c400380288057174c00a8719104a00740188f2f005610740039115080a13fc8998033066e07cc193832924561e141ca845f025a3d7a019d0d108a6250c22f401d9e5e007400380010a7e445420285410a360c52018c015003a12c400080c90fc100ae0038f2f0811007e0248000803b007c01080150962001c2e98337005200b400e8453000a165a010c0310001007e00082db20cd003e0078000803711a40054007800e00663c48000800f001c00a85830e4e12dc2e98019025e006c0b3803b02be095c26540198012001c00c84628037133c01f40198012001c00a871910461abc000842507e226f408d82e8802b000400b800f82e6003a004c0010026002400b800f801e0004005808680130074009802d0d76000400484690b4a031c150809f00890026267806e800f005400584830012408400340158022001e0038016802306040004009811a05cc004400d82360002004c00b011a0f6427d4007893a02d40d2882080030004868800d00220024003844910421bc437d80850012001c00680010022112441086f10df6208c8448667005a174c03380150a7e151c09b82f1059608bc556848700ed0056003800d001200040088449005a208437886fb10461ee4646806680230024000802d001a174c00380110dae008437d880f1e3e4a2c5394011800200b400389b5002202bc41040098caa001a000c0070caa006400a8001000a00240b98f67017600040b98019002a026400289e4803300342e9800700020044411882121121bc437d801903fe029494982f1005e01c41178fe5130d006600382fd0055005600c803b0029006600380c300210056003800d0022208437886fb002a208c3dc90890eae0004267802f003209cc13a86670ff608bc60382cb0532156402180f7111e1a4c01a82b68033001c006801110421bc437d80150cce16c42ab853f23162dba00ac00d002220847a788251f66174c00385b1000205cc00f80190ce6) (q (ReplayFast.packedGroup 3 0xfc435880050cae13f4000818f001201a4016807f00f226f43e991c90e8e01943e387e5222206840d44009800a001c001801900e60fc432b84fd001203ac03f400985f607cc14d8840800b000c003800d0165000e01d8003001a002c0078017093a0024038827106020012004c0110076001c0058003001a19540078017252e12740c38817208a002400086bb005e0a64947851f004e01342f3877d0b49004600592970025002e0038003001a002401d85b10002015c32a80250016005c00884750162026c1f880528017001c01d800900ae003404a80250002000c32e849d256614fc2a080a90cfa1a8488a800a800b) (ReplayFast.packedGroup 1 0x39000e000c000802100b100060018007000200140238062800b000c003801900e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31437 : (runProg 6 (evenMask 217) (s31437,get4 s31437 0) p31437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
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
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h31 h64 h74 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u101 := (R u117 (R u103 (R u102 Z1900 102) 103) 117)
  have good : Claims4 f s31437 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1059 117),(R Z5214 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6292 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2892,(R (R Z7387 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z174 68),Z4252,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1210 96),(R Z5478 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2293,(R Z6690 u110 110),Z2293,Z2293⟩,⟨(R u121 Z3036 121),(R (R Z7626 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4620,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u26 Z1518 26),Z5793,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6943,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,(R (R Z7841 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),Z4732,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),Z5870,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2718,Z7173,Z2718,Z2718⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z5234,Z1105,Z1105⟩,⟨Z2193,Z6374,Z2193,Z2193⟩,⟨(R u57 Z2921 57),(R Z7447 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4354 u91 91),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1279 121),(R Z5497 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2371 u14 14) u42 42),(R (R (R Z6747 u64 64) u74 74) u128 128),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R Z3099 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4650,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5818,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2611,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2611,Z2611⟩,Z3460⟩,⟨⟨Z917,(R Z5098 u91 91),Z917,Z917⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R Z6026 u64 64) u128 128),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R u117 Z2742 117),Z7212,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4170,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1154 u31 31),Z5294,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2230,Z6470,Z2230,Z2230⟩,⟨(R u121 Z2941 121),(R Z7508 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4393,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1364 u31 31),Z5556,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2433,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2433,Z2433⟩,⟨(R Z3179 u64 64),(R (R (R Z7737 u31 31) u94 94) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4678,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5837,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2667,(R Z7040 u74 74),Z2667,Z2667⟩,Z3534⟩,⟨⟨(R Z969 u91 91),Z5161,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z6118 u74 74),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u117 Z2783 117),(R Z7260 u31 31),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4221,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1177,Z5310,Z1177,Z1177⟩,⟨(R Z2266 u42 42),(R (R (R Z6568 u64 64) u94 94) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7567,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z387,Z4420,Z387,Z387⟩,⟨(R Z1470 u31 31),Z5573,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2472,Z6905,Z2472,Z2472⟩,⟨Z3257,(R (R (R Z7795 u31 31) u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4710,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨Z1805,Z5854,Z1805,Z1805⟩,⟨Z2693,(R (R (R Z7106 u64 64) u74 74) u128 128),Z2693,Z2693⟩,Z3579⟩,⟨⟨(R u68 Z1008 68),Z5179,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2062 103),(R Z6198 u31 31),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7304,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1069 117),(R Z5218 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2126 121),Z6322,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2901,Z7395,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z182 1),(R Z4336 u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1217 96),(R Z5484 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2316,Z6702,Z2316,Z2316⟩,⟨Z3052,(R (R Z7632 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z546,Z4628,Z546,Z546⟩,⟨(R u96 Z1588 96),Z5799,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6949 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3375,(R (R Z7847 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z859,Z5065,Z859,Z859⟩,⟨(R u68 Z1860 68),(R Z5958 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z7185,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,Z5282,Z1118,Z1118⟩,⟨Z2207,(R (R Z6400 u64 64) u128 128),Z2207,Z2207⟩,⟨(R u57 Z2929 57),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z281,(R Z4359 u91 91),Z281,Z281⟩,⟨(R u26 Z1293 26),(R Z5501 u91 91),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2404,Z6795,Z2404,Z2404⟩,⟨(R Z3103 u128 128),(R (R Z7687 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4658,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1672 1),Z5822,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,(R (R Z7015 u64 64) u128 128),Z2635,Z2635⟩,Z3467⟩,⟨⟨Z930,Z5106,Z930,Z930⟩,⟨(R (R u102 Z1976 102) u110 110),Z6050,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2750 117),Z7220,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4178,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,Z5298,Z1158,Z1158⟩,⟨Z2235,(R Z6494 u94 94),Z2235,Z2235⟩,⟨(R u121 Z2945 121),(R Z7512 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4400,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u26 Z1397 26),Z5561,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u103 Z2441 103),(R (R Z6873 u64 64) u128 128),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3183,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),Z4686,(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110)⟩,⟨Z1765,Z5841,Z1765,Z1765⟩,⟨Z2672,(R (R (R Z7067 u64 64) u74 74) u128 128),Z2672,Z2672⟩,Z3540⟩,⟨⟨(R u4 Z978 4),Z5165,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,(R Z6142 u74 74),Z2030,Z2030⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z7271 u64 64) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4226,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1181,(R Z5423 u91 91),Z1181,Z1181⟩,⟨(R u106 Z2271 106),(R (R Z6628 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3001 57),Z7581,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4596,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,Z5577,Z1484,Z1484⟩,⟨(R Z2479 u64 64),Z6914,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3261 u128 128),(R (R Z7816 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z765 15),Z4714,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1822 4),Z5858,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,(R (R (R Z7127 u64 64) u74 74) u128 128),Z2700,Z2700⟩,Z3591⟩,⟨⟨(R u68 Z1015 68),Z5183,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z2067 102),Z6222,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2845 117),(R Z7322 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,Z5226,Z1088,Z1088⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z6346 u64 64) u128 128),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2908,(R Z7424 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z213 65),(R Z4343 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1226 96),(R Z5488 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2321,(R (R Z6710 u64 64) u128 128),Z2321,Z2321⟩,⟨(R Z3073 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4636,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1638 96),Z5807,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2582,(R (R Z6970 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3412,(R (R Z7852 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z887,Z5070,Z887,Z887⟩,⟨(R u53 Z1888 53),Z5974,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),Z7191,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4130 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1126 u94 94),Z5286,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2215,(R Z6434 u110 110),Z2215,Z2215⟩,⟨(R u121 Z2933 121),(R (R (R Z7485 u64 64) u110 110) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4363 u91 91),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u26 Z1305 26),(R Z5505 u91 91),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u15 Z2411 15),(R (R Z6805 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7711 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4663,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1700 65),Z5828,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z7031 u110 110),Z2658,Z2658⟩,Z3486⟩,⟨⟨Z940,Z5110,Z940,Z940⟩,⟨(R u103 Z2011 103),Z6090,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2755 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4186,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1163,Z5302,Z1163,Z1163⟩,⟨Z2239,(R Z6518 u110 110),Z2239,Z2239⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z7528 u94 94),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4404,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u26 Z1409 26),Z5565,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2455,(R (R Z6883 u64 64) u128 128),Z2455,Z2455⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R (R Z7762 u64 64) u94 94) u128 128),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z710 15),Z4694,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1788 u39 39),Z5845,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2677,(R (R (R Z7081 u64 64) u74 74) u128 128),Z2677,Z2677⟩,Z3548⟩,⟨⟨(R u4 Z986 4),Z5170,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2054 u38 38) u39 39),(R (R (R Z6166 u64 64) u74 74) u128 128),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u53 Z2807 53),(R Z7287 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4234,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1186,(R Z5427 u91 91),Z1186,Z1186⟩,⟨Z2278,Z6646,Z2278,Z2278⟩,⟨(R u57 Z3011 57),(R (R Z7588 u31 31) u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4606,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1495 u94 94),Z5581,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2498,Z6920,Z2498,Z2498⟩,⟨Z3331,(R Z7827 u110 110),Z3331,Z3331⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4720,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1831 4),Z5862,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2707,(R Z7150 u74 74),Z2707,Z2707⟩,Z3596⟩,⟨⟨(R u53 Z1027 53),Z5187,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2095 57),Z6246,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,Z7341,Z2859,Z2859⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1099,Z5230,Z1099,Z1099⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z6354,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u57 Z2914 57),(R (R Z7433 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4349 u91 91),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5493 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2346 u101 101) u110 110),(R Z6721 u94 94),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3088,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z563 4),Z4644,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5813,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2607,(R Z6983 u31 31),Z2607,Z2607⟩,Z3418⟩,⟨⟨Z913,(R Z5093 u91 91),Z913,Z913⟩,⟨(R u102 Z1963 102),Z6002,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2737 117),Z7200,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4160,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1130,Z5290,Z1130,Z1130⟩,⟨Z2222,Z6450,Z2222,Z2222⟩,⟨(R u121 Z2937 121),(R Z7491 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4386,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u26 Z1313 26),Z5551,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u15 Z2420 15),(R (R Z6828 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4670,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1736 u42 42),Z5833,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2662,(R (R Z7035 u64 64) u128 128),Z2662,Z2662⟩,Z3503⟩,⟨⟨(R Z964 u91 91),Z5114,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2021 103),(R Z6102 u74 74),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2762 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4198,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1169,Z5306,Z1169,Z1169⟩,⟨Z2248,(R Z6542 u94 94),Z2248,Z2248⟩,⟨(R u121 Z2973 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4412,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1439 96),Z5569,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2463,(R Z6888 u74 74),Z2463,Z2463⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R (R Z7781 u31 31) u64 64) u128 128),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4704,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z1796 103),Z5850,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2683,(R (R (R Z7094 u64 64) u74 74) u128 128),Z2683,Z2683⟩,Z3568⟩,⟨⟨(R u68 Z999 68),Z5175,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6182,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u53 Z2819 53),(R (R Z7291 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4244,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1198,(R Z5474 u91 91),Z1198,Z1198⟩,⟨(R u106 Z2282 106),(R (R Z6670 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3015 57),(R Z7602 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4612,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1499,Z5585,Z1499,Z1499⟩,⟨(R (R Z2504 u110 110) u128 128),Z6933,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3351,(R (R Z7832 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z4724,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),Z5866,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2714,(R (R (R Z7166 u64 64) u74 74) u128 128),Z2714,Z2714⟩,Z3632⟩,⟨⟨(R u53 Z1043 53),Z5191,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2102 57),(R Z6278 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2881 u64 64),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1062 117),(R Z5215 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2121 121),Z6298,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2895,(R (R Z7391 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z175,(R Z4314 u91 91),Z175,Z175⟩,⟨Z1212,(R Z5479 u91 91),Z1212,Z1212⟩,⟨Z2295,(R Z6694 u110 110),Z2295,Z2295⟩,⟨(R u121 Z3037 121),(R Z7628 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4622,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5794,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6944,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,(R (R Z7842 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),(R Z5058 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),Z5871,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),Z7176,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5278,Z1108,Z1108⟩,⟨Z2194,Z6378,Z2194,Z2194⟩,⟨(R u57 Z2922 57),(R (R Z7449 u94 94) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z4355 u91 91),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u121 Z1280 121),(R Z5498 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2374 u14 14) u38 38) u42 42),Z6750,(R (R (R Z2374 u14 14) u38 38) u42 42),(R (R (R Z2374 u14 14) u38 38) u42 42)⟩,⟨(R Z3100 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4652,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1659,Z5819,Z1659,Z1659⟩,⟨Z2613,(R (R Z7005 u31 31) u110 110),Z2613,Z2613⟩,Z3462⟩,⟨⟨Z922,(R Z5099 u91 91),Z922,Z922⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z6030 u74 74),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u117 Z2743 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4172,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1155 u31 31),Z5295,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2232,Z6486,Z2232,Z2232⟩,⟨(R u121 Z2942 121),Z7509,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4394,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1367 u31 31),Z5557,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u103 Z2435 103),Z6860,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3180 u64 64),(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),Z4680,(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110)⟩,⟨(R u102 Z1750 102),Z5838,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2668,(R Z7042 u74 74),Z2668,Z2668⟩,Z3536⟩,⟨⟨Z970,Z5162,Z970,Z970⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z6126 u74 74),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u117 Z2784 117),(R (R Z7261 u31 31) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4222,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1178,Z5311,Z1178,Z1178⟩,⟨(R Z2268 u42 42),(R Z6574 u31 31),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7576,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4590,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u31 31),Z5574,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2475 u64 64),(R Z6908 u31 31),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R Z3258 u128 128),(R (R (R Z7796 u31 31) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4711,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u103 Z1808 103),Z5855,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2694,(R (R (R Z7117 u64 64) u74 74) u128 128),Z2694,Z2694⟩,Z3582⟩,⟨⟨(R u68 Z1010 68),Z5180,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2064 103),Z6206,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2836 117),Z7305,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1070,(R Z5219 u91 91),Z1070,Z1070⟩,⟨(R u121 Z2128 121),Z6326,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2904,(R (R Z7396 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z202 65),(R Z4338 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1219 96),(R Z5485 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2318,(R (R Z6706 u64 64) u128 128),Z2318,Z2318⟩,⟨Z3061,(R Z7633 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z548 4),Z4630,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1594,Z5800,Z1594,Z1594⟩,⟨Z2560,Z6956,Z2560,Z2560⟩,⟨Z3376,(R (R Z7848 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z864,Z5066,Z864,Z864⟩,⟨(R u68 Z1862 68),Z5962,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z7186,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3915 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1123 u94 94),Z5283,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,Z6402,Z2210,Z2210⟩,⟨(R u121 Z2930 121),(R (R Z7473 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4360 u91 91),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u26 Z1299 26),(R Z5502 u91 91),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u15 Z2405 15),Z6798,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3104 u128 128),(R (R (R Z7696 u64 64) u94 94) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z599,Z4660,Z599,Z599⟩,⟨(R u1 Z1674 1),Z5824,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2639,(R (R Z7021 u64 64) u128 128),Z2639,Z2639⟩,Z3470⟩,⟨⟨Z932,Z5107,Z932,Z932⟩,⟨(R u103 Z2008 103),Z6058,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 (R Z2752 u101 101) 117),Z7224,(R u117 (R Z2752 u101 101) 117),(R u117 (R Z2752 u101 101) 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4181,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,Z5299,Z1160,Z1160⟩,⟨Z2236,(R Z6498 u31 31),Z2236,Z2236⟩,⟨Z2946,Z7514,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),Z4401,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u26 Z1398 26),Z5562,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u103 Z2444 103),(R (R Z6877 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7755 u94 94) u110 110),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4688,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1773,Z5842,Z1773,Z1773⟩,⟨Z2673,(R Z7069 u74 74),Z2673,Z2673⟩,Z3543⟩,⟨⟨(R u4 Z980 4),Z5166,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2047,(R (R Z6154 u74 74) u110 110),Z2047,Z2047⟩,⟨(R u117 Z2788 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4228,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1182,(R Z5424 u91 91),Z1182,Z1182⟩,⟨Z2274,Z6630,Z2274,Z2274⟩,⟨(R u57 Z3002 57),Z7582,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4598,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,Z5578,Z1485,Z1485⟩,⟨Z2485,Z6915,Z2485,Z2485⟩,⟨Z3263,(R (R Z7817 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z767 15),Z4715,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1825 4),Z5859,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,(R (R (R (R Z7136 u64 64) u74 74) u94 94) u128 128),Z2701,Z2701⟩,Z3593⟩,⟨⟨(R u68 Z1016 68),Z5184,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z2070 102),Z6226,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7329,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1090,Z5227,Z1090,Z1090⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R Z6348 u64 64) u128 128),(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R Z2909 u128 128),(R Z7425 u31 31),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4344 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1228 96),(R Z5490 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2334,(R (R Z6712 u64 64) u128 128),Z2334,Z2334⟩,⟨(R Z3074 u64 64),(R (R Z7648 u94 94) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4638,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1640 96),Z5809,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2585,(R Z6972 u94 94),Z2585,Z2585⟩,Z3413⟩,⟨⟨Z897,Z5071,Z897,Z897⟩,⟨(R u53 Z1891 53),Z5978,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),(R Z7193 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4132 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1127 u94 94),Z5287,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2216,Z6442,Z2216,Z2216⟩,⟨(R u121 Z2934 121),Z7486,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4364 u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u26 Z1310 26),(R Z5506 u91 91),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2413,Z6818,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7717 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4664,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1706 u101 101),Z5830,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2659,(R Z7032 u110 110),Z2659,Z2659⟩,Z3495⟩,⟨⟨Z944,Z5111,Z944,Z944⟩,⟨(R u103 Z2012 103),Z6094,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2757 53),(R Z7238 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3745⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4188,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1164,Z5303,Z1164,Z1164⟩,⟨Z2240,Z6526,Z2240,Z2240⟩,⟨(R u57 Z2951 57),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4406,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u26 Z1410 26),Z5566,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2456,(R Z6884 u74 74),Z2456,Z2456⟩,⟨Z3211,(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z712 15),Z4698,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1789,Z5847,Z1789,Z1789⟩,⟨Z2678,(R Z7084 u74 74),Z2678,Z2678⟩,Z3550⟩,⟨⟨(R u4 Z987 4),Z5171,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2055 u39 39),(R (R (R Z6168 u64 64) u74 74) u128 128),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2808 53),(R Z7288 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4238,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1189,(R Z5428 u91 91),Z1189,Z1189⟩,⟨(R u106 Z2279 106),(R (R Z6650 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3012 57),(R (R Z7593 u94 94) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4608,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1496 u94 94),Z5582,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6924,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3337,(R Z7828 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4721,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1833 4),Z5863,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2709,(R (R (R Z7151 u64 64) u74 74) u128 128),Z2709,Z2709⟩,Z3603⟩,⟨⟨(R u53 Z1032 53),Z5188,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2097 57),(R Z6254 u94 94),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2869,(R (R Z7342 u64 64) u128 128),Z2869,Z2869⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1100,Z5231,Z1100,Z1100⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z6358,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u57 Z2917 57),(R Z7435 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4350 u91 91),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5494 u91 91),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2347 u101 101),(R (R Z6730 u64 64) u128 128),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3092,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z564 4),Z4646,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5814,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2608,(R (R Z6991 u64 64) u128 128),Z2608,Z2608⟩,Z3420⟩,⟨⟨(R Z914 u90 90),(R Z5094 u91 91),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1966 102),(R Z6014 u110 110),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2738 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4164,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,Z5291,Z1135,Z1135⟩,⟨Z2224,(R Z6454 u94 94),Z2224,Z2224⟩,⟨(R u121 Z2938 121),(R Z7492 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4388,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1343,Z5552,Z1343,Z1343⟩,⟨Z2428,Z6831,Z2428,Z2428⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7731 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4672,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5834,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2663,(R (R Z7036 u64 64) u128 128),Z2663,Z2663⟩,Z3505⟩,⟨⟨Z966,Z5157,Z966,Z966⟩,⟨(R u103 Z2022 103),(R Z6106 u74 74),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2780 117),(R (R Z7248 u31 31) u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4200,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1172,Z5307,Z1172,Z1172⟩,⟨Z2249,(R Z6562 u94 94),Z2249,Z2249⟩,⟨(R u121 Z2974 121),(R (R (R Z7563 u64 64) u110 110) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4414,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5570,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2465,(R (R (R Z6900 u64 64) u74 74) u128 128),Z2465,Z2465⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R (R Z7786 u31 31) u64 64) u128 128),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4706,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z1797 103),Z5851,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2684,(R Z7096 u74 74),Z2684,Z2684⟩,Z3574⟩,⟨⟨(R u68 Z1002 68),Z5176,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6186,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u53 Z2821 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4246,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1203 u32 32),(R Z5475 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2284 106),(R (R Z6672 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3026 121),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4614,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u26 Z1505 26),Z5586,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6934,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3352,(R (R Z7836 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z833,Z4726,Z833,Z833⟩,⟨(R u4 Z1838 4),Z5867,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2715,(R (R (R (R Z7169 u64 64) u74 74) u110 110) u128 128),Z2715,Z2715⟩,Z3633⟩,⟨⟨(R u117 Z1053 117),Z5192,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6282,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2883 u64 64),(R (R Z7366 u31 31) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3862,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1064 117),(R Z5216 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2123 121),Z6302,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,(R Z7392 u110 110),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z176 1),(R Z4316 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R Z5481 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2299,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2299,Z2299⟩,⟨(R u121 Z3039 121),(R (R (R Z7629 u64 64) u110 110) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4624,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1581 96),Z5795,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6945 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3372,(R Z7843 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z851 65),Z5059,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),Z5872,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),(R Z7179 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z5280,Z1114,Z1114⟩,⟨Z2196,Z6394,Z2196,Z2196⟩,⟨(R u57 Z2927 57),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4356 u91 91),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5499 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2401,Z6753,Z2401,Z2401⟩,⟨(R Z3101 u128 128),(R (R (R Z7684 u64 64) u110 110) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4654,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),Z5820,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z7006 u31 31),Z2623,Z2623⟩,Z3463⟩,⟨⟨Z924,(R Z5100 u91 91),Z924,Z924⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z6034,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u117 Z2745 117),Z7215,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4174,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,Z5296,Z1156,Z1156⟩,⟨Z2233,(R (R Z6490 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2943 121),Z7510,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4396,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1394,Z5559,Z1394,Z1394⟩,⟨(R u103 Z2438 103),(R (R Z6862 u64 64) u128 128),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3181 u64 64),(R (R (R Z7747 u64 64) u94 94) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4682,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u106 Z1752 106),Z5839,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2669,(R (R (R Z7052 u64 64) u74 74) u128 128),Z2669,Z2669⟩,Z3538⟩,⟨⟨(R u4 Z973 4),Z5163,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z6130 u74 74) u94 94),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7262 u31 31),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4223,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1179,Z5312,Z1179,Z1179⟩,⟨(R u106 Z2269 106),(R (R (R Z6597 u31 31) u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2999,(R (R Z7577 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z392 1),Z4592,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1472,Z5575,Z1472,Z1472⟩,⟨(R Z2477 u64 64),Z6909,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R Z3259 u128 128),(R (R Z7802 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4712,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1815,Z5856,Z1815,Z1815⟩,⟨Z2697,(R Z7123 u74 74),Z2697,Z2697⟩,Z3585⟩,⟨⟨(R u68 Z1012 68),Z5181,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2065 103),Z6210,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2843 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R Z5220 u91 91),Z1076,Z1076⟩,⟨(R u106 Z2164 106),Z6338,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2906 u128 128),(R (R Z7397 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4340 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1222 96),(R Z5486 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2319,(R (R Z6708 u64 64) u128 128),Z2319,Z2319⟩,⟨Z3068,Z7635,Z3068,Z3068⟩⟩,⟨⟨(R u4 Z551 4),Z4632,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5801,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2576,(R (R Z6958 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3380,(R (R (R Z7850 u64 64) u110 110) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u26 Z875 26),Z5067,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u68 Z1863 68),Z5966,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3970,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1124 u94 94),Z5284,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,(R Z6410 u94 94),Z2212,Z2212⟩,⟨(R u121 Z2931 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4361 u91 91),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u26 Z1300 26),(R Z5503 u91 91),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2407,Z6799,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7702 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4661,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u1 Z1677 1),Z5826,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2646,(R (R Z7026 u64 64) u128 128),Z2646,Z2646⟩,Z3471⟩,⟨⟨Z935,Z5108,Z935,Z935⟩,⟨(R u103 Z2009 103),Z6074,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2753,(R (R Z7226 u64 64) u128 128),Z2753,Z2753⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4182,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,Z5300,Z1161,Z1161⟩,⟨Z2237,Z6506,Z2237,Z2237⟩,⟨(R u57 Z2947 57),(R (R Z7521 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4402,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1403,Z5563,Z1403,Z1403⟩,⟨(R Z2450 u79 79),(R (R (R Z6880 u64 64) u110 110) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z7758 u64 64) u94 94) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4690,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1779,Z5843,Z1779,Z1779⟩,⟨Z2674,(R Z7071 u74 74),Z2674,Z2674⟩,Z3546⟩,⟨⟨(R u4 Z982 4),Z5168,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z6158 u74 74),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7282 u64 64) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4230,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1183,(R Z5425 u91 91),Z1183,Z1183⟩,⟨Z2275,(R Z6638 u110 110),Z2275,Z2275⟩,⟨(R u57 Z3003 57),Z7586,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4602,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,Z5579,Z1487,Z1487⟩,⟨Z2487,(R (R Z6916 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3317,(R (R Z7822 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4716,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1827 4),Z5860,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2703,(R (R (R (R Z7144 u31 31) u64 64) u74 74) u128 128),Z2703,Z2703⟩,Z3594⟩,⟨⟨Z1018,Z5185,Z1018,Z1018⟩,⟨(R u102 Z2071 102),(R (R Z6230 u64 64) u128 128),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2847 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,Z5228,Z1093,Z1093⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z6350,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R Z2910 u128 128),(R Z7430 u110 110),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z228,(R Z4346 u91 91),Z228,Z228⟩,⟨Z1231,(R Z5491 u91 91),Z1231,Z1231⟩,⟨(R (R Z2342 u101 101) u110 110),Z6717,(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R Z3075 u64 64),(R Z7649 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4640,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1649 96),Z5811,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2601,Z6980,Z2601,Z2601⟩,Z3415⟩,⟨⟨Z903,Z5072,Z903,Z903⟩,⟨(R (R Z1893 u38 38) u39 39),Z5982,(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R u53 Z2735 53),Z7194,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4134,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1128 u94 94),Z5288,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2220,(R (R Z6446 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u121 Z2935 121),(R (R Z7487 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z334,(R Z4366 u91 91),Z334,Z334⟩,⟨(R u26 Z1311 26),(R Z5507 u91 91),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u15 Z2414 15),(R Z6825 u110 110),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7722 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4666,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1712,Z5831,Z1712,Z1712⟩,⟨Z2660,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2660,Z2660⟩,Z3498⟩,⟨⟨Z947,Z5112,Z947,Z947⟩,⟨(R u103 Z2013 103),(R (R Z6098 u64 64) u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2758 53),(R Z7239 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4194 u91 91),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1165,Z5304,Z1165,Z1165⟩,⟨Z2241,(R (R Z6530 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7536 u31 31),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4408,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1419 u32 32),Z5567,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2458,(R Z6885 u74 74),Z2458,Z2458⟩,⟨(R Z3232 u64 64),(R (R (R Z7767 u64 64) u94 94) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),Z4700,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1790 u39 39),Z5848,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2679,(R Z7092 u74 74),Z2679,Z2679⟩,Z3563⟩,⟨⟨(R u4 Z989 4),Z5172,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2056 u38 38),Z6174,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2810 53),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4240,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1192,(R Z5429 u91 91),Z1192,Z1192⟩,⟨(R u106 Z2280 106),(R (R Z6652 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3013 57),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z493,Z4609,Z493,Z493⟩,⟨(R Z1497 u94 94),Z5583,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2502 u110 110),Z6929,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3339,(R (R (R Z7829 u64 64) u110 110) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u96 Z803 96),Z4722,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1834 4),Z5864,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2710,(R (R (R Z7157 u64 64) u74 74) u128 128),Z2710,Z2710⟩,Z3613⟩,⟨⟨(R u53 Z1038 53),Z5189,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2099 57),Z6266,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2878,Z7350,Z2878,Z2878⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,Z5232,Z1101,Z1101⟩,⟨Z2189,(R Z6362 u94 94),Z2189,Z2189⟩,⟨(R u57 Z2918 57),Z7439,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4352 u91 91),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1248 57),(R Z5495 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2351,(R Z6734 u74 74),Z2351,Z2351⟩,⟨Z3094,(R (R Z7672 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z566 4),Z4647,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5815,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2609,(R Z6995 u94 94),Z2609,Z2609⟩,Z3422⟩,⟨⟨(R Z915 u90 90),(R Z5095 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1969 102),Z6018,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2739 117),Z7204,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4166,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1151 u31 31),Z5292,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2225,(R Z6458 u31 31),Z2225,Z2225⟩,⟨(R u121 Z2939 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4390,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1349,Z5554,Z1349,Z1349⟩,⟨(R u103 Z2429 103),(R (R Z6838 u64 64) u128 128),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3158,(R (R Z7732 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z680 78),Z4674,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5835,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2665,(R Z7037 u74 74),Z2665,Z2665⟩,Z3527⟩,⟨⟨(R Z967 u91 91),Z5158,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2023 103),(R Z6110 u74 74),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2781 117),(R (R Z7253 u94 94) u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4218,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1173,Z5308,Z1173,Z1173⟩,⟨Z2252,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2252,Z2252⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7565 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4416,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1447,Z5571,Z1447,Z1447⟩,⟨Z2467,Z6901,Z2467,Z2467⟩,⟨(R Z3237 u31 31),(R (R (R Z7790 u31 31) u64 64) u128 128),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u15 Z723 15),Z4708,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 Z1802 103),Z5852,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2690,(R (R Z7098 u31 31) u74 74),Z2690,Z2690⟩,Z3575⟩,⟨⟨(R u68 Z1004 68),Z5177,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6190,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u117 Z2833 117),Z7295,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4248,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),(R Z5476 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2285,(R (R Z6686 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u121 Z3027 121),(R (R Z7617 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4616,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u26 Z1507 26),Z5789,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6937 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,(R Z7838 u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),Z4728,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z5868,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2716,(R (R (R Z7171 u64 64) u74 74) u128 128),Z2716,Z2716⟩,Z3635⟩,⟨⟨(R u117 Z1056 117),(R Z5208 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6286,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2885 u64 64),(R Z7367 u31 31),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1067 117),(R Z5217 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2125 121),Z6306,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,(R (R (R Z7394 u64 64) u110 110) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z180 1),(R Z4334 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1216 96),(R Z5482 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2302,(R (R (R Z6700 u64 64) u110 110) u128 128),Z2302,Z2302⟩,⟨(R Z3050 u91 91),(R (R Z7631 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4626,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1583 96),Z5798,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6947,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3373,(R (R (R Z7845 u64 64) u110 110) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z854 65),Z5064,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1859 68),Z5954,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),Z7180,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z5281,Z1115,Z1115⟩,⟨Z2198,(R (R Z6398 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u57 Z2928 57),(R Z7458 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z4357 u91 91),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u26 Z1289 26),(R Z5500 u91 91),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2402,(R (R Z6763 u64 64) u128 128),Z2402,Z2402⟩,⟨Z3102,(R (R Z7686 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z590 68),Z4656,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1668 1),Z5821,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2634,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2634,Z2634⟩,Z3465⟩,⟨⟨Z928,(R Z5101 u91 91),Z928,Z928⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z6046,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u117 Z2748 117),Z7216,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4176,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1157,Z5297,Z1157,Z1157⟩,⟨Z2234,(R (R Z6492 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u121 Z2944 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4398,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u26 Z1396 26),Z5560,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2439,(R (R Z6868 u64 64) u128 128),Z2439,Z2439⟩,⟨(R Z3182 u64 64),(R (R Z7750 u94 94) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),Z4684,(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5840,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2671,(R Z7053 u74 74),Z2671,Z2671⟩,Z3539⟩,⟨⟨(R u4 Z976 4),Z5164,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z6134 u31 31) u74 74),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u117 Z2786 117),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4224,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1180,(R Z5422 u91 91),Z1180,Z1180⟩,⟨(R u106 Z2270 106),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3000 57),(R Z7579 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4594,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1473 u31 31),Z5576,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2478 u64 64),Z6910,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R Z3260 u128 128),(R (R (R Z7814 u64 64) u110 110) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z758,Z4713,Z758,Z758⟩,⟨Z1818,Z5857,Z1818,Z1818⟩,⟨Z2699,(R Z7126 u74 74),Z2699,Z2699⟩,Z3589⟩,⟨⟨(R u68 Z1013 68),Z5182,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2066 103),(R Z6218 u110 110),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7319 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1087,(R Z5221 u91 91),Z1087,Z1087⟩,⟨(R u106 Z2176 106),Z6342,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2907 u128 128),(R (R Z7422 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4342 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1223 96),(R Z5487 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2320,(R (R Z6709 u64 64) u128 128),Z2320,Z2320⟩,⟨Z3072,Z7641,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z554 4),Z4634,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1637 96),Z5805,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2581,Z6968,Z2581,Z2581⟩,⟨Z3382,(R (R (R Z7851 u64 64) u110 110) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u26 Z882 26),Z5069,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1864 68),Z5970,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z7190,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3691⟩⟩,⟨⟨⟨Z35,Z4122,Z35,Z35⟩,⟨Z1125,Z5285,Z1125,Z1125⟩,⟨Z2214,Z6426,Z2214,Z2214⟩,⟨(R u121 Z2932 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4362 u91 91),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u26 Z1302 26),(R Z5504 u91 91),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u15 Z2408 15),Z6803,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7704 u31 31) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4662,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1689 65),Z5827,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R (R Z7030 u64 64) u128 128),Z2649,Z2649⟩,Z3472⟩,⟨⟨Z938,Z5109,Z938,Z938⟩,⟨(R u103 Z2010 103),(R Z6086 u110 110),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2754 53),Z7236,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4184,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1162,Z5301,Z1162,Z1162⟩,⟨Z2238,Z6510,Z2238,Z2238⟩,⟨(R u57 Z2948 57),(R (R Z7522 u31 31) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4403,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1404,Z5564,Z1404,Z1404⟩,⟨Z2454,(R (R Z6882 u64 64) u128 128),Z2454,Z2454⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R Z7759 u94 94) u110 110),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z709 15),Z4692,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1787 u39 39),Z5844,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2675,(R Z7077 u74 74),Z2675,Z2675⟩,Z3547⟩,⟨⟨(R u4 Z984 4),Z5169,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z6162 u74 74),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2806,(R (R Z7286 u64 64) u128 128),Z2806,Z2806⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4232,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1185,(R Z5426 u91 91),Z1185,Z1185⟩,⟨Z2276,Z6642,Z2276,Z2276⟩,⟨(R u57 Z3010 57),(R (R Z7587 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4604,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,Z5580,Z1490,Z1490⟩,⟨Z2489,Z6917,Z2489,Z2489⟩,⟨Z3325,(R (R Z7826 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4718,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1828 4),Z5861,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2706,(R Z7145 u74 74),Z2706,Z2706⟩,Z3595⟩,⟨⟨Z1023,Z5186,Z1023,Z1023⟩,⟨Z2083,(R (R Z6232 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7340,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,Z5229,Z1098,Z1098⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6351,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R Z2911 u128 128),Z7432,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4348 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1235,(R Z5492 u91 91),Z1235,Z1235⟩,⟨(R (R Z2345 u101 101) u110 110),Z6719,(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨Z3086,(R Z7650 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z561 4),Z4642,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5812,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2602,(R (R Z6981 u64 64) u128 128),Z2602,Z2602⟩,Z3417⟩,⟨⟨(R Z911 u90 90),(R Z5088 u91 91),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u102 Z1962 102),Z5986,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2736 53),Z7199,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4156,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,Z5289,Z1129,Z1129⟩,⟨Z2221,(R (R Z6448 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u121 Z2936 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4368 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u26 Z1312 26),(R Z5508 u91 91),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u15 Z2417 15),Z6826,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7726 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4668,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5832,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2661,Z7034,Z2661,Z2661⟩,Z3501⟩,⟨⟨Z950,Z5113,Z950,Z950⟩,⟨(R u103 Z2020 103),(R (R Z6100 u64 64) u128 128),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2760 53),Z7243,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3747⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4196 u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1167,Z5305,Z1167,Z1167⟩,⟨Z2242,(R (R Z6532 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 (R u26 Z2955 26) 57),(R (R (R Z7538 u31 31) u64 64) u128 128),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4410,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1438 96),Z5568,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2461,(R Z6886 u74 74),Z2461,Z2461⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R (R Z7768 u64 64) u94 94) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4702,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z1792 103),Z5849,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2680,(R Z7093 u74 74),Z2680,Z2680⟩,Z3566⟩,⟨⟨(R u4 Z990 4),Z5174,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6178,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u53 Z2817 53),Z7290,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4242,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1195,(R Z5430 u91 91),Z1195,Z1195⟩,⟨(R u106 Z2281 106),Z6666,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3014 57),(R (R Z7601 u31 31) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4611,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1498 u94 94),Z5584,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6931 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3341,(R (R Z7831 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u96 Z804 96),Z4723,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1836 4),Z5865,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2713,(R (R (R Z7162 u64 64) u74 74) u128 128),Z2713,Z2713⟩,Z3620⟩,⟨⟨(R u53 Z1041 53),Z5190,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2100 57),Z6270,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2880 u64 64),(R (R Z7352 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,Z5233,Z1103,Z1103⟩,⟨Z2191,(R Z6366 u31 31),Z2191,Z2191⟩,⟨(R u57 Z2920 57),(R (R Z7443 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z4353 u91 91),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u57 Z1253 57),(R Z5496 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),(R Z6736 u74 74),(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨Z3098,(R Z7674 u110 110),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z577 68),Z4648,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5816,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2610,(R (R Z6997 u94 94) u110 110),Z2610,Z2610⟩,Z3427⟩,⟨⟨(R Z916 u90 90),(R Z5096 u91 91),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z6022,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u117 Z2741 117),(R Z7205 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3726⟩⟩,⟨⟨⟨Z88,Z4168,Z88,Z88⟩,⟨(R Z1153 u31 31),Z5293,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2228,Z6466,Z2228,Z2228⟩,⟨(R u121 Z2940 121),Z7501,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4392,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1363 u31 31),Z5555,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u103 Z2432 103),(R Z6845 u94 94),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3177,(R (R Z7736 u31 31) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4676,(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u106 Z1746 106),Z5836,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2666,(R Z7038 u74 74),Z2666,Z2666⟩,Z3531⟩,⟨⟨(R Z968 u91 91),Z5159,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z6114 u74 74),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4220,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1176,Z5309,Z1176,Z1176⟩,⟨(R Z2264 u42 42),(R (R (R Z6566 u64 64) u94 94) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2977 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z384,Z4418,Z384,Z384⟩,⟨(R Z1469 u31 31),Z5572,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2469,Z6902,Z2469,Z2469⟩,⟨Z3256,(R (R (R (R Z7793 u31 31) u64 64) u110 110) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4709,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u103 Z1803 103),Z5853,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2691,(R Z7099 u74 74),Z2691,Z2691⟩,Z3577⟩,⟨⟨(R u68 Z1006 68),Z5178,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2061 103),(R Z6194 u94 94),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2834 117),Z7299,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4250,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1208 u32 32),(R Z5477 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2287,(R (R Z6688 u64 64) u128 128),Z2287,Z2287⟩,⟨(R u121 Z3028 121),(R (R Z7622 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z517,Z4618,Z517,Z517⟩,⟨Z1509,Z5792,Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6938,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R (R (R Z7839 u64 64) u110 110) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),Z4730,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),Z5869,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2717,(R (R (R Z7172 u64 64) u74 74) u128 128),Z2717,Z2717⟩,Z3637⟩,⟨⟨(R u117 Z1058 117),(R Z5213 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6290 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2891,(R (R (R Z7369 u31 31) u64 64) u128 128),Z2891,Z2891⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31437 ok31437)
