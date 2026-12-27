import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27286 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 1135033560538775654) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301381) (lf 918836586618650682) (lf 121510062301381) (lf 121510062301381)) (node (lf 141303419363505) (lf 990888685782564896) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9887797121270128132100) (lf 1026919680147488820) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959857203) (lf 12080283700) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1035940072535146572) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 14497022008) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832446984211) (lf 138547525812310) (lf 47832446984211) (lf 47832446984211)) (node (lf 8120639541) (lf 14630715482) (lf 8120639541) (lf 8120639541)) (node (lf 23623090256) (lf 8855473103149164445786) (lf 23623090256) (lf 23623090256)) (node (lf 3227913) (lf 1153049061244076102) (lf 3227913) (lf 3227913))) (node (node (lf 105014166282391) (lf 100066162016310) (lf 105014166282391) (lf 105014166282391)) (node (lf 125907840344261) (lf 8486529193584326639668) (lf 125907840344261) (lf 125907840344261)) (node (lf 1007727) (lf 17181016076) (lf 1007727) (lf 1007727)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 139649520484396) (lf 12416589993) (lf 12416589993)) (node (lf 52232104501263) (lf 1135009369000935482) (lf 52232104501263) (lf 52232104501263)) (node (lf 974965) (lf 120960775880736) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 102263641767994) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579221) (lf 12214796342) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777864) (lf 113257751429198) (lf 1777864) (lf 1777864)) (node (lf 2089211) (lf 1153035866164822072) (lf 2089211) (lf 2089211))) (node (node (lf 3825410069) (lf 126452897874022) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 17046683768) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731139018789) (lf 15234859020) (lf 57731139018789) (lf 57731139018789)) (lf 3162391)) (node (node (lf 8191210140627843104910) (lf 102265185566778) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1035937878814244998) (lf 9371783759039157452854) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859787) (lf 972891878251429902) (lf 1859787) (lf 1859787)) (lf 3490133))) (node (node (node (lf 1630343) (lf 126454441500774) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292772) (lf 918828887621337132) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8191291231262545068174) (lf 1135009369001230394) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023635) (lf 1153022670817132582) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 1144026464464650316) (lf 11879587985) (lf 11879587985)) (node (lf 1098977826827436180) (lf 13690912844) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 120410684874907) (lf 138546787303508) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 14497136710) (lf 2089087) (lf 2089087))) (node (node (lf 1270046982567772170) (lf 94568603893804) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 140200551866527) (lf 8043618184630142189620) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 1022408385884373028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309863)) (node (node (lf 12013887651) (lf 1026933975342153806) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 100061330178102) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 972865490508840982) (lf 7315497005) (lf 7315497005)) (lf 3473761))) (node (node (node (lf 1006739467) (lf 13825531982) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693858444) (lf 1080958476085805100) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595533) (lf 1144026463994544204) (lf 132505178595533) (lf 132505178595533)) (node (lf 7852564565) (lf 990893084902883376) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013723795) (lf 1144027564110495822) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 15301640276) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523604055) (lf 1144052852273938516) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 1044953873557291070) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832378011) (lf 16912728188) (lf 14832378011) (lf 14832378011)) (node (lf 97322144410151951708749891) (lf 9371873829932193398836) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500738601) (lf 118760007295038) (lf 66527500738601) (lf 66527500738601)) (lf 3440955)) (node (node (lf 125906229502117) (lf 126454441230422) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 981884782378696758) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 7674701301061115166742) (lf 8523735119) (lf 8523735119)) (lf 3457387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 139648580960376) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 927843783591706682) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347121) (lf 8560118000500578123808) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11611021453) (lf 1144013270459334708) (lf 11611021453) (lf 11611021453)) (node (lf 3691405347) (lf 12080578612) (lf 3691405347) (lf 3691405347)) (node (lf 1531287650685304900) (lf 9372026965513663807564) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 139654554501302) (lf 17181376568) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 100615985504407) (lf 1035947770123173978) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 131956697071716) (lf 101717107974297) (lf 101717107974297)) (node (lf 23622975520) (lf 1135026961187274842) (lf 23622975520) (lf 23622975520)) (node (lf 3178765) (lf 140751985573968) (lf 3178765) (lf 3178765))) (node (node (lf 105014032031895) (lf 1035927980457377846) (lf 105014032031895) (lf 105014032031895)) (node (lf 1026932878448541828) (lf 8855473082258443518004) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811051) (lf 140751985016844) (lf 811051) (lf 811051)) (lf 3457357))) (node (node (node (lf 565253) (lf 94568604295212) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 9297969755648862617644) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300615) (lf 1080966172667199546) (lf 114912858300615) (lf 114912858300615)) (node (lf 974931) (lf 14496858148) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1144016568994218042) (lf 3288473613) (lf 3288473613)) (node (lf 11363716797751741530132) (lf 113262180548666) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564262040) (lf 981897976518230094) (lf 14564262040) (lf 14564262040)) (node (lf 1711436586065756268) (lf 140751985377336) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393367) (lf 1144046255204073479) (lf 12416393367) (lf 12416393367)) (node (lf 1126004372998078634) (lf 7600878312461798129716) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 134705812644005) (lf 15234924564) (lf 134705812644005) (lf 134705812644005)) (lf 3326231)) (node (node (lf 270361) (lf 112160789921868) (lf 270361) (lf 270361)) (node (lf 4899528773) (lf 8412634131997808754742) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 120960775733262) (lf 1663147) (lf 1663147)) (lf 3424599))) (node (node (node (lf 1384583) (lf 138549069406332) (lf 1384583) (lf 1384583)) (node (lf 11068532859376786243596) (lf 9298077842039919706156) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8781650092016033906830) (lf 927853679196356684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859795) (lf 7674701309857208188966) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 113255335444487) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 13691191372) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224362949183415074970) (lf 119854821228628) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544365527102) (lf 17181573200) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550627475) (lf 12080889908) (lf 12550627475) (lf 12550627475)) (node (lf 139650796044446) (lf 7600977391653600460852) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394310) (lf 12348842040) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522861)) (node (node (lf 55528894275619) (lf 1135020366399242318) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 1135007169977679926) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 990883187553255446) (lf 16175177901) (lf 16175177901)) (lf 3391845))) (node (node (node (lf 9597722763) (lf 15436144742) (lf 9597722763) (lf 9597722763)) (node (lf 7583703085) (lf 8855419034664868462636) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579145) (lf 1135019264605601868) (lf 132505178579145) (lf 132505178579145)) (node (lf 16980549813) (lf 14765391920) (lf 16980549813) (lf 16980549813))) (node (node (lf 7748434236364146507923) (lf 126452897726548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 16912449620) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 1135026961187029078) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249059056) (lf 999917877686157380) (lf 17249059056) (lf 17249059056))) (node (node (lf 10805747853) (lf 918833290633904180) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 98964100251700) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404841) (lf 14765719651) (lf 132506789404841) (lf 132506789404841)) (lf 3350935)) (node (node (lf 8412526040113757855876) (lf 139648580960342) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679437) (lf 9371972910223507357750) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 1153025968278323222) (lf 17114718439) (lf 17114718439)) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 102266124582956) (lf 7046897705) (lf 7046897705)) (node (lf 8707800064226900869260) (lf 927843785873408058) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789224625) (lf 14496825376) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1215980696489771014) (lf 100064618512438) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12148170915) (lf 112162400469046) (lf 12148170915) (lf 12148170915)) (node (lf 1531287650685190164) (lf 113255469711438) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1693419988264583224) (lf 990896383974686776) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 819738705199775878) (lf 1144034161180262490) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717040758936) (lf 131956831289446) (lf 101717040758936) (lf 101717040758936)) (node (lf 811043) (lf 9371981942711529554020) (lf 811043) (lf 811043)) (node (lf 3211535) (lf 122060556402782) (lf 3211535) (lf 3211535))) (node (node (lf 122608365592731) (lf 1144014371514466358) (lf 122608365592731) (lf 122608365592731)) (node (lf 56630151028807) (lf 1144013269855305780) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958125) (lf 972874286065123342) (lf 1958125) (lf 1958125)) (lf 3178833))) (node (node (node (lf 1613957) (lf 98966650806324) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 9371765739143089799212) (lf 12550774955) (lf 12550774955)) (node (lf 131406606508239) (lf 8412697184591615311930) (lf 131406606508239) (lf 131406606508239)) (node (lf 679987) (lf 999917875538673700) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 981896878013235276) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 125356808634426) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844703002650) (lf 8855473096552094679118) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436586065756268) (lf 1153049060304551992) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877013) (lf 139647037456504) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 8412535051706494795828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8707908163813707907236) (lf 15234940950) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277083)) (node (node (lf 88521290481808) (lf 1035940075085283404) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028805) (lf 9298077847537477845046) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 999920073085534222) (lf 8389533805) (lf 8389533805)) (lf 3440987))) (node (node (node (lf 1646725) (lf 981879285827190828) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 927836089292013612) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 8855365009061525962828) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 8191291208715307974694) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 1035941173053407310) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 125358150811726) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 125352379449428) (lf 16980353243) (lf 16980353243)) (node (lf 141304358887647) (lf 2097372) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14698373275) (lf 13825720398) (lf 14698373275) (lf 14698373275)) (node (lf 4228259873) (lf 8412634130898297126964) (lf 4228259873) (lf 4228259873)) (node (lf 1908841) (lf 118759604838456) (lf 1908841) (lf 1908841)) (lf 3473717)) (node (node (lf 55528894341157) (lf 125354929586260) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521091) (lf 1035927976699150390) (lf 6107521091) (lf 6107521091)) (node (lf 16980484301) (lf 972878684648570902) (lf 16980484301) (lf 16980484301)) (lf 3539301))) (node (node (node (lf 11476787339) (lf 17046757502) (lf 11476787339) (lf 11476787339)) (node (lf 97318323159184) (lf 1035922480349102124) (lf 97318323159184) (lf 97318323159184)) (node (lf 1080978823360118928) (lf 981896877006602316) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147495) (lf 972881984928333872) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836929063844724740) (lf 138547525812308) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076626847213796245654) (lf 15435874390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202699612319) (lf 1144039658134208598) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227907) (lf 8191291226307494019142) (lf 3227907) (lf 3227907))) (node (node (lf 87971266199692) (lf 1026919681690992692) (lf 87971266199692) (lf 87971266199692)) (node (lf 1613893) (lf 98964100268084) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 140754334498910) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3522881)) (node (node (lf 10847144912192706764806) (lf 119857371611226) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12249124497688531386436) (lf 9372026953419035902006) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454063665) (lf 14496776218) (lf 62129454063665) (lf 62129454063665)) (lf 3391859)))) (node (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 11543429164) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 981886979388637242) (lf 1695823) (lf 1695823)) (node (lf 8892402629997261095088) (lf 972881983854592032) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 711647915559436422) (lf 100064618807350) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 1135020364117213262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040507) (lf 972886383511781432) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 125353386246244) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 16107110512) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859747) (lf 1144039658134372452) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 140753059381352) (lf 3195157) (lf 3195157))) (node (node (lf 122608365592719) (lf 102265185288250) (lf 122608365592719) (lf 122608365592719)) (node (lf 127007486189767) (lf 8043618185729653817398) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941675) (lf 14765113358) (lf 1941675) (lf 1941675)) (lf 3375445))) (node (node (node (lf 581639) (lf 113260301967438) (lf 581639) (lf 581639)) (node (lf 837764100167843978) (lf 837764094462738476) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113813078204559) (lf 9371927876426256826426) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007267) (lf 101166210285606) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 1080976069815566412) (lf 14026940559) (lf 14026940559)) (node (lf 828761849185206420) (lf 138550948364346) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610379350227) (lf 1135020364117508174) (lf 122610379350227) (lf 122610379350227)) (node (lf 1153060609606975724) (lf 114362363281476) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7969822190145161576596) (lf 810742501530304556) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341879) (lf 7527109350565335220276) (lf 8523341879) (lf 8523341879)) (node (lf 65427989127239) (lf 1022424877887946778) (lf 65427989127239) (lf 65427989127239)) (lf 3195173)) (node (node (lf 11476967587) (lf 1144026466142371916) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 8043708257722201391158) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 990893083023835156) (lf 7315693645) (lf 7315693645)) (lf 3318163))) (node (node (node (lf 1384601) (lf 12080685108) (lf 1384601) (lf 1384601)) (node (lf 792728653582860428) (lf 981879282807242796) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448785) (lf 1026932871938080844) (lf 5436448785) (lf 5436448785)) (node (lf 8121131061) (lf 140751985229862) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403094675) (lf 1135020364117164039) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 138552290541646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376087639) (lf 131949449314388) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099734106334) (lf 990900782423916606) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 120409073868939) (lf 15302115428) (lf 120409073868939) (lf 120409073868939)) (node (lf 175926021586976) (lf 927840485056823348) (lf 175926021586976) (lf 175926021586976)) (node (lf 62129454243913) (lf 15235416144) (lf 62129454243913) (lf 62129454243913)) (lf 3408183)) (node (node (lf 99517413499043) (lf 138549069316180) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698520779) (lf 1144014369366655030) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 104463671476246) (lf 8523751535) (lf 8523751535)) (lf 3457383))) (node (node (node (lf 7453250302387237781643) (lf 927840488345157684) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953274978448) (lf 100067638165556) (lf 131953274978448) (lf 131953274978448)) (node (lf 5839167571) (lf 8855464088253328293964) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 140751985311792) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147957909) (lf 125353386082390) (lf 12147957909) (lf 12147957909)) (node (lf 3825655861) (lf 17046683734) (lf 3825655861) (lf 3825655861)) (node (lf 139652943790238) (lf 139646433427542) (lf 139652943790238) (lf 139652943790238)) (node (lf 3547567) (lf 999917877820375110) (lf 3547567) (lf 3547567))) (node (node (lf 120957017686156) (lf 1144013272002838580) (lf 120957017686156) (lf 120957017686156)) (node (lf 55531042086981) (lf 8855419039062914973748) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 101164465455116) (lf 893027) (lf 893027)) (lf 3260741)) (node (node (lf 1035920284480454790) (lf 1080989265498603620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301387) (lf 918836584336949306) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488242360368) (lf 1153012774809681952) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3252619))))) (node (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 1135039058096914544) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323589) (lf 9298077849736501100602) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507191877809) (lf 101165807632416) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9887797121270329483268) (lf 1035926879402246196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3557187619) (lf 12080300084) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 9298194953222417596492) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 14765457464) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256632912558071889926) (lf 139647037456470) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8120639529) (lf 138553095848026) (lf 8120639529) (lf 8120639529)) (node (lf 23623090208) (lf 9298194960918998990938) (lf 23623090208) (lf 23623090208)) (node (lf 3260681) (lf 120960776274000) (lf 3260681) (lf 3260681))) (node (node (lf 122606352326807) (lf 100066162032694) (lf 122606352326807) (lf 122606352326807)) (node (lf 918844288368394372) (lf 8855464075059188760628) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909387) (lf 990896381021896716) (lf 909387) (lf 909387)) (lf 3342663))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 7600869300864496861228) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465414) (lf 1144016568389894202) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958547) (lf 140751985180704) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 102263641784378) (lf 2214731791) (lf 2214731791)) (node (lf 29140480991253) (lf 138550679928886) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564262040) (lf 1135020364117229646) (lf 14564262040) (lf 14564262040)) (node (lf 2056411) (lf 120960776077368) (lf 2056411) (lf 2056411))) (node (node (lf 3825475609) (lf 1135033558995271782) (lf 3825475609) (lf 3825475609)) (node (lf 105015911276715) (lf 139654889193596) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076773038304280644) (lf 1022424876948422668) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211543)) (node (node (lf 8191210140627843072142) (lf 1135009371282964538) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035941177416278150) (lf 7600977392753112088630) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859755) (lf 990906276760911886) (lf 1859755) (lf 1859755)) (lf 3539285))) (node (node (node (lf 79791760605869320014184452) (lf 131951999639664) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 8412634126500250615852) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8781587041621250719886) (lf 1144016568390189114) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023603) (lf 104464745218086) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 1144026463994478599) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296204436) (lf 119860458373196) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029675210) (lf 1026940568519524436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529118) (lf 14497218640) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1270064574753816586) (lf 981879287370694700) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 140200551833759) (lf 8412553066105004310580) (lf 140200551833759) (lf 140200551833759)) (node (lf 108203214782563297027211302) (lf 15235055652) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375405)) (node (node (lf 8338730055520019054755) (lf 1035941174596911182) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 981884780365381686) (lf 14564335817) (lf 14564335817)) (node (lf 16175177957) (lf 990879889018322966) (lf 16175177957) (lf 16175177957)) (lf 3490145))) (node (node (node (lf 1812045835) (lf 1106004) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 94566053756972) (lf 1450033) (lf 1450033)) (node (lf 114912858316945) (lf 981896874993303628) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852564533) (lf 104465416306736) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 9060401236) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 15435874388) (lf 135802505339063) (lf 135802505339063)) (node (lf 8523604047) (lf 1026940568519524438) (lf 8523604047) (lf 8523604047)) (node (lf 141304359002353) (lf 140751985426494) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10403094669) (lf 17046945918) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 98961818550324) (lf 13356277955) (lf 13356277955)) (node (lf 108807456308923179341512744) (lf 1022431477776384068) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473723)) (node (node (lf 6641602578041397330052) (lf 131951999451222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504387) (lf 9298140897932261146678) (lf 14698504387) (lf 14698504387)) (node (lf 16175194343) (lf 972881983183503382) (lf 16175194343) (lf 16175194343)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 1144052854421438588) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629901) (lf 8043708259921224646714) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057660081) (lf 1153022670414479392) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13758505101) (lf 918834388602028086) (lf 13758505101) (lf 13758505101)) (node (lf 3959840787) (lf 138550545711156) (lf 3959840787) (lf 3959840787)) (node (lf 1531270608053633044) (lf 1135019264605880396) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 66528440295481) (lf 7305766438277950718008) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 100615985488019) (lf 119854821228549) (lf 100615985488019) (lf 100615985488019)) (node (lf 833265998702641304) (lf 15301804132) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 827491) (lf 1144034160576233562) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 999920077514719312) (lf 3195149) (lf 3195149))) (node (node (lf 122606218076311) (lf 1080963976731164726) (lf 122606218076311) (lf 122606218076311)) (node (lf 1026932878649892996) (lf 9371981916323250487348) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1007659) (lf 6125039686479826386958) (lf 1007659) (lf 1007659)) (lf 3490125))) (node (node (node (lf 1155205) (lf 1294341) (lf 1155205) (lf 1155205)) (node (lf 3959775267) (lf 9371756731943835041836) (lf 3959775267) (lf 3959775267)) (node (lf 122609573945547) (lf 102262635151418) (lf 122609573945547) (lf 122609573945547)) (node (lf 974899) (lf 122056797306916) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 927853682484691020) (lf 5435957261) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 12482936890) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564262040) (lf 9298140911126400680014) (lf 14564262040) (lf 14564262040)) (node (lf 1711436586065756268) (lf 999920075904106552) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877015) (lf 1144046255808168048) (lf 14563877015) (lf 14563877015)) (node (lf 1126004372998078618) (lf 819754093865517108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 128108474179749) (lf 1022424877485293588) (lf 128108474179749) (lf 128108474179749)) (lf 3162395)) (node (node (lf 270353) (lf 112160789938252) (lf 270353) (lf 270353)) (node (lf 5436416071) (lf 8486421108292781178934) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 999917874062278670) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3490135))) (node (node (node (lf 1646727) (lf 11543830572) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 9371864818334892130348) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 8043708269816829296716) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 990896382766727206) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 113258758045774) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 138552156323916) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 1135026961187029076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457101795695841518534718) (lf 1802456) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14698111123) (lf 12215107638) (lf 14698111123) (lf 14698111123)) (node (lf 139650796011678) (lf 918833285667848244) (lf 139650796011678) (lf 139650796011678)) (node (lf 9076870068535266394278) (lf 15235219512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375413)) (node (node (lf 29140078370853) (lf 1144027565653999694) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302231115) (lf 1144014369366638646) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 1153012774138593302) (lf 16980484325) (lf 16980484325)) (lf 3424613))) (node (node (node (lf 11476770955) (lf 1089656) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 981879284820557868) (lf 7583703057) (lf 7583703057)) (node (lf 132505178579089) (lf 8412697194487219961932) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443547829) (lf 122057602613296) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 131950455947348) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 17046683732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364418639) (lf 1144034160575987798) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249042672) (lf 1044953873959944260) (lf 17249042672) (lf 17249042672))) (node (node (lf 14832378005) (lf 927840489888661556) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 1135006070466052148) (lf 14161600707) (lf 14161600707)) (node (lf 132506789388489) (lf 122060287008862) (lf 132506789388489) (lf 132506789388489)) (lf 3375425)) (node (node (lf 56628540137507) (lf 1026940572411920474) (lf 56628540137507) (lf 56628540137507)) (node (lf 59928820162629) (lf 1035927977907241014) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911055) (lf 999917874599149590) (lf 16040911055) (lf 16040911055)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 112161729380396) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 9298086856935755857978) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419117745) (lf 122056528871456) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9961593089371192508422) (lf 100064618528822) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12148170899) (lf 113261912113206) (lf 12148170899) (lf 12148170899)) (node (lf 65427317907527) (lf 981897974504915022) (lf 65427317907527) (lf 65427317907527)) (node (lf 1693419988264484920) (lf 8191210153817619808312) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 819742003801809030) (lf 1035953267681312868) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 101716906541208) (lf 15436021862) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876195) (lf 1080989262948466788) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 127558114541672) (lf 3244303) (lf 3244303))) (node (node (lf 105014031999119) (lf 918836589168787514) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630687948871) (lf 7527109351664846848054) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 101164599672846) (lf 1941731) (lf 1941731)) (lf 3211601))) (node (node (node (lf 122887) (lf 100066162434102) (lf 122887) (lf 122887)) (node (lf 11611234443) (lf 7527109346167288709164) (lf 11611234443) (lf 11611234443)) (node (lf 122609573945487) (lf 8855419042361449857082) (lf 122609573945487) (lf 122609573945487)) (node (lf 111830139851395718072385586) (lf 140751985213476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 1026932871938015237) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 126456320278586) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844702937114) (lf 1035941172046774350) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304224719069) (lf 114361960628286) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416458905) (lf 1144052852273938439) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 8855256909476329340980) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 1022424877619511318) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359011)) (node (node (lf 2617548835) (lf 1080976071359070284) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 9371864823832450269238) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 972859992816402452) (lf 7584194637) (lf 7584194637)) (lf 3473755))) (node (node (node (lf 1253521) (lf 1144008871808172037) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 9298086849239174463532) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965263) (lf 927853681478058060) (lf 7583965263) (lf 7583965263)) (node (lf 8389599349) (lf 8560226090190170095654) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812127763) (lf 1080977169327194190) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 126457662455886) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353229) (lf 1135032458745249876) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887615) (lf 127558247841886) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776339) (lf 1294420) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825606689) (lf 8855355988668131672116) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243941) (lf 120958627897400) (lf 62129454243941) (lf 62129454243941)) (lf 3506485)) (node (node (lf 88253503491431971867082756) (lf 126454441230420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521035) (lf 1080963973643943990) (lf 6107521035) (lf 6107521035)) (node (lf 16980484269) (lf 990893083158052886) (lf 16980484269) (lf 16980484269)) (lf 3359079))) (node (node (node (lf 13624270987) (lf 819754097288069172) (lf 13624270987) (lf 13624270987)) (node (lf 131953275011240) (lf 9372026947921477763116) (lf 131953275011240) (lf 131953275011240)) (node (lf 1080978823360086160) (lf 9298140910026889052236) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121147479) (lf 990896383437815856) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981044251920580612) (lf 139646433132551) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 16107044950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699514015) (lf 1080990361923141718) (lf 140202699514015) (lf 140202699514015)) (node (lf 3260675) (lf 8560226107782356140102) (lf 3260675) (lf 3260675))) (node (node (lf 120957017735316) (lf 1080962877219536948) (lf 120957017735316) (lf 120957017735316)) (node (lf 55531042021443) (lf 1144013269855027252) (lf 55531042021443) (lf 55531042021443)) (node (lf 1080992019110232232) (lf 87970325725196) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3547567)) (node (node (lf 127005875314855) (lf 1135026963469008986) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124497688531386380) (lf 1135007169977974838) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510992464) (lf 999917874867585050) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 119858310889516) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784583) (lf 1026922976333430842) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818464107209818288) (lf 990896382364074016) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7600770206283894702214) (lf 1144014369970962486) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824099) (lf 125356540198966) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419007622332438) (lf 1144027563506171982) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007707) (lf 1153030368606601272) (lf 1007707) (lf 1007707))) (node (node (lf 2214797335) (lf 1144039658604183652) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957909018) (lf 138554572243056) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 9298240003512342544486) (lf 1876069) (lf 1876069)) (lf 3227925)) (node (node (lf 7010483411371519295630) (lf 981886983952089146) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127007486173379) (lf 8412553067204515938358) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056431) (lf 17181032462) (lf 2056431) (lf 2056431)) (lf 3391829))) (node (node (node (lf 1171591) (lf 10604306518) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 8855464078357723643962) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007251) (lf 7674674288259443916838) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 112158239719429) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319140) (lf 139650460008506) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610379350219) (lf 1144027563506466894) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153060609606975708) (lf 14765555780) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 819749700785061932) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 7600896326860307644468) (lf 69823216705591) (lf 69823216705591)) (node (lf 65427989127207) (lf 1044959918455324698) (lf 65427989127207) (lf 65427989127207)) (lf 3162407)) (node (node (lf 12013838499) (lf 113260301549646) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 927841586850152502) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 14496727060) (lf 7315693613) (lf 7315693613)) (lf 3375457))) (node (node (node (lf 1646745) (lf 12080701492) (lf 1646745) (lf 1646745)) (node (lf 1062946280693907620) (lf 94566053740588) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7583965257) (lf 1080976068271833164) (lf 7583965257) (lf 7583965257)) (node (lf 8389566565) (lf 101166881374256) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013707411) (lf 1135020364855738446) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 139651802185806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376087631) (lf 1144046255204073556) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099734106302) (lf 8191246185913173721150) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8043618172539877081226) (lf 15436333158) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1441185969377509408) (lf 8043708256622689763380) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 66528037642341) (lf 1769571) (lf 66528037642341) (lf 66528037642341)) (lf 3424567)) (node (node (lf 125905692565667) (lf 139648580960340) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980235) (lf 8412697182392592056374) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 14496743446) (lf 7584211023) (lf 7584211023)) (lf 3178857))) (node (node (node (lf 1155085) (lf 98965106884660) (lf 1155085) (lf 1155085)) (node (lf 1080961228892078224) (lf 102266661453876) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107603027) (lf 1026932873280389196) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 104465953177656) (lf 8523800631) (lf 8523800631))) (node (node (lf 810731505810817156) (lf 126452897726550) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136309) (lf 125358956118106) (lf 66524279136309) (lf 66524279136309)) (node (lf 1144036915530023070) (lf 8855464095949909688410) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3383707) (lf 1044953874094161990) (lf 3383707) (lf 3383707))) (node (node (lf 105014166282395) (lf 837769596852715574) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926090784102505085681668) (lf 981883682867068980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 1153022669072302092) (lf 893003) (lf 893003)) (lf 3342661)) (node (node (lf 8486322021408760414342) (lf 125354929750116) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082829) (lf 8043699252721969889338) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312604388730732592) (lf 96767761055776) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3375481))))) (node (node (node (node (node (lf 286731) (lf 3506553) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 1144046257351671920) (lf 3825541159) (lf 3825541159)) (node (lf 114912724033677) (lf 9371864826031473524794) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856689) (lf 972878685319659552) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11610988683) (lf 1080962875676033076) (lf 11610988683) (lf 11610988683)) (node (lf 3557187603) (lf 119858847760436) (lf 3557187603) (lf 3557187603)) (node (lf 119860928987282) (lf 9371981929517390020684) (lf 119860928987282) (lf 119860928987282)) (node (lf 17114783927) (lf 122058139484216) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777027746147745798) (lf 1026940570734198874) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639513) (lf 139652607492186) (lf 8120639513) (lf 8120639513)) (node (lf 193520355377184) (lf 9298239996915272777818) (lf 193520355377184) (lf 193520355377184)) (node (lf 3293449) (lf 999917878491463760) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282383) (lf 981884784928833590) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412634141899923931268) (lf 1026919679140855860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 972891878117212172) (lf 909355) (lf 909355)) (lf 3375437))) (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 810742496698466348) (lf 15637881001) (lf 15637881001)) (node (lf 100948774286038799349235726) (lf 981886979388653626) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 958515) (lf 1153043561135718432) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 981886982408585274) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 139650191573046) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777816) (lf 1144027563506188366) (lf 1777816) (lf 1777816)) (node (lf 2056379) (lf 999917876880851000) (lf 2056379) (lf 2056379))) (node (node (lf 10268893333) (lf 1144040758250029158) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 6863008549512073887796) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 1022408384407977998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227927)) (node (node (lf 8191210140077751713934) (lf 1144016570537721914) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035941177349128326) (lf 918834385179476022) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056395) (lf 8560226076996030562318) (lf 2056395) (lf 2056395)) (lf 3359063))) (node (node (node (lf 1187975) (lf 10604306552) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292748) (lf 8855355984270085161004) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8781650092566125297806) (lf 9372080998813587701818) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056419) (lf 14496874534) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 1144026464598868044) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 125358016593996) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1035947767908483156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902529086) (lf 14765654096) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550660251) (lf 1026915283644481580) (lf 12550660251) (lf 12550660251)) (node (lf 105015844192414) (lf 8855274923874838855732) (lf 105015844192414) (lf 105015844192414)) (node (lf 135805324288167) (lf 15235072038) (lf 135805324288167) (lf 135805324288167)) (lf 3440941)) (node (node (lf 1351717) (lf 1080977170870698062) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1080963973643927606) (lf 15638077641) (lf 15638077641)) (node (lf 16980517101) (lf 91269531746326) (lf 16980517101) (lf 16980517101)) (lf 3514795))) (node (node (node (lf 1812062219) (lf 1106006) (lf 1812062219) (lf 1812062219)) (node (lf 3288703017) (lf 1144008871808516140) (lf 3288703017) (lf 3288703017)) (node (lf 132505178595529) (lf 1080976068271849548) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852433461) (lf 114361021104176) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013756563) (lf 119855827861588) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 16107044948) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938767) (lf 1080983764853276758) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249059068) (lf 999920076306759742) (lf 17249059068) (lf 17249059068))) (node (node (lf 14832328853) (lf 819754098831573044) (lf 14832328853) (lf 14832328853)) (node (lf 13624713411) (lf 981883680853753908) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 1022439174357893188) (lf 132506789404901) (lf 132506789404901)) (lf 3506491)) (node (node (lf 8412490009117514285188) (lf 10604183638) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504331) (lf 9371927874227233570870) (lf 14698504331) (lf 14698504331)) (node (lf 17114734831) (lf 990896381692985366) (lf 17114734831) (lf 17114734831)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 98967589650476) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 8412643141396086767674) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419314385) (lf 104464342564896) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13758734477) (lf 927841587856785462) (lf 13758734477) (lf 13758734477)) (node (lf 12282405043) (lf 139650057355316) (lf 12282405043) (lf 12282405043)) (node (lf 1531287650685304852) (lf 1144026463994839116) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1693419988264583272) (lf 7674701319752812838968) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6715326495144419672198) (lf 119855828107354) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717040857256) (lf 138553766936676) (lf 101717040857256) (lf 101717040857256)) (node (lf 843875) (lf 8855473108646722584676) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 8560289163674697580624) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031887) (lf 100066162311222) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 9372026952319524274228) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 972865489971970062) (lf 614443) (lf 614443)) (lf 3440975))) (node (node (node (lf 1220741) (lf 1294343) (lf 1220741) (lf 1220741)) (node (lf 3959775243) (lf 7527091331768779194412) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300559) (lf 1135009369000951866) (lf 114912858300559) (lf 114912858300559)) (node (lf 811091) (lf 17181212708) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 112155823800327) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 12482953274) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 9371927887421373104206) (lf 1794139) (lf 1794139)) (node (lf 208915598884980) (lf 140752253812792) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 10805780629) (lf 138547525812344) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998013082) (lf 819754093999734836) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003074085041039229124) (lf 124809066479636) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195163)) (node (node (lf 10805829785) (lf 981896879556739148) (lf 10805829785) (lf 10805829785)) (node (lf 7047028807) (lf 8855355989767643299894) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 1044953870336065550) (lf 1941613) (lf 1941613)) (lf 3359067))) (node (node (node (lf 1253509) (lf 810742494416699397) (lf 1253509) (lf 1253509)) (node (lf 97318390292621) (lf 927836087010312236) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465229) (lf 8412643151291691417676) (lf 5436465229) (lf 5436465229)) (node (lf 1728691) (lf 8191210143922015158310) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 113258758062158) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 139651667968076) (lf 34638441930775) (lf 34638441930775)) (node (lf 139103053766861) (lf 1035953265466703956) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304358953183) (lf 14899937374) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12550627467) (lf 12483543098) (lf 12550627467) (lf 12550627467)) (node (lf 4228325425) (lf 918833285802065972) (lf 4228325425) (lf 4228325425)) (node (lf 8781695141208057757862) (lf 12349038648) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391797)) (node (node (lf 55528357437477) (lf 10603905108) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107537483) (lf 981884780365398070) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 101165136543766) (lf 15906676941) (lf 15906676941)) (lf 3457381))) (node (node (node (lf 13624254603) (lf 1106040) (lf 13624254603) (lf 13624254603)) (node (lf 132503030833321) (lf 9298140892434703007788) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118984) (lf 8486484170782192386124) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023543) (lf 127555160834096) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122323) (lf 9060679764) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 14630469718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612367) (lf 1080989262411497558) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162371) (lf 140751985475652) (lf 3162371) (lf 3162371))) (node (node (lf 14832377997) (lf 98966650388532) (lf 14832377997) (lf 14832377997)) (node (lf 14161633475) (lf 1144013269855010868) (lf 14161633475) (lf 14161633475)) (node (lf 1080992019110461640) (lf 127558584303720) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408193)) (node (node (lf 10846928731713944436742) (lf 1035947771666677850) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535388872717) (lf 9298194941127789690934) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 1044953870872936470) (lf 17114718415) (lf 17114718415)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 113261241024556) (lf 11879653543) (lf 11879653543)) (node (lf 8707854107422429315212) (lf 9371873833230728282170) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464107210014928) (lf 127554087092256) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 113810124972175) (lf 981884783385329718) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550856883) (lf 12214501430) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 1035941170838667342) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693419988130267192) (lf 1153025970560024632) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 819742003734659206) (lf 1080989262411497479) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 9372026978707803340900) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 17181671640) (lf 3260687) (lf 3260687))) (node (node (lf 122606218043535) (lf 927843788423544890) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217785703672605851654) (lf 837769591886659638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056429) (lf 7010591488410552565774) (lf 2056429) (lf 2056429)) (lf 3244369))) (node (node (node (lf 188423) (lf 102265185689658) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 7600896322462261133356) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967695) (lf 981886981401952314) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023669) (lf 999920074561929252) (lf 2023669) (lf 2023669))) (node (node (lf 10805715087) (lf 1026932871938015239) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 131953878499386) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696388194831515674) (lf 9298194954321929224270) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304224653533) (lf 14497071166) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14563942553) (lf 1144052852877934716) (lf 14563942553) (lf 14563942553)) (node (lf 4228341815) (lf 9297978767246163886132) (lf 4228341815) (lf 4228341815)) (node (lf 9003074083391570215076) (lf 1044959918186889238) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424547)) (node (node (lf 87650737709102135901454371) (lf 112160790216780) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13490512069) (lf 927841584434233398) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 972865490374623252) (lf 7584194605) (lf 7584194605)) (lf 3490139))) (node (node (node (lf 1384593) (lf 1144008871808172039) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 9371873825534146887724) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465169) (lf 9298086866831360507980) (lf 5436465169) (lf 5436465169)) (node (lf 8121131109) (lf 999917875672891430) (lf 8121131109) (lf 8121131109))) (node (node (lf 3422740499) (lf 113258758340686) (lf 3422740499) (lf 3422740499)) (node (lf 65425170161703) (lf 131955220676686) (lf 65425170161703) (lf 65425170161703)) (node (lf 138553297944780) (lf 1080990361923141716) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304358756543) (lf 17181687902) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120409073901723) (lf 1294422) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926021652528) (lf 9371864822732938641460) (lf 175926021652528) (lf 175926021652528)) (node (lf 66527500755045) (lf 120958628094008) (lf 66527500755045) (lf 66527500755045)) (lf 3522869)) (node (node (lf 88255274378863047984037892) (lf 131951999451220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 100063611895862) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 8191183113528157863958) (lf 15906480301) (lf 15906480301)) (lf 3408231))) (node (node (node (lf 11476885643) (lf 837768490630152199) (lf 11476885643) (lf 11476885643)) (node (lf 1080961228892078224) (lf 1135001672419835948) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823225868432) (lf 9371927886321861476428) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121147447) (lf 120960776011824) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645284720644) (lf 139647037456468) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653868811560468630) (lf 983126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139652943790286) (lf 1144046255204073558) (lf 139652943790286) (lf 139652943790286)) (node (lf 3416479) (lf 1153035867104346182) (lf 3416479) (lf 3416479))) (node (node (lf 120957017735308) (lf 98966650683444) (lf 120957017735308) (lf 120957017735308)) (node (lf 46734412161093) (lf 8412697181293080428596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992018976014504) (lf 1153009474932572172) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3359043)) (node (node (lf 127005875298467) (lf 1144034162723766362) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124496039062568972) (lf 1144014369366933558) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992432) (lf 140751985131546) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 125355869110316) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 1080966172667183162) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464106941382832) (lf 1153029267484344352) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 927820697673220230) (lf 918836587625283642) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824083) (lf 126456051843126) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248573974) (lf 981897974504931406) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007675) (lf 972891881070002232) (lf 1007675) (lf 1007675))) (node (node (lf 3825410071) (lf 1144039658738401380) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957843482) (lf 139654083887216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 59930430971973) (lf 1135033558257041510) (lf 59930430971973) (lf 59930430971973)) (lf 3277077)) (node (node (lf 8191075032088930599054) (lf 1026922980225876026) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 927851487757353094) (lf 8855274924974350483510) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1958091) (lf 990896381156114446) (lf 1958091) (lf 1958091)) (lf 3424597))) (node (node (node (lf 1237127) (lf 119857371734106) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 837764096744439852) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532684431) (lf 1026922977675739194) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007219) (lf 990893084231794726) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 112159246712908) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319124) (lf 113263388508236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439179) (lf 119852807929940) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606910172) (lf 122058944790596) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 50031738707987) (lf 918828892587393068) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911309471) (lf 837768492375031860) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273252903) (lf 124809066577952) (lf 57731273252903) (lf 57731273252903)) (lf 3227943)) (node (node (lf 11476983971) (lf 113260301566030) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 9298086854736732602422) (lf 14027399365) (lf 14027399365)) (node (lf 8389501005) (lf 972881983049285652) (lf 8389501005) (lf 8389501005)) (lf 3408225))) (node (node (node (lf 1646761) (lf 12214919222) (lf 1646761) (lf 1646761)) (node (lf 1062946280693907596) (lf 1135001672419541036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901283135817486237712) (lf 112158239785036) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566549) (lf 7674674293757002055728) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 1144027563506122757) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 704596) (lf 105015777091763) (lf 105015777091763)) (node (lf 8523604059) (lf 138546787582036) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099733975230) (lf 120960776126526) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805797013) (lf 16107421808) (lf 10805797013) (lf 10805797013)) (node (lf 175925618933792) (lf 8412643138097551884340) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454227529) (lf 1859800) (lf 62129454227529) (lf 62129454227529)) (lf 3359035)) (node (node (lf 125906229436579) (lf 119857371365462) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893198019) (lf 8486484158687564480566) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 14765178902) (lf 8523735143) (lf 8523735143)) (lf 3359083))) (node (node (node (lf 9887652990688889487364) (lf 981883683873701940) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 112162266251316) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 9371972922318135263308) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 107764488110136) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 131950455947350) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 126458467762266) (lf 8120639543) (lf 8120639543)) (node (lf 139652943691934) (lf 1026940569861783642) (lf 139652943691934) (lf 139652943691934)) (node (lf 3178761) (lf 140751985492038) (lf 3178761) (lf 3178761))) (node (node (lf 122606352326811) (lf 918834390145531958) (lf 122606352326811) (lf 122606352326811)) (node (lf 97926681079912863791333380) (lf 9298140896832749518900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 14496661516) (lf 892971) (lf 892971)) (lf 3162439)) (node (node (lf 1035927981128999046) (lf 1135032461027147876) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121509793849541) (lf 8412634134196832010298) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192074417) (lf 7674638256163890004000) (lf 132507192074417) (lf 132507192074417)) (lf 3408249))))) (node (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 138549069316216) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 927843783457488954) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419347153) (lf 990893083829141536) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13758472331) (lf 1144013270325116980) (lf 13758472331) (lf 13758472331)) (node (lf 3959873587) (lf 131953475846196) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 1080976068808933452) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 127555697705016) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 1026940570868416602) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974313) (lf 126459138850916) (lf 101717107974313) (lf 101717107974313)) (node (lf 193520355377184) (lf 9372026973210245202010) (lf 193520355377184) (lf 193520355377184)) (node (lf 3326217) (lf 1044953874765250640) (lf 3326217) (lf 3326217))) (node (node (lf 122608365609119) (lf 1026920781202620470) (lf 122608365609119) (lf 122608365609119)) (node (lf 1026930679425286276) (lf 9371972909123995729972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811083) (lf 999917873928060940) (lf 811083) (lf 811083)) (lf 3440973))) (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 8043591158634331406380) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1026922976333447226) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974947) (lf 101166076067876) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 102263642062906) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741530148) (lf 112162668904506) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564262040) (lf 8855419053356566134862) (lf 14564262040) (lf 14564262040)) (node (lf 2072701) (lf 1044953873154637880) (lf 2072701) (lf 2072701))) (node (node (lf 10805780631) (lf 1144046255204073477) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 7527091336166825705524) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076771388835266596) (lf 1022424877082640398) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277079)) (node (node (lf 1318945) (lf 927853684028194892) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 8043699250522946633782) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 1153035863346249742) (lf 2056363) (lf 2056363)) (lf 3408215))) (node (node (node (lf 1253511) (lf 138549069389948) (lf 1253511) (lf 1253511)) (node (lf 11068532857727317475340) (lf 918828890037256236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8781650092566125265038) (lf 927853679062138956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056371) (lf 14765309990) (lf 2056371) (lf 2056371))) (node (node (lf 7674638256168252850316) (lf 113255335444485) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930803) (lf 126457528238156) (lf 34638441930803) (lf 34638441930803)) (node (lf 9224371956933029609626) (lf 1080983764853276756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902398014) (lf 127557308317776) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14698143899) (lf 1144008873956327468) (lf 14698143899) (lf 14698143899)) (node (lf 139650796044470) (lf 9371783757939645825076) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108608413863) (lf 15235153968) (lf 128108608413863) (lf 128108608413863)) (lf 3457325)) (node (node (lf 29140078338083) (lf 113260301844558) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638143177) (lf 100063611879478) (lf 15638143177) (lf 15638143177)) (node (lf 16175177933) (lf 7674593214670058078230) (lf 16175177933) (lf 16175177933)) (lf 3375461))) (node (node (node (lf 5033385995) (lf 14630838362) (lf 5033385995) (lf 5033385995)) (node (lf 3288702993) (lf 8412697176895033917484) (lf 3288702993) (lf 3288702993)) (node (lf 132505178595473) (lf 112158239801420) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549861) (lf 14496956464) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 125351037140997) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 983124) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451415) (lf 119854821228630) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304291885296) (lf 972891881875308612) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14832328845) (lf 837768497341087796) (lf 14832328845) (lf 14832328845)) (node (lf 14161584323) (lf 1026919677798547508) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404873) (lf 140754334384208) (lf 132506789404873) (lf 132506789404873)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 138549069316182) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8043708269824413548682) (lf 8855464076158700388406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 8191210135125922136086) (lf 16175194319) (lf 16175194319)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 100067101294636) (lf 7046832169) (lf 7046832169)) (node (lf 8117504253868195217548) (lf 8855364999165921312826) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419314353) (lf 114359947362336) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7527046280383705464964) (lf 100061195714565) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 102266795671606) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 9372081008709192351820) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466164280) (lf 972881985465204792) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 711652314142883974) (lf 1135026961925505114) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101717040857240) (lf 139653278580836) (lf 101717040857240) (lf 101717040857240)) (node (lf 811075) (lf 1035953266674679908) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 1153049061915164752) (lf 3260685) (lf 3260685))) (node (node (lf 122606218076303) (lf 1135007172259708982) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834058006599) (lf 1135006070466347060) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133264657432618) (lf 990879888481452046) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457359))) (node (node (node (lf 1351813) (lf 1294471) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 8043600165833586163756) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945543) (lf 1144016568389910586) (lf 122609573945543) (lf 122609573945543)) (node (lf 811059) (lf 8560226089090658467876) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 112159246417996) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 119859250413626) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696389844703002698) (lf 8855464089352839921742) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 208915598884972) (lf 8560289150480558047288) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12416393365) (lf 139646433427463) (lf 12416393365) (lf 12416393365)) (node (lf 1126002723126591642) (lf 8043600170231632674868) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074085041039229092) (lf 1044959918052671508) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244315)) (node (node (lf 10805829777) (lf 1026932875830526028) (lf 10805829777) (lf 10805829777)) (node (lf 5436416069) (lf 918834387595395126) (lf 5436416069) (lf 5436416069)) (node (lf 7584194661) (lf 140751985033230) (lf 7584194661) (lf 7584194661)) (lf 3391835))) (node (node (node (lf 1384581) (lf 94567060373548) (lf 1384581) (lf 1384581)) (node (lf 95119232770189) (lf 8855364991469339918380) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 8486430127586663841868) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 1153025969352065062) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422724115) (lf 981897977524863054) (lf 3422724115) (lf 3422724115)) (node (lf 65425170178103) (lf 13825130574) (lf 65425170178103) (lf 65425170178103)) (node (lf 14832853197) (lf 1080989262411497556) (lf 14832853197) (lf 14832853197)) (node (lf 141304358953151) (lf 2097368) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14698111115) (lf 13691502668) (lf 14698111115) (lf 14698111115)) (node (lf 4228325409) (lf 8043699249423435006004) (lf 4228325409) (lf 4228325409)) (node (lf 9076870067985174806694) (lf 118759604641848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565)) (node (node (lf 55528894308389) (lf 119857371365460) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107553867) (lf 1026920777310191670) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 7674674279463350894614) (lf 15906676909) (lf 15906676909)) (lf 3506533))) (node (node (node (lf 10403045515) (lf 16912539772) (lf 10403045515) (lf 10403045515)) (node (lf 132503030833297) (lf 9371927868729675431980) (lf 132503030833297) (lf 132503030833297)) (node (lf 941365585509941392) (lf 8855419052257054507084) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 17181311024) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801155093) (lf 138546787287047) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 15301640278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245034143) (lf 125352379449430) (lf 122610245034143) (lf 122610245034143)) (node (lf 3195139) (lf 990906280519008326) (lf 3195139) (lf 3195139))) (node (node (lf 14832279693) (lf 981883685417205812) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 981883680853770292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110461608) (lf 17181925592) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440961)) (node (node (lf 10847144904496058220550) (lf 1080983767940464730) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551661581) (lf 9371981917422762115126) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 140751985098774) (lf 1974385) (lf 1974385)) (lf 3359091)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 11543412780) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898083468) (lf 102260353433658) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464107210014896) (lf 17181179936) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 113810124955787) (lf 1035927978913873974) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282388643) (lf 12214517814) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672326) (lf 1080977167783460942) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1024123) (lf 990899682509619256) (lf 1024123) (lf 1024123))) (node (node (lf 1253401) (lf 1080989263955099748) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 139653412798566) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859779) (lf 1135032458745413732) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 140752388292702) (lf 3178773) (lf 3178773))) (node (node (lf 122608365592727) (lf 102265185271866) (lf 122608365592727) (lf 122608365592727)) (node (lf 98531217821735768226848774) (lf 837769592020877366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941707) (lf 14496677902) (lf 1941707) (lf 1941707)) (lf 3260753))) (node (node (node (lf 319495) (lf 112160790339660) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 837764094328520748) (lf 12550758539) (lf 12550758539)) (node (lf 122609439695047) (lf 9298140900131284402234) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056437) (lf 140752253648932) (lf 2056437) (lf 2056437))) (node (node (lf 11879456911) (lf 1035940073541779532) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 12483231802) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825607806998102042) (lf 9298239990318203011150) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872513900345131228) (lf 122058542137406) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14564139161) (lf 11544018988) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 9371765743541136310324) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 15234973722) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 11208532131) (lf 1135019266887614540) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 927841584568451126) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 1153009475469443092) (lf 8389501029) (lf 8389501029)) (lf 3539291))) (node (node (node (lf 1646737) (lf 1144008872412823596) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 94563772039212) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965261) (lf 981896874993287244) (lf 7583965261) (lf 7583965261)) (node (lf 8121131093) (lf 1044953871946678310) (lf 8121131093) (lf 8121131093))) (node (node (lf 10134659219) (lf 1135020364117164037) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 13825409102) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 126451891093588) (lf 1826911) (lf 1826911)) (node (lf 140204310257855) (lf 17181769832) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120409073868947) (lf 14631026778) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926021652512) (lf 927840484922605620) (lf 175926021652512) (lf 175926021652512)) (node (lf 66528037642343) (lf 15235317828) (lf 66528037642343) (lf 66528037642343)) (lf 3359031)) (node (node (lf 99517145063587) (lf 10604183636) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758980291) (lf 1135007169977696310) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 1153022669743390742) (lf 7584211047) (lf 7584211047)) (lf 3424615))) (node (node (node (lf 13624369291) (lf 918833289090400308) (lf 13624369291) (lf 13624369291)) (node (lf 131953275011216) (lf 1144008871808794668) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728595) (lf 8486529206778466173004) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 999917876343980080) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925139) (lf 119855827861590) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 16912449622) (lf 1515577) (lf 1515577)) (node (lf 122610177917086) (lf 138546787582038) (lf 122610177917086) (lf 122610177917086)) (node (lf 3514795) (lf 120960776192070) (lf 3514795) (lf 3514795))) (node (node (lf 120956615032972) (lf 1135006072748081204) (lf 120956615032972) (lf 120956615032972)) (node (lf 55531042054213) (lf 8486484157588052852788) (lf 55531042054213) (lf 55531042054213)) (node (lf 909421) (lf 96766418878476) (lf 909421) (lf 909421)) (lf 3195205)) (node (node (lf 819747502366670982) (lf 1035953269224816740) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724082885) (lf 7600977394952135344186) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 990883188224344096) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539315)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 11543707692) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784527) (lf 102262635135034) (lf 52232238784527) (lf 52232238784527)) (node (lf 9445818463007429755056) (lf 1153035864554209312) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 927828394254614662) (lf 927843786880041018) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 1035941170838683726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 990906279579484216) (lf 2072827) (lf 2072827))) (node (node (lf 2214797333) (lf 1080990363466727526) (lf 2214797333) (lf 2214797333)) (node (lf 11585104749883086422042) (lf 16912449656) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 59930430971941) (lf 9372081023002843512934) (lf 59930430971941) (lf 59930430971941)) (lf 3326229)) (node (node (lf 8191210140627843104918) (lf 1080966175754420282) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 9297996782744185028662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958059) (lf 990900779202691086) (lf 1958059) (lf 1958059)) (lf 3473749))) (node (node (node (lf 1368199) (lf 125354929856612) (lf 1368199) (lf 1368199)) (node (lf 11068262641749675245580) (lf 9371783753541599313964) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8781650092566125297862) (lf 9371972912422530613306) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023651) (lf 8191183122324250886182) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 1144026463994478597) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 13690896460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066907) (lf 131948912230484) (lf 122610245066907) (lf 122610245066907)) (node (lf 1139548161054703836) (lf 17181474884) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 50031738707979) (lf 927836091842150444) (lf 50031738707979) (lf 50031738707979)) (node (lf 140200551866551) (lf 837768492509249588) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798918) (lf 140754333990944) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260711)) (node (node (lf 12013854883) (lf 981897979068366926) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 9371873831031705026614) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 990896381558767636) (lf 8389500973) (lf 8389500973)) (lf 3440993))) (node (node (node (lf 7379454317793767374980) (lf 12483354682) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062944631225090188) (lf 981879282807259180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858317001) (lf 1135019264605585484) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389566517) (lf 972878686393401392) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 1144027563506122759) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 14630469716) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054863) (lf 139646433427540) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099197104318) (lf 999917877283504190) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10805797005) (lf 1294456) (lf 10805797005) (lf 10805797005)) (node (lf 4765294659) (lf 927840487338524724) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 15571116136) (lf 66527500738633) (lf 66527500738633)) (lf 3391803)) (node (node (lf 99517413531813) (lf 125354929586262) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698537163) (lf 8855419040162426601526) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 17181098006) (lf 7449927759) (lf 7449927759)) (lf 3391851))) (node (node (node (lf 9887797105876965343236) (lf 1026919677798285317) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 113261777895476) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 8855473095452583051340) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 114361557975096) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 9060679766) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 131956025983066) (lf 3825639449) (lf 3825639449)) (node (lf 6376005665) (lf 9371972930014716657754) (lf 6376005665) (lf 6376005665)) (node (lf 3211529) (lf 999920076843630662) (lf 3211529) (lf 3211529))) (node (node (lf 88521357582479) (lf 927841589400289334) (lf 88521357582479) (lf 88521357582479)) (node (lf 125907840311491) (lf 9371927873127721943092) (lf 125907840311491) (lf 125907840311491)) (node (lf 909411) (lf 122055186694156) (lf 909411) (lf 909411)) (lf 3211591)) (node (node (lf 1035927981061849222) (lf 126454441377894) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 8855355991966666555450) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419363537) (lf 972874287273082912) (lf 141303419363537) (lf 141303419363537)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p27286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac2407cf290f8d1d1e3f6874704811d76802880e8df71bec3ae506f8cb616dc7cc506d854e0904835c75120d31fb43a35067879e3caa832c72b02811ab634b86aca0c7178c30b5061867e413a82fc47d09ce12c23c7c7ed0f1d417627386c28d631ac43ae505b90321be41aa505985020a9a82bc2a70f9b1f343f68750a0ab08a47ce50538f9620043a2505184fe0be416c4ceb8b3e186a3f9c80108ee1fca041c04319d6020a827c5e50db541362f1854aa0973d5c3b547ad8f5a20743dd85008faf3e541f8478d8fae20043c650338fda1f32380c7f90e02010a39cd0330085074e021873903a541263e588011025411e094805e8e432024390503d826640f23f8c8110fe218ca381c70300851c664058718a08b010c03e8ceb8e161bfa652c4d909b613746524cada08a33ac26f8caca08b13842718c9ca08704ac086475b90021d6a820c663207f20043f9c7f30c651d36408874c8e17202c385503d8182017a81dc0c300bd40e601a8723020940de26e8ce2920f0dc42444905920e241402f50358086075439cc7390dfd1c0e38180f30fc61c72819c7010ff21e52818c22104e140be48d891d00bd40b6350902b8d4a0d22814c2290639409e08e84989ec33cac32e8f608ecf0c743b384b6a04b0bd417680df0252043a806c6a3098e13142ce900ca003400426485ab090612041199023845e0082810c0c30362016c239501f828a3cca80ec29d05363eea3b3c7670ee61eda80dc6a10d0617a436d50198d3a0cec3e14f519ea21eb280bc0c103613fbe7f786da8f5320043d450158ee61d9a3ecc7ed0fb1404e2508f168d8b1a64362862b063140463de8502a01f3d5c406500d8c821b827cec69d066a3e72805c47d09b212ba804c6a50d7218f419450079f5e16aa802c8110f79400e33b85dd0d8540062d0864909913ffe1c9853e8adf15bc11083129ffb11842214ffb87aa10327fcc6a51e460cbc792829b053a3efa7fbc5c50dd11cae404872a9f173e2c0214f238d4a16a411a82371e453fd61e3805e9fe711f424c45478a8e15c237dc6fb0e853fc62e386149fdf190c19447e18bb21b0a2c7c7e10b1d3fb62f286d89fd717247f4c3df1fa13ef6352864d05360a747de84ca8deb1bd44074fe7828a12927f1c5d51fc53f961188fe3811a09727f0c81d0f591b2634c86c89fbf1a9411b8159065d3f762f086c89e931a947a44fdb8bca1b7a7ecc80f10221db23e1c67b0d8d1bde37b87c29faf037c08a44a58d4a0a5419e832a8943128402d84a49fab1a941a086e084ef088c138427384ee015413947e58f5a1bec3f285f69fa71d0c1224fd18bce16aa7e7c3e107ba0082354c6990d52206c7e6c6990cee177436245438a1a150a7d6c3d51f593f2e32e8b689f931b8c36d4fc78432084c297478587e63e5c3c2862d0fbb1bec3ee858e9f8b163c406881d0fb93f0e2e48f7503f11ed637b87b49f8320443d74fbf87ca3ef61f180209f770f6c1eb80209f731b0c238c4710f5d3ede3278fb580ee0db407380209f67174c12d4fb184d217d27d1cfa310413ebe28b8519004113ae33c84eb0d851e263f687889f5b17547b74fab8bb23ea634c86c49f4f09a42fb4fa58a26199c2e5852e9f1f144c2e78f6e90373e3c40d4fa390021f5a7d0c0bd04f13e7e046825e9f3b0a1c18c4f9b8b623e6634b86a88d871a643614f97895e0fcc7cac7ad103a1e123edc13706251df63be87da9f27114c2fb4f918f5a3e3e40e880c9f1b035c07d41f7807e07da7c5c7e30e050e7e1b1839e858700bc10981b703cd0ae615c863d05853e2601f821503ed3e1e17183109f0b037406d864e9f070a3c1944f81851a0bba7bfc02d025e017a7bec1b703ca078c33582bc9ef701041b483d507393de601f822f03f13dde7b785ab0d46056a7bac2150426096a7b9c1bd04713c7e78f8f7107460e84217836308193dc61da83b708193c7e21b8f1e9edf1a9411885aa9edb0f642d54f6b8c1a11d27b4c0410776017a7b3c5150d421a0c327473990161ce27b2c13303611df6404877c8d631bec40686b09ec71a5c3ae87650df61bdc40687b5096212cc3118f618af61ac27afc23104be059c1974f5d8d3e172c33386b88af315e4358880d0df61d743f783190b1218ca2bcc5790afa18cc18c87f310021d827adc05309453d6623c84969eaf20743ae4f558d320a1c33d83211e861b127a9cf450a013d4640e87ba88e31bd440f446d88da015c2384f4f889a0f2c1f94f219e42132a79ec50b0cc616ec79e4f4d851e0b027a5c7ad08f60de437d8799091114b6289852c9e930cac196863d0b321afa7a3c7250ff21c4a3b8c82706b21be637c87709e8b3ca43dd4f3f8d5e15f418c46ab8cbe16fc355475f8d323cfc37d880d1e721d7c37a881f0d8e1b2431085770d553ce618d86251e713d0e40f8f4190221d7a79fc6990eba206c18d862b0d8d3cf60e885269e7711342804f39863a15f43554f37878215ca79ac6990f5a1ebc37d86f5101a207c35485770d853cce118832c8fbf0a541a5430f8b1e207c40887de861b0c3c02c830c9e63194c2de86aa9e5f19cc796c65906021a42795c69b08f612ba794c81d10353c9e2df86ae9e4b1324326832e9e471324790c4810906008278fc36907493c7634286e09e37137c1e58393084515be029805904f515b62b6805d0add) (q (ReplayFast.packedGroup 6 0x44161d982110e731ce422e51038cb63e62880c4d30d7d43fe038809ea1fb08c47c150fb83b2096a875c47b21d543e632e867921df43bc28150f786ce0e0a87ac6830bd21b62879c5d5011a104a79acf35095e15ec2c18f9910361b0a878c665207d43ae32e90a11e6a12bc40f90eaa1df1ef43dd86f51e523e642bb86c2a1db3ca425790eb8b061b0a874c66108f212243cf879920661e5c291849721cf1544872c38d0a91438e3da84b0a1c3206c7cc50df8f42205a86ed091089a436e8428816a1b33e6486bd00f063543562dc866108f2430e1bc848907e21e243cf50af8ca619cc8578f2b071a1ec48618548a1a7195423e90bea1a30f1c2a450cf8bd21a0c2a78549043215d2866c21903ed432e7e084aea1931974848404386f61da402150c78b96199c35b50c59e4e110a405c80b0d1a1e963d287faa1871e0c2a8868c870317341c0852ca1831ed4399509d8b96427285fc379215142f60378098a1771bd43fe50b9826e12aa85bc6550aaa1a3a85ac231065d42ce1128572a023428480850b18f061ec23a0c65321421ff434846ff8dfe1d040f650af88fa3cac856c4970f521ec2855c28106353fbe2aa85b91fdd42a68058f7ca14f078415d50a5903e3f047be50a38b7e3e62850cfc10dea3c8284fc37908f21984244509d8cce14b284dc06f013542661e687d29ea33d4428150978a46425624490938f421f3a848c5bd1f31423e7c886ac8fef11343fb50618ca616f4830908d9f223e62845c78f0f65422626985d10d79421637b8500a0f3174426986b6a0c311f482fc3cd095d40f61c38410a053086c0f45025879e12ba805c48920031dec3d84fff8cae1a32354c5bd0d513fbe1bc85229f93088c2b94fc38bda1b62220c59d0881396672c853d1df93e7e1b183a09f2f15543464f7d879a3caa3c2c69b0f09020e01180829ec31a8c80047678d3a1d9a7afc69b1f2d3d563528f5e9e7f1a5c2bc4f398d2e3cfa793c03b21093c9683890249e431a5c7b04f1f807e3f0a78dc6a31e4120760178f7c90231a5c79c480b8cfa3ffa404c6a11fdd20060208f1e8fff1a9479247f986763d523fbc5df1e351fd628690788fdf1a8483047ed844240f23f5c69920bd1f8e34e90288fa71a6c80547cb8d2e3c9a3e4c5d51f3d1f163508fc88f871a643e1431d8d3a0c72291c50b0a4503c601280f08a7f143429f41d5804e07521bec02906f90dee014837a8103008c040407d804601f203fc02300fd041601a8104820700d4081409180660242049c033012507be01b81ee83db00dc0f640f5804a03d20f8c03703e103ce01280f2872b00e41ca439780720e5a363c6990d8d150628685408f3720443cd47b990221f22383c81d0e0d0d8640e83608e0b207438247a5903a1f4a3cbc81d0f491d5e40e875680131f8c00447798fc61de239fc7e30e7d1c3e3f1870e8e2b1f8c38a47818fc61e5a378c7f90de11cf63fc873c8e4b1fe4392471b8ff21c6a3b9c7f90f011d563b987548e931dcc3a447ab8f8a1eaa3d0c7c50f411e2e3e2878a8b1f1fb42c7479d8fda1faa0dac80103691e0e40087fe8e9f20043a7477b90021e723bbc8010f951da63b4877a8eeb1da43c147418f721d02377c80b0ddd1cee40587768e5b202c39646ed90121bb239ac8090e7518ce3fb86328e671fd431947078fde18ca1b0c77506c106d639a81b48e0b1ccc0da40438e0e010a37fc70500851bf637f80428de71bf402140098de60022378c6f100111bbe37780088f5f0de42dc866107ea01ec12f81c50a4d12de40f88110f5e12da7eec6991fb90c6634e831886431a74190431b8d3a0c6a18fc69d063d1abe34b86ae9e631a5c79846cb8d321b2a259c69b096512de34d84b6895f1a6c25744b18d3612c225ac69b0969149628585248a4f142c2935043807a410a827c6a1209d413628a904ca0e7118483950058b8e40127f2c5d51fc93cce3528f32a03f1a9480f4fdb8d423f6a7f6c6a11fd9421e10981f69f8f144c7e34f8d805a3e321cfc041073d3ece1188fb29faf00f47eb44eb8bc213aa7c1c6a51f0507e601f81f883f700fc0fd41ff807e07fa1d0c04107410e9602083a4873b01041ce43a380820e8a36ec6a10db91b6e35086da8dbf1a8436f46d98d421b62370c6a10dc13c763508f1c83fb00fc0fe41e5805e0792263c6a3098d131635184c486631a9419844cb8d46132a261c6a30985132635184c88d771a7c35d41c38a32070a1b7c51706dd027601d809c813f00ec04f454f8a2a153a087c03d021d044601e8110822b00f408a4113807a044a04cc03b0131026e01d809a811f00ac04740fb805a03ea086c03d021914be289852e8a67144c299454d8a2a15322a5c5150a95152628a854883c700bc0f141e9805e07a20f3c02f03cd0e160188384870700c41c1438980620e221c3c031070d0e2e018838a86531a94194432b8d4a0caa196c6a506590cbe352832e8d571a5c35545318a2614c229ac5130a691afe34f86be8d7b1a7c35e46b98d3e1ae235bc69f0d6d1bb63768008a10b026403880730b55420e02180f10e321bfa840c3a10a2e0dac327507f8c9e03a483ec5a30b4201e47d74e179c2e3a241a98e6ea0f7007400a83e6a0f317742a050778b76074412050758462057c12e50738bce0f542225071807a00fc17a50058bce118430d46b18d2e) (ReplayFast.packedGroup 6 0xe747bd91968e5304442aec0e301c2193a20bc55d0de5103e2c8859d0821102e20b8597081d0ffe20583ff0b551c8614d8235065d002e112800a8abb1c8408145598b3216a4209400b8022002c09b8ff4888f1dd439444418882111a0f7c5e90dc1075601b8027036615640f787350e6e1bcc2ae81d4a37301748dc4f19818a11d272cce591e31461e02c9186800f040c00381ec9cf3128473c51ef840e020a88ec4cf223947b61dd83a2a3d7128476751e989be3c5a8f3c76b06ad156601385590aa640d28f2c05d00aa11ca8f1c0c508e6478602e8278a3bf197c7cc51dd8b2e16a412d44098ba60fee33486be85e70fec20485aa85d70bcc32182eaa2db08948b6471b8e361c4a072c0e50c9d06ee0dd81e6856f087c00d8f85056e14a629481e6a3b710041c140f3819a03ca8ebc06123ad1c463858710a3b3014c237519981e2466408251d78126475c388472f81a6050c08287250e5d475e385807e813701a4059809a8d8b3ca47ab86c4a3ab189c31791d39f5247467a18318a39f0f7c27784caa39708c485a828f0536097412f91c98436079a8dfcfcf232d46a610e81e4a07b09fc17c82a6a05b061c322c0c11ec910ee389872502090ab67c385e708c20f5421d84450b8e19142d5843f205a186411283bb207a15c415680711f3e0e84208801f011a08e2344c4890f361ff2156c04107aa1a24191830d055a19ac3679080a07b179c23083d5087611142e3843f205a18641dd822523520e6c2b2903d016646fc7b451c78f5620128e1c4dd15d9470633086630caa2da28dfc1332369332e23e8479199546ee33984d9092d46d67668ec309fe38428d9c5771f5139de26c8e76a3631a448d6c7070ff5469e1438f3ea2b718ac18c502d8bce11841ea843b088a10fc32285c70c1e088405b91ab1f0e16ac8d9822f082240b48da8f890d9e152c8dd502d8bce11841ea843f234e3e7a7c3c69f0d421b9221dc6450b8e11842f3843b0c323e1c0cc902c9f0f11842f383d5088611842f385c70876186411086d50c8a0f547c391a722b60c428d3c2e305be41327c3c2210daa0f54372869f0b563e1c02b83b504e209342084f8787aa1b543728221237e3e1c8adc053236910ee1ea85c708c2179c112843b08860eec8e0846107aa179c21d844307761b542e3839b0aca470c8d8502b81a6040a7b8c065012510ee36a85e7087606647b8902b0a9e1a1c1a5502b85be0d2a7b8c1990daa191423085c707aa179c815464587aa171c23085e70a2a144c32282250ae20eec221843f03324722322c51508c2171c1ea85e70c3208843228f712356066421f8f9f23593dc62f384610b8e14541ea8443088a469c36a91c31ee119168ad86390a2a0f548e584450daa1b9432591c7008218fc3229080a38f0f548e38f70a39b04bc16051cb8a2a0f5405b80991f3e01a4208515b84420f54221843f016e46ac36a8349217a456a8e4c6d5044a15c41e0840d0dca471e26684f8a05740ac11281990daa16ac03880990696015c02980b305c60b742b88313082619ac32784b909f140b605b902d1e4d47161708112a38347042b851c389a61b928d9c221236546f61708129062146be32b865916d91a26038833d013202cc8de42ad87aa0c343358f9f0d1214d415691af0dc947061ea86d50dca199c8df830d1f3e1a2429a82ad235d46fe17191be9f0f0c447c391bf85ba46ba8decf9f082146ee11083d50d421b5422291ab1f3e104412680690b5602648d383432373016c1884f9f876a3e7a8dbc783104146d61a38f6f04e146ce12691aaa3630e1c20651af8d3e01048408f9f0d6610328d6c08d082140de81b8cf0a35702dc13851a9806200ac20851a78a2e0e828d2c6c91e8a14128d1c23122e6468631e832ea33f11e4246519d824e044a8cdc0f123331c6439151978bd616aa8cac74f055145ee8bd9138a32708347c551918ca61ab28c7c65d21454636195832d0c86167c36d518b852a0cfc19551898b72457a8c3c05304f146161b58484a3070f341fa51818cde1b1a8bfc5bd0d5d45f606f810ea2f7140c3cb87baa2f318a42c184aea2ef1a1419f86daa2eb167c19851738ba61ae28b8c2950c9d45be3348f4ca2db0f1c2ba516b83a2198c29251698cba1ab28b3c6690d714596335864ea2c70744153516188f612c28afc3790a4d45760f082c0a2b708c42ea8f6f0c960cba8acc6750ca6455e17e8690a2ab3f3c2d550a78cd6429a8a9cf9910361b1a803c6dd0dbe190c80351518b9a453e335852ca29b161c2575137850e44da8a5c125021945260f0852ea28f0ecc39c5145851e0caa8a1c65f0d5945063c18690a27f04547eb80e1065544f6383880ca277017402c84aa893b0e3424e513988f2126289bc27f168944d62d4825ca26711f423d8cbe86370a1c18d4f639ec60c6a898c12b022544be3aa8632a25b0f5427b512b842e07f2803c59f065105660ac8157064e401a7dbc6d30d9e3edc7b75129826a12ac02b81b0a24f04cc188512580a611d2891c28f057944860f085cf0a69424632e90911f223df288fc1511ff144761ec90f2a237054488551198ba61afa88bc1511e9144563c18760a2270bdc348511188f21222887c6790d8e3d14281510d84620ca2885c3d9099e1322884c28f0c9d441e32e86ad0eba140a150c77b0f0640fc24682a10d21))) (q (q (ReplayFast.packedGroup 6 0x10e61b38388849310e421e85aa847f08fc2be824899b3007c00d838700b603ea666c05700aa0e1c00f81e6990f038c0874c7781be410a4bdc225043a14ba489c05300ae129a45bd0c1096919261de91da8c7f019404845198cd2199c0f345179eea07e21d3c47b24810d6e1ad89a5066a26421adc337067225ea0d9cf290d8d042e2ab8ccc8193042c06481b2841b012c02384aa821703242e986390d7e134c2d192b30d7218fc324864b0a26145428c869f02c205b40b5825f04ba086c13183a7255a030415e8f6505ee04cc89382c503f209e410686e30c26042c19991bd205a41fc02584ab0a26145c1c488b712261c9c6b6835b1a46358c6938d6500c602ac20f87150125244e2898517071231dc1ad8d2f122634d263bcd2b1a66244e0668119020522de2898517071234ec1ad8d3887df0464065810286b7144c28a83ef104e1be41ad43ef87de244c45b837911d1244e2aa8fcd12610fbe4898fcd1239042e31f864b05ea41c4085907c841b18fc325818502fe0bd20d9c4a11a79032628985d30c721afc2698517071213442d186b90a2a146411d80c9074e06cc12f821b255a08340b282b31abe34dc6ab8d211a9600a41d880a72562048c108870d0e0200dc0fc8d44841b069c325863902e20af409d85150a260e9c28b83890a3208ec6af8d291aae34841d8811f014e08343098d5903f20fb48f78d44841b144c28b83891aae098c28a820d07de321c63b83ed1ab2357466ac3c31e31321e28985170712355c106855718f20fb46ae8d590fcb04dc243c3c309550fbe10685130a2a33646878cfd18f6344c24385d7079a12d41f683ef0fc9083628a820d19b20de46438553190108362ad855518fe0de466a41b38a2a144c2e986390d7203241d386bf09a6145c1c485a32566192c0b3808502de094416081b3041a352c8e68d5f1aae34942908d429a4b144c28a8b81170a155c5c1420d8c92192c1108313008e04a40748fae836718e406482510ba61afc0b785150a261ae41d384d30b46146411d86131e3e144c28b8389254e357c6a18d291aae35146ac820d2552047c2908037036602bc81a43a78c1e15b2064c5130ba618e435f84d30a2e0e242d192b30c92192c28a825d04b6059c044808502de4a2c6989297043e0a7c15e85710096016c1d383c71f5e0c4406480e9021602646928d2d1a8e34a46a280ad0406420a696c11f1a5934c695a8d30a517168c95986490c96144c28a85190c7200fc7ba81fb05863ebc15e82e501d134c695385150a32357c6a38d4b1a6e34a46ab820f015a0874945811f019a0ec414f80f10e3a3e2c01b80351a8a34c417281faa56b192c28985190c720bdc15e81e700ba01642558d5c80d302cc0348098a56700bc015825ea563029c957c06300f94ab6289851923914aae09884aaa39b34a41528d429a830c348e68310841b08341038d40a5530ecc1d88d6283a706cc0e940f581ea1bf28f7c03723dd03d638c80f4a54f00940148d2aa10700948414d25806e00cc69252a580d20272951c05500a60c4a950c05b00ba0c4a66cc5130a2a336466bccd10aa6335a5c4cb830aaa2e22945c5130a324a2a94fcf570e954a7604a8444a5371b54374529986022d4294bc5130a32087c0f350978b720de484b529589b24a4e23e84b0a52309b41128616a51f0ef41c3528d817e11ba945c21d03cd4a263318521054d4a1e3718feca50b031423952838cce1afa940c14f0296008293fc5ed09e63c7293ec5d90cde3ea27fac66b1fe949ee2708c248a8f0eec2a352798b9e14b22a3c2190a8d49de1b18386a4eb0ee425352738bce09e27c6c1251f1949c60db81e2a37711f48dd526f853608d4194526d8a9e43342a4526b8a6a087c2964abd88ae114c55e52698b9a0dfc29a52678baa097a8fbc65523ed35fe6bf8e2b047a39aa932c0bd018a10427fcc151099e3fe2931c03d0076069292fc1551f7a497a930d25d065d497e0aa925d06613ef63268fbca4bb16a411a82371e35496e19c87c305fa45044105259867e3c72909c3792425495e33d8fa8a4ab0f642615253843a07a2928c12b0955493e38a8730a49b1fec3484f358cf211f479a524b88fa491230fc34f0d21187630f85910c39127607e849ca493049c08752478c9a12e425f8f23066149167cc8f912049490e2f684f31fa949063d69024a47f19cc91ecf9921761a3291dc68522e1075610681d4a47348842f9480b8bb614342ab880aa46f04a40895235a1761a427dec4cb07ca3ef282ec67920b948ce25f8ff8a463156c34651718d4a45c2917c8210f061a32916c6e30d7148ae8fa868ca4531a343d2c7a50a7d489e1498f85058148967d485850631488e34792218f061fa290fc269048148761809058a4370a541944fb18b6a3ec290cc589062e1fc290bc30105021fc43fe868ea25f40f413f912ea42b40cc3d952138a460fc43c587cea423087c0f4520f87820e2a906c27f0e0d482e1b883f0a4134094903c7b5102e1aba902c2fd066a4154825d04b06a9480e350868524030a3432751ff84520c628fec3351d2947ee32182ba8f731ee43f351f98ab614948fa868ea3ef156c29151f58f721ff209ac13523e7030c0d851f1852603dc15e519784c209740ec8233004145260a290b49feb173c8a44f7b8cba3e623bac46d08ea02e422447378742) (ReplayFast.packedGroup 6 0x195c8a041d58cea4af40ea9050a5af08bc96b534b8b2e16a412f532986ce4d0a289c5130b9e44849949342a69309a490252fba5f6056a015c02f00560962971c65706f24b8c8fa91f6a68f056c06c8178a657142c34e828726554d060458087013134de8908ff51a6e0d9c9a053458ce612629a1d1211fea4d061e08382a67f0f54209533d803a056a99dc0e502b54576335915ca67309640b182b89edb171c7b64d238252348a99bc05900a609c299ac0bd011d4cce1b283e6916f09fc33a847b079a22da97bc05500a60c425c7d2f7171e0be45f952f785fa4bda998d25d1f7a0cba997c3310b3e16a4370864109954cb623d932c8f5f40cc3c487aea3f316bc8fc532d879a12d2995c675235a4b8a994c3650b554c9e2c8859d08190e261b28388a64b08841885323877e0e1a990cd49038a44ba90ac6610b5e156c23d8379079a148c90a84b4a417482c296531fa5de4c141c1531d86ca0e0a299c52f0a660ed41b185cd07054c6e3398690a62b15440e2852ea6234c545105275a6222e4417c8bf4a1a304c407d44a7894e49d486853198b3a132a3d2c7a50d1d4c5e225840aa18b167c2d185a921894c561348b1ca6274c4c1a6834f1bfd3a666aa8d530e0d37467528dd1092a3a62989ce5f06a23812988c30105fa2cda987c47b0969068e01e803b03454c361b68484a617015c04c45459a4e151429753098ae614ba983d26b0ae614b2982d2ef00ba0f040f1852ea60705141965301828a0caa90dd21b0b3e3c7297fc5b504894bf67d8922125794bee00c8484a5f31a6c23d87f0a5ef0c0459a52f58a5e3cdc29a52f3a4421a32978c0b704f5150e92e8fbd0661127e340850d0726150c39982d30f56127a977c53524d6078a865d05d08fa139c865881ea5db0eec2ba52eb8b92186a8fdc63523f543ee11790faa5d304a4087526182aa4982973c0d7021d47168e28113024a0af20acc3d90b8e0562972c5b70cb61492971c55b25793efe1ec84c6852719341498fbf09954b869709281098a131c24183e50041070e0fa81c2a5c312041f184c2a5bf0f6404692dd8baa105295ec67525794b6e017804f005a013418882b89a83350415d52d9803e0dac95c52d783b2070a96ac14525a70a3c85a52d18b924b3e118825aa59b195432d8cdca5971c8485a81e4a59317143e286350d714b1e1128574a58b0be419a8e7aa5870744114921ea4cf3e644068f57066e19ec7ce858521c115ae40685850ad50e761dd839ca393175493391c904b9488e91185f4a013174c1189008a5831d2440c50e1a1c23ea28ffc28123fd042e2ad810aa37f0bec33a868e8a8714342a145158a2a46fa0acc6a502b11e161e68784861f1a6418752578b62495a021c3a900850abe09782aea4b719bc92d520989b64822887c4e1221d420602090809ebf0f347af527b8cba444290cc4dd24f5162e2c59218a46712e491951d58afe475295fc4d9202142a623d90a8a17f198485f481d8426207295cc5e9257d4a962e292b8a07700f481d4d378a2634da948c5c92521475e05091d686c3143c1b041b58a2206d2382c5110e094a0e2e692829a7b087c69e4529843e14a28fbc5af23ed471609491c48feb19dc3fa47c58bca1f123f7c6850fdd49de1da9276816702cc952527f868649fa0f7c68303dd44863359120a10f06dc843439f876a0e7a95fc68324d90c3e286830f1f9946f619f921aa03b0a4c8de4fbb9f7640740a4832ea4af438492b47658eca1ed425a52bd85fa1a3a90ec65924394a0e2699282a5771b8c7ae5023811a144c1ec8f61082a16ac0a5814f06fe408a95cc6e30d794ade0d781ad00bd15ae7ab8318870315ac1c052698cd607843e49269046608bc010829301ee0b0295ac3d9099e131a958cd350a91474e2bb857d23a54ab6343854ea553086c0f14611878a1844953c2230ae94a5e1db842f074534f61e08d3ca29f078c8a781e4a4e7017402b8270a137017402b9272886702e4219818f21354a2e1109187062149e62e48618a17b02dc85e52718b3e16a422452418b22167c12d51ef817202728edc07700ea16aa8e6c0c308e946f61488020a2cb179c1ea85c70b55055e0ab8020a077049c81d51098d4a442285bc30120de42ec85b508389a60fea7d7d0b51ede05340a48faea0ff02dc793507d87960fc2821c6910c5212226a1cf7101a6350a81ac5ed0bd22b4a816c33d22893dd62e592829ed744342e9863d0d7d3d1e8198526901719f44054079846601e278fcdab1e0a107477c4d6d8bc615226b2c4f10db9358e0bd8187098d043609482e10219357e3858d309ab3170c2974d5780b201540d84d4b873a03cc1d040e581ce03926a3c061014201fa6a2c05d0955101612785aa84c30ef4202838284b309642cc82609a873d1c0814d3d8a5615c269dc1e324f2079a69cce67078e129a69bc28d22c934d61b183b5070534ce05583ed00fd34c6031807e9a5f0184050809285c7157408742dd85c60b743274d2d8d0a1b72695c5ed0dbd348e11283128fab062c69145438fe21f542a1404380720d7c0214d29878a3daa15ac2250ae10abe07d82af056a193a079c5eb0a9501b608f80f280d701ac03685aa9a4f084c9384703804a1c0a692c18d2179348e095917c886b10b421a85aa9a430f0c23a4d138bda1b82362c6531f3110f619b82290d89)) (q (ReplayFast.packedGroup 6 0x10e469b88b706022d1422b896724fe11b42508ec2916f1ee422b844d27711ee645b8d208873278c3758513019230ec21c82f706021ee46188b410cd20a3490182bd08ee03ac9a647b997262d0c4b387b924fe2cea5c9c47b0cae19a414682bd01d64d3424687991fc24264613443993c61bac28980c90cae115c69088b70cd2480c23b843918622c961bc909526b910e622b8439116f4a8c9508bf90edf11d4761443988ae032414f8669240610e445b876f24fe11b46068ec31d7214048b6837909b64e023b7c4570b66195c9db899d0a12156c0d3876f0d29278e37585130ba6195c4f18bff17f62e4c34d847b0cea0bf434887fd0f3612342448371164a2ff433393b10a6a0c349908b38964b03ac32b850b23f24be40e2827d05464eca4f1c6eb0a26195c3c593b1061a2c946a68d491a42115c6198b9d226e11ec33a91b08f17195c6a9813b0f160bf45ce8b9926de2e6c23d87cf06f21e84244478b8cae4d4c2d984572172069c3c588030ede4dfa3c5c6950d22156c33a8b9a8edf0f3423d88030ffa1e243cd83f326d61232289c6eb0ba608c43c591bd0d664efc4f1921519aa144c483830d0ede1ec469093c11e660ccc36a8f5b06ad4f0609d81611c0613fc8b089aca42b0bdc18082fd27862c9a66ac231237a335490a92d31e66472c18686d502da3d6c7015215846246f40b0816702ca097c12e821b2782079c186926f1c061b547adc4ff1d09278e9df8231237a195c7ad898b0cea0bf434887fd1f8227bc84c89e29eb74efc375878b0d6608c48de85d308ae4854289830d1a420c0417e89649a433a0473f8d2107863d6a90ac457046246f490a8cd505ee0c0417e8b2f27874b4c0b2912299ab08c48de93c3046246f40b3816504ba4f041868e8119aa39fa9e0c231237a4a2c8915215a77e08c48de93c105ee0c0417e921525a6259290ac13b02ca48548918b30a783115c9df8231237a4f0409d93c3a5a6472c18680891d02348473f53c18cae485499687b10f061a4433a89868a2708c435090fd0da6144a9dfc341203d4ef626d906697ef264c93f8bf708a6136c28053bb8cae1f043df90330ef61e0c292848d0d2a071415280eb05ee0ae459c4c3b987630cc6aa84db2773303c93f899e981b1f049bf847b0f821ef48198fc126ba417c26d8c0ca76f1f04819935d13394ed648387b1213230a2905c55124154ece59c866905814d4e32b8c3b173a0de433a869118661ff423d9352920f195c3bd87830d2a1a442a88629120d4ec620491211fea07849a18d350782007c95c8fc92166455e12c90bf82de0ae285cc65708ae14243e087bf20661e0c9b78e978cea455a6aac47b217d2c9618082fd1649354e6a98b9b1aaa2e725fcd2a1217122de342813b01921a8432b866908120a349018d3702ca0af4160847705ee071445b8bff17fa2fe433991f8916f22dc3398c29184a48546134d55a42a2e626a9c2fd0cea22dc23d8c3325c630c245bc6570d221ff47e0879b265a12241bc8c308f171bac11891bd0192174c35084091eea1afc7b5863d0da60d0419785ab071222dc4be898b061a1e2c1808e9706f2261a3c5cb310f162cba45bc5ab071204ec186865705fa253c74b8d531aaa0de44f588b712e14ebe0a38a08a68b11e49a253ad8ef612229d5d36527234e4424453a986f212228d3c335234d4e9e1a58f82a74b05141a550a79fea183c85353a3828a45129d0cd350a5915e634b8335050e1a042bc4f3f850e197479f429385220a4a9cfc5eb0a914e7680e864ea73711e4897462f8b1218bc18c539987be131a79fc4791e7d4e5e3768708a72b13948334e619ce639829c9c28f065d4e462a883710a594e3e1a482eea71b403c8514f3f8d023cfa9c5c1c504814e260e28263044e096a39fc03f0082153a0f6c1ed0e7e1c9a8d3c675234d4e1e391872d02814d9e17e936096670c0417e8b329ce74d9c7395385836e0bc29c1c1b703f14e0659d8ff518194dfe618903326b94df619f90fca62f0dc498b537b8b9e14c29bcc33f22194dde1a683531c35466e8cd8102a6eb03340785373804a00a42475175852a0cfc8ba9258a6e30cfc90d536f97264d745cd512f8a1a44ba9b6d0930a4d4dae075807b02e14da6075848ca6cf0d3c700431b866a0c6a8aec5e324f11cce24487a10e651f762ef87dca14f19ac8908ff503c24574853897b078209640448f7ea6cb195c9aa536384520904835921ca5e74bcc7d853618cae4c6a9afc58d063d4d761bc91f6a6b70e1c20553598276131a9abc5d1210538561a98e14a6ab19cc34653538f361222483c9070a594d462da81d10ab647e4292862b20ad4d3e2d7855b0be54d3632b837923ee424c24747b98bb6156c2d78379089e47dc3dc85f28f1716bc23d8657079a0de490a91f702761f3c3c587a107ea123c03d80eb02ed3cde14691211fea34dc853897b0d0e3cda825d04b23fd4bb61138f9ca57b4af499652d78a964bb42a7514184e6396a897c67d207d07563b081d51f391d6e14892d68eb317a4341854a8b170cd48a0835504d60a0432b875a83ab0cd48a0835504d64d3433a82810d3a195c2c4858b0c6644bc3ac87fd0eaa07529a6c2810cae0cd48a0831b06aa1d84135875b8e9e1d6c3c1921d03ab0aa407781d4a57b1a743d887b7207e40542c48320a28319d4180876f20a3) (ReplayFast.packedGroup 6 0x445474b4031958e00c25a6c973168b0c047658bf91d052cee18689669667032c8cd443988723a5a592c453074f136c1d34ac7958e1baa56ad0b127792b1e2e884d3122a1afa55ec2312379259e2508ea288731fec0eac675241900c63758657006210e40ea8c6f08f626cc55e8c790cce172c5638bad24fe31449de87b10ef6241c24682f7060203ac4b38b52958f11ec32b8335050e0bf42c589070b12161c3b087b106420b663e9813d027e0b6255ec9b308f6195c285858b175a49fc62893bd0f621dec3c1848d01d62af417b830116a619a44b34abda6c231922c5c69d050e19d48d68e9683ab00c456186eb0b16199c2e581d50d0a2b5455e87fd158e2c9255ec47b0cae3f043cd874d09120dc429a81c5277a487455e4b258cae1a549b2830116992b562e586670d423cdc184868504e62b1c50982691a7239b2184c28d01f20c2415e4ac78aa2155c2968d35158e1bbe2f4854883ab1bbc548934908f60bf40ea8a7c8ddf1bac2c593b115224d24509458b8dde162a3dcc30126a11bbe37586ef0f720c0453e4abd969249fc4b447b9929e49fc55e87b8922b1acc40ec4a11d951bbe23d8669051a2b1432b855b0b5e1bbc34a82f705762c9415e46ef90061ff4819879b0a4a12340e280eb0581162e23d8657158a4cac54844398b1610e21dfc3bf071510e60188aff127a10e44ae927f15a910e6375881d0cce172c54f8657066a0a1c33a82fd0872241c09e813f0f62426416cc47b0cae0cd414386751d2e1ff43fd879b25f21d5c9b9848d0a1e144416c82db006e1bba40ec81d17ce355426c8bd2903b11ec32b8335050e19d417e8e9708721ff43fd813d027e3f043cd92f90eae42649b9848d0a16143c28882db122a1bbe37781192071162e2c58031103a115c1398a1b04d22ccc4ab927f08da3992599d3491531207632b8457116e136c26c84d7103a4d245689035152e2c9e78e8a158686255240ec457116e136c2898a1d126e285493f881d141d2b462eb85570ce24bca4f1c6670b9614d24b3c28d05791dbe27981ee8b171bac35085d308ae162c3b7851315f6199c79b8a8506021ee2289c65726ba156c28990330c52200c346476f8b161bac4b393b10ede0c0417e8b2e92cf2cec54c493b8f063a5a2c5c4570dd6174c2d986a10cae11ec1e689e3116e144c26c84db0b161e2c3338f3717260c04541478b92b249fc568458b8cae1bac4f18e9708ae22dc26c847b0a26162c9d8876f06022cb22c5c457116e13645e741d58b16075221cc47b257900c621c8031154e10e401886eb0f1630cc4cf893b24fe303c49ec44d09b622da49dcc33173a0bf49a986670b964ed23c5c43900622abc22b8439006222dc26d878b129a49fc554478b887200c43c5876f05fa2a3a45bc7ad1ef9207617e876e80631bac45b8685237a462c19f85990b4608d411b81452436253c26b829520e205240a2813b1276199c7ba9171006205940108f2506ce14d440e82f7120e1ec43df932d0a02115c4f7493b89ae24ec4f78d5513f124ee22b85010f821ef48198fc126ba4cb457d4031806200bc29a48b78dd6195c49d89670cce172c49e8bad18de19d417e847b0d221ff43cd848913660dc41a081450a6a49ac93788b703c524f65618f750b96199c49e8a2d04d22ccc17b8301164e0a3c15e8165228a0d044be4b3392fa0d040a29145061a450249ec47b0cae19d417e8691120e1ff43d8879b09120dc42968551127a1c8445b92ee927b04ec0a284b5127a160c97e49678cae259c5d68c6f18f219d417e850b0d221ff497c827f16a62ce44d949679586195c23d896705ee0c0417e8b27145a2ea4334828f224616d42ad82bb164b03ac0e2848d212614924b3c47b0cae259c5168ba90b6a156c34a88030ffa40cc3cd852522d612340e28b2701d645ba4b3c47b0d36195c33a86910ffa1fec7e0879b091a03ac4b38b2516660d040a2832b065a09f4321859f0e0e1b842c384d7095d2cce49e89af26a225a2592c28f22463d3410e81c5259647e40a289ae92cf1acc334830d1d3209fc4b48341028a3d2249dc6eb164a199c2e58f7512762bfc3758b250cce172c7ba893b0ede0bdc18082fd165e448c0b29145068226123b7c4570dd6172c3338d2125ee25ec188805b026e1dba49dc93b166611ec32b8907168a1ec43fe932d0f3604ec2448721116e259a49dc3cd0cae16cc22b89e317260bdc18082fd14f216cc23d828f22460aec0758165038a12349c991450f3e089c1a09069243e24ea5c9c657120e1a543c3920a964b195c5928b9317be29a467d867505fa17041bc869110061ff4819879b22be12440e281d101d645bc5bc4b9388ae2cec2d98a2f17b609a49ae855b0eee1fa42fd4b3ba5c62bea592c657164a2cec3fe8b4516670bf45998b3913152d1632b93610d2219d45e94b3b88f63f043cd909909120de46764b2588f6195c28989e3164a0c0417e8b31130e2ce61a093a2964b195c9b086910cea2f3a4f1c4570b660f3423d88030ffa20143c48fc10f361bdc1f9932d091a142403d813b01d6069c0b8496786e24bba45bc28f065e08dc32b848d091203ac1b8912324d64bdc893808f02e1144e32b8b2488731bac35085d30a26278c342843917fe2fec23d8bf70f7e22dc5fe86671a6e241c1808b38916f156c2d793ba8873278c34285130d42)))) (q (q (q (ReplayFast.packedGroup 6 0xa829f2c0550ae9415e2dd916b03a2415a381c11f0e054f8e57b8b1507262b629f0c5b920f94f7e31a9286a7bb174c35e46ef8d061bba9edc461087d4f663d893bc8a67421c29953d7837a07fa9eac5570aaa2e0a9e0d0870a952e7632b87f117394e8663e909919fd126e01c803509354e463bd87832701406680c906ea657156c86b507d86f241f2015c02b0d46133c9955359902a1e2483e46fb8df60c628fac5551fde47d47ff50198aaa406283ec44d20f94d3e2cb86bea47316bc910c55b2462488486b47698bae155c3b451999d721ec286bc5db08a617ca841c5d70be5406685d8ffe9d73172c33386570ef61e0c49d4cc386e2154484e4c5988f6195c97c8b9c8ed348e47ff471f8ed21c7c0784b9d8e0e1ff43cc893ba7223ffa397c1190e5d1d5e0a3819c8e5f032c8cc43218bb6114c9a7431ba1ae1ab216dc0310dd10b6616c82870cea0cd417e93d10ff61d5c16d87fd1e82195c1908b9d06360c6408d822d0e5d1fce18691b085b34f443fe8fc105fa195c33a828725f24e842c382d88643195c75c4253a782094c49d901909ba138465e42538fe6195c129893b2032135c19d86751f5215fc2c2828727a21ff42c58f4108ee0c8409d84d109891fce62c83df04a61344129893b2032135c19d86751f5216143608ff70ca21fca62cc93b20320cec33a8fa90bc2138464847f3a6b21fca52cd0491f3124ee410878327a24f5462c910110420bf440f8f4120aa24ec7e087830d823fdc2688a5914824f0c31187f898b320845b2c7830ca23a5a49dd3d50ba6207c7e0867516ca4af4841893b0c46195432b82fd27ae31649e18cc2a7af20843c18ff50aa21a4a5b2d3d50ba6207c7e0893b0ca2188c32b865922021afc5a584d127862d9249dc93b10410e161b18384a7ab1b0418a82c5068e1b04372833b09423b8a9e9c6570d214f4632b8e96a79f4bdc7b253cd8bce110a9e5c62320bd4f2622b85b30bed46ce3fe87fb0dea3ca48d951bf889614028aac5e722a91aee33486ba9e8719648df47f98cea1a423f9c33b050e1a7419087f91e861d842bf87f2a463195491853c78f0618ca626c45308ae313285cd03909d242e2958c5e325614f162e9916684a74f0457486750ca6094a9e1c4dd20bd3cee2718f3aa783195c19d8675050e24ec31950398bc213a43654253850e0cec81c424b8496094c2d553bb8bc61532399c50b06f21cca144c51105121c1a9dcc08707b6104a092c12502214e0632b9380a76f08c413850e1a3a643829dac81b20dd4ece2e48616a76307848ab532ba656408a9d5c5e325f944fe32b919e8317062c89f51018ba244029d0cfc108f612d42c392f8a27b142c89e906e833700f401d819a8a8b18d42a252b18b8615949585195a32a204a8cdc3d9099a466c31d84c29e870cec14384c30992135c09d8f430d8d4ac69d0854ca1cf0f2c2f990e708454536409880d207e3f848a6449f8bbe127a219c1472561026e04d843308254e960948110a4af0f1423751f78bb2495a8c7c229231e403c18c505d8ab648ac8fb4fef8cae3fba7a1cf4306411fae33787e088e31fac238905ca2e31a6c361882122e2207a829d05320ed4e7e343939ea70311e49d5537f85020aaa8cdc5d123354a7e140822903a20c7c94f82aaa6df178c34392fc8fdf1b8c3f7536ba07e1ec42575001891a4004257535d9eae1f1a9a9d07f08854d462cf825ca4ab133c92a452d8b8614b28d9d1b31f314d361bf836ea44b3ca47ab9224829f053c1f284caa65f172412e532b8b3e3f8a990c55522d54c263d892fd8ce611e43d48783092e439c9b252df899e4b7a7c8cf9122c14bce34286dca5cf078c9829308a5c7054485a52a589a24a923afc3370ebd4b2e907838b077a1862959c5a907c60f949598020a57b1344204452f8cce14ba21ec43d0e854ac61ef92b08d6f171437186b6a56313bc263526ba6263a3a933c3bd087d482e37586d88dbb1b7490586e0a0a30544268832f0b521322017d051104100b6017802d0581486e33484d11fed412e180904aa42b13b4689520d9eae47fa905c5e50dd547e609292e6a14b429436351e18bc647827fbc6bb1fee1afa7dccfb91ef947862b292b10a5947563da8f7ca293174426986bf0c7a45228ded3a5216946c62508ea8a35b13a4833519b899a1afa8b8d03f1f8245328b7c5e708c218622c4c6990b1140e68e992669d7311e475c4fa78b6a3e9a75cd0390d3a3d0475c50eb89ce43aa8b6c6872099457e10981f8a26f17642d890e0a22b16ec29350b988e24092849c3370cde0c0414090510c671d8484945898b1218cc81f90152127208491245898b124752816c1452059145e12f81b70a2d1f7628683cf0fb940e63fe9360a06b05448a24faf89e230327adc05723c13d462768fc29acb1a141a18d649e4705447914f3786861a1436d4f258d0a0d0c8274ec389e20d040aa932e9d7318bc3f84e9982a20cfc8a24d5389e234e60a392b48d13195c3448e969a4300243984cd588c231961ea841097a703f45e94c5188c20f548794c3b851e08c47d787c903b23eea606c3431e392fee1de838a97ef03ac09d817297cf1ab485d8e9697bf3b741a88e7497a70bdc7c04b9d85fa0cd45ce8e96975b066c36a819c9753136c7a893bc973b201c37c83569727032c08c919a958f13cc689431b8636) (ReplayFast.packedGroup 6 0x4012976d2ed22b60dc44068fe114ce15e46648c8d283e4ebc685541f8276171c66f93bd261e32ec1e4846119aa059c20652ed8af23324646863b2215456e2bc865119be204c3bd911119f133267c8857919be0df42db86510c761f2ca0e88151a161e2483e8cbb1823473c5044bfd8d921b1c2c2915a8af32b9c2bc8a670bca2ff45808faf12bd2ff62bc8b0117fa18ec56b91cf12bd2ff61be8f910af22ff4580906f101a3d5c40a878914ce17942db863920fa2b2455092ed1ed92ff62bc863b19922ff46088c35239e26825fec5790c6a2ff4654924313e12ff60a8863514ce17945fe863b283e0f7c4e3541f899613b44e34f2189da0f7c0a884ca999333242bc837d1f2216dc83788150f1241f47908c351342354c6004f2186fa3e442db906f102a1e2483e857914ce1794a0f8f21167227c2a0fc63518e22ff44da4cc98af2299c2f286351992307c5fe89d68af315e47c8837d0b6e19447cc880d1fc24ef457345798af2257aa0ed06f282b204c3bd93a988f64ea22bccae71f222b5c93f865108f6505457a8579154150567c8837d0c6a2b5c8379243053e194461584d9257e06a4a0a534188c20f542f39073087e4d0493b8cd4a82f0dc466a5411828e442aa07c55313fd43ae33c8af48faf16bc1bc83cd1efa115c3eb50af8cf243aa7c8c669163d3c8631d911a984f11ec9224bcf899e501a5cdcf911ef52c362a9908294cf19a44d74a4388f616dc922494588f625124efc4f31f8526be37591ea928b136c922437d86fa19ac585491b89da246a1bec66b15c22c348b4865106fa19bc58688130f061a444068f290cd625142708aee928b19bc877834f0d8d246e1ef84ca907f0eec10f85748e3f194431a90af25fa15ec4098f9886fb5074335837d0e3e20fc27684f313d520fe38f84d706fa2c34a07941d0bd219ac31a883f19c64bf448d483f89ae17a4328863509e2277c4e092fd21ba1efc40989af0a02428c225911d12891c7e3358959281e50742f4866b181a1c7c16c8a9a8e3f0df438f8b0d281e50742f4866b1736505a1bec71f281e50742f48b0d0cd620fc1be92bf13be303461382d9179d0df65869169161a19ac14f865106fa13644ef88130f065074a07883f0bd219ac6069410907f2c3414f865109ae404441f837d901a3f841be483fa2d22c3238fd41d16722c3438f880d1ef616b432890a3219218d4a07941d0bd21cfc335883f135e30ec4a2471f8cd61c7c26b8a4309b2277a521d41d062a5064a0b471f9fc22c34a0e866b0ca2290c38f90110a061efc3de87830dea3a5c8518bdb26fa299a38fcb0d0cd60a7c32889eb06fb11ec8508f2122c23df425787bd10260f44280877b091212341d780cd023e1c7c1be4a43961a18d4a07941d0bd219ac328941f25fa204c521541f8cd6277a521d0c92146290a96bd08703be4b5aa0ec66b161d181630285aa948718f431d8a42a837135c92a4a43a5c6446c52154198c7a18ec0a8832f0b52132a5fec4f11fa92e6e4ce8faf1aa62e6c5fe93d121764322a0bc66b18622ce44f5541588f6204c406877b1fc212348b08f2b019a03c40339413a0ca1c5a3bcc71d0ef20df2a07cb0d0cd61944a078b07161e19c42ee94131f522a6c558902d12b13ea619b8fa9103645a2a09d3d1067246caa07c66b160e2c3433586690c6a19c4a079413282e1b72a09c4d7282e504c17b87412829505e1a18958a82718f431a82ef01fa504ca0acafb09e22562a09c4d721421e9c9a28aeea81f19aca0788130f0650469e88a9aa81f19443568b0ca81b4c249de4b0d8cd619a45864bd38ca218d43d4878309322f4c34854018bc213a43614cd7879e5002085c10b19ad502e22683cb21a943be32e866f21dd50262f6843ea80f0f7c27684c2a80b1ef43dd8fc11e524f0c31486c6a677476c99d406f80de056aa01c3010cb21a3aa00c5e121954ffe22684df0a014ff627086790fc14fee1e98008a39f051c8e752f386864bca9fcd08f25c94fde1a18d2ca7eb19bc36153f384fe19943f853f189ba3ee29d0c6190c3a17143725315842a08060de81f683a708040e940078e4a1cf400352f980c202427a1c6590e9e1e0c81e93151e8539f61df8b6c9a9b02f413d4c5988f6122248dc81322d1221e409878327a10efe162830d05fa0efc37291b0877f2a349f582c5061a221c97c86e905fa4f443fe83bf1eea134433385c504fe0bf433a8d4d1a92316458243bf87d2246c1bc8e7d077e3a0248dcfc107d230fc48d891d0ffe4e8467852f985fa3a22460d1730c7a46f2443c2c5061a221c13f865705fa4fac33a93d10ffa4fc460288c1118a1ffc63a92f90942353a9f8c2fd12cf134c4b34887a7d62d1c5aa888711121ffc2e8908909a62dfc374847b27a21a243fe83711f824ef45b093ef87aa118420650c1815e1ce2791c69b213211f486047ff8ffe1344791400980121cc40a051bda37a44329f6c4610bce3fc2972c47d09ca4092824d2e5209241ba9f5c25305b22baa9c6d38d20a9163e1e6858ea7d311f42bc53e79f4a349c2a54f9d8ca63a5c3fe8f410dea3e742be8f98a69f42ec83753218b764c823eec69b0fb93db63518f6c9e6b137479a51898cc2462266ac5c719a94b3633092cc83870a5c0e1516b8b7645aa964c6e325911ffe2688151065e18f49a787fe9f6f1a947db42a18cb2)) (q (ReplayFast.packedGroup 6 0x324e0de8f6c98db31a438f8c6c96cb0f549ed4ad595aa4f4218ec37d16ca052c8ad88130f060c742bc86511d2e2a5a616c9b717552f164cd82d91309285650a8bd696cb19a457b4a1585b230b20e9c03703a50c7650a831d0af2052c634837d12aa49fc5b285b722b6406440a879d178a13c45764bc59e3a07bc2f28c9f265633ca5b2ca15063a31a4334863519d213c436e4a15942a31a23f3c3770abe148a24ec5e51fe10c760a58c690af20df43348635063a135c26d87e703de344c521849d2032327a521c9c92032270a3f3cc69063a135c26d866906861f9c4f3488f8aaa28023f3c14b0af231a41be866b0cd2194431a9019283a1f9c4a885618ac23f0a3f3c9b7136115869a086ea863b052c1be86690ca20c742b0814b0af20df414f86510fce127444747e788f61dec2448377091a1e0c6aa85b720de4044850880d023e1ef43f38fe10a02458425780af019a160c078871d0f0211742ad85f506a61a52447c66913cd15860a5837d0cd21ec440993bd22b6279c24ecc690cd249fc651431d94862bda0a5cadd0cd231a431a849d063a0d0c36e84d7276a0df42bc814b20de204c339847d17a50c769da837d0af241bc409878316ca194418e8e9717290c762bc831d0cea19cc5e0431da76a0df42bc814b20de205c37b880d1fc2204c3c187a9231616dc34b8651178a136423e909925ca48fc18e85010a061a4424d90270abe158444790c0978b4ed42bc8f9d178112760a5837d276a31a42bc8651139a41bc40987a90b6e48fc8dd85510aaa0e3437789d2863b204c3c187a90cea11f47f98691059245320a5c31d231631a43348953178a052c2f2849c978b0c74634814b1f5e2a5224ec9d50dd635945e2414b863a15e49da814b231631a41be86510c7a18d466389cf19262f0c2f28343181a41bc65e84d7102619cc66487a90f061a443468cc505ee1544177849d0ddd0c765b2831d1555306698c86e0863b15e47ce93b48297462c63486690c6a052c7a88cc68297306456f93b506fa31a431d8635242a13b41ef8333099604ec8078a170c760f7c63484ed0996052c0a793b506fa41bc4068f57027618d490a91cf066617b431c85c91eee089c18e4c1996ca18ec60c91cf132d462e9da837d20de19441be85790ab6204c3c1935515b93d463758f50a01f1f8c807906e999319cc1c985df19913a66193925c96cb31a459c866913b231a459c918b1d322d928c5cc691672273c6348b390cd22764634926d06fa41bc4068fe1167249ec8c5813b096211f44e6527b98d22ce45b2c98106fa15e48378b65102549b66348b3909b22732872c5e324d9406633890189e6b06e411c4c698cd2317e37291ea989316a420646378b8e18e431b846122ca335430c81bd00d6093411c4c27842a09e258ac6731eb126de58a871f159926ae2bc867321c91c7e55f837d135616dc2f485790ca226dc62f894f181a49fc26b8c270e3e312262fc37d135641bc40987830af24f4454849b786fa26ac2bc915b10261e0c9e88a910c6a0df42bc89ab22b6204c4a785e9181a3ebc26b92fd18c526ae4d585790cd2317c60182d9176231a41a189b698d315e43348c5f0c6a26ac60182d9176217a40f784d71e6a31cc4db927f18d2503462a4f3583de19a427889b693572c5433489ab191e2ce44db49ab962a2b344d58341067e15e41be865120de204c3c18e9712f9221e443906e93572afc81a837d0af218d42f481ef09ae41bc409880d25fa3f844d5924318924ef46314b159e6a2c5427089549e6b2c54271927b1e6a2b3a93dc4e11629203e4078fcc9e6b18ec8e78f34a45317ac335863b0c6a0e6c1b7920f0a9146de41087831ffd437e1bc90c921be49ea79acb1509c2470c58a4cc98aaa48a258dc5e7087d2c562bc8b1506fa16dc3378651236e15e458a8b1b1e6a0df46648aab205a2a527c8c2470152090258dc579162a0df42db866f0ca22c6c3638f7b10261e0c7c84b1b86fa2c542db881f0dea3dea58ac5790ca2496c3348aa3162a18d4334837d0af24ed49d783372302208457b92fd0fd62c6a58ac669162a15e49d78337230220843c1866f06fa19447cb53af8cd24ebc55c50ed9fc243b2407c80f1fdd4ed63348ae8a75f40b479a4cc98cde3322976c337155546de19c9152a1cb43942bc50ef8cd226da872c47917a53f762f190e4999341bc4068f2919911fae33787eb236e48c258dc5e316353cd6768837d276a3cd43c185790cde194436389531f2319bc30f90ee9e6b0df4409906e9da319a44b04cc9866e1b1a3e1c3390f8515e64af8f9106fa15e4837880d1eae3ca4328863b199241f47ee8ed11e6a2bd283ec33717f93f7655b8ad7028a3f741999144999315e431d84e309ba3322768d1cf1601332658091cf15ad304640d86c894cf19e461545798af20df47c885b70cd2337c9768815101a1e247f08a67197641f49de8c8d1a161b942678ed094cf4bb440a903314ce15e46648a771f220df42db86690ca218e431b8c1122ca1b9423085e70b9218548028551049a505c2914c118af23e4466f837d0ca218ec646941d1822342a976c5791f22337c1be915b8b6e3dea664cf910af2337c1be85b71ef6299c2bc8cc9191a337c1be8f910b6e19a431c8637102a20348348fe122b60dc49768d0b277a32ec8b28cd5044e01ec12282630dca) (ReplayFast.packedGroup 6 0xeb47c546fd9abe1bf2785c6130dd53bfe1128f7e9def1b5427d45238cb616dc2914ef18e2201f2098c131090d3b0e0668ec29dd3028497c4ed182fe06c2681c0c11a053b0e08f80f09cfb0ce45474e518aaa154c58c4a5985f229625c8ce7d1721351602d805d061504de09b8d45062138c66118bcb27d6337a662cd15198a2e326d8cbb318c2323416c8c049b5345ac9ae91fe9acb02d47b24d1b8ce242da10cc21903f1340e0938d029a0b0edc8404a59a0b641ba291ca590a45340e0c081b09993136467f4cc784360792662c1d114e51bee114828106a60d3c37d9076996f0a04331822903a241dc83582a6996b16642cf86168d8b16fc3624c9f8cde137432b90ed2499320e8ca8f9898db3c2c6d8841d1dfd31a67788e510a7a15cc786488f87be223a62ac5ed07aa1122627c5e7008200ec1ea8ffc985b19c47cb4c198bc24fd2601c5e90d061cfa5eec5e70b2e10ac30a4bcf87720f0c21f4b3389c213746724a938ce247d2529c1551d86190c3268c189487035c8a54a0382a23cca399c6610e65280620c84df089a11b478249ed866a3b7a4efc6e927b926de19b91fe861f177411485c1061d26c62e9823123421afa4d5c47d093d223e2f684488feb3f347d187f48a5f159429748478c4a3e622d0c09b0d4616841f2939c8b1311e433c85888fcf19dc36547dd88f643c218bc47d0d3a44bc18b87dc8e3f142c2db8fc520dd1ac6358831e8cd716e488146698b8a459a31cc7b5104a1edc80a907c8c6f153c2a58369073915e604d82c1057a0874893456b8bde1ba22b0c6310c52188c299c33723a643842b58f98899b0f642668d62888f118c94e440d813647c407b91a91e990df64cc82d913050c764cd84d91331052e41f854e819f1a0c2f486ef0a66152a04dc65106fa15e418e814b0ce611e404d869b081a16dc837913d102a204c40690330ef61ea43c18fe10fce122424686910d1a4e541b980cf0242155426c82c9892e3fcc1ca82c9088e040a206c6371da107d616c898e8137026c206814b063a11e431b8c6906fa19a4328863b0c6a158431c866b0bda13b41ef84cb111e1cfc38f922921be425c2a8854b108e263c0fa9280911f15e40a5831d08f218dc1be86690ca226ac4d8888f212d26c631b90ee935719cc2db90df1f32204c3c1868d0aaa26c2335c6390af2052c18e867306fa19a4328866b1356437c80c8c4e935732d462a855524563fba335c14b063a18dc634837d0cd21c7c86f89c88c7315e40a5831d0c6e31a41be86690c7618d45e78639139217a48ad881328364bf231cc579029631a431d86690c6e2f3c521837c8ac315e40a5863718d20df4334863b0ac218e45e78a428c7315842bc814b05b218dc1be8669148631a4276831d0af219cc0a5837d0cd25064559901923ea300a2b0c57902960b6418e847918d20df4334863b0ac21c7c1bc86888ac32f3c88d8cc4881b18dc33489f30c6a31a42068537013615e40a5831d0c6e0df4335866921be31b42f4915b10264bf426b8561137d103631b89ed0af2052c31b837d0cd240644f9409b86fa15e40a5831d01360a7c32884790ce6137c8ad8813110e1dec3d48783091a44e434881211665026e20c857902960c7431b837d0cd619a4328863b0c6a33244d584a109be27cc50093ab0f7e4ffc31c85c707b2495488584cf013614046d4844b083a103493b8ef693570df42bc831d0ce618dc3349239140518e633489b7190518de31c857902960c74634837d0cd2194431a8a5321be26ac64f85ed2486277c27984a10dd6456c80c88130ef61e0c888936506e215444438a93185a2f7431b854a993f26ac5298639063a052c2bc837d053e456c409877b227e1e0c9b081210f5211e4339888717a62ccc24c4bd389b2137c5dc49ab98d219a431a83430dba31a41a18a53063a052c1be84d71356204c8ad4a538c7215e40a5831d18d219a431a84a114a6490c93f84f3152630dc16c8be2952713647664a538c7215e418e837d0cd219445298a931a0633246554a9394a60c740a58c690af20df4334865115260b6459c8ab31992304a549ca9314a619a418e86391756052c23c85790ce631a41be865119924ef45f687b106862f4a549ca530cd20c7431c8bab029611e42bc867318d20df414f8651196a2ef42aa834326aa26ac3fe87fb0f7e1e6c3cb8503227e12640d48b3294a719a418e8639175631a454985e50bde052c23c85790ce60df431a93ab0e8a1ec43df8c9f277a434c25785010a06315446c88d70b1a15ec1e4844b015e06a42e390e906e20ddc208873900f6023452982650489327e334863916052eae26c84df19552a4e31c8579063a19cc0a58c6906fa19a432886350dd6277c64f8cb7152634145d584db0bd24c2264fc5af24422b62649c06700112eae65b93bd1a0918e6634863d1d8618e2549cd1b199232da31ccc6909e22eac2f686390cd22a4c3758d64952715e418e814b06fa19a425086eb23d22a4a5d5c63918d213c43348635241518e663484f10c6a15e40a5831d06fa19ac33486510c76179460684a1239e2a4c26f8cc9193e502c0a585790c7618e455982d924aa2eaa31ccc690bca18e431a90e50a9e324c38f4c9f871a49dc64f4a9395260b64662c8871825327e3398ee91eb21e9c3cb86f50ff6456c9b285510a424f4471893c117d9))) (q (q (ReplayFast.packedGroup 6 0x2c6422b845318a51cfe2f586a506521454321873ea633113426d85010f7e1ef43c18fc127961a423d6c4db0f5a4b92987c71322e14c261de8474a15b11f485692e4a5ff1a0c3e24847845216fc4238318998709a450b45f38b661e743c483f1198617ca97cc1b903c54ba626a8485261a05bc1b384108a670a0432f8532a5c30cdc887493b8cae24ea813d02706ae046c24c52db8a02438c28152c3a7fa13847a952b78a1a19f423c83930fe21e9c7ac52b385020a1c59b4a6594ca13742708a5e94cb29bc26c8a64a53f30bc26c8c38a53b0f542f58442a4cf00f401f82ea9d931eec2814ebf9d7e2fec7644385870a499c1c54f4b8cc23d2c9964ad38bb6175c569528f89ba13845b74b7396fe13645b952818cc219945c34f3d8d023c8a3e6c86b0f9a3cf293dc521143949b611e8d7c93d349b44fa84d913d149b627084dd13b932b627f8f08994b32946564ba189c613744df4b47974209fc5a3526988fa1fc2930c57b0c4612ba3eec7dd0f61497e1408318805b0f8c016475d8a0a1d74357522789de489a6d4c2811b511fe632a87770f06149434781c505ee0aea17dc2fb0ff1497623d909586f242548c44fc79f8e07da2c4c66505021622892c05b2249481e2de9207213106860d081a5035a0442926c281208147062b2852c970b47045c2866519a148e6110821d04b1487e2e285e50dc618528eac00505760a440fb5179804602a47c54f3b89c63cea882c32f0e42192c14e9154a1d7134488c50e3815e1a44346910b22091c4e2c1857f26d5050e06981428a8705442a146c9807e06dc90f41ed992a13748714091992a13748ea400789ba325436386c90f6a45e2002c28d0575000e10180070e260244001800503d932ce10d82ba8d9719ec64a87b509ba1a6423d84af0b06161c36593f3103d325626e8825230243ac36347e78bba1f9a21ec2290bb209a421e92fe964f48e464a84d909ae17a45934c9589ae48e426d8c9524fe256a64ac4ad138630349fb85e5196600c464a524b84264e0a923c5d31de31ba48b34d2f9a5e0184778516d88ce4a722b4c06b011d07ce0f9856922d948fe1e28474a4731374906c4d915f11bee33181d10df632dc82c8351241a1d2a05bc3d524ca02dc7cf84428117134c04585588b1f1a6c2c752318cbe48c279cc6ad0c4a3ce22d0c027004a1682919d0b51ede0a747e75231804e00949bf522b80520094245506b855641ac12345a18ef61d3c9b98631055500b601685a0a45300b495b4543805a150a88fc02d223d3a660168e988fff00b43ff5155805a4552913c02d24bd48860169330987700b461d521f805a4b82149c02d052505660168158a42700b4930503b805a40ea7ddc02d1f75482e0169268a03b00b480e5023805a408a7fcc02d1ff1480e0169280a3eb00b49235197805a465a7dec02d1f7947c601692328a2b00b428a4fb7805a3eda7dac02d1f691fb601687ec9ec300b47b04fcf805a3f3a78dc02d1e353da60168f68804300b4010405f805a017a8f4c5e5069501de03b83e68c8f00b4323829d053608c48aa4c118afa16146088f989e8b178433c84df0d863d149ff51e18bd207e228cc5190d7128061f48a00a3bf136492547dd8d361f72881c13322051c7e34b871e83a7009c0e9440d80361032862c4dd2809251632e89448b4f169c86241578b764b0a03ac07502ad18de2ce8636a3a7195c888444787aa111a87cc4e121f1456e08c915a80a31b8c028463f814618fa529c34114a5223e276888e8613026c18451238136448a884c09b2211471604d91f08ed3026c90142bb81360aea160c09b05810af604d82bc8a53026c29444398cb210e22e6c6710ed100ae2e6802aa29b1a6c8a650a78b86429a862c599218946a604d91c4a087195c821505d8caa41728d3c663253d46862cb92b2a32b170c8f047b98cb21ee28c9c5b5243d075632c81d4a317194c8d34e73a6ee39ca021c0290085458e04d9226a2b7032c0784d3187da34c28a5c6f51e820a048ef857d063114ce33c8532a27b0bd417680e325d144be2e583faa217048c348508b808e01140d847f7a132422c3fb4157805a08d40ab42bf81360afa881d2a303613e3604d8f8ca0c715a483150f189c6136c4fa46fd80461bf23c6c393237514fe02b80550ae5108e29f878d08453f2e329865f1f9534c60538d30a1df16bc3399220a1cf19cc918444f8bb61e743c7844f21cd415e22b8f51a13213643d64da98cc608a47a89057069a36a2874c27f05f621aa248c0272325122e2488623091543862bd86aea11b174c823c25904ba06e40f34f95805a00f482344158cba423498743db80320f6c9dc928f08293d362d484109ddb18ac796486b8cc6458a42cd3e11f2a4ef2028c5c50bca185a026c09b1e9900b6016804c809f0de4776404d90b20134027805110d60c4c25583011d01437e33c84e10d85434e13f9040a17311ec85c45f58bb217d2860c4dd0c724f0a7d8c5d91f613cee79d8f45183142de31487e0a083142c820509788fa4822016c02d25b5416e2558ea8a0a70c04751500f87263bf27fec65d27d13fc61c98f589fdf19c42ab8ffe9f8b01840508ef125f13e8e11490769f2f198484b4f51a0a645aa016c09b051a00b21dac03f007a193432082f4870b0ed41c24299853203a2786c5b9242507b60f681029abf) (ReplayFast.packedGroup 6 0x39328bfc7cb232245fc523415582aa3ef49094cbd979a32f416c8ce69c9b2dec17c8be098331ed44128c18977332a416c8bb8942b309c1118758871333dc50a8cc0857f0a3415f438587120e122b3c5671c994aa6094872894cf19bc5335279991a318416c8bb2a4d7170c9c0524f86d201da90bc659242d44d666a8f9f16c9113e2d9844e88470e4c2114e6b889617e2726c399273d379e14682f49b6b0fe43974db38d020a1c81f4d939b26384a052ce931bce0b447264003814a000a6c9ce8506a639aa294cd931b6636d20dcc1b90a51351e18082f9131912fe4a683351295039e07384be8b27164c6c582589a8b351489292ef08e917ee2fd8d46824b448c71d8124a0ff4ddc4af4cada47209641598312864732b471140e98e420c8c11b80e90041182e305860320fd3f462cb859d0c31030e0618f649ce3171435e4e0d851a0af21ffd26b262638641a98e70835b101c0d683fe9bf71a5493c4251806e094400b92a885d3038417481149af338346fd8e029aef35e46bb4f718286493c7b845698d460f7c89a8fd0817b02f41268568a4db0a4c15e52199eea102484652019c5249b47334dff88ca119c7bf4d91a4324a7a6c6c05727c9273604d9200815b273405680a31b2127366ff80a51b190df64e6837d13c94f1e32e865b0cbe2d9a9e0c3bd076e0dba0ebc1d705754ee62d5806b1e69031e04480c68403085c1004c9f88f60c0464f53b59726467a926c69d24994b0e22b92c2908f3d0437a8846a75f051c9cc53ab9c423c4427f8f02a74b11ac234805ea3b3016c8ec53958bfe4e529cec22f00413fae3518feaa72b181c05fc0bf0ad112de1e784b7280140e61e784b720711cbe2ff872e934b28244d2899105b2276a7e8c5c91fa14dde4a9894b05b225329adc5970b3a186a9a9c5e708c24d4c8024e7397ca4fac61c4e619ce639847035299a53231ea987c4dd261d4d46337833705024f1c796530f88f64c3a6dcc5e525d51cbe30385aa82b7374c3978db881bf056c71d80df26ed1ac62df86b087870f1c1e186188d6308a4358534d8bce112296bd0e30a014ace3388f2c96530bf41808b28a4c300ec0208440a00311ec800481b9f9e1112187c3cd061d001e40d8006a2df09b4137805ea2db0cdc4a650e18d5e49843564fcd86723f3457e463987f2186a2b0c561066e13740038639103e12bc37a90e0a27b171c8b7500b88f6402c9de512b8f021172878d0ed0f753ba619c86ca9c4b0cdc55a4d47936611344e24a69a77a29a22d2c5a508251c466a387111dd116961eb935a8b2b16542d284109743191c712464b87aa5022323d0f11742272a1edc64b0c8d021e04383da8317193489e41898312062a811d12b26a12d1e9598b469ee7179c8b645a18cca1682746c0711ee5364e08f8d928a5f17142974c6987ae4d325b2c5e716c9084e1098e8c94a713c452942c98c620b2229bc53718d13ede1928fb68dfb078496b45cf8b9e408a211c5df0845029e05386fc9907197c6414c3b8baa30ea7ddc5a91f754e0e2d889449a9711ec7cb47378e6e06f46a5414380ca050a6e4c2cd0596372281bc337154d332681b84e119914dee1348a18a6a3421c0ff8291057542ee2d785b514393bbe85d8f2c9b47368c7774ffd9ffa23326d1c4211b454bee80e82c0897f12fc97d533da5b21212983c65f23bd4bbe02a830aa25b0f64896495b8bae256a6ebc2d305a23a526e5cde91b960b2c6eb52dd84a24dea95cd0a10f79047684382be800704740014f4d8b323d328f0c09d033906fe2a792b9037e3d9a6fdc34d1bf544d61178f1a824b407415e40d781ae04925e8c6730cea19c45e84eb38ca6202a001c2d1000539867308e7306a23a42746c1b723c13a1e05580829c93173c9834d7986a635e2707c3d525b9346e68d8e0e9c2b3924707425585860bc2126c24d04aa16aa2d1ce151d0d164e2c985a304b938e6951876925ed37362cb91348d2b16449a843b987720e8a349c2f91775188634986210d2910166e68e7b05a638e212bc25708092e062f793d50ab62e02724ce491cfd056e00b815a9cdb172c9774e49869e3aca71dc01926793786192864e93ef39b44fd855713ed373e1ea84429b8f371c7468de105a239226e3ce3b1b9e0b2c6e34e3b859a0b4c71d4e3d859a0b4c71e40b380d213cc0594e6d8ab6503a0adc01b02b531262cc8c489a3739b473f49c39392270c4e3896b1a3627029bfc08900bd4dde8ed80209cdb0d4c7324e159c2a39b2787c14d00413b4605a81271da13c063208d129b4f115c22988aa995b32b478b471b815602846d340f5804a03d231fc71b0c7d3bd67808f0f075a3bd2780c3b307563c029b9c21b04420ae22fdc45708a6269a2fcc5fb0aee17e29b5c26914354a3e1348a1e9b67047c6d945738ae6300c02f4f87843a0b02037c18f00dd370613489369b6704646e04d93823636ca6b8c269109535be6bc8fc51b25357e01c8d5e9a7f02e49844bcf817e11d20c4c1891fad2dce2e393ee8b374a3c5b941ad8d3e1a840d686e51a7d06b67c38d710d461a842d2859b13d232946b781ad179e128a6b3c3e909a934fe6b38d3f09fe35c299ac6a10d4613e2924c6d50dc9362e04d82b10c9d00de1289334806700dc0198d8a85c30b849d2418183024922238c8ff08e224329aec47b193d4cc623d81eca657)) (q (ReplayFast.packedGroup 6 0x13441fd912f0b22165c2e2843d0b13135c2638147136510f65228ac10cf231e43638821103e3d043f1813b0992190458c8e5125fa31fa105c123041613441fd85c518b5082e8b28ac10cf2315c62e84a108fa139c87681ed19ae3254129876b1d9a3ad43d58ec9135206647f990270356350c6cb40a7954e048c8b28ac10cf21b042f78fab1046207c41390690f3a3d0437c820b087a22b40539247148110f656084790aa219e48b28fab104e1be440f8f4110421ea4411879d20d2048c14f849b014e284c7fa83591589082e560867922ca3eac410878310461e7455381231f62082c5209365148d082e10593c486b320843d484e10cf244e423c877b103e1a6428586610fe20a1c9da420b8d8215aa091c58914f9029e2ec85b5045210f413487e323260d542fb835904160ecc09180a6a53b497431283188b1345945608589157d4a3e09d9330a2cb1b0419c8dc1129e3f9c54851378ca619bc89b40e1822a03848b2510988f63b2626e8ec8813f43fc884809ea36f19bc8db9180a4f7178c2b293e6a11f423c257525d89b211f489c8b930919312e9ed845708a6312a8ead08723a948f68b785c904624b4412e821f26fd2c265848e511622156c5894b0996164f84584523b850e29e2919c76f07412a9673e8aa4880708cc9ce43f788060fdc2d5522d8ca648f25e2cbc5139d476e2f38444a3530cd479f5195872613928b8c231216a059c9974c3797c6342416c8c369a83026c6a05165948648dc15e51638b923b4a663d337198e4c9415d515f8ae218528aec99727d62602552caa5066a2aea1edc3db2379318e6318ba726ce31c25dccbb9181545569b58afea21301cc2d55105932625f416c89b4a19b199c34391949d832bac55d82d9154937767608ddd1d9907d64d18a0703ea276285ccc3f27d62fa26ecc65d0cb633426aecd5d1bb10b4e6ae82d28c73357431c4dc99aba37226a3cd5d1a8d36d66ae8db48c1335743044de99aba37a2124cd5d049142b66ae92a8817b357405e45699aba15a20d6cd5d0359182e6ae860a9b1735746c550959aba4d4a126cd5d049902fe6ae80be8e5f35743974feb9aba3faa4e6cd5d1399095e6ae8256a0c735749ca40df9aba037a39bcd5d0e6d0b8e6ae82e28e5335743944e399aba38e281bcd5d2465092e6ae824a9fd3357499d4fb79aba45527d6cd5d1f593e166ae91da9edb35747b64f779aba45927b7cd5d221101ae6ae806a886b357421a40e59aba039216ecd5d05b90abe6ae82ae8abb35742ae4f699aba458a3b4cd5d0ed10ade6ae82b685e735741794f439aba3eda793cd5d1e4d3bae6ae8f849da735747b74c199aba3dda2d5cd5d0b55193e6ae864e89d313a460c4bc5978a27c265eccbd184939ce6ae923a8b87170c7a1481b8bda206a6f0cd5d0d421b3c6f04c119ce6342a1f1c019003e0f8c78d471f98221c7a75ed1b9216506ce0d987989c9f0bf458c4b2da7962cb26d1cf891b45363e7c48d8e942b015450a4e4389c23c5a174c2e92351173e35185ce837b4c540de4d2f814234ba1edc5c907b5062e320818a978f19bc5e342c98c560b2271ec0dd25d116062c091708e7f49bc39f40b788c602da389c6a5220916062c087129c57198492e45cf899e173a2d1c1a70b45139627290ac9c0f198484a4d5d89423572700c04b008a11d212bc2572771065e0cb832a9aef17149164d739aee35ca6fbcf81000a0bac343915e9b974d7455b4dc1a06e2b326c6c6851f0118166e0895c85a717f430242cd9b960b341694d47a66a37da31cc6a10bca18e22bac56d1b1a15d47b483c5253918e62e386390b5506f62cc81bd1b4525d679986d5234525966a3896505fa25d26fbc4f91fd213f26f4c5e70b5610ac30d46098d4a4edc30485aa9bb3005c0068015046645526ebce4f1bae37a26e9c4072519372666a83d51f3e4d4a21bc4370a9d1a5634a8dcd088537167ae908c978f19d45e342d385a63902202d27516f61a4c85c8b2a85970b2c2028dd905a2390a6e1c9130645368e6d181f699d716646754da3a0c607fa165c405059a0b2c6e24d9f9c7a37246e94d8fa19a45740ff4b298cde19ec5944d7f9da638ac75e8d7f24f52f1e3388bee96d34a3c58c4b2b978e2cac5b44b5f94f20c045504b298cee2faa20fc41f1b451a4e5af8b290d25000e6c78df71b86381c0018e00883f106c20f8d9e9dcf3bac78383b11dcd092604e823904913bae1d783b31dd539167228e66a7e70dfc2074e459d02376c6cb80031c892dc66dd8e80819303245b84e7d866e39f29f7cae915460b6455c53e5956a2b9416c8a9ea7c3155c2ad8b069c27136c7094b2b85fa2caa6ddcdbb054a38a25b8c2310ba61a546e685aa965b2cb417e8b7097132e2458c4b5f96522d7a823c5d5208d4f6e637844d194d2f1e17c8301178d4f561db91cca7970be41808bd4a35b07442dd8246983330648d65225861a3a028f3c66f06020a0419b922523cd4e7e02480470626499a9c0c67d1fe13b268768ec8a29b114c3d64e6984c617e23eec7dd20cd393623e84d922990bee32c82fa9c8f3ae45c34ddd892a376a0c1c1831c9936666cc8ddd1d0639a40018e46a6ef00ec020934c84ef09dc30a531399b632247a58d14a5df286c57f8a8516021ee457d4e4d82fe11125bdce4d165e0bf45bd52138ca6197c5b84e4d8602) (ReplayFast.packedGroup 6 0xcc6db8d751c3a37e470f8e0b075e08140908082826b045c14e8fad002e08c43908145040e175460c839f1fca023416b83f902f204d41c0902085af045c14e8fad04621c840a285d5073e1f240ed8fe5011a0b5c0bc85a500b6405a16bc405022e1c840a28fe5217a08c43e481b71ff20a747d6813b24de076c2698161081e0b5c7d6859d09f62e822cecabd12ca382a16bcfe5011a08ec77b86e5157a0b5c4dd8e13139d103e08b8721028a058414e84d31ff216747d6840e880b3fe408b829d1f5a005c1188721028a081c2ea8c19073e02340d3817907f21014301840f97f20c8c20784fa8c0702340d3817909a61676372840f957a0c32202c1a7011a045c39081451fca42f4118829d1ff23eb41cf817909a649bc199813b0f9206dc0ed84051dee1b9411d8abd04c60b5c4ec898112da29644e842d7881e263c4e4897713e627f417c827f09b6142c6ea8e3f05ae1f72207c40f0c1e25943ac89c30b3a180c4f584db1d09180e44385b7128a27c22cec98d130e40644c4440f881e16743bc898a8b3b0be46b7440f92de25cc9c1896a880b045c14e8fad002e08c43908145040e175460c839f034e02340bc83f9034e44b42508322873f1c847f282310f92076c046820702ca03ec66c90d100b6102c94283818c263c52041c71b01050a762ce81170e4205147f282310f92076c00f821b1ff2023414e90f3081e0584666838726460e7c84d8380873f179413c438189f609e43008322853b3f9411887c9043603143018278822f045c103c29d029242d208bc08d046247247dd8f8f0f923f9410d85d5040e3ccc85a83330c7a0a544d485e50c0247a41c09229061a05c408b92ab24ea3aa2103c08d046247247dd8f8f0f923f9410d85d5040d0b4e5c88b36840f05240a689a90042180c9f941179f76023411891c91f1e1f247f2821b1ff217541f4823b0d4a46f47c4863d053a26a47bb86030bc60e0430082d3081e45bc1cf8117061a2ca477a84051d623a6c7508d7b1c82081c01c8e8693533eec8c3827901f60304932817106fe3c3a49dd3df1aed22ee19b8c67024619e42708c8b0d8e207c37a916918b922d6199928e916717143719166915b16f49e38f988ff31fe446d45fd8bfa09323fcc88d119e227c7fe88ca8feb12546f647f1938e0b644dd47df93fe0b644e9479185b2441458c87d713f51e069f28b188ef316c44c2897f1302136c5cd476ba0c24b6a388c21523a91bbe78c83c50ca30edc37745f7a2160c141ab45ad950a424c56f42418b7e428c96082408b2f179492c4449889234fc21f43258d4a08c42d583251eaa421c927854e8b13174c118809b051e3e0c96993c508123d0c0ec8f5489cf42d43ef8f32896313f495a445ba48610f61a0864326010fbe2b2904d1a4e35621d5ce6f25e235346cd87111b010b265248a47145a3e7451940299582128426881230052318462b84d9229a311c76684f3135100a62f78ac10052134463883ab09b2048c64684a1059226d21d5d32b074e314a164c4f31d9900a62f784d102462b0401484d9075500a656084d1024600a456186570ce611e416487a70f521e5c7e0879b0f7e1fec25884af227e474c28185011e5e439c88583d1019a03c422d87788593019c3de87fd0591019e33991390d36195c23c8fc10f36019c257925d0502161c3f842c98a02116c28181a90ce644e4592869b0cae11e479793d31fde49745c9879920023f842c383d109621c1c06982c880cf11e47e0879b096212bc89f806701a64e1c1f740298cae19cc23c82d90d124f4401487fd0ff63f043cd8797227e126c89c8f5901960d7c21e869b096212bc1448c92887b17bc1d5cc75006247aa105cbff11721ffc63741eb8dd23d72091c0a70bde1b0437491ea814f029c18a9165158219e409181eb09a213843638821103e20943d48fc10dee140c28081ab087a315c62e847d1fe6082c1d591ba887b029c5609165024607ac27086790d8e209437b85030356140440f8fc110421e0c3d484d1062a11e489c8f590756082c6318fe71359082e27084b119ae1f4c069845d07a641943c841eb8b8a19e435f83fb0c7618f4328905109c21b1c410878303d6082c5a78f2f18e1082e33c84e10d8e20843bd847d221e4cc424681a717ed07ae5a58f2f18b9048e18a88b90ffe31bc33c84e70d8e209437b881f1f8220843d4847d0962335c2578c5b07a6443c89c8f590a0206ac06983ab028211743c08730814f2a9c0919165158219e4053820b03d64af426883fb225e165c2d685c5087a1624363443d948a08a463c8821103e3d0421e41eb84164594560867909c21b1c41088250f061bdc28181ab035207ac62b936518e107ae27086790d8e209437b8501103e3f0441087a90d8211f42588cd71fe61f4c24d8497027e04f41e883ab08ba1e543b98725072a040c3fa81eb27d622ec378443d863209f43fc8b188417048c14f916515821544105843d0bee3fd433c84e1221e1b1c410882506b21e0c37b8c7b18d622d4459876b0a0117de23c855101360a7c33c85f70b8a138488786c71042207c41283590ef61ea43c18f410dee44e424d8501115a14b449d8371148e122c82a8b92915b19e463d8c6b11661dae32b8cd721c517de14f867918de291427382290d8e208440f877b0f523d0482a929c887b082c0919165257a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14de37189310882135c33b900310421ea429b88d511da3fc447f45378dc624c42ee8677008200ec62793cd117a0f7c48693f111d9138e4218c4f106d128e18082fd10e51076020803b1d1610746ca44598ca6195c4784441807601042208757107200ec02084410eae14dc46d84e3008e00f402588cd0f92068444f87f5119e354c0a384a311563c146d58df31bd611647b847f588fa1fd409d92950f6e1ed47f09015102e1eec40881a3034e140a408c33310211fd69318343111a462c46a41a1801e00ec1a0814522ea06823e4c8db09b2233c0a38a531196498c44f8343235222323abc96b09be2192271c5370eae25ac27189a88eaf00ec020844111b62384465803b007a233485790f9119e069c3ab88388a6f1f2429b86e310e114de01d80410882011c022803d0092012c47e88e111a6300c2b988d111aa155c29b820d119a1fd477d45378076010422088d511a6300c4688557008e0114024804b0ae600fc29b8da726ae21e418983011d5d26a626f890291fb1ba447e896b808e012c020803b09563c7a47ec047008a0124025857309be26a447e88ff08a6155c4b549a9980623ea4b5c04100763bcc2108da48f931b0401d804108821f2437488cb008e010401f804b095623543378657119a138472a8ef924b622343c088d1200614f491747c98082011c02584ab0076138c78f4781808200fc2f192ac8e6f436c35745bd8b7a4d647bd471b8bb63e4a351c3cf0c4a18c426d908e89ff136c812441f883e31b2223c9bf134e26ec6a589c0859709cc9888e7883830b2c19a81c085972c7c0e08b0115ea3cfc9038c5c84931e040c184f3019e17b436c8641239e092457b8b0309b23b52124c249049b194c5f34249963e2b243518af4838330046158c41240e30d20c1c00b011a13cc5b28cd50d42002c2f683d50f9249fc2308d8f24ee3e7c04bc5650eb1002e06784f30bda1a8438d83d5088e1cdc83984610b8e3ddc5b2809708b63a3412481c1001625ac156824d030a060c16542ad85fa0be4544424d9d0a39fc27f8e0280171c6c39b84f320e6025c35085ed088e2d942e3824d08b6092400f927f206246e4005913c849b1cdc38d84f321ea0932005d23300160ab24b5cf3505750d561aa8fd91e610b2622d8ab712d6116c067927f0ca63a5c3fe86f50d8a3cc4164496b88b62ae238dc9a912d6116c067871b147a28cc79888130f064f4451b471b9352033c38d8a1e935325ac22d80cf1352415480a88190f9526a60678ab70cea0bf436288130f064f4c555496b92d6116c93f93ef163d076e0098019003a007c11c81da92d71cdc3c0c4f312751cde39b927f08b61e020dfc683037d194623a923f0ca11cde2f789af09e6033c38f845b23d61cdc2f78031142e4d2455547378bde09cc2508b69160239dc57a44499f3e112238dc2d9142d0e6e9ab8a88819f1c6c1cd80cf135e13cc93f871f23d61cdc4b58aa10062415c5e0496b975e00c45d2476f952a00c4550473797c200c45e1471f89a24eba38dc0cf24fe2a7a2aac4a11d990e6e06789af073312842698eca849b41cc1ea85ed0d424fb480282232356093489a40cf89e624ec067418da6524482067c0cf24fe2a8a067c4f324fe1a8435389af1542194c3b785550d06033c54883d50b8e41cc5b2818d012e0e6c1cc871b102645a454a471b871a2a5c42e87a90f0646ec9aa8a990aa21cdc78d40cfa4fe15545508a970ce61c7c04d85bd1e62204c916877b0aa2033c54a909f15351556353927f135e1c7c54e871b15422a4479888130f061dec3298a9701364d542aa8a9b24d62a5238dd27f0d4e2a7427989af15422a5c339871f0136116c2f686a10e351dbe353927f09e626bc5508a970ce6116c38f809b0bda1a84689876f0c822a744b5871b87aa171c5b291351f3e095c29a871b153525ae5489207239e2a6238fc4f308b61a5c93f8a8f15422a5c53c896b0ce6194c4d483331a261dbc3208a9d239e1434797871f153126a68a589878ffa3cba4c0c4d923761f4c280838d0792112c58d49738cba45a4409877b233e1ea45c9913892d70a0491d47dd8c564972391c3d50e4509e650a82788fab026c80e864e8f93175411785aa8ef30234707472d807601049308c551c011c8e2ea85aa8e3f49a43fe471b8b6e155491646a3a40e2c02325cf9f0802192a301c665273517862508ea48ad317243518d5d0ad1167670d815f1b050ef623d83cd218500ae88e92df077a02348f292850056411a207c77b233d10163b1882317f90ff626e87b3104642dc257439f903243821c0c26905af09cc73c429d986a0c045a040bb82e605dc05d81b0840b15b44fb8f1283b71a7c2e28fb6836f08346d74121830e422a08dcf8d02e1028e08d80a3058a0d0c09a8d430e4610640904135823640aa090c72d09ea12b40a141178422357a019c7210d4a3f3c12685ed0695005e08b8721028a0a747d6926f1ff204d400b8ef70faa3b3a00bc117002e08c43908145040e175414e8c19011a3fe47d6839f24de3f9409a8d0302f20ff41fc84d307920ccc85e813b0f9206dc0ed80330242191c102896f139e27d44df89f313d619942f0871e840b12cc3da8817192a282c8b489da8243043455e8c7712ca020e75284ff1d3900ce7f28d03011a05e42698145040e04341f4823b00661b9455e8fd68067) (ReplayFast.packedGroup 6 0xb2601b84610ff209ec26f8ecc84f724044518893061e23e213ac4df09b632f2130c049008e058c18886a11a820af41308d8b0d9a1b3c931815d0345098600780130909068601b8045008200ec025888f1aa611ba0b1c03f007a1a141a18de6811f1a840f18037008e0044024827b011e2ce414781a10c0e184c2ff860d062235048918261229e08c49698163265d09860238045036200dc009804b04c20e0c1fb864902ea0c9c73041a1811e011401b8041001e004c01d804b08e61cb444786cd090a3dba047c2750dc621bc13a80370c260114020803b009606847f293bf08de223c41d883d09b2023a0d0c2750dc60c5401b80450096068423782c9105d068613a803708c20c2c26b81a11072137c41d430b8616069c417803b007a05145d6430b806e112c42585bf0eb909d60248045006e012c23a84730bda3eb413a872d09e61b5413d8047008a06c4024830b009612a41ff4249909221144198f9d106908362dc83bc83c7078c0228037009608342378441099e374c601844b008e12ac124849f11c61eb4465449f808a00dc025846f07d200ec0db844b074e475c6c442498082242447b900f119d083660180490096127c12484a30ae20834020803f1cb22102251c037093e1184020803b111e11047ae84d4893f010401d888f0882300c01b8047008a012402584750e5a134c26b820d0ae6127c01b844b0946242447492b90a01128e020803f1cb1127e1068041007e396449141e3888215342ba888903c624d424f8911006e112c022804b08ea24ac20085b111ea3dec32e881509461e748a885370aa2420c4924575893e24440f18935006e112c32f84a30a6e24942a6892b0b6223d42e689308a9b127c0f180371222112c47a84d508c20e9c4704537808200fc29b8565277514de01b844b12563e6c481881709b24212251c49f1222078c49a80370896011c020803f0076012448e85b720de2054406879d1fc2359c46288f5277a2384627892b161a24942f585750a99078e24f8911006e112c0f184d3118a23d41e68f5d123a435448141e3802201249ee86bb218e215c0f18889123a074471b449f893e24d42688440893f00dc251849f08c2231429b84d7089623d486d90c8893f00dc022804b093d14de25183df006e01140259377093f127c23a44a3806e0114025846f093f133c220c20d1e2909ee342833f04f5108e023804b09523b8a20ec871062f0cdc42f430f850e16dc837865b21b2204c406886510ce0c5c4344037806e012c02384a91d9d08161878898806f00dc35382050dc90ed637a83b50f96213a1dac6f50cba4284851885084f70a54838420588820814278882e840b300c102827b1242243447f88d505bb19f48ca427b888200dc102882f0daa1a84366827b24ce300c26b803f007a194c1878dc705fa0b749d18861083a0ed443388650d2e11f424f8868876b09fc42d42dda4ce0c3c5e882dd050e2acc45288a3232a227a187cbd11126223444b919511290b763298697007e00f417e8dc705ba227c46793e911990b7620e8335156622944d588a284f7011c024831106260ed44e64205806e1a9c375844109ae13cc627883b011f211441b9061107900de2208423006e1b9460189230ce21f24487884909e624048ca88da806f110410285c50dc600dc047939f24ce0fec17b84d110ce21c49ae8862811f1b8c0478aa50dc6023c2e284d7008200fc0c3935707f6134427a85e704f619b42a78bd084f709ec9f588a911422294852889c84f7226c4488895214a222a047c08f008200ec27c84f5260616a49e6408f89a2445a01bc441040a1b8c26b8333006e023c0c38fe7105d061e0c388f510f622440c8c65924b5061e0c3866f0d8e20843c184a327a5061e1df889a811f0ccc2e284d7008e0044009804900964d5c1fd828f0706134404783111a820af40b292d3229e154443191b710e1023e7f384f8806f0ccc22082050dc6171434f84d70082003c009803b006e026c9ab83fb09a2121427a93cd079206441a38781051a0b7415e80eb011e4d0c13d88e511c611f40c3427b808e0114024804b0cae400448288b115262422047c01300960e0c0088049229e15440478657200246dc48841918d3e0d1c04d82dd0009061e47a88af11424304472408f91ea22bc47488a1109e0c3c4724037905e081422086e3001e011c07d83470f0201241898333009612ac0c3819102e605c42698037007e00ec01e8e44806f004c025820507060114006808f0092011c189800f01f612ac371860f006e4b745b88883111221dc43d880f11010816220827b0dd214dc1068047008a012402585731806004c1c1909d0fea134427882048feb1fd401888af20ae238a3fac047008a0124025890511ca144c458427b8ba2134c29b820d1eea0124022804b0b4a023413d8d711ce914de02380450092012c3748c030ae6247c255853709a64d5c1899053110914de45c8013009623ac1c18a93213a245a211c5370fea1104374804100761b4458c842308a6115c46a8dcf1179108e58c8c031242135c42284f109e6243447f88d50fee19f41e788bd0846134c2a98f7512311fd629b89ae8f9313c4424475789de20ba29bc92d0882135c020803f0dc624c434c853712421e049dd85651132246433d87c311fe20843bd88ed213e11e409190d30735)) (q (ReplayFast.packedGroup 6 0x8dc11a840d004100de01d80030bca40142e386170c360f1435080371fb6413c80d918d101249bc32091ed1f0a00fc15a8c6900ea00840a984f6806f000c2f290050b8e185c30d83c508d60a3c8bb809b06820ba401b8f6723da00f401f8eff056a31a478a8639064e03a201fc003051e0af415d821f01f24e9201ec13702620af201bc0030bca45dc3208fed23e200da01dc003051e17948bb85c700761c84969832f1b464cdc66385a9264a025c15d821b04e24e949328d3d0c2900ee001803b051e026c2e385e50d420c9c0ac85ab07ae00f43418f6701ca121201ec0030d4217942e383270b560f5c7c2828f22ee30ec00185c7266e4c9415e82bb01b2086c0108271274a077402b915e807717948bb8fdb167240d401bc5c70d4213dc89690950d423ddc11a81bd27da0eec2f28fad200a171c01b86830dae37244008167231900de147809b0d42420404b8cc6802706a428140118aa23fd4584400f8bca16aa006c5af1619001e87885008007003c001885d001a094c4768003001e001c01d84d309a22174006833b04a622ec048890c801b000c00780070076134c268803710ba112c19c800d115e239486284dd0a010036001800f000e00ec26984d110ba0ce4006889d01222292006c007006e00ec2698e010b8a004c0258383001e01840228011009200348b3828f25a63504694914e801b000c003803b001e134442e83390d820ab401e818726ba003201eca890d96243201dc047009612ac765400f80c2001c01d8047006e47cc01f8003001e19dc2ee844b107a137401e400f808e003c268808f01f605ca01fc037007600fc420403b806e00fc4348007000600dc22585dd0cee00ec04784d1008200f67a986c28077000c030803b007a02840cd819d0666135c3f388250dee00ec030803d033a135c8df803681433f9c9cf81210666069c00185dd000e00dc22580450096028c23784cd014213748d240a3800e000c38f80a10006137401b844b2349028643e890d23ce2292020c4e109ba23da01fc045008200fc02592ad0f020282003c00710dd02862f58472800f001c051939f0666056c42d80030a66452c3fe80a111fd056e00380a3273e20bc19e885e8147000c051833910b9028e0248047000e0c4c00186c10dca010401f80a3151221cc3378653055a47dc8d98e411d361a3c44285510a7a4eec44140a38006197c35688130f0621b4050c66f1e59001e003803700c2000c360815b0dca21240bd8047090e24040518df4800f000c003866f0cf223fa003c00302b60a3436086e5034200fc01e82f105ee05ec0b180070142000c0db81a311fd06de32991b30d21028600188a70ca646cc05041a182c6000c0ad8007006e112c3208687034213847a986c68347011c01b8487058a0a7c00186c109c21b1c3af8973103e1bd44768e43226e3cc405184e309f9028e01d81b7000600f472181211c46028c6f741a1800623fc451883b11f6158432988f70d525044560417b82c6000c36086e50845058e00186c1000e10720adc85d0006001c36083471cfa011c01f803d00921b941888dd6800f01849c985a9000e45140248045276e000c36080370096058c23784b1099e3f9c6b1815a82c7010401d875724e1001e4378061228a0ccc14790b50006212c43385bf000e1aba0adc04700921b941888e16811f023c01b41198c26364a050d3d31141023e35d935707f6181c700406180c2135c00180a10f86400c047814702761b0401b844b008200fc27a84310a021ef47e081190b0612cc48492ad11290466361866f08e1028603084d7006e112c7a9408f80c2000c36084f909ae04ec0018151106a0cdc3af8849011e405441391811089023e85587e310624af44144061808e011404781a702ba05840ad806102f606c2030c041007600f42ce8dbf1dca379476c8d9d00c202840658119092a108421d809282b7000c4178145062d023e41781a30666051c09d8003008e010401e804b0956023c6ee88f6811f4cc40f6847d11c5003627088f6800721c40f1808f000600dc022804b08e61cb4279882e80071b8c00681a100064bcc0ad8c03019e0812001c00d0342000c3718c030daa13cc9cf820502b721bc42f8f9d10d900363718003180600344248841106a20c4422883d1076194c8c8867105023932006c049008e000c1898037008a010401f803b007a012c447846f099e0f64006868505e2499c32686d509850036371824880071b8c01b85ff08960114020800d002200ec025815b00060b24447846f04723db2001c0370dc6056c0e081a102c6002c04d87f904c2190c00181a704ea00dc22585050f7a0ac41da892c800701240238311008a012c005846f0c261a84006801100061b5473082391b69000e024804706220114025800b08de1b8c30685ff0c26181c60186a1008200fc0068011007600f436e8333047236d41fb80031cea453c29a83531ba209ea164c849105220f441d85bf09b21cda0e0c047090d056e01b8613105e012402381630622068413081c10c861834371844b090e056c26b886d0a020ac63df87830f521ef422c8e9711222254033889282b7056c36e41c18c9a190c350803b007a0ac42c9933902d22eb20adc33303420124023816306223fd414f8c03006e011402582c908de135406781c105fa010401e8dd102b5) (ReplayFast.packedGroup 6 0xed21dec6670a5e421c95843b5853e2d1c23d869b074e0efc5e38bef0a1a2e721d3c29f061a2fd41c0cc43068e4b121bfc29f24ea051439081631f8e4ac459083bf178e2ecc98c8bbe867b0b6c57540c785b62bac1bf830f0ba60b6c7f3833d0702031c1d390cd0cce1a6c23d83b50602241c3b083bd07ae0a043178b170ce22e721ebc301120e1ec4602929f1ef90ef618089070f6211ec34d8dc11efa4264593850d0ce22e741408c2e876b0dfc18782db1fce0cf41c080c7074e433416d830f16aa11ec5c586711d721ec42cd8f7c86b32b341ac8b0e874f46bc2508aeb159a0d641da8c3f19e20a043398d5b1e45031e1c0837f061e0cf416d85d30cd20c1c146810d06120a7c57582c5018e066c2b383a7076b195c1628359079a33c4664909920021ec45c987a926890e9e32b83b518f9031e32b82c5018e0e9c01e83590ace0ed66428671185a1ff43fd8ac10f361e5c92e43a7818e195c2f382c5074e3444338902f08ca18642a8868d0ffa1fec6788cc900cf1e5c0334307860e077c00240c7812a119c0d780c6874f159c0f98159205e025423380c687030b6c582437f85b6128465284f51d990d665498b271aa90cfe32b935709a6023419f8b4516c10cfe1d3931720150cf616d8b20805f19bc0179180867711ec34c866f0cae13a49ae90ed2212001c98782f706021e643fd834f04fa48ac246809101d6438c15e8874814f0c5c1ac80a706760e6455f40a7862e0d6419f837f014e2b7c26e84a1067a094c96a830d16563a921bfd14915550d6619f81b309420c5c2e9835906fe0e041da812322922aba1dacf3b076a30940b18c9c876b138476643818366128419f85d3062e0d641bf8c3519ce45240b180a71e8a32a21bfc4dd1d990d6618b81b305b60d64652833f0aa90d6619b833f0366128418b830f014e024476684e115d90cfe0d9831705b6174c27a830f014e058c19e833f066e024419b84d715da2c0423c867926a2460441083591d722bea19fca67155e0244884834f1b950cf619d8aaa82c70514118816286772b7c19b8327992a1ed484c8adc862f134440e431389a210ca187c4d318a10b6e37191ea83670b6c0d98b1915ca12847678031061743ac268814709e218ec26241b385b6277c26981b306162afc66d830f192a1ed489993c2861f0ccc19b901f18390c2e18581b30626277c2698d55061d0c2e0d98b190dd24f147ae8b83193e34520d9c30b036607ac67d41b385b60c2c683831713be134c6378adf0626339433c81b3213d0c5e1998337203e30ca189c30b1666341c26c8cf4861f048c644430b89a2277a015d40700550bee89491031d450b6e16d89ef09a24af418542db895a275416d8b1905f60c3c4cf82d913161a144d9893d006227147ae8fc313f2135c6aa430fa6ae134c185cb4d16310bee14989d505b626cc5028e2501210b6e58c89d5095a0bec09d82db23450bee4ea830b05f6468a185c4ad05b50bee4ea82fb0ba61a7c9e286bd21123d74804816726260cfc064898b061a461c7ad8e4f20b50bee36086e9201222d48d142f385e6478c941808d09a6174c7ad85a485e702342698fe3243247942ac42c98bde0b22174cc1f06022cf216bc12723e50b2666182d685632afc2f786c105271ba4844427b879a115c2f942418452090213ac5e522c509869a78f2e84a70cf480f41959e4e02740ca843e849302e47934239a13242c479742359f9242cc72d421d8bde0e02102d19110261e0c17d400380061f520f6c0030ad100ae001802a8067000c01941e58006162200bc003002d078e001840283bb000c91e41c180060f6a0dec00307c506de001926c835b000c40d4155800605520d1c0031bfd068600193a481bf000c06f419b800645ba0c3c00325f505ee001922682e7000c2a1416380061c4a0afc003206d01d6001807482b7000c77f402d800600b20acc0032451054e001911e824b000c3ff41218006488208ec0032341043600190a681d3000c14940d98006482a051c0030b9d02860019202813f000c8fa40978006465a047c0031f79018600191f080bf000c28a404d80063ed2025c0030fd901260018f60808b000c7e7404180063c6a01fc0031efd00860018020807b000c02f403b97be388201bc0030b8e1a8404d803700761b543668f6f23ea2ce48a28f8309ee03942308485007e0d9c7fd403b8bca00ec37080451faa1a842cb8037007a1b8c020404580063a647b640418b8e3dbc97b8f65008204dc7939073008a08c4193903102ea05c41598e3d2402112c4a0893f0f5a250a022cf6f013601140729392808f06b417993aa808304dc97b8f651d96101c8da403d807a00ec2f286e11faa165c01b86e30d420104023907300d244d2023c00309423dbc04d85c7013e448c775804527ae3a647658e3d1e163912022c5c71eda4c342d5404180763dbc2cb828f0d424b640228f7700810116001828f013608dc11a80211dd60af2020c09b0b8e17943508f6d0b564cf431b8eeb023900f601d85e50dc23dbc7ea85971486038c0869122807700dc3678f83006e128401d86cf0b8e00f401fc003046a08dc87e8b39206a45140b28149024a059c02680211e9a08741bf81e4807b16a420993ab02be451201dc0370d9e43f434186410d42118423483a3103a000c306809b08020fe46da836f0a5a))) (q (q (ReplayFast.packedGroup 6 0x1a7c269808d2506440417986350bda4cfc3bc8d130e46118c93b9271049234940c28174818f029c0638abb00be031c25685ef23d62aac0188ab6820f115c45b40c780be0fa405380c7020e043e82b8adc820f017c22b8107151219944af810f02322b5c2ed93bd023709ec3d9411995120a04067927f055a0c346a48f3d15e9043e1068b0a820f12b42f78b2500620b642898f5d0f162a6a063cb21018e2bac1ac8ec081bf264c3eb899c814f037c0538107186a307c02f86c10bde043c60084d313bd043e26e85d9079a1f5c1fe827b1879041e0538a8901be017c2ec85d30502041c26e810f079a16cc22b83fd0f121e7413d83f327922e1403d826304ba089c2c7862d0c4e1602087c05f0d8217bc4ef84d31175041e56f805f0d8217bc06389df0dd233f4269834708ae0de475f40a7814e037e268805f0d8217bc4ef40a780be17642e980a715be037c28585af0ab619541588107104640cc3ce858f0a4a4e242fa4107a5da49f206fc0a70d82031c57040a780be029c2d68aae818f017c05ec5ef03d5029e33785d90d8217bc374935d27e213748448f5d0fd64a6202fc1b3014e017c2f2859f0ba6351c40e84a109a201de4f48ecc80bf01dc02f80a70366174c05e8619018e049c80b40c7a43e128409c40bd80ee029c8fc80c70366174c34f80df020e24ec18b89e905ae207426991d9025645f4087817120f64a3405e92a11b25041e27b92a509f9037e03b80a723f2017c0d985d30d3e0c3c232811b020e10ac8b18119254a014406f80bd02e1046618b84f8820f029c03b81b308ca119c063869f103a041c7ca812905ce4a4435982e2820f06cc49d80a700ee046c40e84d113d20464083411b9aae40ea083c93b094239c426889e91e2d01de02f80c7014e06cc0cd93c522e618d431e8077020e0bba03bce7109a2174c844869f00ee24ec27b93b30c2a182c11d841917ba128405e8d7d1a5e365a03bd3b304da1a7c2e986150c1645cc31e86351ce213448448f5d278a08ec1a484e722c63d540b385190586007c178807717f210645ee89e90236361a0cdc1b3014e1284371891521d627a487584f91d99058e6d08d2f1b09046e6978daa8187191406193a081433de428b405f894206cc02f80c7014e1a7c0508309023604ae146809b23f20b8c17382bc8237183c2e983fb051a45c487d8309257a4d5c30686e30236058c0cd81b902c204aa0dcc3490c1e4cbc146810d060e18342a881711eca359402b85710d0e0bd427c89e90a8e49c478f8446833705b4095416382de32b208dc3491bed028640e81b3014e031c02f86e30c1a183c05081630336046c30786e30ba61a7c26886b302ce3fa499782590d0e0d2410f8f7905d5066e27381391aae066c90c932f211a0d24269822f219a0864175419b82da446431a863d271d058e30686e3220604e618b812a8143348c0d9805f0c1e183437180c7014e174c09c812521d6134488e86350c7618f433392cb06920bb4161854723ba096c1b784c9045e028209cc1b300be183c30686e3014e04e47688127036202246e684f9088a191c7664139814e017c0d9860d0dc604ae27c91b48107020c702411b8366183c063829522e23b2a02fc0c7014e06cc02f83c71d9d017e9e2805f020f2fe4767405f8236041c02f411ba78a015413780891b89041e8b9863d0c6a39c42688f5d278a174c3f78f5509ce45c40ee82c302c21844178812b09f20c8a02fc5d30d3e058c2d591730c7639c42688f5d21124f1409c81070336046c0b7816700bd041e975825b08520b0c10f92ad0ae1017e136819b04a215c40e1805f020e0a6209cc5d30d3e058c73884d121123d748b993c524ae186c0cd811b02de05b409c812b1d9d04e62508138823718f431a825f023609520b1d1730c7a18d473884d10ba63d7434f85a90462058c30885fd0336046c17882ef0a8e0d242d384f71275046e09380df0235058e8b981b91ce20cf412c40c782c61b0405381b30696031c9ab84d3061e005c1ad81c109fa466a0e0c4fb0c8e3b92063c287014e058c360834b0366174c34f833f024a08c406391bd09ce07049378f6b0c7a05340b380c904be09bc307860104da18249998d3a867f029c0b186c106b60d2c19f8409061a259474843479176300219fc0a702c61b0419f915d13ad0cfe26880a702c61b041ad8bc502c6029c0489104850f029c0b186c106964f14804830d06b6259474a4163814e06cc0b192a5024a26920b1c0a703660a1c0b1433d82da385a143c2db0365058e4d280c7002e058c6468d0b19be24f40e08cba82c726444d280c7077e276a063c231274d029e0d982db062e029c063833d02c60b4c9ab92d5182236c47188287217211ec1bc8d550d120dfa143cbf51a32310c2858661050e3cf467c4163867a031c16d85d3068e178c19f8e31229205143908163237a472c8b18643010a0f9c1b490e4867f031c16d829f24ea0c3419e83b5067e34641c0896719190e0616d8bf5053e0c342e988591976058c1c0433f85b60efc5f4833f176635541bfc4d917b10cfe16d830f067d0d1e16d829f067a031c57583b5068e4524187833f074d0d1e14f8b21077e2fa45d98a9317dd0cf606382db0ba6199c9418f751eba0cf41de834705a60dfc1dacbe5077e342a1a3d2d51fea183c5528347276204dc75a437f86fe) (ReplayFast.packedGroup 6 0xd142249409088a033c0c99121012a34940c2856d024e05c40f1836b055e041a064c5ed01360a344e6927f03164a6ca0484452616420205cc5ed0ba61a7c2d5805f00564d5c2f780b3083201bc019809b257a07948b3912501720634064805700ba0edc09c927f03163c9c94d9270827317bc2b6809b0e521dbc18881078022128406fcea71cae0b446f640c98c9a17bc2f690810eea135c36a84f303161dbc5e2879101bd02e634f805f00564d5c25080330bde08ec3b48003278211d48e68f190a7e4bdc05c8ff5018335cc69781b31b5902ce11980b28113174c01583fb26ae022402f40b387c216aa037c02b0ba60fec9ab805f00de022622b802880df00ac03781e1049e174c1fd816702da02143ad803300be17bc2b6802b0ba64d5c34f81b31d8e11b404485ed0b5502261fd916726ae026c2f7869f08da10d402283dd0aba000c5d684770052254c7cb895880df174c01583fb02de017c2f7806f26e63e82037c5d300560fec0b782c1051a0ae409b805f0bde00cc75e935723722f3c7fa838b1dce193404281870d3e3da495e81e5053e08ec920825b23ba089c1b7806f0dc205bc0b6802905c2115c29480b3011206cc71740b38366394a044c1d304d606ac6fe406fa37201ec26b8029074616cc22b84f3178a256c3c240338ba600ac1fd935700be17bc34185e900661d642a78d350776448496392a7107e455a019c5e90d0600ac95e85d307f64d5c02f85ef0d3e030487d80330dfa07dc12c8217217d00ce01585d30d3e017c2f79357257a00cc0f780c109ae1a0c1fd89cd1a6e11dc03781a702da09640e2802908ae14143e087bd20663f0482f8adf23122bea037c05f006600ac34f8683139a128423b93571a6e0c1c18485d30bde4af404d80c107f607948b3823b0112015c32880b304b2049c014806f02e20acc064406f88ae07bc26b85e90d0601bc0b183cb089e041c3d984af15bd041e22b8139020e339c86a8cfc827317bc01840b380564d5c34f8683139a11dc14685d300be4af401981ef09ae17a41fd81e522ce01ec0b3816f01660b04706802904ae0b942d984571ebe0f245d683f315be27744f892fd0f0d0226341803d219e02241b5812709090306341809b1eb6461c10a803d1f4203040938139139a34dc8c290ce82734c94388404b856646e402581708257026c01083e7238a049c2798644806717a434185d300560fec9ab805f0bde1a7c019812b0eb2153c1dd8d3522424b1c9539156825704ac09c82bb05721c44326816f0b2504e6945820104b504ae16f80048067174c015916700be17bc1fd929b0bd21a0c9ab869f03c21bf44e6803305be38340b580c9184e1bbc48991b4819300ac8e285d307f605ac0b785e90d064d5c02f85ef012e0dac01490cf0a92115c1e28d1a806717a43ac883f255900ae02f85ef0056005c09593bf00661a0c2f480c927ba3dd47b5929b03863ecc161814b0eb103262e9802b025600cc2f48ed3157a0c349df80170462081c092805f0bde1a7c09c84d712ea04ec0a6816102ce032412f82630dde086c0af910d0e7e06ec999909d0aa207043d9819b02e907062f7879d0bf617e20bacc4b1c29057e2f48ed30d060c9484384368273174c015812b006617a47698683157a049402f85ef0d3e43d437086b3027203247d98167210e1c840af86368273081c13c91870112030407d8171267a3782019c02b02562af418693bf002e08c4103805f0bde174c0ba8139259e097c0b6816712ea3ccc0198f5b230e11b425581c082eb04ac0158abd277e005c02f85ef0ba64f747ba8f6b13621b540ba81c39eb6461c78c901709564eaa09cc02b02562af418693bf002e08c402f85ef0d3e04e4886832f02c2059c0648f5b230e3c6425581c10bde4a6c76741398056081c31e829b0272070c0a6802100561a7c0b380c902c2174c35c812b00be17bc00b8abd061a4efc7ad91871e32392425583651da61b440e041c38ba604ac02f85ef0056005c35c8abd277e25d479986d3094200a47c7815f08ae0f242368ad30be61f040e181a70a11070e18681c192ca020a09cc12b00562af49df805f0376086c6ab813883732e0454441b38bde2c220cdd16109660f3455f4175a0ea04e62f7856d061a25944fb85a31c1104ae015812b118215ac02f412b80563f9c273805f0bde1a7c09582630192059c4ef412b80563f9c273802b002e049402f85ef0dd2277c27c8e7902c23d6c8c38f1909560c8a08ccfe713e9029e9a381748057017c2f780c7014e00ac2688adf02323d740188b008233031c01584d115be017c58084d115f6134c28980288057029c063805f27ba44647ba863b025604640158139280e0c2c0cd83010366144c2ad862110061e7419089a6836717bc2368c4d1d3e2fe4781419b8bde11b49958ec4827317bc0188c7119fa115c1bc8ec517f63aea015d1190c76029c02f85ef0055046609591190c76029c02f85ef027200ae015811882732a247ba93dd00be17bc018830b12d22a2428989708257029c0638adf0616254a053c0c7014e017c2f789df09a22c12093ceeb01ca05c2063c0c7014e017c2f7812713be134c5664127895a017c08c8029157e017c2f793dd00622b2208cc05f0bde174c269808d25060bcc08c84f3267e1de422f83871c7605d40bb812d23e5046602f85ef0ba6)) (q (ReplayFast.packedGroup 6 0x16dc072410f88f6198c244410b80223e6464740b982161e6400d80b90a4203243318c5915d5042e57580c9003601f405c810b079a3f8429081c90a3e009c140823b0cc6146c285869b08f63df49968707027a04fc087812b09260d8410684890f3e1dec3c48813230622b405592af12664e5a095c10f0192006c03e80b902163f84996813f027a0a04331850b0d3611ec3838f7d079a14840e4851f004e08ec28d820d09120ecc3cf877b0f12204c8c188ad01564abc499870d0ee61bc41b0841b0a720e5a087c01100f9042e008866318c211ec290851f191e3e649d68812817302e456640d181a2033425a40e58022323a05cce2b15d501fe087870480fb006c06486630a161a6c03e8aeb08f6039446188bf149630142dd81d1050208a405c810b20ee3e44123820f01da018c03f80ef0e1a0aac8d3873d0ea21d2c09e90331eae1c1c29391ff06e61bc438282d5021d042e14081d108f6198c3a2874f249a0a9c3458c8c81db08a414081d10b7611ec33187010de61c3439a810901da042c12387450e861ddc3a7924d1eae0a9c18f91ff027e0b3c0878527036a0dcc376410f8a7607c2085c06300fd0426114828103a216ec33191a720d604fc03f40b98abe3232031c06307a602e2072caeb019203842568a651aa901f65668aeb1e960394064801b1c560de423d85b9079a198c03e83f5275a1e1a03ec85310aa198c1068063039e0c5433183b3015601f438687090e021cac17f80ef27521e8c3aa82a9050a0502083c5b90cc650547cc40e5819203860e88e2a8037006c56640df85fe03bc641401b8192006c5758663079a115c786401b95d6352c06f88bf118611ec06486630036323c2db924520de412429190112142204c0e783770f7a1dec280848d015e03bc39c401b917e230c23d86630022292c2dd81d122d6006c3e387cf0fa20ddc1b98fe10dee1e843a493bd095e12342c683d301de03b42818501015e117439c87950f261bc438582830e0a34cc101824281bf11ec06480df0022292c8b587c72066200c64686630a161a6c0ea8c2d164e2eca06fcc8f08f6198c837904910261dec3c1848d054a188464640c996da2d54256859b1aa9031e00882ca817311ec11482810eca0c7a04ec1a5033e02d404e40b392a6051456f80550172451419983270165015605c809b00aa35dc575405592a602e402a8b3919b502e605c8fe712a502e605c8adf15022bac54a8ae709ba064205cc05515ca1b8c3f78b2b0fe5015600880c700aa2ce44a94055998617bc13980c701720b24570866722022afc22b805526e20c345958e5d08da002c4a940558b96199c13986d50da249bc9828e6d263e43dc1b18e73037e0c3459592e71cba015498440c7817217bc0f58ae0818317641e6827b07f902e656f8a1715ce1ee4540810f01674d5c55f40a1802229aa04ac6570cb219545b340898dc600c2042c65309be4372037caad156e19cc019806f157613840428a7b0cb23cbc92d87fb151e3ca43f084eb0d8e400c55a8aa9066645b455983df09de159c0f98f7302b200f40a38109033d02160378abb00662ab455b829f1556021490d8ab8810b138432b925b0ce625ca037c06f006625342788ab7155a2aac23c8657010a2ae49798a8f27a21a2444387fd06e22ac437a912121462842042c06f00662534278808526ae2a9a042cab71556195c2508aad010a3a5c54780cf0d0a2aa49438a00810b2adc32b8aad08f21ff4402879b0dee122484f93ff06e22ac45549121001501be019894d09e22adc5568a7b1e5e1ff44028d390dea1bdc5538f3127fe2ae438f8aa880bf194c91a90a2809744ec09b87690fb500ce5568ab7155e13640198a7b1e5e1ff47e086f521c22ae406387fb08fa19cc87684ff15762aa4005894c80672ab45578ab7053e00cc55c8aab008b1364339874105fa25ca019c09b155a136455b9357154e415c55a8d7715760cec555402b8cae19ec34c930f058e4d7200cc019002a021404b401b8cc24db424440118056174c02f85ef1de2174c01583fb0036190c00881df23f60b040b79238802300cc02f85ef0056006c34286431a8207842b685d307f612848b386cd0d9e079400882bd02ca05ac06b819f097e27dc77040118ba600ac1fd801b0d0a017c2f793570c8635040f080330ada00a422b92f7237211d4008401b806600ac2e983fb008a408c14683070036084c050816f0581006e019869f0056174c0229023060e3de44e692bd0b564c3400d81f8808b00cc2e9802b26ae017c2f7806f01120114236804b0ada00460088ec68097026c7fa81e125ea088c12c404580561d6c0378033257a07942e9916726ae017c2f7869f0bda02cc022804b012a2b1c83f40958d3e174c02f85ef0056459c04d80330bda02cc9ab875b257a01bc022804b017216ac250808903ca08ec94d83450892033c890856d02163c1c08585ef0ada0d14250869f224a1ca4060809508ea46e406f40c18bde15b4250841924e20edc9ea84751e324bdc060404b8bda16ac04d828d139a49fc064818b04924a6c6829270808b17b404d934b1b9a0f74022812b238a049c07286e1009604cc1a190168173017c2e9802b26ae1a7c2f785ed0166128420c808900de00cc0f29167047616ac05c80c9020e2b1c070816301324bdc6e3894a820f17b404d85ef2536) (ReplayFast.packedGroup 6 0xc345bd8e2703d244ec740417f860219bc9e987fd0e9a43a44ab8fe7153104660bf81190fde2af4977417f82fe061c0c6818f8daa47aa0c6c01125924bba0c3c3b515d505fe4ab817d076a02ca0bec341028a4c0c195859f0c863f52050cb0101422bec6d485510df607442dd823b26c6479c1318b0500a24bba050c0a102fa00449a88a6e82fb05f400892ee82fb004437189431e4a2b7c16c8a2e82eb11ec23e8b62821f2c64087898a82df0044139416384e6181473c413985be04e41b5854e82b732846488c0905b22eda0abc9950fe225fa0aac337006504be1c59273025d050613991551cf1018e2ab806282630494059410f933e0b644ea4105a6b633ac2e2800e81f3047473c40df85221d6c0ec82bb042e3502064cd791cf60d4472d40c3a2da258a05fc6570cde137406f847b26ba09f487682f7057a1e649b440ada42240a430b40939ea233e203bc29103ad01d61f2802080cb0aec1128d4080830a3c7ef809b0d4a0cac1978721024216a402086d70c9d018603b828f017e024c0cb80bf00c201dc37280750c2604c40498ddb051e0cac0cc80ad1be201946cb4093828a02fa032c31501a601940a087310e2a024c20c812509e902fe03080770dca049427c407780ea184c09880771d02399c1a98e1080ef018409880bf01863b2c0b2812100ed030e30680610dca02fc1598fa50c2604c403a8ecb0bfe0a3c0aa80c3065e129411b80d702de06748f7810f070a055c08240c3817e04c40b140bf80c21b9409880751d96184c147809b0d4a45c490d910120c605c40a2807680eb181c30685ff00c20a3c04d86e50d7e05ac15e8579205a030a030c06102fa02fc367815100e902fe81a817c80eb01843428075051e179401b86a525a60cbc2cc8175196a02fc1e28e1725ee056c0b8407580c21a1414780c90af203e48f940618d4a026c147864f02fa01842408fed024201d430384c1001d05f604d8d77006e13540988eca82eb0a3c0628175276d055e0ab84e1238504c614781310fca0af20bac221196505b6337847b23324f0a0b3c2f7224625920b1c1651d95057e36791ea82b306e45c4400f8d42003a0abd20d1609052e04f8f6e82871a1c7ee84968273153c1ce854a808312e4020412fa41e2fec30e412b8d3a36ca08ed37b15e500a62698028821f11848f740c986820322085c655185904262f789ae820f02545c2410584b235fa076c69d242d03960978cac81bf1a6c98740d1859a375a064d00702fa4632063cd9f1c96367c6f282d11d2102e631f806c815f08ec10e403581a600d4057841681570d7c1d4837a810f143428583ad010e1df42b1408b806a1444287814300ca3482043c50f0a1a0eb41ca408184960474986406785fe06a41ab40638bae488a02ac7fd00ce1fea00dc4ad0a36006c02a806300fa13e49a0407f88c2179c2e38277200901f628d801b00aa018c62f84610bce0f542e3869f0022134c7bb808716e6022c93b8b65279a06540c7819909423d2476e81db1d1a2a941c392a105d5018e575801b0a364a041f480810156134c03f80b9151a074423d869b00c613fc3d987b1018e41a42d08301125e310c03e8fa280c7237c46e8cbb00c63052063c1d10a161ec43a782a720b218ac1508c4281733f9c93a8b3a80ff004423d851b250229545158a7709fe0efc7f0807f14623f9c51f40ab95d602ac8378b22815720347f093bd15b502064e580ab15d612b4323808120cd02ae25684fb0c8e006c28d801109a625e450480ab060238d49298eaa815725e40e8894681031ed440b906f141501fe180874b0f321fec90e84890a42188203dc7070ff64f4a031c1d10b76018c9b1405580aa006c03d86e50596005c037407b8dd2031a02ac0552622006c575805500f601fc51586e9043901ee02a8a2100362bac02a807f08f6146c94081570e8a1dec1f4807b05261b9a03fc51b25020fa45c68a73198a24a449385bb00c64d8c58c40639b5208a4140847b0a161a6c132826700fa1f34435837706e61d443a580ed20d23d5c38380ef235a415418f810900c604f4386873d00fe1bc203ec26704ca36a42dd834d05fe47fc076876306ee3d1a03dc51b1cf20eac8148223044238b476b8e890ab6148424782a515110156575801b00fa258c58e851b250216dc7cc880d015600443738f5710261d3c3bd88150f3a023411d847b07d22a3414080df00f604ec09e813f1b0201547e2808101d6366c38681710e4a069c0bf92bf020a377a055c5b7128a2b6a03ec011164501ee9af841480ab175424782ab06e214840e28c6504b2112c734401b80fa02e40728c230036094c4ed401b81ca2afc05c8c2300fa006c0648bcb04fe12b402a8ce10b720f34479866305f2320c33588151026203440c87890e9e3f8437c82a7251203440e281cf07ea0fc41d980ab00f6336c2f8870306b901ee03d82310b92097a072c0c90cc6039423d8379003601f40838489046200441bc85b9079a11ec2a886630a161a6c3cf87990ef640cc3c487af1fc2204c8c491830b22172499681c500f604ec12c90b50e4209f432182950e0e3e242a5810b0aa619fc5f8410ba192347a083c0e5019201f400880b9020e3112072c0b900fa006c0648c0501ca148428e8011191e198c7cc88130e9e40f45d982531371039603e80c90cc6043c3bd88130216)))) (q (q (q (ReplayFast.packedGroup 6 0x2a2400087eb007100060038a8909c2004433c81050046496c18b804308fa03bc000404389c2004433c802324b60c5c5a08b79144e2dd4597833704521b1c410881f0f521e0c7a0935502160c642a88b770c62050a011c6250caa28745a18337045247443634001800e04145448317022e00043d580ec800311f433c84e100220c5c8dd8499093605543638c951046208441386f7206641a43c186f926aa1a442fb80230606010c28380b10001010e3b886c680030eb4021800102061c9c7c58491109a445443f40018002034c25b914680470c1418183ad0d3206ac1a783530d8e20840118727020604d406a9039010e40fa011cf8b0922008c11f884c822f11f433c84e121da011c3cc925c820b2a2433c84e10262041c23c925b020a0e640914105862e02845978fe712dd02869ae8091069e3b22003c67909c21a640088317000e028414083370c661b1c40f8f41136e2874820847d15bd03ce23e80efa0be1ed4076c1551929028600383170166009460f40478f4e1ea47e088210fa6160c86f40078cf2138436083170d3e11e433280a10246174426980c92212001c87681a708961e6488883711892102c7fd932709ea128402340c9853e02be18b8032814311e414f867909c2004418b80330cca355488490a9214a3ee400390ed143a0d441f583ed0b0a3f4a047cd7901920d3c1a98e6281172c9458c40398072287203ec62505164d543488103022e1c9a03dc0251641009e33385cb004d00b625e802c80c7054c97181510976023a028c09b151100e636085ef0dd202ba013d27b0a8a4ac2012c027014247ac0128a53011202ca012c027014200440058051004a00e46078c291e5e1ff47e08063186613c46a984a11402082a031d3bd183900e601380a10022002c0128659007228d451c880b1e5e137c55988030bd21a0c2278a331aa6041451d4039802209a4180829f00a2128401c405186020a7c013808b014100e6733856f1d010096050802700f60c0401285e9053e08ec0458273007209a42508e6680730c5457293e505b23ebc57980ef15fd009603184a1060201ec01380a10476002c140869d0cb20a7c012826300720a9c43581c500a219c40458f2d0ffa3d048ff9055066601f42e5866725ea25ec740405181162c4201cc06300f6009c3a587551eae201c8ff8f2f066600e433686710f8a33ca01cc301004e500c9e9855100a232fa012c0630602009c050807b0476002c140869d0cb2412c9028cb7066601f43338025038a00e203eca9b0d0a1f146768caf199e343426f92b68073018c03d8027243a4d8c3aa85c1100e3cbc56084d30d6e4acc6794025804e02847d289e30aa20f041b8802509e2354c0a384d1263a131a012c07b240a018c1808027014208ec00582810cb20a7c03e850d0ce203b4a0188030ffa201c3ec874d0df20aa4153835d004a072c0e3811f035600e40459133194d00e633885df0f4a150401c83910dfd01f6571808b1a02402c6584063860201ec11482810cb209a42da87b920da018c0e285ef160e3e944f183c1046901ee01380a100fa0b64067801100f603cc50d84f1028e13448068343141d03ce5928a4d01df0154797407b853e0284013830100fa022c00882d9019e293c18082810d3a196453084a10ce63cbc23c84df0ffa01ec6b58fc109e229a2045c6e30bca3cdc3f9407d8022285a013c07d26a201f4180866f004e028414f808b061a01bc07780b323d64d749e98e830dd200cc54c87fb09a61ad43598fc71e524ac47e6408b81423f9c037407d80fa199c180801101420a7c0458aeb27a6188433686710aa23e9484e81c51a4e0dc407981eb1fce0fbc5e340f3804e196408c8c391566402c0798c148233009c32c921d0ea62c143d08c588117022c57587fd0e9a04941b8879b0cb2316408c412580fa0c0432c89e3038a0a9a08cc0271609022e18080270c560a0408c93d3004e0a0404581198166308a045c7fd0f36022c140863100fa199c00880a10cb20a7c24483711cda30bc077c1450e41022e13f8281004e0284797808b1fce02cc5f2805589b20152045cc391846364402a407d804e0a7c01980a100fa2c3a013c12502322aec0508313023213440a383010cb21a74140802709ae131423b8af9094219cc26f8c9b1ad201ea013c01102322884050831302322b6c08c8af91e5e1ff43a6921d0396009c18082810cb20aa41148f41063e4fac34e84ad15d6033479787fb0f2e200c3c786730602196423c93451eb203bc24d807b0206022c1c785870afe1c9c21384551f1504669a8806e820b2c9451b40a181420c04082817f09a2061c08c80892361046608c89d4830f05fc268810501420c044a985ef006246c20bfc10506023ab40bf81050022028418086e30942181472f417f820a0044050830104e6046637191b080c719c4031410581420a7c186868525464a840088bf902fe04643f786e30bca1f1481882df00a204140c3846f09a63c520c3c225254640c42e2830d25421a7c6f4842f200a076c97c92ad0706278c15a411982fe0a7c0508011060215bc5fc910323d61b54733811906a23ad20bfc29f17f2028418686852546004494386052062399a08cce0317f23842050c9630602254c9ae909312ae04940374033814200cc0088a1b15f60464059817f030e3f9c4f8418783a2) (ReplayFast.packedGroup 6 0x1e003800d116600040088273062e047473c803115e900360028007001a006e0008af8801b024473e8333274602fc4af4007800a11ec008800709ba4f0c3da8825001a00940708ee91536400c0608b19004e2faa006c007000a2a2426e8091005635540b68b30800f000418b800705a60c345448089165a46c2003c00705b601ea003c0251632001400885ef08ae001c134800d0086257c005846d04e63992006c2690bde004400d800d15360be41398e5b1a8a3992003c001017a001c0218a88800f00941868bd504d217bc00882f92281001656080018002001c0028023005200bc01c802509b200440198a5b1aaa291a019c001000a008c01481d1005e1b8c25085e5053e1714008851b015a38a2017c029053e006c0034029804a001c014802f191a001c014802f004a134c7ba8d18805f009414f80110dc600bc341927b211231ea017c6e3211200940088c810cfa4654629800b136900a601280110052287495d8a768053001c03d92bb07d242643d8877b0f6e405401486e3094217942e28025053e1a6c00880ad19a2041c687919f0c060a8c71440298dc612842f285c5004a0a7c00892ff004e0ccc0568cd1020e47fc8cf8c3d01d61fbc6dd9224804700140008007005200bc019802320ae3452011c001006600a400880051442001c84c87b3163a09a4011403380020014014802f004a001c64680331a3100be0128667005e32343749078805f00940038b1908ae024a014c001000e0014014802515cd00a6012829f09b200442508b190116415c0148f111e2a1b5476e816f1cea00ec1a6826905f6002c528400d80362e1a002c001000e0014028800d1aee128458c905700523b2a006c00500022c82002c00d0002001c26c8011005e00d404d800521321ec47f0877b0f521e0c3dd8501089a00245758d7713aa002c64b40098ce6011a002c09b094200040038011157e010c5258ff7157e195c26c8009045249e49f5828d00aa4d8417b8005057a0714075816b233e4004708879f0af60d4c3a34009937222fc46186570ce611f426c869b180a40b45d98e970ffa1fec7e0879b0f2e0a243e99161227e12641e883d301960022021c317011247aa01ac001001a1284017800708fa004418b8035157e2d545a980890bca010c3d893bd1692002c4b440438b8a19cc008877b0f063ae48e98fff16a202b42908e32806b0004339800708fa136400890990f623f843bd87a90f061eec280844d006a010c023c65727a24972021c96d00162d5a01ac01b1c8e2db2017c0070bde415c0148abf062e128478a80890dd1003694193570002001c0068b87073600bc01c8b82805f19cc26c85ef005e1fa43c1803502b2025434640358bd21a0c97e8b66805f004450e826921761c6c5ae800b12e100369ab84d30ba20fa4000800708fa1364008802f073619cc32a90e721de417440187fd0ff60dc43ce879b0f2e46ec24c83a906be00341ca877f0e321cec8ad919f0155003632a800d15a2112c7fd8a2280674d5c00d402fa6ae0004003801b21121b8c9ab8a86800f004418b8035000e17442699357005e2dd45138b7f073600cc5bc80398dc64222019c2690ce6439c877855b20ba200c5ad83710f3a39ac7fd402fa6ae02ba003c035062e00cc0034023a0d21e7483b85852791001e01c80350046004418b800719fa29ac6388b1908ae2b7c84f90d50f3e160c3ce8fa6800f1ba418b800680470c5c3718c7519fe2dfc6858673005e2b7c61c869d004500e601a8011062e010c01c8669025e2dd45a78adf0942013a021c035019100ce14f803280730c5c0088140806b00e47ae8317000e0c5c582400781122b7a000c001006a010c01c8a89250619e42708011024642641e680c10f661ed47f090cb20d232543dd85850aee17740038b1922121994013850106a242a453883ed0489010e000803500864a0c091404389c20c5c021813101e6010c18b8ade80870fa401286670b961384008831702da4b0c9c88b791042009c8018b76806b000433385cb09c21b0418b935722ce048c37484a1006a010c0b686572722496c410918120060ccc19b8ecd15fa13e486693a31731010e270831701662b7c23e905f0f6a4bb464a403580024d5c09185cb22ce0a7c33386c10dd2001c01a8039862e2c0201ac4790cf21384876804701223ee43cc8ff306722e4c2ee848b16260dc48e04007862e010a000c31700024d5c0918007007200d4021c0b315be307c23e90c0806b026c3608ff709424d5c091867909c21a64008831708f2355484f8f970e66381c535890b0f321dec13e81c5039a3ca43cb87bf05821f0c89c8f590026140c2808165075a00d46f84039800e4d5c091831719fa334404889fb06660cdc9d18c3c800f4d5c09180110072001c50e40398cf2138434c83170caa008c56f847d20be3b2487687b50ff6187c64a40238caa11e484f87331c0e1e8413e8022805f1954098828f08f2427c70387a10047071440291130575001e33c93570246138418b8007026211e432b80a124b62f6c81689ea800f4d5c0918317000e188c32b8adf2182306a003d35702461704270831724b62a6c0038c3115be0cdc11492e1005e101417b835320d24e2c002400789c2496c33c847d017e3b248768047092e12642c08c1b11ce06a40d587fb00f9000600384e10022)) (q (ReplayFast.packedGroup 6 0x481482a822904ca1d8c3b380f501721e3c228838f0849007e52984f113da00ca00ec00727a20b643fd8797003a294c278811d018207bc26f812c803b4f443fd87970ffa1e6c7e082d90cae19d4250801d01f202fc04080ed023e03ec58a93450d361f4c62c916106be040414493fa803b4f4440286f70ffa3f0417e93bd014e008407d93ff00ae00dc186807b1a9e354421c401b9f821bd48704007800e0074366801b09ee41fc0a5809f061a2594501911b0942353c6a8801f019626f4560921321b9007e4b2801f1f96008c4e390dd1369008e339805f141e081449c401f817602bc050807d08f210e200ec01b0dc21904002837d003a02ec057809305fa0cd476f81371d2500760ab81ef00de008c4c689ff066a0e4c76d83a50746007400f805b00ba46e408881fb0149008e7ce80850ca625f49fc92551309006e26b86e1000a0df426f8156800f406c36d80050036043c003837d02ae0494759895e80371b7c36d80052036001c1be815709420e4c77e929723da3c2424e844d003500860938ade802b08948934005800a04d43428a0f00461a0c336802114a6116c00a8b390096023407280dd012a01fc3c691c71e59012e0258be1165e3bbc362404b8b7e11f49048bbb0d261d045da40218d0a252a00ac0230d0a294c22d8bd2800b1284321813102be10f400286850d06190c0108d2b01de012c08981151fae016c029801d002a0cc404c83a10b524d32025c43d0d0a1a0c321804b1aae4f3c0fe832b02c2031a025c021000a34ac0b9843d0d0a190c194926f0656052402593ab035a01a403a404b81de018408d830d011d0086002843d009601640a4814d0d0a1a0c041802107fe355c0b081fd018d008634286830c82190c18691b91f060e8c93790070b32167c2d4802101de0dbc0308619056a14ac0324083887a001402c868504e64cdc7ed9325202e046c9d5808302ca059a02cc6430655012e342919d022648dc02c805304e20ffa002c04b0d9a1b5c26b809d00461a14341866d0c86128488680a9000a051459c8331061a3f2c9eb86ad01a2204c07e87a922722cac754400580ea13dc002816281531b5c25086cd0d0a294c81a830d12ca3aa2025c6cd0dae1a1434186410c8649bc195818903fe03440258f1480d316a42cc868300d243fc3258410813b004422d809d0d9a1a1434180bd16720c3405483b91d5102f63428b39020902a60858e9a813b027436783412026008c32084df09b202f479080a8813b00042f280230d0a190c88681730022116c0a28b39023e0cc418681050b3208dc04e8ea52276244c92882710785008e0648135025e2a0c09780230272484c34186351432428c40a881315e22bd481993210b862bba09cc685152d04d6321813182be4432097cb3912a9008e0778022825b4e0455940cd819a504c9ba4001800226ba084c0010211049e0008c36824b00040fa412380024fba08fc001175504760008388823700047854119800238f208bc00125e5042e00093e2820f000436e410580022e3a081c001259903ee0008cca81f3000446c40f380021b92077c0010dd503b600088d681cf000447740e580022fb2070c001173d03760008be281b700045eb40d580022c0a069c0011515032e00089e68193000457b40c18002304a05fc001194502f600089c8817700044c740b78002345a05ac00114e902ce0008cb88163000467b40af8002281a056c001188102ae0008d08815300044f940a7800233a2050c00113b1025e0008ae8812b00045de40938002268a048c0011a3902360008bf28117000458f408980022b62043c001164502060008caa80ff000459a407d800225da03dc00116f901e60008a2880eb000426a406b80022b2a02bc00118e501460008bb0809f0004536404d80023372023c0011791010e0008cd280770004660403980022daa01ac00114b900ce0008c208063000464c402f81524112014c00118bd00960008c5f003300043b4801903161a1436e937d0bca1a840ec809b06120b8c7c082b3005e172404d802502f205c425c8fe8804b07848f99017036202d46fd8dcd0a8e110c07384f7097205da00cc00126fa17943b4868503b207840ef8309005e00648f99017036202d46dc8dfb004a373402b92491c1a15c48ed813880330004350809b0ed217949be868503b20c24017812703be17240408019012e120471d8367014e05c426a81a1005100be00085e50d4217240358257011a0db4026802b09aa008406e80ba80570db424180748053000471e84d50b2a2732013c00109e24bca012c34323f205ac09681690d0a1a8412c80e5004a036c15b82f12496129c00091f31bf61bac78a40258d0a0d0c8fc816904b203940138dcd02d604b40ae86a1004a47cc0d88d5721e602d40f38079139a0a34010848106d60bc434a924b09ee152420f8551088d009e14b9384804b04b40f080fa8037441455f401180022582006c2ad16bd001e55987df131100162e385e7200a02dc03f4001800e0014000801114ae010c531400780020044002831714be006c5318025144a02fc52b4005800a000456e400587320004002831715d90016002800700023f9c4aa4005801a00140008af9062e0554048402384e603e2006c0070d0a00140008011008627941a1800b0f8a328458c84db10b2419c2ed811b19dd) (ReplayFast.packedGroup 6 0x1444cb8813101a19743bd8fe1233e4a4c3e983d3019900be03a8037005100b6012803f00510096007806e8033006400784cf13d200dc18e401989ae01d4007803900dd003e0148019001e255a00cc0250032135c008801b0ffa019200cd1eb004a1b54007808300fe24dc1468769061211dc6438d8d00b600b402183070ed20a3400c82c1094201a408c8eca805b00444a892090b6e2562012d1eb01061a14162807f126e00440168025051a1da423b802f12a248242db805b12b100be23b829f0022012c80a801b0f4e344c1998f39102620343bd8fe1095e163418c895312aa18943ee4025810600b44a4802f12a200444a4865f105a013c78e895f06660092017c011010600b40259015228620347f086851a260ccc92f858d009900b626c8954804b00441e786a31ec6006c025908f027e04f43b68755202a11ec23f8319045620ac4a486ed0e2e014a007c00f010601fc49b8011004a1a14027802d066648544af895512a20214130894f01462562016c02d0022452c3b6806722862054409880d0f121d3c7ab923124be089c2be822d00ba25444168953129e16f41ba8f4f12be0c0490e802f06a900b602780430502004432f83d9099e01040244025801e00444b1853312a9003e041807f126e2524021828d004a0b0401484a101ee1a143b4848103c6003c0168eca800f19e427080071f51020e18a907e80ff01fc18a80c312a60044423881f22d220347ab896312aa138483e407f92a6004432e938d1296020c008916910261e0c3bd881520d2197403f829f045216fc342895f09121234075804f010e18ac1458fff27a608441d882f7060a0afc07881c50e3a0904123882d22f1021e8b488170dee2054834865d045216fc358918f06661b8426b87370a060d4476182450e3a1c3c6984083802201fc18a84770c621da425f918e80ff252400886ab10261e0c032c94912be3cbc4aa400180ca000203ec2750001007600e8000803300640004025804a0002007c00f000100de01b800080f707b40004079a6de0002036cfd1000101a60d1800080bf1cbc000405d9fd6000202dc10d0001013e2f2800080871724000403b8b8e0002013c6c50075007e014817d09ae007c22d8a5316724efc0138a1f15122bd45808ad70b7e4c1a013d3bf1672294c22d801f0ca6009c1808a0d15062a1453f85bf23bd009e9df8b3914a6116c00f802700862832013c01f277e294c22d8043004e286400d898680871b1402f880d0c5219cc7f08aed09fe2b3a00fc043000240b400f40438116010c06a8a53010e034c06484e11e5e013c3fd83331e5205ec02d40438116034c0648043010e116c0448f2f0ffa3f049de80968087034c04583010085016e2758088809f19cc36388210f063cba021d35d012d00f632b8c5880730544090403583060002018c50322f61efc5c9840e800f15dc8a94005800200140cf85e51e3a1b8406b86430c82001c011c1291c720c348dc8f870079001e25080231fb5001600385ef0bca3f6c0028f1d226248dc011c08f0c2646d2003c03112b900160cf8005000e17942cf832d006900160cf8039000a008c02189e5131a27c44d084d9066a3ada021c023000a00e40cf810f00460014008837d0ca64644409880d102e1ea43c18fe10dee3a5c4c08984806b043c0778d2c800f3c7400340318022010c2f68035009e00c4329895e809f0bdc4a881ef12be00442d888150f3a435c40987830ca64c6c2ab89e0808703bc36f4035811e17b44a8845323c63852018cf9b002100be104802e800b001468940238bda3c7200fc03123d603cc529845b167200141a0810709ae0034027869b003e00d423e80430f9620347f084af204a161c53f843915ad007e2f2805d00b601fc0468023003d016e2df87cb00b6204c3298783263501765db805d01b5013e01891eb01e6294c22d8b390682003402780351799013e02780dd17c219cc02f404f81e6010c3e588130f062a14580865f1d2d010e2f2801c806347ac0798a5308b64efc59c80050682041c26b8a0f006a00c4021804e80631a6c23e8031095e40942c38a2308722942018c7b5102e00c4544919100f100c63da88170062450c05a4065800a0d048274061a1c22b7a02ec5bf212e2a5a02dcaf5011a2f8484b8bba80b303146e1405780ea3c42029c281060242ac1ab806d055101468b4919113ad0136795895280971edc1cf4043804e24da020c13b063500fe0a8804102a5009e50d8d53004e283c8bf88130f06456450f402f847a00ba01dc6ab151100e62768f01123500d60648b3915ea484c35688130f064f4456e40318d363cbc23e87fd08723f042c387d28047036c04a8d531e5e03743fe8fc1277a011a00fc29f061a001c180801f01b6014404a823909be037427885e0803f0a7c186801d0db60014037830123f9007600384a1003a02c405984df003e02ac52984f113da02b200fc04d08f21a049de8ba90f620b7427281a701220e343418d6d0c1e15941ff80b7061a142c0818b39025602b200ec007094219d417e801d007600c426f801f15be03ec34d9319157e008c0198037061a00e46a78438804719d417e9319157e171c1e7869b0076137c07384a10d420cd476f8e8f1ac21b348dc92f7061a10e42c5809b0caa42b40218de312f603fc01f91271b7a38640d580d9006a))) (q (q (ReplayFast.packedGroup 5 0x6ac1d7912b0e39005614f80031816301c0228c088027003456b8013001a46444098783002a2d5c0228b58802b3cbc5674013801a000c56f8b5b1952464440983010f064d8464e400d801a000c5808af5002a4fe490385bf1f96006c32e800701b2296a006c00d0026003c0019191101a3f8401180190f521dec7ce829f0ca6005c01392e520ce2f02013cadf197a11e4012c48d17264d1200bc653000646444068fe100321ea43bd8f9d053e1da423b902515be12345c9934500062bb2009c00d053e194c001800f0046464400c880d0f521e0c7f08e9700261da423b902515be309403c812c80272e545cb80451731003600786530006008c00986732322006440687a90f063f8434892e5001a2b7c03c93811e5e2dda009c0230006004c8c88019101a1e0c7f090250c523cb40ba40138046005c329800315be2dbc86e8281000e0064180801300761dec3a787830c42410c0e2855125120dc42988ce28047013c00184d709b6137c6068cbc802f000c8c88019101a1e0c7f080170c5219cc8128c24802f194c3488f2d05d20a740228b3e800f01ac00b80071599005e55f865d0d5a204c3c1801727a22b2200bcabf0cba000c356880d1fc2204c3c18075009e003c06780170686303426b8ac10942441c76e834f26c2314c9de8c70802f2e8c9de8ba6800f003c00f806f066e2b04037806b157e19740034015a12e2bd2001c00309e2003a002c1230115000e0078003004a00140278faf004a128400a8017004e035c0db4017802a009400184a1002e1904367802300b2385a00bc19d005a013c35086d9236a005c8f7807100bd0056012804f1f5e0c34074802d002a00aa016c07b001500ae027802500063ebc97b80230c821b640ce84a10d424784039807100be46d2011c91b029e478200ac0d705c2038c0114003804a00bc0019399098a131c7df84830302003c08b8185005604cc97b91b9002a4c94237806c805706bc015800d1d0500ae26384c50056193403b82bb01be09c43648d988007000c0b5802f0c9a00b401b8578805b00bc250802c8073002c0074003805e00940de84a10d42132c1f2815f000600b601680378686003a017c0250942013c3708f1d201a190c0b58579005b0c34013c00d1d0100960a3800e8037194c6ec40198f62204c8b48060802f01cc21691ee802300a49df800f8032003c0148025052a4de400d400f80360094007801112be00a403e801700c608144c2897d0472260a00dc95f126e00641808011001e009c409878312aa4d844a94019801e2522009c3010e9e1e0c77682a6801f20740168019053e003c008802f1332266c00d87bd0026) (ReplayFast.packedGroup 4 0x1404a804700160232002c001000e00440068003004213642508ecd031e0014003833500261284027801d1dc5004e007800d000e000c0008011004213642508012800b003c000800700220034001802109b212840708033000a004e279803500ad003600380c88003001c00080c8801700249ec40018006001c06a800b0212013c000800f181a135c003927f058a003407680f90166195c339800900aa3cb43d887bf00623df496b400d8016001c9de87b10012022a005c007012d00263c187a90ef60022002c0ad15aa0302000c007001e00340058005000e013c1a0801d00010036007800b000e000c06e8047012a4ef43d8877b0f521e0c04680db00133cbc0044007801e005c00a800d002600440678035000e481c8488af51f3a305a00bc015001a13640078af5049a033a00ac00f00062b7c8b488130f06003406793d11601004e01c800d801a007c007400d801a2b5c009829f001a000c0278653002a005c56f8bb905b21da423b9191001e204c606877b0f52327426b8024802f003400980150ca604240278017118e23248c88f9d001e204c40b8bb5181a1e0c37b8c9109ae19cc3b54017801a004c14f8017008a056a00bc47b0212194c14f804f2322003c409880d102e30343bd8fe10dee135c01e848d22c23df428185011d86)) (q (ReplayFast.packedGroup 1 0x1c162800301f6195c339800501da03e4040805500123cb43d887bf0062417c96b4005801a001c001800b01a900060068001000e000c00880210026) (ReplayFast.packedGroup 0 0x29001e001c04b80070116000493f8109009e003401b8f1d09ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27286 : (runProg 6 (evenMask 217) (s27286,get4 s27286 0) p27286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h44 h46 h48 h64 h78 h87 h94 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27286 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R Z5049 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1961,(R Z5529 u124 124),Z1961,Z1961⟩,⟨Z2894,(R Z7430 u46 46),Z2894,Z2894⟩⟩,⟨⟨(R Z253 u14 14),Z4292,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u57 Z1242 57),(R (R (R Z5198 u23 23) u87 87) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),(R Z5699 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3015 57),(R (R (R Z7692 u30 30) u44 44) u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z509,(R Z4616 u107 107),Z509,Z509⟩,⟨(R u32 Z1407 32),(R (R (R Z5289 u23 23) u87 87) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z5828,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3353,(R Z7832 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z737,(R (R Z4956 u15 15) u106 106),Z737,Z737⟩,⟨Z1750,Z5403,Z1750,Z1750⟩,⟨(R u53 Z2727 53),(R (R (R Z6847 u30 30) u64 64) u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R Z5072 u23 23) u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1995,(R Z5549 u106 106),Z1995,Z1995⟩,⟨(R u57 Z2914 57),(R (R Z7479 u44 44) u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4384 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1291,(R (R (R Z5219 u23 23) u87 87) u124 124),Z1291,Z1291⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R Z5722 u107 107) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4700 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,(R (R (R Z5311 u23 23) u87 87) u124 124),Z1473,Z1473⟩,⟨Z2576,(R (R Z5990 u30 30) u94 94),Z2576,Z2576⟩,Z3422⟩,⟨⟨Z755,(R (R Z4976 u15 15) u124 124),Z755,Z755⟩,⟨(R Z1815 u107 107),Z5430,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2747 117),(R Z7022 u44 44),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4104 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1098 u30 30),(R Z5128 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2025,(R Z5584 u124 124),Z2025,Z2025⟩,⟨(R u121 Z2937 121),(R Z7587 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4510,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1339 u94 94),(R (R (R Z5249 u23 23) u87 87) u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2339,(R (R Z5759 u106 106) u107 107),Z2339,Z2339⟩,⟨Z3211,(R (R (R Z7749 u30 30) u44 44) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4912 u15 15) u107 107),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1595,Z5332,Z1595,Z1595⟩,⟨Z2635,Z6350,Z2635,Z2635⟩,Z3505⟩,⟨⟨(R u65 Z854 65),(R Z5006 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),(R (R Z5464 u106 106) u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),(R Z7197 u44 44),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4212 u23 23) u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1128 u94 94),(R Z5161 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2059,(R Z5671 u106 106),Z2059,Z2059⟩,⟨(R u57 Z2954 57),(R Z7639 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4552,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R (R Z5271 u23 23) u87 87) u106 106),Z1373,Z1373⟩,⟨(R u48 Z2407 48),(R Z5788 u106 106),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3263,(R Z7789 u44 44),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z682 78),(R (R (R Z4935 u15 15) u23 23) u87 87),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1680,Z5372,Z1680,Z1680⟩,⟨Z2681,(R Z6581 u44 44),Z2681,Z2681⟩,Z3593⟩,⟨⟨Z908,(R (R Z5024 u15 15) u107 107),Z908,Z908⟩,⟨(R u117 Z1913 117),(R Z5485 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),Z7259,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R (R Z5055 u15 15) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,(R Z5533 u107 107),Z1966,Z1966⟩,⟨Z2900,Z7442,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z268 78),Z4312,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1250 57),(R (R (R Z5205 u23 23) u87 87) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5704,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z3050 u107 107) u124 124),(R (R (R Z7696 u30 30) u64 64) u94 94),(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨Z525,Z4632,Z525,Z525⟩,⟨Z1423,(R (R Z5299 u23 23) u87 87),Z1423,Z1423⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z5835 u124 124),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3372,(R (R Z7836 u44 44) u64 64),Z3372,Z3372⟩⟩,⟨⟨Z743,(R Z4961 u15 15),Z743,Z743⟩,⟨(R Z1763 u106 106),Z5408,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2732 53),(R (R Z6877 u44 44) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4052 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z5086,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2004,(R Z5555 u107 107),Z2004,Z2004⟩,⟨(R u57 Z2921 57),(R (R (R Z7526 u30 30) u44 44) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4420,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1311 u30 30),(R (R Z5224 u23 23) u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z5729 u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7726 u44 44) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4719,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u94 94),Z5316,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2601,(R (R Z6130 u30 30) u94 94),Z2601,Z2601⟩,Z3430⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R Z4992 u15 15) u106 106),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u4 Z1822 4),Z5448,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R (R Z7027 u44 44) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4116 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1102 u30 30),Z5136,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2029,(R Z5654 u107 107),Z2029,Z2029⟩,⟨(R u121 Z2942 121),Z7599,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z387,(R Z4515 u106 106),Z387,Z387⟩,⟨Z1344,(R (R (R Z5255 u23 23) u87 87) u124 124),Z1344,Z1344⟩,⟨Z2346,(R (R Z5765 u106 106) u124 124),Z2346,Z2346⟩,⟨(R Z3235 u64 64),(R (R (R Z7758 u30 30) u64 64) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4921 u15 15) u23 23) u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5352,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2660,(R (R Z6493 u30 30) u94 94),Z2660,Z2660⟩,Z3534⟩,⟨⟨Z873,(R Z5010 u15 15),Z873,Z873⟩,⟨Z1871,(R Z5471 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2783 117),(R Z7223 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4236 u23 23) u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1197 32),Z5168,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2068,(R Z5678 u107 107),Z2068,Z2068⟩,⟨(R u121 Z2979 121),(R (R (R Z7648 u30 30) u46 46) u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z436,(R Z4572 u106 106),Z436,Z436⟩,⟨Z1379,(R (R (R Z5275 u23 23) u87 87) u106 106),Z1379,Z1379⟩,⟨Z2415,(R Z5794 u107 107),Z2415,Z2415⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7809 u44 44),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4940 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),(R (R Z5379 u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2699,(R (R Z6673 u44 44) u46 46),Z2699,Z2699⟩,Z3613⟩,⟨⟨Z916,(R (R Z5028 u15 15) u107 107),Z916,Z916⟩,⟨Z1924,Z5498,Z1924,Z1924⟩,⟨(R u117 Z2843 117),(R Z7264 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R (R Z5059 u23 23) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1973,(R Z5539 u124 124),Z1973,Z1973⟩,⟨Z2904,(R (R (R Z7448 u30 30) u44 44) u94 94),Z2904,Z2904⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4332 u106 106),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u121 Z1270 121),(R (R Z5210 u23 23) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5708 u106 106) u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z7701 u46 46),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z543 u107 107),Z4648,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5303 u23 23) u87 87),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5856,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3384,(R (R Z7843 u44 44) u46 46),Z3384,Z3384⟩⟩,⟨⟨Z747,(R Z4965 u15 15),Z747,Z747⟩,⟨Z1771,(R Z5416 u124 124),Z1771,Z1771⟩,⟨(R u117 Z2737 117),(R Z6977 u44 44),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4060 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),Z5101,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2011,Z5560,Z2011,Z2011⟩,⟨(R u57 Z2928 57),(R Z7558 u44 44),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4484,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,(R (R Z5229 u23 23) u87 87),Z1322,Z1322⟩,⟨(R Z2318 u46 46),Z5743,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7732 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4728 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,Z5321,Z1499,Z1499⟩,⟨Z2609,(R (R Z6194 u30 30) u94 94),Z2609,Z2609⟩,Z3446⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4997 u15 15),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1834 4),Z5452,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z7031 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4160,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R Z5145 u124 124),Z1114,Z1114⟩,⟨(R u48 Z2035 48),Z5659,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,Z7620,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z396 1),Z4536,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1349,(R (R Z5262 u23 23) u87 87),Z1349,Z1349⟩,⟨(R u78 Z2384 78),(R (R Z5776 u106 106) u124 124),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3245,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u94 94),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4926 u15 15) u23 23) u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1614 32),Z5357,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2666,(R Z6515 u44 44),Z2666,Z2666⟩,Z3568⟩,⟨⟨Z882,(R (R Z5015 u15 15) u106 106),Z882,Z882⟩,⟨(R u53 Z1888 53),(R Z5476 u107 107),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2787 117),(R Z7243 u44 44),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4252 u23 23) u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5184 u124 124),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2080 u112 112),(R Z5684 u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3001 57),(R Z7655 u44 44),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4584 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1391,(R (R (R Z5280 u23 23) u87 87) u107 107),Z1391,Z1391⟩,⟨Z2443,(R Z5806 u107 107),Z2443,Z2443⟩,⟨Z3321,Z7820,Z3321,Z3321⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4946 u15 15),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1712,(R (R Z5387 u107 107) u124 124),Z1712,Z1712⟩,⟨(R Z2716 u124 124),(R Z6708 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3619⟩,⟨⟨(R Z942 u23 23),(R (R Z5033 u15 15) u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1945 u46 46),Z5505,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2878,(R (R (R Z7357 u30 30) u44 44) u94 94),Z2878,Z2878⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5064 u23 23) u87 87) u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1977,(R Z5543 u106 106),Z1977,Z1977⟩,⟨Z2908,(R Z7456 u44 44),Z2908,Z2908⟩⟩,⟨⟨(R Z328 u87 87),(R Z4360 u124 124),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1277 121),(R (R Z5214 u23 23) u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u44 44),(R Z5715 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7713 u44 44),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4684 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1469 u30 30),(R (R (R Z5307 u23 23) u87 87) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5861 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,(R (R Z7848 u44 44) u64 64),Z3413,Z3413⟩⟩,⟨⟨Z751,(R (R Z4970 u15 15) u107 107),Z751,Z751⟩,⟨Z1797,Z5423,Z1797,Z1797⟩,⟨(R u117 Z2741 117),(R (R (R Z6997 u30 30) u46 46) u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4080 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1070 u87 87),(R Z5106 u107 107),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2016,Z5565,Z2016,Z2016⟩,⟨(R u121 Z2932 121),(R (R Z7578 u30 30) u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4500,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1335 u94 94),(R (R Z5233 u23 23) u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2322,(R Z5750 u124 124),Z2322,Z2322⟩,⟨(R Z3206 u94 94),(R (R Z7742 u30 30) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z595,(R Z4905 u15 15),Z595,Z595⟩,⟨(R u32 Z1560 32),Z5328,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2621,Z6262,Z2621,Z2621⟩,Z3489⟩,⟨⟨(R u65 Z843 65),(R Z5001 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),Z5456,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),(R Z7124 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4190 u23 23) u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1123 u94 94),(R Z5149 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u48 Z2045 48),(R Z5666 u106 106),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2950 57),(R (R Z7626 u44 44) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4547,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,(R (R Z5266 u23 23) u87 87),Z1363,Z1363⟩,⟨(R u48 Z2402 48),(R (R Z5783 u106 106) u124 124),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3258,(R Z7778 u46 46),Z3258,Z3258⟩⟩,⟨⟨Z645,(R (R (R Z4931 u15 15) u23 23) u87 87),Z645,Z645⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5364 u107 107),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2672,(R (R Z6546 u30 30) u94 94),Z2672,Z2672⟩,Z3574⟩,⟨⟨Z895,(R (R Z5019 u15 15) u106 106),Z895,Z895⟩,⟨(R u117 Z1905 117),(R Z5480 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),(R (R Z7248 u30 30) u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3789⟩⟩,⟨⟨⟨Z225,Z4272,Z225,Z225⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5193 u23 23) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u57 Z2086 57),Z5694,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3011 57),(R (R Z7681 u44 44) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4600 u107 107),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1395 32),(R (R (R Z5284 u23 23) u87 87) u107 107),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2450 u107 107) u112 112),(R (R Z5815 u107 107) u124 124),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3339,(R Z7824 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4951 u15 15),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1729,Z5393,Z1729,Z1729⟩,⟨(R u53 Z2722 53),(R (R Z6829 u30 30) u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3637⟩,⟨⟨(R Z966 u87 87),(R Z5043 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1952,(R Z5523 u107 107),Z1952,Z1952⟩,⟨(R Z2884 u64 64),(R Z7422 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z5052 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1962,Z5530,Z1962,Z1962⟩,⟨Z2895,(R (R Z7434 u30 30) u94 94),Z2895,Z2895⟩⟩,⟨⟨(R Z254 u14 14),Z4296,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1244 57),(R (R (R Z5199 u23 23) u87 87) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z5700,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3036 121),(R (R (R Z7693 u30 30) u46 46) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4620 u107 107),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1412 32),(R (R Z5290 u23 23) u87 87),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z5830,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3355,(R (R Z7833 u44 44) u46 46),Z3355,Z3355⟩⟩,⟨⟨Z738,(R (R Z4957 u15 15) u107 107),Z738,Z738⟩,⟨(R Z1760 u106 106),Z5404,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2728 53),(R Z6852 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z5077,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1998,(R Z5550 u106 106),Z1998,Z1998⟩,⟨(R u57 Z2917 57),(R (R Z7482 u44 44) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4388 u107 107),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1296,(R (R Z5220 u23 23) u87 87),Z1296,Z1296⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),(R Z5723 u107 107),(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7723 u44 44) u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4704,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1484,(R (R Z5312 u23 23) u87 87),Z1484,Z1484⟩,⟨Z2581,Z5998,Z2581,Z2581⟩,Z3424⟩,⟨⟨Z756,(R Z4977 u15 15),Z756,Z756⟩,⟨(R Z1816 u107 107),Z5443,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2748 117),(R Z7023 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4108 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1099,Z5132,Z1099,Z1099⟩,⟨Z2026,(R Z5585 u124 124),Z2026,Z2026⟩,⟨(R u121 Z2938 121),(R (R Z7588 u30 30) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4511,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1340 u94 94),(R (R Z5250 u23 23) u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2342,(R Z5762 u106 106),Z2342,Z2342⟩,⟨(R Z3232 u64 64),(R (R (R Z7754 u30 30) u44 44) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4913 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1598,Z5334,Z1598,Z1598⟩,⟨Z2639,(R (R Z6362 u30 30) u94 94),Z2639,Z2639⟩,Z3527⟩,⟨⟨Z859,(R Z5007 u15 15),Z859,Z859⟩,⟨(R u68 Z1862 68),(R Z5465 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2780 117),(R Z7198 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4216 u23 23) u87 87) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,(R (R Z5162 u107 107) u124 124),Z1182,Z1182⟩,⟨Z2060,(R Z5672 u107 107),Z2060,Z2060⟩,⟨(R u57 Z2955 57),(R (R Z7643 u30 30) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4556 u106 106) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R (R (R Z5272 u23 23) u87 87) u106 106),Z1374,Z1374⟩,⟨(R u48 Z2409 48),(R Z5790 u107 107),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3292,(R (R Z7790 u44 44) u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4936 u15 15) u23 23) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),(R (R Z5373 u106 106) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2689,Z6606,Z2689,Z2689⟩,Z3594⟩,⟨⟨Z911,(R (R Z5025 u15 15) u107 107),Z911,Z911⟩,⟨(R u117 Z1914 117),Z5486,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2833 117),(R Z7260 u44 44),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z5056 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1970,Z5534,Z1970,Z1970⟩,⟨Z2901,(R Z7443 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z269 78),Z4324,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1254 57),(R (R Z5206 u23 23) u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5705 u124 124),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3061,Z7698,Z3061,Z3061⟩⟩,⟨⟨Z531,(R Z4637 u124 124),Z531,Z531⟩,⟨(R Z1441 u96 96),(R (R (R Z5300 u23 23) u87 87) u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5836 u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R Z7837 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z744,(R Z4962 u15 15),Z744,Z744⟩,⟨(R Z1764 u106 106),Z5411,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2734 53),Z6933,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4053 u15 15) u23 23) u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),Z5087,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2005,(R (R Z5556 u107 107) u124 124),Z2005,Z2005⟩,⟨(R u57 Z2922 57),(R (R Z7528 u30 30) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4472,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1313 u30 30),(R (R (R Z5225 u23 23) u87 87) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z5730,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7727 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4720,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1496 u94 94),(R Z5317 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2602,Z6138,Z2602,Z2602⟩,Z3441⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z4993 u15 15) u107 107),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u4 Z1825 4),Z5449,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),(R Z7028 u44 44),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4124 u23 23) u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,Z5137,Z1103,Z1103⟩,⟨Z2030,Z5655,Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R Z7601 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4516 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,(R (R Z5256 u23 23) u87 87),Z1346,Z1346⟩,⟨Z2347,(R Z5766 u106 106),Z2347,Z2347⟩,⟨Z3237,(R (R (R (R Z7759 u30 30) u44 44) u46 46) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4922 u15 15) u23 23) u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5353 u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2661,(R (R Z6494 u30 30) u94 94),Z2661,Z2661⟩,Z3563⟩,⟨⟨Z875,(R Z5011 u15 15),Z875,Z875⟩,⟨(R u53 Z1874 53),(R Z5472 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),(R Z7226 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4242 u23 23) u87 87) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1202 32),(R Z5169 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2072,Z5681,Z2072,Z2072⟩,⟨(R u121 Z2981 121),(R (R Z7649 u30 30) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z440,(R Z4576 u106 106),Z440,Z440⟩,⟨Z1388,(R (R (R Z5276 u23 23) u87 87) u106 106),Z1388,Z1388⟩,⟨Z2418,(R Z5795 u107 107),Z2418,Z2418⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7810 u44 44),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4941 u15 15),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),(R Z5380 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2704,(R Z6677 u44 44),Z2704,Z2704⟩,Z3614⟩,⟨⟨Z932,(R Z5030 u15 15),Z932,Z932⟩,⟨Z1936,(R Z5500 u124 124),Z1936,Z1936⟩,⟨(R u117 Z2844 117),(R Z7284 u44 44),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R (R Z5061 u23 23) u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1974,Z5540,Z1974,Z1974⟩,⟨Z2905,(R (R Z7450 u30 30) u94 94),Z2905,Z2905⟩⟩,⟨⟨(R Z303 u15 15),(R Z4336 u107 107),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1271 121),(R (R Z5211 u23 23) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2206,(R Z5709 u106 106),Z2206,Z2206⟩,⟨(R (R Z3077 u44 44) u64 64),Z7702,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R Z544 u107 107),Z4676,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5304 u23 23) u87 87) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5857 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,(R (R Z7844 u44 44) u46 46),Z3385,Z3385⟩⟩,⟨⟨Z748,(R Z4967 u15 15),Z748,Z748⟩,⟨Z1782,Z5419,Z1782,Z1782⟩,⟨(R u117 Z2738 117),(R (R Z6982 u30 30) u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4064 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),Z5103,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2012,Z5562,Z2012,Z2012⟩,⟨(R u57 Z2929 57),(R (R Z7560 u44 44) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4489,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R (R Z5230 u23 23) u87 87),Z1328,Z1328⟩,⟨(R Z2319 u46 46),(R Z5744 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3196,(R (R Z7735 u30 30) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z589 68),Z4731,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,Z5323,Z1553,Z1553⟩,⟨Z2610,Z6202,Z2610,Z2610⟩,Z3477⟩,⟨⟨(R u1 Z814 1),(R Z4998 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),Z5453,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),(R Z7048 u44 44),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4185,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,Z5146,Z1115,Z1115⟩,⟨(R u48 Z2038 48),(R Z5660 u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2947 57),Z7621,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4540,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5263 u23 23) u87 87),Z1358,Z1358⟩,⟨(R u78 Z2394 78),(R Z5777 u106 106),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3246,(R (R Z7766 u30 30) u94 94),Z3246,Z3246⟩⟩,⟨⟨Z637,(R (R (R (R Z4927 u15 15) u23 23) u87 87) u106 106),Z637,Z637⟩,⟨(R u32 Z1623 32),Z5359,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2667,(R Z6517 u46 46),Z2667,Z2667⟩,Z3569⟩,⟨⟨Z885,(R (R Z5016 u15 15) u106 106),Z885,Z885⟩,⟨(R u53 Z1891 53),(R Z5477 u107 107),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2788 117),(R Z7244 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4256,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5189,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R Z2081 u112 112),Z5685,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3002 57),(R Z7656 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4587 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1392,(R (R (R Z5281 u23 23) u87 87) u107 107),Z1392,Z1392⟩,⟨Z2447,(R Z5807 u107 107),Z2447,Z2447⟩,⟨Z3323,Z7821,Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4948 u15 15),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1720,(R Z5389 u107 107),Z1720,Z1720⟩,⟨(R Z2717 u124 124),(R (R Z6783 u30 30) u94 94),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3620⟩,⟨⟨Z952,(R Z5034 u15 15),Z952,Z952⟩,⟨(R Z1948 u46 46),(R Z5506 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2880 u64 64),(R Z7389 u44 44),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R (R Z5065 u23 23) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1982,(R Z5545 u106 106),Z1982,Z1982⟩,⟨Z2909,(R Z7457 u46 46),Z2909,Z2909⟩⟩,⟨⟨Z329,Z4368,Z329,Z329⟩,⟨(R u121 Z1279 121),(R (R Z5216 u23 23) u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2213 u44 44),(R Z5716 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7717 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4690,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1470 u30 30),(R (R Z5308 u23 23) u87 87),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2560,Z5864,Z2560,Z2560⟩,Z3415⟩,⟨⟨Z752,(R Z4971 u15 15),Z752,Z752⟩,⟨Z1803,Z5425,Z1803,Z1803⟩,⟨(R u117 Z2743 117),(R (R (R Z7000 u30 30) u64 64) u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4088 u15 15) u107 107),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z5107,Z1076,Z1076⟩,⟨Z2021,Z5573,Z2021,Z2021⟩,⟨(R u121 Z2933 121),Z7582,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4501 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1336 u94 94),(R (R Z5234 u23 23) u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2323,(R Z5751 u124 124),Z2323,Z2323⟩,⟨(R Z3207 u94 94),(R (R (R Z7744 u30 30) u46 46) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z599,(R Z4906 u15 15),Z599,Z599⟩,⟨Z1566,Z5329,Z1566,Z1566⟩,⟨Z2622,Z6286,Z2622,Z2622⟩,Z3498⟩,⟨⟨(R u65 Z845 65),(R (R Z5002 u15 15) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R Z5461 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),(R (R (R Z7132 u30 30) u44 44) u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4192 u23 23) u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1124 u94 94),(R (R Z5154 u106 106) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u48 Z2047 48),(R Z5668 u106 106),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2951 57),(R (R Z7633 u30 30) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4548,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,(R (R Z5267 u23 23) u87 87),Z1364,Z1364⟩,⟨(R u48 Z2403 48),(R Z5785 u106 106),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3259,Z7779,Z3259,Z3259⟩⟩,⟨⟨Z651,(R (R (R Z4932 u15 15) u23 23) u87 87),Z651,Z651⟩,⟨(R (R u32 Z1631 32) u64 64),Z5365,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2677,(R (R (R Z6549 u30 30) u44 44) u94 94),Z2677,Z2677⟩,Z3575⟩,⟨⟨Z897,(R (R Z5020 u15 15) u106 106),Z897,Z897⟩,⟨(R u117 Z1907 117),Z5482,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),(R (R (R Z7252 u30 30) u44 44) u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3793⟩⟩,⟨⟨⟨Z228,(R Z4276 u106 106),Z228,Z228⟩,⟨(R Z1234 u96 96),(R (R Z5194 u23 23) u87 87),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2089 57),(R Z5695 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3012 57),(R (R Z7688 u30 30) u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4604 u107 107),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1398,(R (R Z5286 u23 23) u87 87),Z1398,Z1398⟩,⟨(R Z2451 u112 112),Z5824,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3341,(R Z7825 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z734,(R Z4952 u15 15),Z734,Z734⟩,⟨Z1734,(R Z5394 u124 124),Z1734,Z1734⟩,⟨(R u53 Z2724 53),(R Z6838 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3641⟩,⟨⟨Z967,(R (R Z5044 u15 15) u124 124),Z967,Z967⟩,⟨Z1954,Z5524,Z1954,Z1954⟩,⟨(R Z2885 u64 64),(R (R Z7424 u30 30) u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z5053 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1963,Z5531,Z1963,Z1963⟩,⟨Z2898,(R Z7439 u44 44),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z262 78),Z4300,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1245 57),(R (R Z5200 u23 23) u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5701,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z3038 121),(R (R Z7694 u30 30) u94 94),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4626,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1413 32),(R (R Z5291 u23 23) u87 87),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z5833,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3357,(R Z7834 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z739,(R Z4958 u15 15),Z739,Z739⟩,⟨Z1761,(R Z5405 u124 124),Z1761,Z1761⟩,⟨(R u53 Z2729 53),(R Z6869 u44 44),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5079 u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1999,(R Z5551 u107 107),Z1999,Z1999⟩,⟨(R u57 Z2918 57),(R Z7487 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4392,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R (R Z5221 u23 23) u87 87),Z1302,Z1302⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R Z5724 u107 107),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7724 u44 44),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4708,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,Z5313,Z1485,Z1485⟩,⟨Z2582,Z6050,Z2582,Z2582⟩,Z3425⟩,⟨⟨Z757,(R Z4978 u15 15),Z757,Z757⟩,⟨(R Z1817 u107 107),(R Z5444 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2749 117),Z7025,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4112 u15 15) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),Z5134,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2027,Z5586,Z2027,Z2027⟩,⟨(R u121 Z2939 121),(R (R (R Z7592 u30 30) u44 44) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4512,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1341,(R (R Z5252 u23 23) u87 87),Z1341,Z1341⟩,⟨Z2344,(R Z5763 u106 106),Z2344,Z2344⟩,⟨(R Z3233 u64 64),(R (R (R Z7755 u30 30) u46 46) u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4915 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5336,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2648,(R (R Z6410 u30 30) u94 94),Z2648,Z2648⟩,Z3530⟩,⟨⟨Z864,(R Z5008 u15 15),Z864,Z864⟩,⟨(R u68 Z1863 68),(R Z5469 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2781 117),(R (R Z7217 u30 30) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4220 u23 23) u87 87) u107 107),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1193 32),(R Z5164 u107 107),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2062,(R Z5676 u107 107),Z2062,Z2062⟩,⟨(R u57 Z2956 57),(R (R Z7646 u30 30) u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4560 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R (R Z5273 u23 23) u87 87) u106 106),Z1375,Z1375⟩,⟨Z2412,(R Z5792 u107 107),Z2412,Z2412⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7791 u46 46),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4937 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1692 65),(R Z5374 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,Z6618,Z2693,Z2693⟩,Z3595⟩,⟨⟨Z913,(R (R (R Z5026 u15 15) u107 107) u124 124),Z913,Z913⟩,⟨(R u117 Z1917 117),Z5487,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2834 117),(R Z7261 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R (R Z5057 u23 23) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1971,Z5536,Z1971,Z1971⟩,⟨Z2902,(R (R Z7444 u30 30) u94 94),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z274 78),Z4328,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1265 121),(R (R Z5207 u23 23) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5706 u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R Z3073 u44 44) u64 64),Z7699,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z540,(R Z4640 u124 124),Z540,Z540⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5301 u23 23) u87 87),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5853,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,Z7840,Z3375,Z3375⟩⟩,⟨⟨Z745,(R (R Z4963 u15 15) u124 124),Z745,Z745⟩,⟨Z1765,Z5414,Z1765,Z1765⟩,⟨(R u53 Z2735 53),(R Z6941 u44 44),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4055 u15 15) u23 23) u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),Z5090,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2007,(R Z5557 u107 107),Z2007,Z2007⟩,⟨(R u57 Z2926 57),(R (R (R Z7530 u30 30) u64 64) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4475 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1316,(R (R (R Z5226 u23 23) u87 87) u107 107),Z1316,Z1316⟩,⟨Z2295,Z5731,Z2295,Z2295⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7729 u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4724 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1497 u94 94),(R Z5318 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2607,(R Z6150 u44 44),Z2607,Z2607⟩,Z3443⟩,⟨⟨(R u78 Z785 78),(R Z4994 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1828 4),Z5450,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,(R Z7029 u44 44),Z2753,Z2753⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4125,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1105,(R Z5139 u107 107),Z1105,Z1105⟩,⟨(R u48 Z2032 48),Z5657,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2944 121),Z7602,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4520 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R (R Z5257 u23 23) u87 87),Z1347,Z1347⟩,⟨Z2382,(R Z5774 u106 106),Z2382,Z2382⟩,⟨Z3243,(R (R (R Z7760 u30 30) u44 44) u94 94),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4923 u15 15) u23 23) u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1611 32),(R Z5354 u107 107),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2662,(R (R Z6495 u30 30) u94 94),Z2662,Z2662⟩,Z3564⟩,⟨⟨Z877,(R (R (R Z5012 u15 15) u106 106) u107 107),Z877,Z877⟩,⟨(R u53 Z1879 53),(R Z5473 u107 107),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R (R Z7238 u30 30) u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z4244 u23 23) u87 87) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1221,Z5170,Z1221,Z1221⟩,⟨(R Z2077 u112 112),Z5682,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2999,(R (R Z7650 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z450,(R (R Z4580 u106 106) u124 124),Z450,Z450⟩,⟨Z1389,(R (R (R Z5277 u23 23) u87 87) u107 107),Z1389,Z1389⟩,⟨Z2441,(R Z5803 u107 107),Z2441,Z2441⟩,⟨Z3317,(R (R Z7811 u44 44) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4942 u15 15) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1703 65),(R Z5381 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2713 u124 124),(R Z6682 u44 44),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3615⟩,⟨⟨(R Z938 u23 23),(R Z5031 u15 15),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1937,Z5501,Z1937,Z1937⟩,⟨(R u117 Z2846 117),(R Z7285 u44 44),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R Z5062 u23 23) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1975,Z5541,Z1975,Z1975⟩,⟨Z2906,(R (R Z7451 u30 30) u94 94),Z2906,Z2906⟩⟩,⟨⟨Z316,Z4340,Z316,Z316⟩,⟨(R u121 Z1274 121),(R (R (R Z5212 u23 23) u87 87) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R Z5712 u106 106),Z2207,Z2207⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7704 u64 64),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4679,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1447,(R (R Z5305 u23 23) u87 87),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5859,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,(R (R (R Z7845 u44 44) u46 46) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z749,(R Z4968 u15 15),Z749,Z749⟩,⟨Z1788,(R Z5421 u106 106),Z1788,Z1788⟩,⟨(R u117 Z2739 117),Z6983,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4068 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),Z5104,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2013,(R Z5563 u124 124),Z2013,Z2013⟩,⟨(R u121 Z2930 121),(R Z7561 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4491,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1330,(R (R Z5231 u23 23) u87 87),Z1330,Z1330⟩,⟨(R Z2320 u46 46),Z5745,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3198,(R (R (R Z7736 u30 30) u44 44) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z590 68),Z4732,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1554 32),Z5325,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2611,Z6226,Z2611,Z2611⟩,Z3481⟩,⟨⟨Z833,(R (R Z4999 u15 15) u124 124),Z833,Z833⟩,⟨(R u68 Z1848 68),(R Z5454 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),(R Z7077 u44 44),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4187,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,Z5147,Z1118,Z1118⟩,⟨(R u48 Z2039 48),Z5661,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2948 57),(R Z7624 u44 44),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4544 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1359,(R (R Z5264 u23 23) u87 87),Z1359,Z1359⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5779 u106 106),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3247,(R (R (R Z7767 u30 30) u64 64) u94 94),Z3247,Z3247⟩⟩,⟨⟨Z641,(R (R (R (R Z4928 u15 15) u23 23) u87 87) u107 107),Z641,Z641⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5362,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2668,(R Z6519 u46 46),Z2668,Z2668⟩,Z3570⟩,⟨⟨Z887,(R (R Z5017 u15 15) u106 106),Z887,Z887⟩,⟨(R u117 Z1900 117),(R (R Z5478 u107 107) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2789 117),Z7245,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4259,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1231 u87 87),(R Z5190 u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R Z2082 u112 112),Z5686,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3003 57),(R (R Z7678 u44 44) u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4588 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1393,(R (R (R (R Z5282 u23 23) u87 87) u107 107) u124 124),Z1393,Z1393⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z5813 u107 107),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3331,(R Z7822 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4949 u15 15) u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1723,Z5391,Z1723,Z1723⟩,⟨(R Z2718 u124 124),(R Z6792 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3621⟩,⟨⟨Z958,(R Z5035 u15 15),Z958,Z958⟩,⟨(R Z1949 u46 46),(R Z5507 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2881 u64 64),(R (R Z7391 u44 44) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R (R Z5067 u23 23) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,(R Z5547 u106 106),Z1984,Z1984⟩,⟨Z2910,(R Z7467 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z330 u87 87),Z4376,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1280 121),(R (R Z5217 u23 23) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2214 u44 44),(R Z5717 u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7718 u44 44),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4692,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1471 u30 30),(R (R Z5309 u23 23) u87 87),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2572,(R Z5866 u124 124),Z2572,Z2572⟩,Z3417⟩,⟨⟨Z753,(R Z4973 u15 15),Z753,Z753⟩,⟨(R Z1813 u107 107),Z5427,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2744 117),(R Z7005 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4092 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z5112 u124 124),Z1088,Z1088⟩,⟨Z2022,(R Z5574 u124 124),Z2022,Z2022⟩,⟨(R u121 Z2934 121),(R Z7584 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4504 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1337 u94 94),(R (R Z5247 u23 23) u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2326,(R (R Z5753 u106 106) u107 107),Z2326,Z2326⟩,⟨(R Z3208 u94 94),(R (R Z7745 u30 30) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z618,(R Z4909 u15 15),Z618,Z618⟩,⟨Z1591,(R Z5330 u106 106),Z1591,Z1591⟩,⟨Z2623,(R Z6330 u44 44),Z2623,Z2623⟩,Z3501⟩,⟨⟨(R u65 Z849 65),(R (R Z5003 u15 15) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),Z5462,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2761 53),(R Z7140 u44 44),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4196 u23 23) u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1126 u94 94),(R Z5155 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2053,(R (R Z5669 u106 106) u124 124),Z2053,Z2053⟩,⟨(R u57 Z2952 57),Z7637,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4549,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,(R (R (R (R Z5268 u23 23) u87 87) u106 106) u107 107),Z1368,Z1368⟩,⟨(R u48 Z2404 48),(R (R Z5786 u106 106) u124 124),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3260,(R (R Z7787 u44 44) u46 46),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4933 u15 15) u23 23) u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5367,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2678,(R (R (R Z6550 u30 30) u44 44) u94 94),Z2678,Z2678⟩,Z3589⟩,⟨⟨Z899,(R (R Z5021 u15 15) u107 107),Z899,Z899⟩,⟨(R u117 Z1909 117),Z5483,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R (R (R Z7253 u30 30) u46 46) u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3801⟩⟩,⟨⟨⟨(R Z249 u14 14),Z4284,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1235,(R (R Z5196 u23 23) u87 87),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z5697,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3013 57),(R (R Z7689 u30 30) u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z493,(R Z4608 u107 107),Z493,Z493⟩,⟨(R u32 Z1401 32),(R (R Z5287 u23 23) u87 87),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z5825 u124 124),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3351,(R (R Z7826 u44 44) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z735,(R Z4954 u15 15),Z735,Z735⟩,⟨Z1735,Z5395,Z1735,Z1735⟩,⟨(R u53 Z2725 53),(R (R (R Z6843 u30 30) u44 44) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3642⟩,⟨⟨(R Z968 u87 87),(R Z5045 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1955,Z5526,Z1955,Z1955⟩,⟨Z2892,Z7428,Z2892,Z2892⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R (R Z5054 u15 15) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,(R Z5532 u106 106),Z1965,Z1965⟩,⟨Z2899,(R Z7440 u46 46),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z263 78),Z4310,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1248 57),(R (R Z5204 u23 23) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R Z5702 u124 124),Z2145,Z2145⟩,⟨(R u121 Z3040 121),(R (R Z7695 u30 30) u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z522,Z4628,Z522,Z522⟩,⟨Z1422,(R (R Z5298 u23 23) u87 87),Z1422,Z1422⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z5834,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3359,(R Z7835 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z741,(R Z4960 u15 15),Z741,Z741⟩,⟨(R Z1762 u106 106),Z5407,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2731 53),(R Z6875 u44 44),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3886,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,Z5080,Z1023,Z1023⟩,⟨Z2001,(R Z5553 u107 107),Z2001,Z2001⟩,⟨(R u57 Z2920 57),(R (R Z7512 u30 30) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4412 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1310 u30 30),(R (R Z5223 u23 23) u87 87),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z5728,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z3158,(R Z7725 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z577 68),Z4717,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,Z5315,Z1487,Z1487⟩,⟨Z2585,Z6070,Z2585,Z2585⟩,Z3427⟩,⟨⟨Z758,(R Z4991 u15 15),Z758,Z758⟩,⟨Z1818,Z5446,Z1818,Z1818⟩,⟨(R u117 Z2750 117),(R Z7026 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4114 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1101 u30 30),(R Z5135 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2028,(R Z5653 u106 106),Z2028,Z2028⟩,⟨(R u121 Z2941 121),(R (R (R Z7593 u30 30) u46 46) u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z384,(R Z4513 u106 106),Z384,Z384⟩,⟨Z1342,(R (R Z5253 u23 23) u87 87),Z1342,Z1342⟩,⟨Z2345,(R Z5764 u106 106),Z2345,Z2345⟩,⟨(R Z3234 u64 64),(R (R Z7757 u30 30) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4920 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5339,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2649,(R (R Z6454 u30 30) u94 94),Z2649,Z2649⟩,Z3531⟩,⟨⟨Z869,(R (R Z5009 u15 15) u124 124),Z869,Z869⟩,⟨(R u68 Z1864 68),(R (R Z5470 u106 106) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2782 117),Z7221,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z4224 u23 23) u87 87),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u32 Z1196 32),Z5166,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2066,(R (R Z5677 u107 107) u124 124),Z2066,Z2066⟩,⟨(R u121 Z2977 121),(R (R (R Z7647 u30 30) u44 44) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4565 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),Z1377,Z1377⟩,⟨Z2413,(R (R Z5793 u107 107) u124 124),Z2413,Z2413⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7803 u44 44),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4938 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1694 65),(R Z5376 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2698,(R Z6672 u64 64),Z2698,Z2698⟩,Z3596⟩,⟨⟨Z914,(R (R Z5027 u15 15) u107 107),Z914,Z914⟩,⟨Z1919,Z5495,Z1919,Z1919⟩,⟨(R u117 Z2835 117),Z7262,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z5058 u23 23) u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1972,Z5538,Z1972,Z1972⟩,⟨Z2903,(R (R Z7447 u30 30) u94 94),Z2903,Z2903⟩⟩,⟨⟨Z277,(R Z4329 u106 106),Z277,Z277⟩,⟨(R u121 Z1268 121),(R (R Z5208 u23 23) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),Z5707,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3074 u64 64),(R Z7700 u44 44),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z541 u107 107),Z4644,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5302 u23 23) u87 87),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5854 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,(R Z7842 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z746,(R Z4964 u15 15),Z746,Z746⟩,⟨Z1770,(R Z5415 u124 124),Z1770,Z1770⟩,⟨(R u53 Z2736 53),(R Z6942 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4056 u15 15) u23 23) u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),Z5094,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2008,(R Z5558 u107 107),Z2008,Z2008⟩,⟨(R u57 Z2927 57),Z7555,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4476 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,(R (R Z5227 u23 23) u87 87),Z1317,Z1317⟩,⟨(R Z2316 u46 46),Z5739,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7730,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4727 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1498 u94 94),Z5319,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2608,Z6162,Z2608,Z2608⟩,Z3445⟩,⟨⟨(R u78 Z786 78),(R Z4996 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1831 4),(R Z5451 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2754 53),(R (R Z7030 u44 44) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4152 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1108,Z5144,Z1108,Z1108⟩,⟨Z2033,Z5658,Z2033,Z2033⟩,⟨(R u121 Z2945 121),(R Z7604 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4524,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1348,(R (R (R Z5259 u23 23) u87 87) u107 107),Z1348,Z1348⟩,⟨(R u78 Z2383 78),(R Z5775 u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3244,(R (R (R (R Z7762 u30 30) u44 44) u64 64) u94 94),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4925 u15 15) u23 23) u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1612 32),Z5355,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2665,(R Z6513 u44 44),Z2665,Z2665⟩,Z3566⟩,⟨⟨Z879,(R (R Z5013 u15 15) u106 106),Z879,Z879⟩,⟨(R u53 Z1885 53),(R Z5475 u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),Z7242,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4248 u23 23) u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1224,Z5171,Z1224,Z1224⟩,⟨(R Z2078 u112 112),Z5683,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3000 57),(R (R (R Z7651 u30 30) u64 64) u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z456,(R Z4583 u106 106),Z456,Z456⟩,⟨Z1390,(R (R (R Z5279 u23 23) u87 87) u107 107),Z1390,Z1390⟩,⟨Z2442,(R (R Z5804 u107 107) u124 124),Z2442,Z2442⟩,⟨Z3319,(R Z7819 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z696 78),(R Z4944 u15 15),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,(R Z5382 u107 107),Z1706,Z1706⟩,⟨(R Z2714 u124 124),(R (R Z6688 u44 44) u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3616⟩,⟨⟨(R Z940 u23 23),(R Z5032 u15 15),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1943,Z5502,Z1943,Z1943⟩,⟨Z2859,(R (R Z7286 u44 44) u64 64),Z2859,Z2859⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5063 u23 23) u87 87) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1976,(R (R Z5542 u106 106) u107 107),Z1976,Z1976⟩,⟨Z2907,(R (R (R Z7452 u30 30) u64 64) u94 94),Z2907,Z2907⟩⟩,⟨⟨Z322,Z4352,Z322,Z322⟩,⟨(R u121 Z1276 121),(R (R (R Z5213 u23 23) u87 87) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u44 44),(R Z5713 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7708 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z546,Z4680,Z546,Z546⟩,⟨Z1464,(R (R Z5306 u23 23) u87 87),Z1464,Z1464⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5860 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,(R (R Z7847 u44 44) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z750,(R (R Z4969 u15 15) u106 106),Z750,Z750⟩,⟨Z1790,(R Z5422 u107 107),Z1790,Z1790⟩,⟨(R u117 Z2740 117),(R (R (R Z6996 u30 30) u44 44) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4076 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5105 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2014,Z5564,Z2014,Z2014⟩,⟨(R u121 Z2931 121),(R (R Z7563 u46 46) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4496,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1334,Z1334⟩,⟨Z2321,Z5748,Z2321,Z2321⟩,⟨Z3205,(R (R Z7738 u30 30) u94 94),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4904 u15 15) u23 23) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1557 32),Z5326,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2613,(R (R Z6254 u30 30) u94 94),Z2613,Z2613⟩,Z3488⟩,⟨⟨(R u65 Z840 65),(R Z5000 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R Z5455 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),(R Z7081 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4188,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,(R (R Z5148 u106 106) u107 107),Z1121,Z1121⟩,⟨(R u48 Z2044 48),(R Z5664 u106 106),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2949 57),(R Z7625 u44 44),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4545,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,(R (R (R Z5265 u23 23) u87 87) u124 124),Z1361,Z1361⟩,⟨Z2401,(R (R Z5780 u106 106) u124 124),Z2401,Z2401⟩,⟨Z3256,(R (R (R Z7768 u30 30) u64 64) u94 94),Z3256,Z3256⟩⟩,⟨⟨Z644,(R (R (R Z4929 u15 15) u23 23) u87 87),Z644,Z644⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5363 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2671,(R (R Z6538 u30 30) u94 94),Z2671,Z2671⟩,Z3572⟩,⟨⟨Z892,(R (R (R Z5018 u15 15) u106 106) u124 124),Z892,Z892⟩,⟨(R u117 Z1903 117),(R Z5479 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),(R Z7247 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4268,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5191 u124 124),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨(R u57 Z3010 57),(R Z7679 u44 44),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4592 u107 107),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1394,(R (R (R Z5283 u23 23) u87 87) u107 107),Z1394,Z1394⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z5814 u107 107) u124 124),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3337,(R (R Z7823 u44 44) u46 46),Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4950 u15 15),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1726,Z5392,Z1726,Z1726⟩,⟨(R u53 Z2721 53),(R (R Z6819 u30 30) u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3633⟩,⟨⟨(R Z964 u87 87),(R Z5042 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1951,Z5521,Z1951,Z1951⟩,⟨(R Z2883 u64 64),(R Z7419 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5070 u23 23) u87 87) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1986,(R (R Z5548 u106 106) u124 124),Z1986,Z1986⟩,⟨Z2911,(R Z7478 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R Z333 u87 87),Z4380,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1288,(R (R Z5218 u23 23) u87 87),Z1288,Z1288⟩,⟨Z2215,(R Z5720 u107 107),Z2215,Z2215⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7719 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4696,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1472 u30 30),(R (R (R Z5310 u23 23) u87 87) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2573,Z5868,Z2573,Z2573⟩,Z3420⟩,⟨⟨Z754,(R Z4975 u15 15),Z754,Z754⟩,⟨Z1814,Z5429,Z1814,Z1814⟩,⟨(R u117 Z2745 117),(R Z7018 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4098 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1097 u30 30),Z5114,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2024,Z5576,Z2024,Z2024⟩,⟨(R u121 Z2936 121),Z7585,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4509,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,(R (R (R Z5248 u23 23) u87 87) u106 106),Z1338,Z1338⟩,⟨Z2334,(R (R Z5757 u106 106) u107 107),Z2334,Z2334⟩,⟨(R Z3209 u94 94),(R (R (R Z7747 u30 30) u64 64) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z619,(R Z4910 u15 15),Z619,Z619⟩,⟨Z1592,(R Z5331 u107 107),Z1592,Z1592⟩,⟨Z2634,(R Z6348 u64 64),Z2634,Z2634⟩,Z3503⟩,⟨⟨(R u65 Z851 65),(R Z5004 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),Z5463,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),(R Z7141 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4200 u23 23) u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1127 u94 94),(R Z5157 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2057,(R Z5670 u106 106),Z2057,Z2057⟩,⟨(R u57 Z2953 57),(R Z7638 u44 44),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4551,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R (R (R Z5269 u23 23) u87 87) u106 106),Z1372,Z1372⟩,⟨(R u48 Z2406 48),(R (R Z5787 u106 106) u124 124),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3261,(R Z7788 u44 44),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R (R Z4934 u15 15) u23 23) u87 87) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1663 1),(R Z5370 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,(R (R Z6562 u30 30) u94 94),Z2680,Z2680⟩,Z3591⟩,⟨⟨Z901,(R (R Z5023 u15 15) u107 107),Z901,Z901⟩,⟨(R u117 Z1911 117),Z5484,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),(R (R (R Z7256 u30 30) u64 64) u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3803⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4289,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5197 u23 23) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),Z5698,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3014 57),(R (R Z7691 u30 30) u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z503,(R (R Z4612 u107 107) u124 124),Z503,Z503⟩,⟨(R u32 Z1406 32),(R (R Z5288 u23 23) u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u48 Z2463 48),Z5827,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3352,(R Z7827 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z736,(R Z4955 u15 15),Z736,Z736⟩,⟨Z1744,Z5396,Z1744,Z1744⟩,⟨(R u53 Z2726 53),(R (R Z6845 u30 30) u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3644⟩,⟨⟨(R Z969 u87 87),(R (R Z5048 u15 15) u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1959,Z5528,Z1959,Z1959⟩,⟨Z2893,(R Z7429 u44 44),Z2893,Z2893⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27286 ok27286)
