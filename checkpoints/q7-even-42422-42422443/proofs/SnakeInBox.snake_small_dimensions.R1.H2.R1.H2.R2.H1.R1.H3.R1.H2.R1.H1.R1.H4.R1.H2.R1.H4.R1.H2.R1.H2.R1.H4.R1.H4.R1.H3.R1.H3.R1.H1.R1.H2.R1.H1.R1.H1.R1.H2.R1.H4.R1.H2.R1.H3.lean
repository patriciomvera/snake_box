import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s35771 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 14765260832) (lf 90117)) (node (lf 1035923583082487942) (lf 1135043454465704056) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707854109071898132620) (lf 1117004865827602486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 6124958620587021942796) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 138546786828293) (lf 14899937368) (lf 1138699)) (node (lf 1450033) (lf 963882476215304220) (lf 1450033) (lf 1450033)) (node (lf 14832836757) (lf 9298122895628379537484) (lf 14832836757) (lf 14832836757)) (node (lf 8121147495) (lf 999880490666328078) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 927840488210939956) (lf 10134659219) (lf 10134659219)) (node (lf 1414163272303001642) (lf 918836583665713182) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 136904298930329) (lf 1022407284896333838) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293449) (lf 7969714097152671875092) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 1117004865827602437) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 9150503890549486485550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 1022425978070679588) (lf 16040911047) (lf 16040911047)) (node (lf 3227961) (lf 122060555862038) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1204359) (lf 3449251) (lf 6936768496512700645414) (lf 1204359)) (node (lf 12416589993) (lf 125351036698652) (lf 12416589993) (lf 12416589993)) (node (lf 122609439695047) (lf 1035953265466703926) (lf 122609439695047) (lf 122609439695047)) (node (lf 1712305) (lf 82472767504396) (lf 1712305) (lf 1712305))) (node (node (lf 5167620109) (lf 117653515780103) (lf 5167620109) (lf 5167620109)) (node (lf 12550824083) (lf 1035945568885194780) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788998) (lf 9298185947122674466894) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2039929) (lf 7231817309306648477710) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190675) (lf 112159112134710) (lf 99516071190675) (lf 99516071190675)) (node (lf 68723570860085) (lf 963883575726948382) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621446862) (lf 1022435872601735188) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3277077) (lf 990899680093700116) (lf 3277077) (lf 3277077))) (node (node (lf 18144022421519) (lf 1135020364117164037) (lf 18144022421519) (lf 18144022421519)) (node (lf 5436416069) (lf 918833285130797108) (lf 5436416069) (lf 5436416069)) (node (lf 2040009) (lf 1022418282294476848) (lf 2040009) (lf 2040009)) (node (lf 3162439) (lf 90170288537626) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 3473791) (lf 103365904662576) (lf 1351813)) (node (lf 3288637453) (lf 1144009971319816220) (lf 3288637453) (lf 3288637453)) (node (lf 12396644407632502259728) (lf 9298077849736501100602) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007251) (lf 990879888347234316) (lf 2007251) (lf 2007251))) (node (node (lf 927820697673220230) (lf 810743599364210734) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916265447573) (lf 1135043453861691420) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 9372063005305799114848) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089211) (lf 7674638246268285353998) (lf 2089211) (lf 2089211))) (node (node (lf 2214797335) (lf 138547525812278) (lf 2214797335) (lf 2214797335)) (node (lf 17114292399) (lf 1144037459110920222) (lf 17114292399) (lf 17114292399)) (node (lf 123710025113761) (lf 16845553686) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490079) (lf 84672461881366) (lf 3490079) (lf 3490079))) (node (node (lf 15100813457) (lf 1135024762902249558) (lf 15100813457) (lf 15100813457)) (node (lf 647243) (lf 8412634130898297126964) (lf 647243) (lf 647243)) (node (lf 2056429) (lf 16845832248) (lf 2056429) (lf 2056429)) (node (lf 3408215) (lf 114359544709146) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1106053) (lf 102263641554972) (lf 107764756545596) (lf 1106053)) (node (lf 11142328842871013425166) (lf 123151745204252) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728595) (lf 9150611983537613340730) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 999902480764993548) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715087) (lf 1116988373152940037) (lf 10805715087) (lf 10805715087)) (node (lf 66524279136309) (lf 918833285130780702) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601495359512) (lf 1022408384273760268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 210015244697710) (lf 14899331086) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12416458905) (lf 1116994970222804997) (lf 12416458905) (lf 12416458905)) (node (lf 13624729795) (lf 837765192095285294) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 1022418281220735008) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 999895884366217238) (lf 3457327) (lf 3457327))) (node (node (lf 125906229436579) (lf 1117018060839911524) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531337228) (lf 9150620987438333214772) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 893029) (lf 1022435876628267088) (lf 893029) (lf 893029)) (node (lf 3375457) (lf 6936804522011184791584) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 91270471270436) (lf 548871)) (node (lf 3288670247) (lf 1144050653854679160) (lf 3288670247) (lf 3288670247)) (node (lf 12322920481182758551622) (lf 1117005965339246646) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1958063) (lf 5682263784414951669772) (lf 1958063) (lf 1958063))) (node (node (lf 9597722763) (lf 139646903238684) (lf 9597722763) (lf 9597722763)) (node (lf 1450159) (lf 1117004865827602460) (lf 1450159) (lf 1450159)) (node (lf 14832672917) (lf 9371954907919625748556) (lf 14832672917) (lf 14832672917)) (node (lf 8523800663) (lf 6789077437138304417806) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 1026919680013271092) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 1026922976333217822) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 23220273178) (lf 1022425976594284558) (lf 23220273178) (lf 23220273178)) (node (lf 3244301) (lf 6789140490831622602772) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025429) (lf 1135019265344110668) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393151171) (lf 9150548926545760272430) (lf 118211393151171) (lf 118211393151171)) (node (lf 15503777959) (lf 15235055652) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 6125039693076896153626) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3219847) (lf 990895283255083046) (lf 1597579)) (node (lf 385067) (lf 139646432690204) (lf 385067) (lf 385067)) (node (lf 131406606491791) (lf 1117019159478976566) (lf 131406606491791) (lf 131406606491791)) (node (lf 958547) (lf 6789095450437302304780) (lf 958547) (lf 958547))) (node (node (lf 918813498284261508) (lf 125353386082334) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286613) (lf 1026943867054456860) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 9150593984532266614870) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466033208) (lf 84671925010446) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 810731505810817156) (lf 117656670355510) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094074909) (lf 1135020364117164062) (lf 4094074909) (lf 4094074909)) (node (lf 1144037465621446862) (lf 16845537300) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211543) (lf 118757188632596) (lf 3211543) (lf 3211543))) (node (node (lf 1288046537603203086) (lf 1144027564110495822) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 14027399367) (lf 1135006070465806388) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 1022431476434206768) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 999895884634652698) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 9060139013) (lf 114361021104176) (lf 188423)) (node (lf 4093943821) (lf 927840484519739420) (lf 4093943821) (lf 4093943821)) (node (lf 114912858316945) (lf 9150512904345811009594) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023635) (lf 6789140486433576091660) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 837765197128482862) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 95661135872030) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 9298276031209849946212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585663037500) (lf 101164599672846) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825410069) (lf 918836587491065914) (lf 3825410069) (lf 3825410069)) (node (lf 1548449) (lf 1144039658134208542) (lf 1548449) (lf 1548449)) (node (lf 123709622460577) (lf 1022413882771505178) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244321) (lf 7305631311597431685142) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 1026943869269082208) (lf 11476967587) (lf 11476967587)) (node (lf 13758980291) (lf 7896134304032744914996) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 124809335242812) (lf 2056431) (lf 2056431)) (node (lf 3178841) (lf 14899429402) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646727) (lf 113258757996572) (lf 990910677894496316) (lf 1646727)) (node (lf 97318524510351) (lf 138546787041308) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761491) (lf 9298194943326812946490) (lf 1761491) (lf 1761491)) (node (lf 16980582645) (lf 990900779068473356) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879456909) (lf 1135002772535476270) (lf 11879456909) (lf 11879456909)) (node (lf 11511025036863824265240) (lf 1135006070465789982) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16711885015) (lf 1022425976460066828) (lf 16711885015) (lf 16711885015)) (node (lf 17114783967) (lf 7969669061156398088212) (lf 17114783967) (lf 17114783967))) (node (node (lf 1269787) (lf 1135009369605242938) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1135002771930923054) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382426148) (lf 1022435873407041568) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260721) (lf 101165136543766) (lf 3260721) (lf 3260721))) (node (node (lf 1026919682161262724) (lf 1144039658134208517) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121509793849485) (lf 9372062981116543303732) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941733) (lf 16846028880) (lf 1941733) (lf 1941733)) (node (lf 3375461) (lf 7969840204539308245024) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 990895283120865316) (lf 286739)) (node (lf 3825606697) (lf 95660598870044) (lf 3825606697) (lf 3825606697)) (node (lf 122609573945547) (lf 1035945568885194806) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718415) (lf 990873291277369356) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403045515) (lf 98965106622494) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 1008919572671741980) (lf 1466419) (lf 1466419)) (node (lf 990910679371776148) (lf 9150621000632472748108) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986667575) (lf 990874390923231246) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1116991672560844852) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 1144016568389681182) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 15234875406) (lf 16980386013) (lf 16980386013)) (node (lf 3211535) (lf 91269397528596) (lf 3211535) (lf 3211535))) (node (node (lf 33537319477261) (lf 963883579015348302) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486430125394151096454) (lf 9298185929530488422446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040039) (lf 1022420480646676518) (lf 2040039) (lf 2040039)) (node (lf 3522875) (lf 7231844337501482516506) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 118758396592166) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 918829986595848220) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297806) (lf 1144050653250650166) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974899) (lf 999883789067042828) (lf 974899) (lf 974899))) (node (node (lf 25840603766799) (lf 136347495153669) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 1144037459110920220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 9298276023513268551766) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130745) (lf 7674566188674247294990) (lf 16712130745) (lf 16712130745))) (node (node (lf 84023517438318590189256710) (lf 125353251864630) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107381) (lf 1035945568885194782) (lf 12685107381) (lf 12685107381)) (node (lf 193520556769360) (lf 1022418280549646358) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326231) (lf 6051225692985136201750) (lf 3326231) (lf 3326231))) (node (node (lf 53328528793629) (lf 1026938371710943318) (lf 53328528793629) (lf 53328528793629)) (node (lf 14564270277) (lf 7896044232040197341236) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 15235153968) (lf 909387) (lf 909387)) (node (lf 3490125) (lf 101165404979226) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 95666571690012) (lf 14899609648) (lf 1237127)) (node (lf 11068532865974057385996) (lf 1035926877187244060) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 123709085573265) (lf 9150548933142830039098) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056371) (lf 90169349013516) (lf 2056371) (lf 2056371))) (node (node (lf 5435957263) (lf 918829990555516974) (lf 5435957263) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 963865983540641822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 9372081023002843512934) (lf 1777753) (lf 1777753)) (node (lf 139104664395965) (lf 107761669537806) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5973155865) (lf 963872580610506757) (lf 5973155865) (lf 5973155865)) (node (lf 12685090993) (lf 1144050653250650142) (lf 12685090993) (lf 12685090993)) (node (lf 1013431976714698912) (lf 124809334964250) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260711) (lf 999887088273063958) (lf 3260711) (lf 3260711))) (node (node (lf 12013887651) (lf 1117015861950873696) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 9298122882434240004148) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859755) (lf 15235317828) (lf 1859755) (lf 1859755)) (node (lf 3342681) (lf 90170691190816) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646725) (lf 123154362794012) (lf 14899707964) (lf 1646725)) (node (lf 11879702671) (lf 963872580610506780) (lf 11879702671) (lf 11879702671)) (node (lf 14430134419) (lf 7896134317226884448332) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 118756651761676) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027202705) (lf 98964972421172) (lf 14027202705) (lf 14027202705)) (node (lf 12416622761) (lf 113254932594718) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043081) (lf 138003474382860) (lf 136903762043081) (lf 136903762043081)) (node (lf 3416479) (lf 6125012668180596998164) (lf 3416479) (lf 3416479))) (node (node (lf 3959676955) (lf 1144016568994218042) (lf 3959676955) (lf 3959676955)) (node (lf 13758931139) (lf 7896044228741662457902) (lf 13758931139) (lf 13758931139)) (node (lf 15906676901) (lf 15235022880) (lf 15906676901) (lf 15906676901)) (node (lf 3473717) (lf 107762206408726) (lf 3473717) (lf 3473717))) (node (node (lf 56628540153895) (lf 1117019160351539302) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301325) (lf 963872580610506806) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 16846094424) (lf 15906676941) (lf 15906676941)) (node (lf 3539301) (lf 107762877497376) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 114360215797796) (lf 1204357)) (node (lf 1384615) (lf 112155286552604) (lf 1384615) (lf 1384615)) (node (lf 114912858267791) (lf 1026943867054456886) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040730801) (lf 5903633720499123699724) (lf 16040730801) (lf 16040730801))) (node (node (lf 13624369291) (lf 112159112134686) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 1135020364117164060) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269854576788) (lf 9372081008709192351820) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17114783975) (lf 6051225688587089690638) (lf 17114783975) (lf 17114783975))) (node (node (lf 83417800140907063963435012) (lf 1144013270325116980) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224218816401005428890) (lf 1035940071326973982) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025162959) (lf 1022407285298987028) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326223) (lf 101165002326036) (lf 3326223) (lf 3326223))) (node (node (lf 10478020865789331144716) (lf 1035941170838618117) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1646665) (lf 9298276001523035996206) (lf 1646665) (lf 1646665)) (node (lf 16711999657) (lf 138003608813606) (lf 16711999657) (lf 16711999657)) (node (lf 3227973) (lf 999887088541499418) (lf 3227973) (lf 3227973)))) (node (node (node (lf 303109) (lf 3359103) (lf 6936804530807277813808) (lf 303109)) (node (lf 837765199679471754) (lf 1026916379263352860) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412365) (lf 8265060181606887161914) (lf 53331750412365) (lf 53331750412365)) (node (lf 13651122103079349665842) (lf 6493974566855176880140) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81605370723237347941498886) (lf 138547525812254) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973740181) (lf 1144039658134208540) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631447) (lf 9150612004428334268512) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641107641) (lf 87970459942926) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117657945956486) (lf 136348368306230) (lf 117657945956486) (lf 117657945956486)) (node (lf 138551150198964) (lf 1026943867054456862) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025212113) (lf 124809469149206) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473693) (lf 7305604289999667413014) (lf 3473693) (lf 3473693))) (node (node (lf 87046200935750735069642768) (lf 1117010364258517078) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1777865) (lf 9297996781644673400884) (lf 1777865) (lf 1777865)) (node (lf 614443) (lf 1022435875017654328) (lf 614443) (lf 614443)) (node (lf 3490127) (lf 999902481704517658) (lf 3490127) (lf 3490127)))) (node (node (node (lf 335889) (lf 9060139036) (lf 999917876880801848) (lf 335889)) (node (lf 26941189316623) (lf 102258474139676) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 9150593969139103825978) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056518695862450) (lf 990893082486964236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 1026916381478387758) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968695318) (lf 1135002771930857502) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 66526426882073) (lf 1022399588180606988) (lf 66526426882073) (lf 66526426882073)) (node (lf 1139548160517701820) (lf 999917874062229518) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14563877015) (lf 1026922976333217797) (lf 14563877015) (lf 14563877015)) (node (lf 1597507) (lf 8486313017503677579310) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 1022407286104293408) (lf 843875) (lf 843875)) (node (lf 3506477) (lf 90170020102166) (lf 3506477) (lf 3506477))) (node (node (lf 3557105701) (lf 1144037459715145824) (lf 3557105701) (lf 3557105701)) (node (lf 12249124497688531386436) (lf 9371954894725486215220) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023323630321834) (lf 124809469542470) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473755) (lf 7674638256163890004000) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1384601) (lf 126452897726492) (lf 14899789894) (lf 1384601)) (node (lf 11745452175) (lf 1116994970222805020) (lf 11745452175) (lf 11745452175)) (node (lf 14832787605) (lf 8265105227498765598796) (lf 14832787605) (lf 14832787605)) (node (lf 16443547829) (lf 5534689832924518449166) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 837768495797583924) (lf 1812111379) (lf 1812111379)) (node (lf 16711622825) (lf 126450682740766) (lf 16711622825) (lf 16711622825)) (node (lf 15101272217) (lf 675618016075104270) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 84672327663636) (lf 3178761) (lf 3178761))) (node (node (lf 12483518610) (lf 1026932874152804428) (lf 12483518610) (lf 12483518610)) (node (lf 8412634141899923931268) (lf 9297996778346138517550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1022418281489170468) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 990906277297782806) (lf 3473719) (lf 3473719))) (node (node (lf 127005338427555) (lf 1144040757645852677) (lf 127005338427555) (lf 127005338427555)) (node (lf 130305886822541) (lf 1135009369000722486) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 1859806) (lf 7449927759) (lf 7449927759)) (node (lf 3457383) (lf 114359947362336) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 14899478560) (lf 155653)) (node (lf 1035923583015338118) (lf 1135043454599921784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 1135019264605519926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958119) (lf 6493893502061884063756) (lf 1958119) (lf 1958119))) (node (node (lf 1006739467) (lf 138547391594524) (lf 1818844) (lf 1006739467)) (node (lf 1369121227842846736) (lf 1008918473160097820) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14564237461) (lf 9371909871923351961676) (lf 14564237461) (lf 14564237461)) (node (lf 8121147479) (lf 81373390077966) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 963869285364187188) (lf 10403094675) (lf 10403094675)) (node (lf 1414163272303001626) (lf 927843783054671902) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 9150593986187843141784) (lf 1022408384407977998) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3326217) (lf 990879888884105236) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 1117004866700378188) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821732469624815622) (lf 9298077843139431333934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1022431475628900388) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 14765178902) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335431) (lf 3473785) (lf 96768163708966) (lf 1335431)) (node (lf 1450153) (lf 126450682544156) (lf 1450153) (lf 1450153)) (node (lf 122609439694991) (lf 1117018059967332406) (lf 122609439694991) (lf 122609439694991)) (node (lf 130857723101360) (lf 5903651734897633214476) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 81000833945388945089052676) (lf 117656804573214) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837768498751226002) (lf 1117010363385823260) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12618104419557713788950) (lf 9298194954321929224270) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528305946681) (lf 7305604285601620901902) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10268876947) (lf 112159246352438) (lf 10268876947) (lf 10268876947)) (node (lf 4094124061) (lf 1026933971449659422) (lf 4094124061) (lf 4094124061)) (node (lf 123160269340878) (lf 124809334915092) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293461) (lf 107762072190996) (lf 3293461) (lf 3293461))) (node (node (lf 17044242358287) (lf 1135020364721520718) (lf 17044242358287) (lf 17044242358287)) (node (lf 5973286981) (lf 1026919677798301748) (lf 5973286981) (lf 5973286981)) (node (lf 2039977) (lf 1022420481317765168) (lf 2039977) (lf 2039977)) (node (lf 3211591) (lf 990883187821690906) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 3506559) (lf 107763951239216) (lf 1613957)) (node (lf 4094042125) (lf 98959670804508) (lf 4094042125) (lf 4094042125)) (node (lf 12396644407632368042000) (lf 9371864826031473524794) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007219) (lf 999887087601975308) (lf 2007219) (lf 2007219))) (node (node (lf 7600842263877932630150) (lf 95666437537838) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 1144050653250650140) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 9372081019704308629600) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 7969786151448175050766) (lf 2056379) (lf 2056379))) (node (node (lf 3825410071) (lf 139646903238710) (lf 3825410071) (lf 3825410071)) (node (lf 17047175342) (lf 1035953265466703902) (lf 17047175342) (lf 17047175342)) (node (lf 123709890961617) (lf 1022405086678351898) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522847) (lf 6493974572352735019030) (lf 3522847) (lf 3522847))) (node (node (lf 123156108083344) (lf 1144031962022789206) (lf 123156108083344) (lf 123156108083344)) (node (lf 614467) (lf 8486421107193269551156) (lf 614467) (lf 614467)) (node (lf 1941707) (lf 1022424880169648188) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 118757591285786) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187975) (lf 112155286536197) (lf 990900782289698876) (lf 1187975)) (node (lf 11142328842320922066958) (lf 125351036895260) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 712787) (lf 9298185936127558189114) (lf 712787) (lf 712787)) (node (lf 8389566565) (lf 103363488743436) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456911) (lf 1116988374025961518) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136297) (lf 1008905279020367902) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900407449987383320) (lf 1022413881831981068) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 25636626550) (lf 5682272796012252938260) (lf 25636626550) (lf 25636626550))) (node (node (lf 14563942553) (lf 1116994971095728186) (lf 14563942553) (lf 14563942553)) (node (lf 14161600707) (lf 918829986595913774) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1022420480244023328) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 96767089967126) (lf 3522863) (lf 3522863))) (node (node (lf 810740302977712260) (lf 1135032458745249797) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301387) (lf 9298194940028278063156) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501005) (lf 124809335406672) (lf 8389501005) (lf 8389501005)) (node (lf 3408225) (lf 7969822190140798730272) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 96768029491236) (lf 155659)) (node (lf 3825541159) (lf 1144052852273938437) (lf 3825541159) (lf 3825541159)) (node (lf 12322920481182758551566) (lf 1135020364117164086) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718439) (lf 5903624713299868942348) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403029131) (lf 139647037456412) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 1135019264605519900) (lf 11879702673) (lf 11879702673)) (node (lf 16443482261) (lf 8486529206778466173004) (lf 16443482261) (lf 16443482261)) (node (lf 8523800631) (lf 7231799294908138962958) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1026919680147488820) (lf 12013723795) (lf 12013723795)) (node (lf 12685107371) (lf 1035930175722176542) (lf 12685107371) (lf 12685107371)) (node (lf 190221015138330) (lf 1022431474152505358) (lf 190221015138330) (lf 190221015138330)) (node (lf 3260685) (lf 6936714443421567451156) (lf 3260685) (lf 3260685))) (node (node (lf 33537051025421) (lf 1144026464464650316) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023044291) (lf 9298122879135705120814) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 16845668388) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 6493974574551758274586) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3375485) (lf 103365233573926) (lf 1335443)) (node (lf 483371) (lf 810743593928343580) (lf 483371) (lf 483371)) (node (lf 8781650092566125297862) (lf 1135033558256894006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 6936669403027247153164) (lf 958515) (lf 958515))) (node (node (lf 112159649513604) (lf 126450682544133) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339638464533) (lf 1035951066443415580) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 9298167937122211463254) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693419988264353848) (lf 6493974567954688507918) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1237015) (lf 117656804573238) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 1144027563506122782) (lf 8389107765) (lf 8389107765)) (node (lf 139652943757518) (lf 1022401787874983958) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227927) (lf 14765162516) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 1008923970718318597) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 1144013269854765108) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 1022435874480783408) (lf 893003) (lf 893003)) (node (lf 3375437) (lf 96767358402586) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 138547525812229) (lf 118759067680816) (lf 319495)) (node (lf 7315365901) (lf 963869282075574300) (lf 7315365901) (lf 7315365901)) (node (lf 123709085573321) (lf 9298086856935755857978) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 6936714439023520940044) (lf 2023603) (lf 2023603))) (node (node (lf 1140973581) (lf 837765192095219719) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 837765192095219742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 9372063007504822370404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208915598835772) (lf 990895281644470286) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 5972893717) (lf 918836587625283642) (lf 5972893717) (lf 5972893717)) (node (lf 1515697) (lf 1117019159478976542) (lf 1515697) (lf 1515697)) (node (lf 1013431976714764496) (lf 1022418280818081818) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277089) (lf 7674566193072293806102) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 1026943869403299936) (lf 12013838499) (lf 12013838499)) (node (lf 13758980235) (lf 9298086853637220974644) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 138003474776124) (lf 1958091) (lf 1958091)) (node (lf 3211609) (lf 6125057710773940551712) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1187973) (lf 117656670355484) (lf 118759872987196) (lf 1187973)) (node (lf 11879702695) (lf 139646432886812) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 9371981919621785370682) (lf 1728707) (lf 1728707)) (node (lf 16712114405) (lf 108861046964236) (lf 16712114405) (lf 16712114405))) (node (node (lf 14026940557) (lf 1135002772669693998) (lf 14026940557) (lf 14026940557)) (node (lf 94300641405253634983526424) (lf 1144013269854748702) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564384921) (lf 1022431474018287628) (lf 14564384921) (lf 14564384921)) (node (lf 17114718431) (lf 999881590580625428) (lf 17114718431) (lf 17114718431))) (node (node (lf 32437673631771) (lf 1135009369739460666) (lf 32437673631771) (lf 32437673631771)) (node (lf 55530505183301) (lf 1144009971319881774) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134568224772871192612) (lf 124809335013408) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3309873) (lf 990895282181341206) (lf 3309873) (lf 3309873))) (node (node (lf 1026919682362613892) (lf 1144039658604183652) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 121510062301381) (lf 9372080995515052818484) (lf 121510062301381) (lf 121510062301381)) (node (lf 2072813) (lf 124809335472216) (lf 2072813) (lf 2072813)) (node (lf 3424613) (lf 990895282852429856) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3473779) (lf 999902482375606308) (lf 548883)) (node (lf 11342766245) (lf 98959536406556) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300559) (lf 1117010363385823286) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 999880490532110348) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 9060139038) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 1026933971449659420) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854691476) (lf 9298194953222417596492) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114800375) (lf 999881590177972238) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 1135006070465789957) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824107) (lf 927853678659469342) (lf 12550824107) (lf 12550824107)) (node (lf 139103322218701) (lf 16845488142) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244303) (lf 96766955749396) (lf 3244303) (lf 3244303))) (node (node (lf 33537050976269) (lf 1008919575154917454) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 9371972905825460846638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892553) (lf 1022425978204897318) (lf 1892553) (lf 1892553)) (node (lf 3350935) (lf 7674566195271317061658) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3473789) (lf 122060555993126) (lf 1089541)) (node (lf 11745452171) (lf 927837185984806940) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125265038) (lf 1144052852273938486) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811091) (lf 84671790792716) (lf 811091) (lf 811091))) (node (node (lf 43433863667727) (lf 136348502523934) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 1035953265466703900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 9372062999808240975958) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 7969714093854136991758) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84023517546404981246148614) (lf 126450682740741) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091067) (lf 1117010363385823262) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769312) (lf 1022420479572934678) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244315) (lf 6493947550754970746902) (lf 3244315) (lf 3244315))) (node (node (lf 53328528793617) (lf 1035945568885194757) (lf 53328528793617) (lf 53328528793617)) (node (lf 1646789) (lf 8412553066105004310580) (lf 1646789) (lf 1646789)) (node (lf 909355) (lf 16845766704) (lf 909355) (lf 909355)) (node (lf 3359055) (lf 7305757414586021543962) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1368199) (lf 98964972404764) (lf 7231970454783723536440) (lf 1368199)) (node (lf 11068532865973654683660) (lf 1116991671687872540) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 14027448465) (lf 9298122885732774887482) (lf 14027448465) (lf 14027448465)) (node (lf 1859795) (lf 91268860657676) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 927837189810274350) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424645268) (lf 1008901980485435422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 9372081032898448162936) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548161054703836) (lf 108861181181966) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10268893333) (lf 963872583899070522) (lf 10268893333) (lf 10268893333)) (node (lf 12685025441) (lf 1144052852273938462) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976446263456) (lf 138003608715290) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375405) (lf 87970996813846) (lf 3375405) (lf 3375405))) (node (node (lf 8338730055520019054755) (lf 1135030259721961477) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 9371909858729212428340) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 16845930564) (lf 2056395) (lf 2056395)) (node (lf 3359067) (lf 7969741125347505913888) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253521) (lf 125351036682245) (lf 14765555780) (lf 1253521)) (node (lf 16040468655) (lf 1008908577555300380) (lf 16040468655) (lf 16040468655)) (node (lf 14832836819) (lf 9150512914241415659596) (lf 14832836819) (lf 14832836819)) (node (lf 2072821) (lf 122060555780108) (lf 2072821) (lf 2072821))) (node (node (lf 7674638256168252850316) (lf 98965106638900) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 117653515976734) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043033) (lf 124809469067276) (lf 136903762043033) (lf 136903762043033)) (node (lf 3514795) (lf 6936669407425293664276) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 927853682484691020) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369543875) (lf 8264979110216524578862) (lf 15369543875) (lf 15369543875)) (node (lf 16443547813) (lf 16845635616) (lf 16443547813) (lf 16443547813)) (node (lf 3522869) (lf 990900779739562006) (lf 3522869) (lf 3522869))) (node (node (lf 30239724199971) (lf 1135033558256893957) (lf 30239724199971) (lf 30239724199971)) (node (lf 130306155323533) (lf 1008908577555300406) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 15235530972) (lf 16980484301) (lf 16980484301)) (node (lf 3359079) (lf 7969885240535582031904) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 118758262374436) (lf 1335429)) (node (lf 11879653541) (lf 113254932398108) (lf 11879653541) (lf 11879653541)) (node (lf 131406606508239) (lf 1117015860944044086) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941713) (lf 6124994649384040972300) (lf 1941713) (lf 1941713))) (node (node (lf 7453250302387237781643) (lf 112159246352414) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 1144027563506122780) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 9298122896727891165262) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 6493947546356924235790) (lf 17114783959) (lf 17114783959))) (node (node (lf 10182728842672787832836) (lf 1144013270459334708) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548349) (lf 1117004865827602462) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 1022418280415428628) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178773) (lf 990895282047123476) (lf 3178773) (lf 3178773))) (node (node (lf 10478020867438799912972) (lf 1035941173053407310) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4899528773) (lf 9372062977818008420398) (lf 4899528773) (lf 4899528773)) (node (lf 2040037) (lf 11140882470) (lf 2040037) (lf 2040037)) (node (lf 3260741) (lf 87971265249306) (lf 3260741) (lf 3260741)))) (node (node (node (lf 565253) (lf 3383707) (lf 101166881374256) (lf 565253)) (node (lf 3288686605) (lf 1035923578652311580) (lf 3288686605) (lf 3288686605)) (node (lf 53331750412305) (lf 8412634134196832010298) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023669) (lf 6936696424625011425292) (lf 2023669) (lf 2023669))) (node (node (lf 113811198713999) (lf 139646903238686) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915996995749) (lf 1117019159478976540) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 9371972933313251541088) (lf 118211661586583) (lf 118211661586583)) (node (lf 16711884985) (lf 6125057700878335901710) (lf 16711884985) (lf 16711884985))) (node (node (lf 117657878806662) (lf 136348502523958) (lf 117657878806662) (lf 117657878806662)) (node (lf 1532079) (lf 1035951066443415582) (lf 1532079) (lf 1532079)) (node (lf 123710025212065) (lf 138003608682518) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490077) (lf 7674539171474529533974) (lf 3490077) (lf 3490077))) (node (node (lf 10625756950164884619280) (lf 1135024762163740677) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1663051) (lf 9371783757939645825076) (lf 1663051) (lf 1663051)) (node (lf 13355938164704931299370) (lf 124809335210040) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3178833) (lf 103364428267546) (lf 3178833) (lf 3178833)))) (node (node (node (lf 335897) (lf 102258473926661) (lf 118759604551736) (lf 335897)) (node (lf 11142049619144025096206) (lf 112155286749212) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 15101206729) (lf 9298167921729048674362) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 101164465455116) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 1035923578652311557) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 1144009971319816222) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 1022401787203895308) (lf 66526963769417) (lf 66526963769417)) (node (lf 9335178535360133824700) (lf 118756785979406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805780629) (lf 1026922978548154426) (lf 10805780629) (lf 10805780629)) (node (lf 4765294659) (lf 9150395804158429397038) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 1022408385615937568) (lf 1876195) (lf 1876195)) (node (lf 3522861) (lf 999890386807996438) (lf 3522861) (lf 3522861))) (node (node (lf 6778331173) (lf 1035953265466703877) (lf 6778331173) (lf 6778331173)) (node (lf 12248998395249496195084) (lf 9150611980239078457396) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941613) (lf 138003609075782) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 7969786161343779700768) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646745) (lf 136347495137285) (lf 14765654096) (lf 1646745)) (node (lf 11745419407) (lf 1135009369000722460) (lf 11745419407) (lf 11745419407)) (node (lf 14161584277) (lf 8412679180088710447180) (lf 14161584277) (lf 14161584277)) (node (lf 2007221) (lf 5682263785514463297550) (lf 2007221) (lf 2007221))) (node (node (lf 3422724115) (lf 918833285130780677) (lf 3422724115) (lf 3422724115)) (node (lf 16711622809) (lf 136347495350302) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 1022399588314824718) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 6125039689778361270292) (lf 3211529) (lf 3211529))) (node (node (lf 12483518602) (lf 1035940071326973957) (lf 12483518602) (lf 12483518602)) (node (lf 1630279) (lf 9371783754641110941742) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 1022420480512458788) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522871) (lf 114359276273686) (lf 3522871) (lf 3522871))) (node (node (lf 783718705347707014) (lf 1144040758115811430) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306960629901) (lf 1144016568389681206) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 2056414) (lf 7449927727) (lf 7449927727)) (node (lf 3506535) (lf 999917875270189088) (lf 3506535) (lf 3506535)))))) (node (node (node (node (node (lf 548869) (lf 3506539) (lf 6789149506826970382372) (lf 548869)) (node (lf 1384489) (lf 1144050653250650117) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1144026463994478646) (lf 1695823) (lf 1695823)) (node (lf 2089199) (lf 7674485122781442850828) (lf 2089199) (lf 2089199))) (node (node (lf 1812045835) (lf 138546786828295) (lf 1812045835) (lf 1812045835)) (node (lf 11879702697) (lf 1026932871938015260) (lf 11879702697) (lf 11879702697)) (node (lf 16443449493) (lf 8412724216084984234060) (lf 16443449493) (lf 16443449493)) (node (lf 8121147447) (lf 6124994650483552600078) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1008905281503756340) (lf 12013707411) (lf 12013707411)) (node (lf 1414163272302936090) (lf 963872580610506782) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 23220338762) (lf 1022413881966198798) (lf 23220338762) (lf 23220338762)) (node (lf 3178765) (lf 999887088138846228) (lf 3178765) (lf 3178765))) (node (node (lf 33537319477275) (lf 1135019264605519877) (lf 33537319477275) (lf 33537319477275)) (node (lf 98531217821735768226848774) (lf 9150512897748741242926) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781959) (lf 1022435873675477028) (lf 16577781959) (lf 16577781959)) (node (lf 3309881) (lf 14899396630) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3506553) (lf 6936804525309719674918) (lf 1204363)) (node (lf 1515689) (lf 136347495153692) (lf 1515689) (lf 1515689)) (node (lf 131406606491847) (lf 1135032458745249846) (lf 131406606491847) (lf 131406606491847)) (node (lf 974965) (lf 6051225687487578062860) (lf 974965) (lf 974965))) (node (node (lf 112709673787531) (lf 125351036698629) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 1135024762163740700) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 9298276019115222040654) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1693419988264583256) (lf 7674539167076483022862) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12147925139) (lf 113258623778870) (lf 12147925139) (lf 12147925139)) (node (lf 8389107771) (lf 1035941170838618142) (lf 8389107771) (lf 8389107771)) (node (lf 139653010940118) (lf 124809469132820) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326229) (lf 108861583835156) (lf 3326229) (lf 3326229))) (node (node (lf 1288047087694594070) (lf 1135020364855738446) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 5973352521) (lf 1035926877187260468) (lf 5973352521) (lf 5973352521)) (node (lf 1117019166727536808) (lf 1130506872374657072) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3227975) (lf 91269800181786) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3539327) (lf 108863462883376) (lf 1105927)) (node (lf 7315365937) (lf 837768490630152220) (lf 7315365937) (lf 7315365937)) (node (lf 123709085573325) (lf 8412643141396086767674) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 87970325725196) (lf 2056439) (lf 2056439))) (node (node (lf 927837190414786694) (lf 95666571755566) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702591025317) (lf 1144052852273938460) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 9298194966416557129828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 96766553096206) (lf 2072701) (lf 2072701))) (node (node (lf 5972893719) (lf 139647037456438) (lf 5972893719) (lf 5972893719)) (node (lf 1548473) (lf 1117018059967332382) (lf 1548473) (lf 1548473)) (node (lf 123709890961569) (lf 1022407285701640218) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178785) (lf 6789122477532624715798) (lf 3178785) (lf 3178785))) (node (node (lf 1335331) (lf 1144031962157006934) (lf 1335331) (lf 1335331)) (node (lf 614411) (lf 9150503893848021368884) (lf 614411) (lf 614411)) (node (lf 1941675) (lf 1022425979681292348) (lf 1941675) (lf 1941675)) (node (lf 3473751) (lf 122060555894810) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253511) (lf 112159112134684) (lf 108864268189756) (lf 1253511)) (node (lf 97318524510375) (lf 126450682740764) (lf 97318524510375) (lf 97318524510375)) (node (lf 680003) (lf 9371972912422530613306) (lf 680003) (lf 680003)) (node (lf 8389566517) (lf 990899679556829196) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940559) (lf 1116988374160179246) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136281) (lf 1026919677798285342) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272279) (lf 1022418279878557708) (lf 15101272279) (lf 15101272279)) (node (lf 25636626542) (lf 5903633724897170210836) (lf 25636626542) (lf 25636626542))) (node (node (lf 14564139161) (lf 1116994971229945914) (lf 14564139161) (lf 14564139161)) (node (lf 14161633475) (lf 927837185984872494) (lf 14161633475) (lf 14161633475)) (node (lf 64328208785445) (lf 1022425977802244128) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178801) (lf 6936804516513626652694) (lf 3178801) (lf 3178801))) (node (node (lf 1026913085091496068) (lf 1135032459349426276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724082829) (lf 9371981916323250487348) (lf 114912724082829) (lf 114912724082829)) (node (lf 1024109) (lf 124809469624400) (lf 1024109) (lf 1024109)) (node (lf 3490145) (lf 999900283083882528) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 6936804524210208047140) (lf 286731)) (node (lf 3288670245) (lf 1144052852743716988) (lf 3288670245) (lf 3288670245)) (node (lf 12322920480632667160590) (lf 1144027563506122806) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040911055) (lf 6124985642184786214924) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 95666571690014) (lf 11476770955) (lf 11476770955)) (node (lf 1450153) (lf 1144026463994478620) (lf 1450153) (lf 1450153)) (node (lf 16443285653) (lf 9298185946023162839116) (lf 16443285653) (lf 16443285653)) (node (lf 7986798679) (lf 7305586271203111387150) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1035926877187244037) (lf 14161207443) (lf 14161207443)) (node (lf 12685107355) (lf 1116994970222805022) (lf 12685107355) (lf 12685107355)) (node (lf 190221015138330) (lf 124809334865934) (lf 190221015138330) (lf 190221015138330)) (node (lf 3326221) (lf 7231862348601457147924) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 1144026464598868044) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 9150593962542034059310) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 1022413883576811558) (lf 1892581) (lf 1892581)) (node (lf 3473723) (lf 6789122479731647971354) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3391869) (lf 107763280150566) (lf 1597587)) (node (lf 3959808043) (lf 95661135872028) (lf 3959808043) (lf 3959808043)) (node (lf 8191291231262545068174) (lf 1144040757645852726) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974947) (lf 7969687071156861091852) (lf 974947) (lf 974947))) (node (node (lf 112159850864772) (lf 126450682544135) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538661720085) (lf 1117015860944044060) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 9298185951520720978006) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693419988130136120) (lf 6789122473134578204686) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 47832447049751) (lf 123154362794038) (lf 47832447049751) (lf 47832447049751)) (node (lf 68723570810909) (lf 1008923970718318622) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 1022405086409916438) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 14899380244) (lf 3277079) (lf 3277079))) (node (node (lf 18144022470681) (lf 1008923973201428566) (lf 18144022470681) (lf 18144022470681)) (node (lf 1646791) (lf 7527109350565335220276) (lf 1646791) (lf 1646791)) (node (lf 892971) (lf 124809335144496) (lf 892971) (lf 892971)) (node (lf 3440973) (lf 990893083426488346) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 9059942428) (lf 122060556075056) (lf 581639)) (node (lf 11068316686594471133196) (lf 1008905279020367900) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 14027448521) (lf 8412679170193105797178) (lf 14027448521) (lf 14027448521)) (node (lf 2056419) (lf 7231862344203410636812) (lf 2056419) (lf 2056419))) (node (node (lf 2214731791) (lf 837765197262700590) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759956) (lf 918829986595848222) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 9372081021903331885156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208915598770236) (lf 999902480899211278) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 3825475609) (lf 927843786745823290) (lf 3825475609) (lf 3825475609)) (node (lf 1515681) (lf 1135033558256893982) (lf 1515681) (lf 1515681)) (node (lf 8302034753247350751392) (lf 1022420479841370138) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162407) (lf 7969714098252183502870) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 1035951068523839584) (lf 11476983971) (lf 11476983971)) (node (lf 13893198019) (lf 8412679166894570913844) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 15235252284) (lf 1958059) (lf 1958059)) (node (lf 3227993) (lf 6493992592248802672672) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1253509) (lf 117656804573212) (lf 122060556173372) (lf 1253509)) (node (lf 97318524477583) (lf 918836583665713180) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 9298276008120105762874) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 114358605185036) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 1144009971790233646) (lf 11879587985) (lf 11879587985)) (node (lf 11511308765289750265880) (lf 102258474139678) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930391) (lf 1022435872064864268) (lf 136904298930391) (lf 136904298930391)) (node (lf 1148555360443678942) (lf 82473304375316) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2080612379) (lf 1144016568389681157) (lf 2080612379) (lf 2080612379)) (node (lf 11953832472922519257092) (lf 7527109347266800336942) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076771388835266596) (lf 124809469231136) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 999902481436082198) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 1144039658738401380) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 918836583665713206) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941709) (lf 124809469689944) (lf 1941709) (lf 1941709)) (node (lf 3457381) (lf 999902482107170848) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 103365099356196) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 3624124444) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945543) (lf 1135024762163740726) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958097) (lf 81373255860236) (lf 1958097) (lf 1958097))) (node (node (lf 13624270987) (lf 102263507337246) (lf 13624270987) (lf 13624270987)) (node (lf 3959857203) (lf 1035941170838618140) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070428668052) (lf 9298276018015710412876) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712130791) (lf 82472901722126) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1135006071070359604) (lf 1220629) (lf 1220629)) (node (lf 12550824091) (lf 963882476215304222) (lf 12550824091) (lf 12550824091)) (node (lf 16980353229) (lf 1022401787740766228) (lf 16980353229) (lf 16980353229)) (node (lf 3260687) (lf 6936804515414115024916) (lf 3260687) (lf 3260687))) (node (node (lf 10478020867438799962132) (lf 1026933971449659397) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8486466157489772093574) (lf 9150620984139798331438) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892521) (lf 1022431475763118118) (lf 1892521) (lf 1892521)) (node (lf 3547567) (lf 7969714100451206758426) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3506557) (lf 14765309990) (lf 106501)) (node (lf 12550758563) (lf 963865983540641820) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092016033906830) (lf 7600977394952135344186) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811059) (lf 6051252709085342334988) (lf 811059) (lf 811059))) (node (node (lf 81604190059559036492267526) (lf 138546786844677) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025196665124454420) (lf 1117018059967332380) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 9372081014206750490710) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114393) (lf 990879888481452046) (lf 16712114393) (lf 16712114393))) (node (node (lf 83573018345606) (lf 126452763508790) (lf 83573018345606) (lf 83573018345606)) (node (lf 139100906021045) (lf 1135024762163740702) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556703776) (lf 1022435872735952918) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375389) (lf 6789095455934860443670) (lf 3375389) (lf 3375389))) (node (node (lf 53328528777241) (lf 1035945571099918422) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564335817) (lf 8486340042399976734772) (lf 14564335817) (lf 14564335817)) (node (lf 811083) (lf 846777891659677752) (lf 811083) (lf 811083)) (node (lf 3440975) (lf 7969840201240773361690) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1630343) (lf 98965106622492) (lf 103366441533496) (lf 1630343)) (node (lf 11068532865974057336844) (lf 1135006070465789980) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 14027432137) (lf 9371909862027747311674) (lf 14027432137) (lf 14027432137)) (node (lf 1859763) (lf 96766418878476) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 963865986829303854) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 1026916379263352862) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 1022395190134030348) (lf 66526963769431) (lf 66526963769431)) (node (lf 1139548161054703804) (lf 114358739402766) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780631) (lf 1008908580038639674) (lf 10805780631) (lf 10805780631)) (node (lf 12416589985) (lf 6862999539014284247086) (lf 12416589985) (lf 12416589985)) (node (lf 1013430876934635680) (lf 15234973722) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440941) (lf 6125057705276382412822) (lf 3440941) (lf 3440941))) (node (node (lf 1351717) (lf 1135030260326170720) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 9150593965840568942644) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056363) (lf 1022435875957178438) (lf 2056363) (lf 2056363)) (node (lf 3391835) (lf 91270202834976) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384593) (lf 125353251864604) (lf 999917877820325958) (lf 1384593)) (node (lf 131403519221903) (lf 1026922976333217820) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352149) (lf 9298086866831360507980) (lf 14564352149) (lf 14564352149)) (node (lf 16980549813) (lf 14765096972) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 837768490630152197) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 123151745204254) (lf 16711622837) (lf 16711622837)) (node (lf 15101272265) (lf 15234859020) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 990876590349172756) (lf 3547567) (lf 3547567))) (node (node (lf 102264984453258) (lf 963882479369502796) (lf 102264984453258) (lf 102264984453258)) (node (lf 13758963909) (lf 8412553062806469427246) (lf 13758963909) (lf 13758963909)) (node (lf 15369543845) (lf 1022408385884373028) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 999907978994302998) (lf 3408183) (lf 3408183))) (node (node (lf 56628540203047) (lf 1135033558861054054) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629957) (lf 1026922976333217846) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1859804) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 990900780410650656) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 14765293604) (lf 1597573)) (node (lf 12416524453) (lf 117653515780124) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945487) (lf 1135030259721961526) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941681) (lf 990874390789013516) (lf 1941681) (lf 1941681))) (node (node (lf 1155085) (lf 113258757996574) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1008923970718318620) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 9298167932724164952142) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 6789095451536813932558) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836929063844724740) (lf 102263507337270) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4094124085) (lf 1135019264605519902) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862863) (lf 1022420479438716948) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195157) (lf 999902481301864468) (lf 3195157) (lf 3195157))) (node (node (lf 18144022454295) (lf 1117005965339246597) (lf 18144022454295) (lf 18144022454295)) (node (lf 5436416071) (lf 9372080992216517935150) (lf 5436416071) (lf 5436416071)) (node (lf 1876169) (lf 15235072038) (lf 1876169) (lf 1876169)) (node (lf 3293509) (lf 6789140494130157486106) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 3408255) (lf 990895283926171696) (lf 1155205)) (node (lf 4093992973) (lf 1116988373152940060) (lf 4093992973) (lf 4093992973)) (node (lf 53331750395921) (lf 8486421110491804434490) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056437) (lf 7674566187574735667212) (lf 2056437) (lf 2056437))) (node (node (lf 113811198697611) (lf 139646432690183) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915996995733) (lf 1135033558256893980) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068487) (lf 9150621011627589025888) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531563521802424) (lf 90169483231246) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1253401) (lf 138546787041285) (lf 1253401) (lf 1253401)) (node (lf 2089147) (lf 1117015860944044062) (lf 2089147) (lf 2089147)) (node (lf 123710025179345) (lf 10067140630) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522845) (lf 990876590483390486) (lf 3522845) (lf 3522845))) (node (node (lf 10625756950164750401552) (lf 1135024762768031830) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5302231115) (lf 7600977391653600460852) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 138003608961080) (lf 1958125) (lf 1958125)) (node (lf 3244369) (lf 990899680496353306) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598057) (lf 102263507337244) (lf 14765457464) (lf 598057)) (node (lf 11142328842871013457958) (lf 113254932594716) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 15101206673) (lf 9371954898024021098554) (lf 15101206673) (lf 15101206673)) (node (lf 8389599349) (lf 7969840193544191967244) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 1035923580733145134) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 98959670804510) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 1022405085738827788) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 122060555796494) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 1026922978682372154) (lf 12416393365) (lf 12416393365)) (node (lf 5570601027) (lf 9297969756748374245422) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 1022413883174158368) (lf 1892579) (lf 1892579)) (node (lf 3408175) (lf 91269531746326) (lf 3408175) (lf 3408175))) (node (node (lf 55528894308389) (lf 1035953267547095140) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124497688531386380) (lf 9298185932829023305780) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501029) (lf 15235334214) (lf 8389501029) (lf 8389501029)) (node (lf 3539291) (lf 999895885037305888) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646761) (lf 136348368306204) (lf 14899871824) (lf 1646761)) (node (lf 16040452239) (lf 1144016568389681180) (lf 16040452239) (lf 16040452239)) (node (lf 14832836805) (lf 8486466156383682871372) (lf 14832836805) (lf 14832836805)) (node (lf 2023543) (lf 5903624714399380570126) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 918833288956182580) (lf 5570207763) (lf 5570207763)) (node (lf 1116994424494424216) (lf 138546787041310) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16711884953) (lf 1022401787338113038) (lf 16711884953) (lf 16711884953)) (node (lf 3227913) (lf 6789122476433113088020) (lf 3227913) (lf 3227913))) (node (node (lf 102264984453258) (lf 1035940073407561804) (lf 102264984453258) (lf 102264984453258)) (node (lf 56630687948871) (lf 7896125293534955274286) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219110) (lf 1130506871569350692) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178809) (lf 999917874599100438) (lf 3178809) (lf 3178809))) (node (node (lf 8486285992611741450374) (lf 1144040758250029158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132676) (lf 963882476215304246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 5682236762817187397644) (lf 8523735119) (lf 8523735119)) (node (lf 3539303) (lf 118757993938976) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 90119) (lf 3539307) (lf 6936723459416915230756) (lf 90119)) (node (lf 2751782949) (lf 1144050653720461432) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 1026933971449659446) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958095) (lf 78074720927756) (lf 1958095) (lf 1958095))) (node (node (lf 1812062219) (lf 138547525812252) (lf 1812062219) (lf 1812062219)) (node (lf 11879702673) (lf 1035940071326973980) (lf 11879702673) (lf 11879702673)) (node (lf 16443482309) (lf 9150593979034708475980) (lf 16443482309) (lf 16443482309)) (node (lf 8523800679) (lf 6493929531958414721038) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 1026919677798285317) (lf 14161191059) (lf 14161191059)) (node (lf 11584825526706189451290) (lf 1008908577555300382) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 23220338714) (lf 1022420479036063758) (lf 23220338714) (lf 23220338714)) (node (lf 3195149) (lf 87970862596116) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1135019265209892940) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 9298086850338686091310) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781927) (lf 124809469263908) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 6051252716781923729434) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3187075) (lf 101166210285606) (lf 1335435)) (node (lf 1400875) (lf 138546786844700) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 1144039658134208566) (lf 122609439662223) (lf 122609439662223)) (node (lf 958563) (lf 6125012663782550487052) (lf 958563) (lf 958563))) (node (node (lf 79174300680324) (lf 125353251864606) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538930286629) (lf 1144031961552699420) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110882003) (lf 9372081009808703979598) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264583224) (lf 990876589946519566) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12147957909) (lf 113258757996598) (lf 12147957909) (lf 12147957909)) (node (lf 68723570860061) (lf 1117005965339246622) (lf 68723570860061) (lf 68723570860061)) (node (lf 139653010940110) (lf 15234924564) (lf 139653010940110) (lf 139653010940110)) (node (lf 3162391) (lf 114359142055956) (lf 3162391) (lf 3162391))) (node (node (lf 1288047087694594062) (lf 1144027563976278094) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 13490512069) (lf 1116991671687888948) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 1022425978875985968) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 990888685379911706) (lf 3260743) (lf 3260743)))) (node (node (node (lf 122887) (lf 9059926021) (lf 999913478297354288) (lf 122887)) (node (lf 7315267597) (lf 918833285130780700) (lf 7315267597) (lf 7315267597)) (node (lf 14027448525) (lf 8486430117691059191866) (lf 14027448525) (lf 14027448525)) (node (lf 2023651) (lf 6125057699778824273932) (lf 2023651) (lf 2023651))) (node (node (lf 927837190347636870) (lf 837765192095219717) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103915996881045) (lf 810743593928343582) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 9371981942711529554020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 208915598835820) (lf 6936804512115580141582) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2214797333) (lf 918836583665713157) (lf 2214797333) (lf 2214797333)) (node (lf 1548465) (lf 1135032458745249822) (lf 1548465) (lf 1548465)) (node (lf 123709890896033) (lf 1022408385213284378) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211553) (lf 7231844335302459260950) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 1026943867054456837) (lf 11208532131) (lf 11208532131)) (node (lf 13893214411) (lf 9371864822732938641460) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 1022431477239513148) (lf 1958115) (lf 1958115)) (node (lf 3490135) (lf 14765211674) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384583) (lf 112159246352412) (lf 114361826410556) (lf 1384583)) (node (lf 11879702699) (lf 136347495350300) (lf 11879702699) (lf 11879702699)) (node (lf 679955) (lf 9150620990736868098106) (lf 679955) (lf 679955)) (node (lf 7852564533) (lf 107761535320076) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715085) (lf 1135002771930857477) (lf 10805715085) (lf 10805715085)) (node (lf 66524279119913) (lf 1116991671687872542) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564384969) (lf 1022420478901846028) (lf 14564384969) (lf 14564384969)) (node (lf 210015244697710) (lf 6789077440436839301140) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 7969822190145161576596) (lf 1135009369000722437) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8338874188302428700867) (lf 1026916379263418414) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382426180) (lf 1022431475360464928) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244337) (lf 999900282412793878) (lf 3244337) (lf 3244337))) (node (node (lf 8412526037914533249156) (lf 1135032459483644004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713566560397) (lf 9298276004821570879540) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 15235416144) (lf 893005) (lf 893005)) (node (lf 3514795) (lf 101165807632416) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 101166076067876) (lf 548875)) (node (lf 3825541157) (lf 1144052852877934716) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300615) (lf 1026938369496236086) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 6936642381429482881036) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 98964972404766) (lf 13624254603) (lf 13624254603)) (node (lf 1450129) (lf 963883575726948380) (lf 1450129) (lf 1450129)) (node (lf 1098999269854691524) (lf 9371972922318135263308) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986798647) (lf 7674521152677973508110) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1035926879268028468) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 1135009369000722462) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 138003608616974) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 90169885884436) (lf 3162383) (lf 3162383))) (node (node (lf 33537319477269) (lf 963883578881130574) (lf 33537319477269) (lf 33537319477269)) (node (lf 7896134315035445444742) (lf 9298167915131978907694) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711999717) (lf 1022418281623388198) (lf 16711999717) (lf 16711999717)) (node (lf 3506491) (lf 6936696432321592819738) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3416479) (lf 114360350015526) (lf 1597603)) (node (lf 11745452195) (lf 837765192095219740) (lf 11745452195) (lf 11745452195)) (node (lf 8781587041621250719886) (lf 1135043453861691446) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974931) (lf 990876589812301836) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 126452897726494) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 1135030259721961500) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881943) (lf 9298194958719975735382) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130777) (lf 7231844330904412749838) (lf 16712130777) (lf 16712130777))) (node (node (lf 84022336846697872777953286) (lf 125351036895237) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8389107741) (lf 1026938369496236062) (lf 8389107741) (lf 8389107741)) (node (lf 53332287299617) (lf 1022408384944848918) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 5903651740395191353366) (lf 3293463) (lf 3293463))) (node (node (lf 18144022470673) (lf 1026938369496236037) (lf 18144022470673) (lf 18144022470673)) (node (lf 14027399365) (lf 7600896326860307644468) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 138003608895536) (lf 909411) (lf 909411)) (node (lf 3457357) (lf 999900282681229338) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171591) (lf 95666437472284) (lf 14765391920) (lf 1171591)) (node (lf 11068532865974057386020) (lf 1026919677798285340) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 15101206735) (lf 8486466146488078221370) (lf 15101206735) (lf 15101206735)) (node (lf 2056403) (lf 7969732107153134878732) (lf 2056403) (lf 2056403))) (node (node (lf 3288473615) (lf 918829990421299246) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 927837185984806942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 9372063008604333998182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436585663037500) (lf 103363622961166) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 5972959257) (lf 927843786880041018) (lf 5972959257) (lf 5972959257)) (node (lf 1450145) (lf 1135043453861691422) (lf 1450145) (lf 1450145)) (node (lf 1013431976714764448) (lf 972862188551864346) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227943) (lf 990879889018322966) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 1117015861816655968) (lf 12013854883) (lf 12013854883)) (node (lf 13893197963) (lf 9150548929844295155764) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 16845865020) (lf 1859787) (lf 1859787)) (node (lf 3277145) (lf 6789140497428692369440) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384581) (lf 123151744991239) (lf 14765490236) (lf 1384581)) (node (lf 131403519221927) (lf 927843783054671900) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 9372080998813587701818) (lf 14430134467) (lf 14430134467)) (node (lf 16712114357) (lf 990910674673270796) (lf 16712114357) (lf 16712114357))) (node (node (lf 14027071633) (lf 1144009971924451374) (lf 14027071633) (lf 14027071633)) (node (lf 11511308765289616048152) (lf 112155286749214) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509721) (lf 124809334849548) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 5903651739295679725588) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 1144016568860000314) (lf 3959660571) (lf 3959660571)) (node (lf 11953940561512800755716) (lf 7600896323561772761134) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676933) (lf 138003608764448) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 103364159832086) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 1117019159478976517) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724033677) (lf 927843783054671926) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484325) (lf 15235481688) (lf 16980484325) (lf 16980484325)) (node (lf 3506533) (lf 103364830920736) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 107763145932836) (lf 1138821)) (node (lf 12416524455) (lf 102258473943068) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967751) (lf 1144031961552699446) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958065) (lf 5682272791614206427148) (lf 1958065) (lf 1958065))) (node (node (lf 11476885643) (lf 102263641554974) (lf 11476885643) (lf 11476885643)) (node (lf 3959873587) (lf 1117005965339246620) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269451923604) (lf 9372062994310682837068) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130775) (lf 5903651735997144842254) (lf 16712130775) (lf 16712130775))) (node (node (lf 29139004497941) (lf 1135006071204577332) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550758555) (lf 1026932871938015262) (lf 12550758555) (lf 12550758555)) (node (lf 138553499295948) (lf 1022405086275698708) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293455) (lf 990893083023835156) (lf 3293455) (lf 3293455))) (node (node (lf 10478020867438799962124) (lf 1026933973664432206) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489704943750) (lf 9298194936729743179822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16711999689) (lf 1022435873809694758) (lf 16711999689) (lf 16711999689)) (node (lf 3195205) (lf 990879889286758426) (lf 3195205) (lf 3195205)))) (node (node (node (lf 172037) (lf 3539325) (lf 14899527718) (lf 172037)) (node (lf 12550758539) (lf 1008901980485435420) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 7896125300132025040954) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 6125039685380314759180) (lf 679987) (lf 679987))) (node (node (lf 81605370651179753903570950) (lf 138547391594526) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 101716973740197) (lf 1135032458745249820) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631495) (lf 8486529217773582450784) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114361) (lf 999887087736193038) (lf 16712114361) (lf 16712114361))) (node (node (lf 963853893275631750) (lf 126452897726518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980091061) (lf 1144031961552699422) (lf 16980091061) (lf 16980091061)) (node (lf 123710025212121) (lf 124809334931478) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440925) (lf 7231817313704694988822) (lf 3440925) (lf 3440925))) (node (node (lf 10625473221738958618640) (lf 1117010363385823237) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1712329) (lf 9150422829054728552500) (lf 1712329) (lf 1712329)) (node (lf 811051) (lf 1022420481854636088) (lf 811051) (lf 811051)) (node (lf 3457359) (lf 990895282449776666) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335879) (lf 8925921308) (lf 114361557975096) (lf 335879)) (node (lf 1433647) (lf 1144013269854748700) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 8486511182484352008250) (lf 15101206733) (lf 15101206733)) (node (lf 1728691) (lf 6936804511016068513804) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1026916379263352837) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968695334) (lf 1116988373152940062) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 66526426882121) (lf 1022398488668962828) (lf 66526426882121) (lf 66526426882121)) (node (lf 1139548161054572732) (lf 990910674807488526) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12416393367) (lf 1008908580172857402) (lf 12416393367) (lf 12416393367)) (node (lf 103366442483872) (lf 8412526041208705155118) (lf 103366442483872) (lf 103366442483872)) (node (lf 827491) (lf 16845586458) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 6936714444521079078934) (lf 3457325) (lf 3457325))) (node (node (lf 3557072931) (lf 1144037459580928096) (lf 3557072931) (lf 3557072931)) (node (lf 44535388872717) (lf 9298167918430513791028) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 124809335324742) (lf 1663147) (lf 1663147)) (node (lf 3440987) (lf 6789194540624220913696) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646737) (lf 126450682527749) (lf 14765572166) (lf 1646737)) (node (lf 11745452199) (lf 1035930175722176540) (lf 11745452199) (lf 11745452199)) (node (lf 14832787653) (lf 9371873843126332932172) (lf 14832787653) (lf 14832787653)) (node (lf 2007269) (lf 14899314700) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 837768495663366196) (lf 1543675923) (lf 1543675923)) (node (lf 136901614280857) (lf 125351036895262) (lf 136901614280857) (lf 136901614280857)) (node (lf 16711950553) (lf 16845471756) (lf 16711950553) (lf 16711950553)) (node (lf 3383707) (lf 999883789603913748) (lf 3383707) (lf 3383707))) (node (node (lf 10403070090) (lf 1008918475643289676) (lf 10403070090) (lf 10403070090)) (node (lf 15369609413) (lf 9150422825756193669166) (lf 15369609413) (lf 15369609413)) (node (lf 9003074083391570215076) (lf 1022413883442593828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424567) (lf 108861718052886) (lf 3424567) (lf 3424567))) (node (node (lf 88858040197222780681601030) (lf 1135033558995271782) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 1116994970222805046) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 2056412) (lf 8523735143) (lf 8523735143)) (node (lf 3424615) (lf 990906277968871456) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 14899511332) (lf 1138823)) (node (lf 1384613) (lf 123151745007644) (lf 1384613) (lf 1384613)) (node (lf 131405666967695) (lf 1144037459110920246) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906513073) (lf 999881590043754508) (lf 15906513073) (lf 15906513073))) (node (node (lf 1946296333) (lf 117653515780101) (lf 1946296333) (lf 1946296333)) (node (lf 12550824099) (lf 1026938369496236060) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 9150611994532729618510) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050661371723990) (lf 6936669404126758780942) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10182836931263069331460) (lf 102263641554998) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064504349) (lf 1144026463994478622) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579599) (lf 1022431474555158548) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227925) (lf 103364025614356) (lf 3227925) (lf 3227925))) (node (node (lf 18144022454287) (lf 1117005966212005966) (lf 18144022454287) (lf 18144022454287)) (node (lf 5973286983) (lf 837768490630168628) (lf 5973286983) (lf 5973286983)) (node (lf 1876137) (lf 16845684774) (lf 1876137) (lf 1876137)) (node (lf 3342661) (lf 6936714446720102334490) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 3441023) (lf 999902483180912688) (lf 1220741)) (node (lf 4094042149) (lf 1135002771930857500) (lf 4094042149) (lf 4094042149)) (node (lf 101553310987325458780586000) (lf 9150503897146556252218) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 7969714092754625363980) (lf 2007267) (lf 2007267))) (node (node (lf 783705509597364358) (lf 139647037456414) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 99517816152213) (lf 1144040757645852700) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 9298276029010826690656) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 91268994875406) (lf 2072827) (lf 2072827))) (node (node (lf 1677910037) (lf 138547391594550) (lf 1677910037) (lf 1677910037)) (node (lf 2089135) (lf 1135030259721961502) (lf 2089135) (lf 2089135)) (node (lf 123710025179297) (lf 15234940950) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408159) (lf 999883789738131478) (lf 3408159) (lf 3408159))) (node (node (lf 15100813465) (lf 1135024762163740679) (lf 15100813465) (lf 15100813465)) (node (lf 630859) (lf 7896125296833490157620) (lf 630859) (lf 630859)) (node (lf 1941731) (lf 15235219512) (lf 1941731) (lf 1941731)) (node (lf 3260753) (lf 108861986488346) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760605869320014184452) (lf 102258473926663) (lf 14899675192) (lf 79791760605869320014184452)) (node (lf 11142328842871013457934) (lf 117653515976732) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8265082710607389065360) (lf 8486529196882861523002) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121131109) (lf 990895281510252556) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 1035923580867362862) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 837768490630152222) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210438467608) (lf 1022407284762116108) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 210015244697710) (lf 14765113358) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14563877013) (lf 1035930177802911802) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 9371756733043346669614) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 828750299010629664) (lf 1859779) (lf 1859779)) (node (lf 3440943) (lf 6936768487716607623190) (lf 3440943) (lf 3440943))) (node (node (lf 6778429477) (lf 1117018059967332357) (lf 6778429477) (lf 6778429477)) (node (lf 12249124496039062568972) (lf 9371972909123995729972) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693645) (lf 16845946950) (lf 7315693645) (lf 7315693645)) (node (lf 3318163) (lf 96767761055776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793767374980) (lf 136348502523932) (lf 14765719640) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 927853678659469340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443482329) (lf 9150548943038434689100) (lf 16443482329) (lf 16443482329)) (node (lf 8523817079) (lf 990873291411587086) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812127763) (lf 918833289090400308) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 139646432886814) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 1022405085873045518) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260681) (lf 6936696429023057936404) (lf 3260681) (lf 3260681))) (node (node (lf 102264984453258) (lf 1035940073541779532) (lf 102264984453258) (lf 102264984453258)) (node (lf 98530627489893313900199942) (lf 8412634127599762243630) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 1022424878559035428) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211577) (lf 118757322850326) (lf 3211577) (lf 3211577))) (node (node (lf 1035920284480454790) (lf 1135043453861691397) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707800064226900869260) (lf 1026932871938015286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 5903597691702104670220) (lf 8523735087) (lf 8523735087)) (node (lf 3359083) (lf 122060555943968) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p35771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a63618178a3cf13a4264417b8b661b9a0bcc17b004a05e28f2c28f23c70a3403f450d860a126686e850c892312443208498a3c30d8c1af848ea3970a5c0b890c70a0e43763c887950fb91f4e86e87d2a3871a448e151358d7e44d286dd0db176e1bc6378833d17d11f0e41087c2a1b7472c2f58be69003436c40051df8fce1ee28eec0f100fd476e0b790eea3b31e543c851d78ef2475640587f8a397475441d882b2395475611583250f0e0c0414b8ba6a3a70a4432c51d190721e1c8e7c6e10c620c028e6d0e31055472e2ed91c9864a1b328e3c1710a1137761be8ddc8f6720ac41d87b2a29315648a451c58cc617748c651c3825a0b6a8ccc37d0af5464e3f291688de31bc419d8b5aa30702440bb46d58bd61b52378ca530de22b9c2ff816d0666464c5f3515b888e10ba847c3b300fd20063ea880123051bc657385ff0dca20f4378908f22b62f9a847d1990bfe1b9441e86f110021b0c84785db0be617bc5e28bdb077e08a42ab85baa33317fc372883d0de21f54573919917ce14545e290a114a546662ff86e5107a1bc4573915ba2b646628e0c3c1237f118c28251bd8e9646ee37f805ea3731d243c0c8190f011e163ef8784a36f118c25151b58b12169237bc6f70ea546ce30486229007200c2dd51b18c0a1bb28d7c0a11ced46b634d86eca3570df483c51a98de220b289fc839107a1bdc378882b0faa44fc8d3c5ab0d9945661df85e322b1469611885d8a3470ddc1fe51a18c86195c249519f90761f4a8b4c5090a0e16c48b451998faa20b48cc519d8362400a8cdc07700f6070a3f2c839107a1bdc378882b0faa4662379c6f30fc9466628485070b5618a43635197821204ea8cac5172105464e2f2832f0d9a4554415862f0dee1f4c28351558bca4552266c46b08da00c2263c4cd0c92131a8c8c5ff21d1463e1e783cd00614636363876323171a1c8c4c5f70dc115fe2ac857ea30f1574306838d0d3a162a8c2c55d0ac207f28c1c5050c6616ea8c0c3dd22661eac31987ff8dee1ffc2dd46cf8d9e45fe2dd882b10761ffa3acc7b10fce1d623edc6f30fb545f62f1917ba2ee1b1c8bcc82b0dee1f4c41c90cea2ef0f042fe86250c521b7c8bad16f0a090f2e41787d487930f2c1e48030a2e714248b8c6df22df436c3ea516d805a05da1b2c09906ca0444018516ba29a20fa8b4c62f0dbd459e2af85610061459634486dea2c720cc3d7c80b0f5d458628985f30db144c689883dea2bf198c364515d8cc61b1a8adc16d14a5456641e86f10faa20e437b882b0d8e18a42825157907e1b828aac6cd22a720ac8a8c6f710721b7a3b1d12d10711bd637a8762a29f1d7c8a6c8210fed452e116825ca12f425c2dd514986fa15fa8a3c7f910161f128a2c6e7228744ac12e51418b761f644058802a1ab05bc86a513f8a0a18a4365513d852e0c0289dc2630b72102a89cc22d226f0a5c18451358a2219cc36951338a0a0f74898c7d310761eaa897c7d3225b20ec415476190161d82895c76110162102307c05303f6183c87d512985da017c3c186ff90121bfa893c35f072109be029858304de07f2169c0410426071c0f342c98592190c169512580a6085413581faa2471c744148746a243034c0db4107820e041432c40a78c1202b405385ed011e08cc2ec511f8c96195c262511d8a82188a253c4a7095a196288dc03f02ba01fa88cc589075a442a88bc1c703ca078c33c82cca22b071c0f2511388420d841c75111a10e44441ca8393082a0d7c1fe5111874e0ea41fe50878842421a885c0532215443e0818128a21b040c0ae8128a21707fc0178392a21312f425b8658a20f01541d6807ea20b0bf42c781e6a2070d2c7ef51018aba1b0434c8658a1ff040c1618128a1fb00f405350fb8426014c0e381fea1f309ac3d0c053042a080239fc8270f4106a618481a90f1220bc39f50f7a1e2142418187d30c5643d637b90f390561b3a878c7870f1e1bdc379882b0fb6141c28486290b561b3a877c30721db18dc28550eb8d7e17bc33886d485f30be417d807ea1d31a2c37350e7876e01fa2d4c5a90d9e20ac37b8787101a0c042db86388b5316a42d686390602439640888210f15433687090cc8f5b1d543d690b70b720f7a871c83b0f0d438685f86e0a1bf127420450c5a18a14c286ec83b0fc1436e378883ca1b310e429a50d78f121e3c37886f3107a1f6c36f85b10a1142de2f390b6a1ab17fc11686e5217e0c12858c5570cce178485850d385320b42868c72b10321c4a867c5fd07821b7c3178504a14305b485050cd82d6432e191822b0609432617a82cca18f05c418450c5a1221f8236bc6bf0dad430e2ad83770aed430633285e506561b2285dc16b21761bdc41586cb0c4a18ac3718303217f20f485ec82f0f1142ee3c3883921730c0c31886e2a16f028412950b5852a0c02859c6bf0da942c60ef856ca15f10e429850ad905642ae37b88390dc542a63e987d50dee1bc4415883d214f1b1c2d386dea14705c411690a30a0d42962f986bf0a2a1b62851c63706111eee38788270f7542861df8508a13f1b8c41e86f10faa0efc2f3909d0c66141284ec5ff0452426e37090998b7620f484bc82f1001425614b8306a12705c41825091907620e2847c6730db5423634586e2a1171bcc42150898142065a843c361072d42161de837d0811) (ReplayFast.packedGroup 6 0x1d843c6509ba1ca18e2485c1df1af5200641d878706011fde3fb88210f6904f609e890b1001377e17a82ce921718844854d5389d21312485c03d0082242a4bec80b0fd9242e6d98d8b048233da400c13d007a010c2c8890b0d82174c36183ff1002354c4c5897d12921a1c2fb832522a9354e01e80431aa5374e27b84949aa737a46e983d719ed20062ab8a0d12d227d44c386870bee177c1df822b21351e862fb857a8dfb11040dd87bf10121d2a280c8190dfa017a0e9c44123ea017a09ec5010c7a19142d085a30b922004311890b027a354c5ee85910ac6194432685d50d4237a46b980db23e61aec147807f09e605640af8d29006e481c6ef839d241e0a240f592030f42074a907c6630bba155c16782cd03aa0c6c2b486c924131fac4108830a40f34a401b80db072600bc1af8dd307420a24901cd41009237040a681fd1b3e0b541059128a3e737a431e864517ba35cc06d86a11be20e940a7852f08821ef43e6c8190f9a138a280c405121604f44008d530b92188c2d086c10c8a18f414791e505f21af427985012405376e13581fc97bb32345ee86bc9b7b1f24393c8270e4d36be280807e97bb05845ee4d538b9217742e9804f00aa10bc6a986bb1b5e376c6de480f905e203c31c4ddb9bd2377c2038d129b7b193c02880550c8a132c4c88df1093a377a6d7c0511a81354e2e9804f0b92015421780510d82354c6a08daf05aa37026d7c0531b3d354e493917b128920062d08d530c8a18f440086bd0c4236bc17c4cb7996e1caa6d7cdf11b66193c32285d50b920144027805300aa35046898d9f04fe377c2658259093a23526cccd3b023635be3e5871d90521c726a9c45d08b2343a69dc3a309c5343e28b8df693db1f3440c88c58e9206f2400c80108ba114c27486c12405200635d86210b4613f403f85c9009e1754029827f00a237046d98d411a26367c16a825911891e2607b8130827b16442d1890b0b4217244f686230f12191431e86bd0b92175436088011afa174c3618ddb027a09fc0ff802f004e00ac6a9817f1a1e0bb60ac8134827b095c322863d0d7a35f436086a101ca09ec03f813d09e6058c0ac85251b7a36bc69d8d6f1b32084406c82d505060bb48a3c7810ecd376e322863d0d7a17242ea86c11002451c6ed91f3083a37ea8f9c0e50189451e2ab8b9d172e17dc34386e71082202c3fc84e909fa2e2c03f919908a62e1a6edc5c90baa1b0440082011b3e344c12c8db29aa735f4229807f09e614941c984349a1f1b0432786450a4e0e446878d3b1aa6133c6ed81a3166a2d341be8b289afb14045f1c45d00fd20062ab804f00a6283c4fb827f0bee1a1c475894103ea451c2be47898d7617244f686230b22168c48585a105ea0bec2b181eb0f121b0c4b58d7d122d1e262b181eb0aae1b04327864500fe1174229845923e60e543c4812b10022fac6628be2900335f440051f3a3e604ac3c4c2dd0d8217844008d7d17d62f8c34387889afb0c740ef83451af920063618bb903be362a3c4d20704561b0440082d90eea1dec41787950f122114180831d23122faa400c6c11866300c2fb86e7077e2002903c295052e2ea23bbc8210eed47ce360864f0c8a47ca8ffc667102320844088638a3e7132c90151ed90321f328c0c7450e1f209c3874cb790321d224f6c9ed196d331634385f7198a132a8a3d16b0dcd369634385f7085e33161bd86e722d615ea65bc6450c7a0d2c35e4ca1a3aa1e324f6c6210b22168c48585570b421b042e985c909a227b45078cd1241e37ec27484fd196a148403f846301c60a2c2178b9d06f617ec34684a1228e15ea383c8290e0d27b631085911216155c2d085d30b9227b427e91e4991b058c5eec0ed00fd27b6027805513ee10bc2fb8687134a1b9c420880b0ff2466427489c09217166c2d085a323e632dc4f68bdd23fe1b0c6e7828f12152f768f98cb713da172436186230b222f746e782f5191a0cac5d94c8d864247b2485c2f512160be44ad83211211242e4ae832112152f7621b86c10d86333463189e513ce331403f82f50bee114c22c8bdd194232340f583c10bce08ac18e8d7d230209046d2520581de01fa8f9ccb713da168c2d091f2a3ff27944f391e4a3f706ac1ab51f39b9e47cc18e91faa3e71724361895d12b647fc8f9807ea3f719442e4863d23da0b3401f832513ce01fc8f291f38c4603bc1ab51ed864a2f7265bc9ed0ca21914361863d0b36373c17d86bd1b82057c1668d2905522f741928bb293db18f432291fb0d7a166c8f685c913da4814903862323e6482465b520f9bee14dc6fd4cb78c8a18f435e8591063613dc65b920d8bee482e3439154a41318f432285a10b461af436085d30b9214b46fd84e90a420a3c03f9107009e10ba903cdf70a8613a46fb86c11bf614842238516a40b18f432291fb240313f435e49ed8c8a18f48fd86bd09fa1b042cd863d0c8a47ec2d185a123e227b44f586bd0b9248048f2862308a613a4901c5211bf5480636089ed13d6172428091f123ca117431149cb9392272c03f51ff92ba256c8f251fda17a1dd28fdc2f50d860ce28fcc4e30dff017c37f87cea3eb47d437e51f7874a053c29784e308861f348fac8190f7947ce6f485d3008600f41ff8dd319ee0f5c4bc51f193d627b403f51ef81ca01fa8f6c6c318c62adc0b791eb9aae)) (q (ReplayFast.packedGroup 6 0x201640686388b77201c2dd4703900a16ea02fc70300bd1c06380805e8df71bec02f46f98df2017a417c171060618dc18285b90c6216cc370883d0fab20bc3ea850a8ad3155c2b4456b8aae15aa2b6c5570ad9103e02a840e85db01441764ddf8cde377a7a7c4471e9d23762f688dc880717b4201413d8d7e04f236ac6bf0da946c636091b0a35b1b048d6426f842a09ba307c2130c1d495607490fca24f0154893519780a2465a8b0c6bf22c1494e2fe9164a10f0154843511380aa444a88ac2132229443601f910ca233086488c510f807e443a928c08b21f907ee02981fa83fb014c0fe41ff80a607fa101c05304050e4e02a8392872f01541cb439180aa0e421c7c055071d0e5602a83948ddb1b04376420180a608020f2c04103c902ae01e80aa86cf157c1b34129807e04a2061c04f0185031e02780c68b1715742c5413780a204da09dc051027504e60288138818b013c06240bf809e02fa060c04f018102a601e80a8815b00f4056413580a204d20f1c04103c507ae02081ea83cf01040f341e9808207a21bcc04306f10c6636183188aef156c2bb46db8d7e1b6a36cc6bf0db11b4e35f86d2a477013c91d4f4780823d1a8c2c0532309493e192817121e2424a377c243047e394200ac6ef002949361ce81d2a49702fc0499249812a1762416c82f105a1b22923c6a5248b2074417882d0d8d3cbe7d28fd5033e3afa1b1c3930abe0d8c32c4e199c323b940c38f2ea48719640899020a483174411b82350cb211bc2388030a47f3fbc833852f20d540862e890209b33052c01d8d98a043173c04d91669ebf408481c82d51ebd48f6016802507a1422e208853908bd1ee62fb857c8dcf17f420586e721161ee291dc0e5082648ea207c40f06c20e4291dc095018148e6027805304fd48de2ff80b321d244ac13152358bc2077c127515fa2be48ce02a84c6a46317ec34386e6a45f0ef421c840aa40319b49004caf8d0e1a24657522d9f56060c72a522b9e3206047d852278d2e19b4906c4e90d792e5e2ff85f7172d480e27484c6a2bf1a5c26384c906c60e426e9c469092936be3368dd289ff13fc6d75145830206347174f9182b2055c35e4f4f8c0e0f1c2184f4780ce008c0f34eaf9d2e37fc0c38e7c9c8f3abc7a381a31f2132867cb8f4f03463ad24afc01f004205da46ec607088e188a3fcc60708a6188a3c3c041007e32843c3833b0ff20c6c8a282f505911fe63c3859106760cfc650859b0ff219bc6ef829111ba256c49889dd13d6243e115913d0f231e443ca920291bb179446e822b121e44f4183816f10ad243e331921091bb0cec19f895f241a25ba3fcc7870b220cec19f8ca10b3617943fc895b121227744f5822b0cca23723fcc33b0cc617942c8833f0ff2198c2ab85e511ee257c4b781df0ad2462c84887e88ff308ac3fc8919121e23762fb8f8e8ff308ac0ef82951002488a3c3cca10b3600fc02088dd1c8e19bc17a8ddf05920a4418d85910bca489c11583010f0e1e3441d880b10561fe4915915f11b148ae8af893113ba487e2ac85fb0d1e487a913c5e512b6232448e895f0aae198c0fa85fb0d1e15f487ad0f50fe547d6331822d21e5391e65088dd228a166c723859123ea230448488f7121e155c1168297244e0c028facca111ba451472385910b3647d446c895b13ba3bec914c559244f07d434785fb0f1a202c3fc857ca3eb328446e91451c8e1794149866523ea232490ac22b242547d665088dd228a391c00d85e50cca018403781fb242a077c2c8804123ea257a90fc1f50af94516192832b11ed43ce2ff8f8e9eab05248944ebb807e010c90f46f78dee1e1a723c8dd1c8d20e641d88392315391e478859b0cca247449888c31df6177490848dd91ba19bc14c8dde91bb0184037801b03f61644020803d0b360cf475d8f550d16237419588c1121e17fc11481f521e6391c1219144a1e708a42ff823f228923762cd8591067a3aec46e88d912124304803c5ff0d16454a46ec59b0b220cf475d868b21e623742ff9006a1e71a2c2fb9007a2a2198c2ee90f29f97198c2ee86c89eab0cf475d893111e2230c49a85dd0cc617fc0ef868722a2488a75dc01900da018409a801700d602fc037801b03f60104476891913d6250c45d89fb0656077c0fa90071eaa3aec1a481a11f95489671d8ef2a447155c3f485689eaf40347ab82d5200d1d5e4058756a443405478f82ab20a9487e27b8490880700f40218457080548760c38d42a16b181c22784329df708b485a4e379f1238dc0c38efaa4370a0412e52199e0e39140c38f9aa3a3181c2278622a25b118c2834f8f8d9244b48e847b790161eda71dd2171c76061c7c75217830206347155215845a0a54909c301242343d43c344a9895219626efc03f0082377a870d0e12279483e1518658a40f08b41805203908a462a650c59113ea166c4f285571942178419f8a0d0d0e17dc90189150cce077c2b487e910761e1c19d893f12d208ac18e913ca4070cfc506803f00820bd4164833112d2220c86688b68fdb0ac43b8c7ed10161dc2650cca100de01842c8801b03fa23a44fa8041127e47d60fa9008994316444fa88e90bf6166c4f28557007e01048fa89150cde0bd416482cf127e0c6c19882910d1e07d44b4857d045232828fac59b03be2792650cca1060147ce2e68622a1cb) (q (ReplayFast.packedGroup 6 0x4e7606f80aca73717fc37042b38ede0aca9ccc5c506314e5e32e86caa72b1c2c3905393877e0f7a9c6d1bb27194e468cf8734a71f19fc371538d8f9e13829c5c6890dc54e260848136a70f18bc2d88504a70b0a4c16c5383908620d437286e30b4e4e0631286c6a6ff04b416c537d845a424a9bdc33521654de60ea83690aed4dde33f9350a6eb19ec32c536f8fba1f6c8ec884326dd4dce0ef86670ad14dc685e90c6a6df1b9437185b30c620c229b6c3211df54dae2ff86e4a6d319d485953678cea0cdc8595365845a431a9b1c22d0fba4764863536182e20c1a9afc1df05614d76884842e881b0f04300840c861f0c3c32c535b877e471a9acd18f0bb118e63bd8638a6af02cc1de826326ab1bd42dd53538cba4d4685686c6a69f0c9c0b7930ca49f13a433684690d2e489c264865905f6493a9a6d24106314d2e2769340a2bf16d428244f1a44e13a4278915ea6930224018534783623e629a2c5e50d8d4d0e34a866ea6831a5c33752bd8cca4af299fc46909954cf62fe90e8a6771a4c337528f8bc64a3a337c66f05ea1af299cc12d06fa129299bd0a923254cd6345816f26514cce0a98134a6630a6418c532fa4624cb68b5921ea3af1a3c0fa921f23ae0b5a995c5590d1e2042994c7e50dc513c603884f0a177180485d5327852e05c418485b9238d4c9619686650d954c8e115832522794c86059860104bd4c4e0b8829726254c7e3f3882aa37b46f40db531d85ba489a984c16f064e4c2298dc29723854c661af8494a45f02cc300922ea62f203425153158cba4a02989d1cb0a0e16dc95950c98cde4322988c12d0d2246da205c3c101661804205530f852e0c0a986d0f106054c2e0ac8138a61343c489c530788c608b48e5530580ea01e40e1530382c24c060e1807505f94bfe2348492a5fb0a641664f7d861a05e276ccf7d03423b6297dc15502694be638e86faa5ef184c2ec52f585321962979c22b060d4b8633f92e0a2bb17748ae52f1846e1332977c08d21f94bb634e838d08d2139426252eb8e76065a974c50925cf1f6c42186e2a5cb1a6430586eca5c7118c34492e18cba454e85485050b5616c48a986c6a5bf135429952dd8fc61f84853d1a92122429a96dd0910a0a16c436f508982da422296cc7630d914b5e0e581e2a5ab0d7c1c752d3833a128a968c6c9239a0c0a967c16b24e94a168cf8504901b1f1c40645138a264a12966c8110fae1412965c5dd22f54b26234848ea58f04d426552c5839e4b0e10c81faa58320d436352bf820e0ae409452bd865a1b2295dc36d0f26017a95cc5ef0ce21b4a95bc83b085d4ab68d487c089e31a5c278807d00f601dc3368469220e0ecc95652b585ba0b2a959c7db10194ac604880bea55f19b427d86bca55b125426592ab820204d2954d1a910391b3e1de86cea54f0424925c1570269457e34b915f02ae04d492592a5805a0e42951c65f0d4d4a861e084630fea1fec1e591df0f8e142c20681a309494a7e1e58504a53b1f0c3eb529b82ba04a294cd28f0a114a5e04880c6a52b041c09452938e021dac14152918a1e1552947d12f0d914a362f286c88fa706c40b687d2a5171c9c37c52898a1e0ddc23484e50cee123a8d1c445078e17c428791a2a50f17c48d152858be61b4a941c09101810a1e346928310810a16143828500fd4a0e8ea87a0a11306c484447d38a0e1f4c29952818bc61b1a934c5f30ce649a2409c439102549d61169274a4ff0ccc875527d8bde44d293dc65d24f3178c9309277a25e1b1a93ac3270d9249ce8e68304a4e30394062526f8be642ca936c611235949ae2f992698a2a1b4a933c0ef038549962558502a4c71bcc298526188c6497e1df8504a4bb184428e86ec8d9f08b419386cea4b73f240ce8f84a4b3086c0f5525787821412927c10b026949360848134a497131c26284710269488e26a86a4a42f08b418451f78436078a8edc1a12005466634991298c221bb288bc0e3018942ee11487ea816302c485d442d8b9610b2888c35f0725441684b87f4a2070efc3f550ff829a44a285dc0150df1422e3339222a10b01349264ddb843a44126bec22b249d20ee027924a9053116c6be4827877e476a053c03d014d20860209116903f036c8fb48198d1a466240bc0552221205619390ba902717e4842480b87c6422a3dcc5590f7120260c792168f1301243c447a18ab21e82402c0531bb5200e0ae90fe8fe70d3488145678aae159a08cc037023115ee2ac857a86db00ec1b640a3806a028a099c049026504c60248130825f0124097411d806e047205ac047016902e602380b8816f011c05b41f7809607da08fc037023d0dbe01d836e823700dc08d4381809a0e021c1c04d07050dfe026837e870b01341c2457d8ab215f23f3c83b10091efe41d87f28f3720243cd475190121d42385c8090e151da640487688e2b202438a47a790121efa3d2c8090f4d1e6640c87988e9f20643a7472b90321caa38fc8190e3d1e5640c87a48ef71e543bd47738f2a1dca3adc7950eb51d0e3ca87428e7b1e5439e47c78fce1f1a3d8c7e70f611d063f387408e771f9c39d47eb9016200a3efc821103d1dbe410876e8f3f20843f547938f261e7a3e8c7930fa11ea63c987a88ed71f7c3b5479790521e5a00ac82700291d36413874c8c73205c31c480d902a18e2403c8130c71) (ReplayFast.packedGroup 6 0x531e1f880a8a98b53140c781851a29531668e81811a995306a6086faa987034c06d8ceaa9831c7408f54bba976339c0c68d1ca977063ca5d54bf803e018c054549185865242a5ec63f2165340e02580471a05030e04480c2a977064466b549b8756526aa5cc18101f236620cac303032a52de39d878e9b7b04c46de84de8f9f054c3e754b58e1e02d2a59c7450e4e04baa48c55b0ac25242a58c025015152be6a58d4505563452a56c141026152ae05494a9804a04a2a53c6470ca615742af84cb099210541c854a5860e528e2dc850aa943156c2b081e8a93f10749e7549d82de44b2a4dc55d0abe12ac1c9549990a6215403f4851909e214403f54979bde379c2978d70a92b0fac1d78378a91f00fca47549399de0634691503f9ad633bc0c681831a4640fc6a854858a025212a48c21d03cd34e66ec8ded093a34e2a47c1030116459aa46c7dd23b20c0aa45c3c10a11522633f86e08f370eb43cd44bb809212ec74a46ff8dfe137a25dc04d00963b4c75f85890975521e15591b582523a0a885c1cf054512ee0258ebf009a3b4c6898d11236a07fc01581cf290e12ec8858136a90f013476991b50cda19dc1d685a4a7bf05649ef51b58096086475f47cf820204a23cdc2192369130e3cd87ce897712ec2618658a90b1d240dd510b80f601e48855483842e07faa40c10102a604daa3fc1c703c5128623184a096af19943318b56a8fb4b0c2c54f9f843e15da785cf9f1c96061c785503f82be443a809ce612026090481f547b8bda11640738400a8f3038495854558c3e18642ec537b867a29049bd9455146951ce231850aa8df1684a31c5a300fd50962728552a6f70cf4520937b08d2518c418882b0fbe42448c58a3b284a1b6c2c8944f147a134433f86a4a8c7518c5159467218228faa12ca330bfa5092a31c299067a2904a338a3f0db61b0ca37883d231651b451d545d843a07aa9bdd45d0cf6518c51f85eb26f5518ea39833d1482518c9c78a3ca8c7518c51a945d28ef13a49a0545d9456519c51f945d28eb20f48d490c0a8bb0cf4a2e8a40a8e71b6ca38c83d28df46a49a2546d8aba1a749ba5369892a0fdc24943358bd60cd49b4537588d24dd2a35c68908c6454a947d28f24c14b6696c86dea8d3118ca2d54558db651542319153147e519e19994658ce61b5240cc5591031518ea319443147e1b6c231833d14821a248a954638936518619e8524a8bf19a436a545da11a28b2a2dc6c7225e495aa2cc68309aa491a954d2a90d491f9e14986910fcd515e1c6944f099e162c1768219005607eaa2ac6911459514e0968f50a8a3055c09c544f871a1a7426248c58a022312a26c659020e0a6494d544b8ce642caa24c3690acd49ae336926aa18719dc8615447a88628faa22c6e10b660c02a21c5eb226913be2778552a88318148d6543f8a3a4b92a1ec51d233150ee10f81eaa8734a6c35e543787660de2a18d25714631f6c41a86cc8db71b6c5208629145a0cf45178a110456472a36dca31147e50c451e865f147243aca188a3d0cc228ac5188a3f066a1b6c5175435866e1b5aa18c59b1472199c5158a31147e17aca185433877e0f62a18ca3126ce28faa17c22b060150b62f99366946319743318a3d0b3628e236dc22b0cba28fc32f8a390bde18ac31286290cb61b8c41e83cb217a0c0418d86db0a0a14541df8a30a85719cc36b52f18cae503c9788318a56b210441f897d0fbe15a435381d5256950a632582caa6731f0c99c542788d2140aa12c6e10d1628b2a11c66506421b223bdd21f03ea1ff43bd82daa843168c3c3807ea83f03bc2a481c2a83b1ad43578658a83704dc086c10d02161962a0cc08901be43f23d4c0130016101c05b837f0e331ea438c541780564beaa0ac0f70239504e2de85cb07fd50461fd83e90bb1503e14f82350631503608c82e90e471e14391474d87360d6c08d93f506d915be3a681f704ae02fa1f6c56f07da0de2a05c58509620e4aa04c5c50bae100230dc02b004e05f230ac61b0c2a1762a03c18d02350dbe3cb836f0ac607aaa02c0f90302046a4f6c05d00b601644f684dea8071aec1dc85a5280615da9f4c3b30bda4fa2a01c6bb280317a42d253ff8a86188a33cc6790aed1cc63d4873088670d6c1b6442d885a10ca9fec52f21011c361b687930e194fee03c8502a7f301cc2814011825e00440fb53f7875a0e529fac7930e494fce0b18502a7e3042417653ef825a4ea47bf53ed87ca0fcc2ec53eb841e00e402481432375201e8ea8806a7d315bc1bc53e7821e19629f2c0f702354f8e15f8128a7c3084c0fd53df896604da9eec6bb05f94f6e07c818702354f6620a84bf071d4f5e04580a8a7ab025c0bb53d3810602dc05187070e214f4608c93a102614f3e04480df0181473e84890e3239d4f3637093cba17e0c029e4c21b03cd423e021908e80bf46ec02f872d0f5204cc009837ea78f0e9429780db03a5128634184d509414f1633d84cd09294f0e9048566a78303fc0974fd9819e03347ec53bf810e02da9dec0db01a23aaa9ddc72b025d3c3601b803b00723c329dcc64b0cae13229dbc22d04bd44461d39110a76b05bc93a53b38d164d4291bc1f5246d4ec619793af8bca1b329d6c0a103354eae07380aca753055409c53a7869a41529d2c0e101894e8e08c93a18e3a1ca29cfc08b02ed)))) (q (q (ReplayFast.packedGroup 6 0x5faaf4c0a10bce0942af3c0e90151579678d8e5f031a3faaaf1c5e70fd557860c98fea87f33db40d08ecc87cf0f9c1fc85d8abbf0efc28555dd81d202b2aedcecb1fd606847b5516d805245b278bd50924a9396678b8fad030e39621c5c055071600c2aecd1410a15575e0759250a0eb0df483a52b78b9a17442eb92b6abab00a406055d38bf20df4950857eaba31f1c25255cf8aee3e7c0f155cd877e16ec3f591d90fb2209a8bad16508c645d2ae5c08b01551de60fa82d704ba1d843bc54298c7650a2ae4c0930631571ea28813902a60b3284dc29702e2118c84d930eab8b17743318568ab8705c499455c18d92473489e55bf82da464a9aac3c126aa4c82aded5b5281d56ee2ef855703be08a419487ff0ea642da286c1710dca1b8c2d985b10c5e1432adcc3ad071d56de860876326d555662ff80b32ab21b82adac027005605da94cc3bf253156ce1df95a29c9702841948e4aa84748d43ad883697c7116c5f1536da84647349b655b1852a0c74a1755af85c256b634286a6a6af18049ab54218b4250829a6c6c3269933162ac8cc49b4b15646d24005873e0012261c3a3098553860a394e0a81b0524a0653c7829e4f1a920c6c324810d8e02a8362a2670efc8994ddb8082376a870c68b21c143460d190d0aaa719fcaa95503810e540a3d4c0d10f514cce0809332a8070894a01477b8d1e1dea410c213104156ae14b942eab4f182cad3558982925622902c051240909560a48254aa0b0344a8254f5828a53d2a03c147280d4f4e06593d2a83f056ca0f4433873e10caad4c14528294a8e34092a288f7087c23d5591883a49c2a9ac21f2b210fb61db83ec882f0eb420b53c5824a4f129eec22527b9541e1d99506a96b0864a9a48198bf22062a05c3b928154f661d493d8a77b086c0f24fd981a23f6296ac0dd27791ee634387b88f1304fc3c447a18d0e1e82402c2151009200e01f88028ecb033c14194b50ec928be9bd8a2e8977011c25d40c381be030a2e0c3a725a9103e1d4840e827b170409e460f838e183a893c3a7224d44560209114ab4f1a64a3e5583853a560a6b7c14b1add569634991b0ab4705bc28455a188c61432acfd0dd060d56762d385ad2799566e1f88622aa7703ac056448d875210541ca447b876654ea02fc47b091a1962002c04d093a017c00280030e5a04caaccc049028a1402acbc50f0a4d4a0e072841d250556562e18430ab27184c21755918aea079aac7c1510a01002601d87990a0200241b6558d81d249423ddc0e3256110fe3dd843eab1717342eb8434ab130aac08f558781d60fc49eb50e78446439aac2c099012e176220bc581082e0e42aa2c0eb2a89560e14d8030ab0312ac291557f805e07929f0c1c727c155f620e80e508bd55ee30383c72af317b42ec54338bc650ca902c155240947f614b82db23fa0c02261c4c306d94bd636192f4aaef17b41e38f4f2aeb09a4ab9c0e310750f661de83d8aae34af4149931eaadf190432486bcaadb0ea41c850d1aa0203fc868556b8e1e1c9c05b800b025d4fe603b93f8aad3302c28e8c1caacf146c28e8b20aacb2114372556385320cc48645561864a29caaafc83312fa15b2aacd559034d55760aa924caab7038494155598e82210aaabc49d20c955560739250a11f17b41118621211e0ff2aa9c65d25b1535607b94d4a7cb04fc9f25551a8da04a2aa7c4bf026d4f9e08893e6aa9b020caa650c38be2430aaa6c0cb0145552e01d83a1237554560a09514aa930ea420c838eaa8f109c9e7554587de02a2aa1c53b28c205e2a63c0eb298d550620e80e5018154fe0429528a78b0094010801900564f12a9ec2a502394346868812eaa7715d42d255398af207faa9bc02521f9130e26184dea7bb05949ee55358b1207fa0ddccb7037554ce0c39526aa630eb41c954b3a96606daa97c0e70151046608c952da24606daa95c0e721f954a606b83d70145549e04280a2aa4b089403f5523818a0cfc29454e38f0a1cbaa6ac13f29c65352a90c3d70e99547e04180cb016d54763a381bcaa37087c88348bf917e22ec03f55198032008403f5517802e007c03f42c5858a0adc32c47238e46047aa8ac049033a46f2a89c3b5082a12ac1c755118016028aa87c1290cda041aa86c2250b4950160a39404aa170b048865509811a023c2ec54fb895e53eaa83c57506f151fe109947eaa0b101c05b55038346096405a550183464efaa69c03729a553fe01b814b074a534aa7ec511285553ee0ac9388a9f300f4073807e8827104c20f85d8a9ef0e6c1ad837f06da1e5c3d1526d8cba1b2213ac51f24d909a613482750bb153d624e813084ab03e41558118849b09342d68254a9e714ec0e142d38ae60b4aa78c159095e04daa77c04b29db1c04a75c78505d135be08d8d6f09bd53a6213838ea9cf109c94154e588d213a43368494a9c74e8408d40058f4a46ec002837ea90b0364a4254e18372448c08d54df874e109c96a50e781e2439aa6ec03b074646eaa6dc087016920264048e09030a383aa67d4cf0322061466d42ad9a3235e46db82ad1a35536615481490231535e09f94d581ee04baa69d1bb0e42046aa68c0df011202faa67cd4d0306339aa66cdb7032233929e4c55b0ac24f22685c0dd019e342aa65c51506f13466a658d1d054e3462a65c2a9055635eaa64c0e50112) (ReplayFast.packedGroup 6 0x5b40508f9b275638ca62fd15927061b8c3ed862f24bd311e2748522976b2c2c53b816d176a319c6238c6b0cfe49a46348c4f8cba4cda623cbb518ce2c2c53b816d188e1f6c41a96e924d231a2623c509188e141a5dad329176a2c2c53b816d24d631a46278c6b23261f6c41a8c5e989f0bd4b7a8c5716164cec91384d1189e118c3e95329961629dc0b6926b18d24c94415919f2b7e14242838c6b188f0f042318c46a5831f948c993290dca1f6c31285a725815bee1218e74adf302440bf56f789ee4ceab7ad6f52dee31a4585850f14ee30f40b685e3077e14243ed8835065e1b32a92c3b72a49311e6278275188d5b9e0bc96e6adef1444b7acb0b14ee59f60bc967cade70efc8ba56f18bce028489956efa5ce4982b10c53106f65882b76c02b23ed5bae1e085fd22e9317e8ae859b18bd5ba632e9344adcf05b47e451e788d2479a3a7c215039a09940fd40118e561d3c00856e5810602d2b71c139026a1a5c08656e18cd21b4ab6fc3bf0bce02841ee83a127255b760ad910ead3f052c07c969eadb71c8408e47ad8142179c3d656d9878e111c1fe56d78fb21ebc9c956d58156572c11b8318a53f0efc94f56d3804a5b460398128a567498423192b28563430419581df056220c297bc23125ed5b3eae2920922b95b363ed95b2ad8b17b4b6256cb81ee534a8d2c6c3234957860c695e0aa07033ca8147a9873a1ea2976c51925d915fe343857eac4f17b4b1353738bc24dca9b3c5eb26cd4ad632f92b4aae31994ab854ef807253ba3f6c5e126e6077c3f65669852e59a4b5d56c98c7646c2b63c3b508bd5b1622b8622ad871d7413145b78fae1f7440891d90b6e0c1a31cc63905b159ce2f29672a86b086c1ab46758cea50d2b0fc5ef2c3d0f6621c83d8ad831f8c298564b864e592c8e6d1cd2d755afe2f79366a29f07d48a7921ead7b1bd4131511f8d821a6c32c84cf223e05640868134ad770a5c90356b98a3651029e8c0f727a15a0634e9680ad3b0d7c1bc54a3a17a0f2ca5153798e3e4f928b9d08d0d0a4de4b4e883d217a0a5c8b9822b218e289ab5bc607085d5ad606991bcabc717f4af154498bc6177454250a7a8920ff240dc81d214e206a9acc60726b136f60a28dbcad5b19ec247849306ea5ab2b08c5e32c215a76192969cad33197c14b82e103be56c418e82b10f1556be33095aea6f35a64a3250b7a6f242da8b9c16f21ae45cab59c36909a2123ab17d62f2c995ac62c690faa2e70c242d985b922e55abe5a6858d168d5ab6093807ead570da424b56a98782568a286c82f217e1432b53d1d9108a1e3c3ed84630dc216c4285568d88ae5a32b52c4c90d3a449ab51c60904fd5a86272854ead3b1a14b4e569fa5f20472b4ec65d2b395a6e272944ead330c6cb4bd5ab23b2211484656958de642bab40c38d099d57ce0b795f2acff0bfc19c559d852e5674364967f2d015a4eb478356a5d74bac3c75691863e2d72b47c07500e60bf2b46c5ed23655a2e0c58e44ad1344941ab48078ab2201c90f568788ae1542b42c28906855a0e059840ca70b0b849c25681ab3a4b62b3fc82b0b66438c89e567d82da3f1ab3dc22d0bba484a968c16b25a159e63b1915cacef181cabb5675821604eab39c3252c750ac63b782b0ace30e2c2c5565d8ab25972b37c22122354c7e2ab931f22b90e261c48366acdb05840e142b3856620c2b35c22b21c159a60fa878b0eee0b5ab33c02b02e95996086813aacc748a489c566186564b6291bc229246d597e1db845eacbb07d49ab54a3a9460c228afc831105620448cf915ea53b04b40b691b7253a141aaf1c3bd2bc5453e8a78262acb7086410052a1852e05c495056598bfe45be896916f22c9595e14488dcac671b7c41f9633107954be045952eacab077c9b987718ee20ad28d9c289236552dea5b8198a19b17dc86653cd8bfe08b49e65653ab0a05d2b28d0e30fd157d60b895f526c9582e1e0960aac9f17fcaa9564d8bfa1b7aaffc5592bfd15fe2fb857ea1e70c9411585e521e549ce93986caac970c9c365564982e243c49be56478bca4db2b22c0e10181590ea9d9641abba188ab1fc69b0cb158f62f586d2ac7708acae042bb85761962b1cc041007e0b42b1bc38d0d3a1834a3e534d8d3a4d32b1ac1f50afd58ce40883cb22bd58c6973912cac33111cb0c9628ac5f45bc92b51a58c124692abbd57711b958b68008f2b031a39d2b15c3110bb158a62f684472bdd589e2239625878e0ffa9d1c0f7027e4e8a945d28b026157aeac295eaac47064c7115621886e10b2b0fc043008215dab0ec0630061586e2ac85f907821faa3b9c773106d5866a0c842e8f7b1c7c3de5617aa1202aab0ac0750b49584e21b83dca6ff0a4c348937eac230ef43f5560f83463b72b06c7690e591b3e2f186010d9d582e30087ea8ea3014c02a858a83ef07dc3a8872cac13156485d5607877e0f720fec1c703f94e8e9d1812eaba31a342ac83c106fa574438155f18ab257c2b02c0732961483e016802f241d580e41191d5103158062ac85f90fd557fe2fc87feabfb16e418355fb83062022a52d19f21c65292afcc613085557de8cf850aabeb4a843c595f38a1616d440855f18d1a2042950c7d70fba20448ec85b70611424e1be92a1103112660b883bf0932424aaf6c0292bd957be1e38400abdb00b40bf55eba7ce)) (q (ReplayFast.packedGroup 6 0x5b02030c825129e181c412894f0aca25ac7fa894b00a6008400f8061004645648ad882b233e49844a9851f095a59c44b8918b14ed456e98a915d12ca166c4ae4f79879646a492f862925013ad641c8a768acb17ac33986d30aca10dc412894f1fea252c3038f7900a6008400f80610046019c03488611d6a254c25684e92ce2169275ac4632de1159623988611ef22574412894f1fea252c027860700aa10bc2e783bb1d6a01940298021003e0184011806700d2159428185a5095a59c22b2c6730bbe17ac2ab86bf0b2213a4a0e8a772166188c4a9829106360a0434691bf25661f643d7875701424e4c2b2824c9feb181c02a804f078e456a7bcc0230bde19c49b392b908fa573a412c8250b36209475a84d112ca3de44b5865d1fea1a9440e91a923fa21827fac67f0d0225c47b98a769ef301a4202895700c6008400f92b924d212044a5845f297e21840be84391cda3f040c38f26904b20944b5840500d2018c75a8f7924d2117a412c95d0cc6134441289711fea259433f9695107e1f7c3524ff592ba16447fa8a76904b25742ee86631ef210dc41284e928d2254a412cf7314ee198c75a895709a2259434086a524c620927bcc95d09a23de44b5866322e22594970883110561f7c848969512e23dcc53b86810d495a562fe9488a5c345744ae517192ba3de44b5859114ee5c543fa881909d2254a7fad1c512e13de67bc89711fea19a42f5860521663fde1a386229feb3dcc03380690b493de62fe8eb512ae13447bc89650cfe49a436f894b2d2a210a7bcc6dd080a3ad427485209ee7182c34c87509d6b14fc29b853d00aa013c2688eb5129e146428e895312e2118c8b88a770c1a1d4421786950b86259489a92e112d53ad644b853d0a6e3dcc29f80550042007c02784d11ef23ad40ce817f1d4d3de60d08ff5080e3fda7b9c055009e01447b98f79080e3a428b8c68d0042007c02780510a3a225c0bf8971194217dc3709171107e1f0c969532587560ed42154773865a4c943b982b4aa371794b8453df8082546a259c3ab27be12ccb66c02d071d5a9e0288055099d59a699984c88713487c53b4371878e0dc41c452eb8646028497590ca83530a5c0d4566182ae4e22b05d4310c66582ab09c33729f909860b6948a84b709842d9825a971b17ec5c655df864a08ac2ff8f8e99735b3465c55b98bca59828fec5e522930cbc3644cc18796522a184c4632d4e528c184883d02f532fe415919f2bbd316609691fc967b1a348a44aad8d1e59a24e7caad197e17ac4e78c59155a32fc66087db167a05c4b9f917f8ce61b4a60dc5570bba45fc7e54aad98362ab2908d211060d51161c7858a9837306c4e78c59279705bc2f2832504564d3484a45a98c66189c31686350b514d368ec88370d990f86116830487b70f842d583daa5e715742ad85a4a327584c8d950e58bc6581a7c7cf8f21ca18ac9e550e58dc218947c74cc1955a273c62c832319821e3c4e78c8718b133064e78c59052e306a65ec2970d16511265cc3250bca08ac3c7883502de32a6364862b060d321e0b792f297ab18ac36443618b160d84adc4b8dad7607d4872825c939f464c19d8b8d1836273c65e85ff265a5c324e8c22505f9273e6438cc118361a2c19d8b8d0bfe08a4a0789d1139e163465c85570bc25c34420883f12fa1fac3bb87c307765d145ea867b05324d3418c8ca90b9a5d1ca3e86492e95085e33d93e103f6085c165574b967a321c6608c1b025a0a6418c82370cf632e42f0940f13a2273cba482cb05ba0b6431b862b0946159c268836906ce4f140185749843e0792ba3cb3d190e330460d974517aa0a644e789d10cf64d34654812d06762e342ff970d107e1f0c345837b08c61292ba2c33b171a17fcb86884112fa16349b98cb8ae1b43a460d4cc186622f541998cbf218220ac848833d06765c3466057439ede06847674c87990e464e19e8cc0990f5d0c41e83cb02d2464c2848cbf077e321c19990a4ae87423460d5169a33e42448b451498bf24522ba0c5e325795cfe28483bf0a2a321ab9ec67b008200fc167573b9d923da40d08fe6ae0b0c9c90950ed82e20f04b82878d0fb243b49b2573988c657d2b9ac17107825cdc3c687d92e695cde1e0971eae6b142c31b9216a4471a0c91157338c0651f2b98c3ad07215c7e2ab971eae5f05ac18353c38bba4f0c8ae572d866205e2acdc5cd0bda023492a959aae57023492a572986620d0ab93c33106315c960fd82f12d113b5ea8490fc9d6b3ad429f8ed6a5bf06c496f57238c0e10aab90c20f2b894b6e8cf92da8dfb053c06d86fcae3f178485d571d96065c6e19d8acea37305340de91b905d15c668b98a68ae2f45cc57e5715a3524572b89c33b26f55c46587833b15b15c3e3448aa2ab3b0c94ace5029a07a3b2c12c9028ae1b2e348c88c1aae1703a49eb57098452425ab83c58b0b495c16116960aae070c9c87b57018f5e1ce2b7fc7db10864cf46175317852e04b43489316835304b40d450938d1a424a08cc0f9028e0462b7ec68b2b39428e8cf90e32145515e3069456adeb18742ec457f809a012c2bf53298bda469293bc14329d945c68b8912c98d713dc634c66d0d79319e308842a98af0eac1c94c3d8dd219625dad29304221a9a585c5e30c5e189493b925e94ef2ed461e96f518ae2c2c53b81790362) (q (ReplayFast.packedGroup 6 0x17840ef9655031a337a5cdc55b2ca22d2455c816b17351d962ae85610ec9144e0f3831b11de171c2e8855d0ac218fc5dd8b5f052e08ac1a3830114ae2bac3c7816b0e76333c04e9419032e09fc0d881ff17b201d42894ccf97762bac52b816b0ac2156c0f48b9b82f235220f3c8ef1a8a331c0f386550ba20c644d48db71a020b84323855d0ac218fc19d820317361af46c893f1199d34064d48d0106762d7a680c6551b6e157431f82cb059a43ec68041e79352195431f8d191a66079c99982cc83cf079c5f5855b17be1774331963b1775352e2ad85610c7e4ef41654d19935236dc2ae856105aa36443b2c21903fd079e4d48db70aba158415282df03ce36440ff820304f643e487d80791a0e368c15692ab1a661d948878d4c8ecb021c0d1876483cf26a46db82a50ab6158416a8d331a9604d403c815303ce34626a5c2a5135236dc08094a11a3135166a288ef198e35dc19d8d4a9aef2e745af832d1481352eba28c6f063a2faa6a2c8ef1a8a352c19793671739352e31f85bf067642ccbab4d459a8a29f46a3c33b14813516192863f0b7e42cc5624d2b94fa05c45144d1b9a8e34ac16a8d4a9a034cccba34ccf85aa34ca663c5bf297923be2ae856104ae080c6ce88ef292a156c2ae856103ea331c667830d06620d245f28abf03d2077c6bb8d591a8a09640c18d012832337a667c55d04ae26a42e886550b7e18fc859835706323344a3c8abf065e368c12c8d0691df525412b89a90c8e174432a85bf0aba18fca5c88ef03ea0d1c1a790b30632334455f8d1b05aa557c66786bd27e20cbc6994d1b9b6e35840c794cd291e346aaafc55d157e19542e88319135218fc16a82e117ca4bf4999948f1a6634b40c88cd8a97315742b094b8a92b557c2ae856104ae080ca4a8d9caeb3523c0319250ae8f34cc16a8d90aabf0bfc12b8342a963198ca5854b984063672a58c5dd2e09525653b81f516f5333e6678c3103ea2e6a8b8c55b0abe5252819c5dd0cc6557c8ae49fd8aba1584a4148ef928a27f40fa88ee8a27144c0564ddda536143ca5849c59a4e52e46aa49a9aeb21aec2df863f206618844d482fb051e5d1cbad49a98c8e171c2e786530aba0144027805513fa10bc26589a91bba2712819d7590b4240cc35d855d0ac208940ff85c70b7e188c8e891712ebe5d842ae8051128a27f447794a703ea27146cb8d2f093a364abb0d7590ab6157c2d090330b8e5b141bc85bf0c4611741128653223636babafd0330b8e16fcbac862308ba174431f923905f60d14bad50338ab65d7c65d90332eb20bd419d8bd92ca23172bafd0332eb21aec2ae8561044a07fc2e385d10b7e18fc17d834b068a0d3491c827f2166525c0729420aeb742cca105033aeb20bd4a50975f2eb20bd4a50855d0ac208940ff855b206636746c481f52eb62e4a819c55b184e5d6417a94a120662eaabafc55b0aba331c8198be4aebb0894323863f17ba5cc2badc1df16bd5d661128eb50b8e16fc1a58622aeaf5d5c637832f14f95d5e1928323158943feb5390feaca34dccb2895b0aeab03a4ba9d51721f9110e1d28442aea30ee46c1521da43a5d3e0c681831a295d361128eb49b07088c9794d7f9b06337c1eb8d7eae97173c2ad85bf0abe532c2008378ae8f171c2df83510c455d16195832517755cfe9b48378ae63171c2df86229b87339c6e183d71b8d5c5666e8d5d04823562b0ec5610abe01acb0e570d84b2356a67ecd2b19fa06846a14d499a8a35241208cdaa43b487468b5709873a534ab60d12f23f933966d08d7904823392b53c20f042235da402c55d0ac22012b38c36909295746323863f0d7956561f7837892170cac485541d8a1e0de2970c039041e2312931cd891b62090467a52039b1236fc1558d26a3df08648c251718aba157cb9850af8ab615849de507988c65742819c1df1b113d6e00594069d6b0edc979497181a6051c0c681b692bb139c2654957877e56ea4a9c3b523dd253e660883c92973f4472282411fbd2096800907f0a5e41ea409c5bd2b291f8e01f803d00823c3c728818d1fa114c644183291229133e195832f29310ace15986c8886b204c3fb881880c310d44ab9443104a013c02a8061086a255c26787e30a62253a412c43512ae150c03090828fc7111421644cf92d610d44ab80610fc6133c4b847e39296013c02a8061086a255c85a917d129d14c683e9079080e3b82267c04f00aa42d44a78f73288229dc8d58952893f04b47ad44358a5a018421a915b12e110d603084d1099e254c21a894b00aa01447c29079093e497c8cf87e10a6110d621a926912d5133e2688061086a25ac26787e32d4e118443087d3112d1f8e030805300a2134433e869d0d2e29dc4b2891f2316145441f90331f021f7c16a86aa899f252c030805109a214c43f187e1099e0f2c848894f24be462c230968114ed14c602a804f0a6242bc21b842d129d10d6412894b00c2015402784d112ba253c21683c7086e10d429886110c1a1f8475a897092bb14b4030805500a213441e0915b12e217f48ba917b22ee254c2ee895d0b1a29dc8c58687107e1f7c90186a512c9456e03280692b4a140c34d84692d4d133e1e0805500a21f8c3f083cb2122495c8df90cf08c2254c4b8869b099d20960308055009e1344412842d129e159621c8564904b134421b85659ef2) (ReplayFast.packedGroup 6 0x33c1ba92390c42338a05cc55b0abe0ecc1bc83d306f602e4384954d0ed60dd62ad855f07660de405785c70b9e10bc67583f706ea21a4a7c8223043234546d482591b2902e62af855b07660de41bd80af1b1a2f7405c80831a2a1dae8b880ef0e2f115c6c740b9815e0dec5ee8d8d0ab6157c1d9837907a602e438b87110ed61c1c0518d152472338c1418765041233826c7c375038534562ad855f07660de42e385cf0ba210bc67583f710d20dd45198d1529f12f761d9804317b936361d9804304ae47bc6c68d9504b22f746d44d8d84ae47bc91c86211b1a00d4670825919c536366d580ef04ae47bc0238d8d069a363c1088deb1b2e15246bb4dab81de156c2af83b306f2011c12c84570c4236ac1a68da09b57082c6f58d771b5537ae1cf958e8e0b156c2af8d67075e48e41bc8cdd07a6020c06580a30e0a1c3c05c825723de356c12c8d878c423572692c37b19be02bc2e385cf086e10bc6928dd11ad6156c2af8a930766532c69cd0f5153134966e8930d1ba2337c2e7837b0b8e02bc21b842f1a4a361c23e8d390a7605e419e85269a73191c32984c51a3634e45474d878ab6173c2df855f080250da692c5cf06f6171c0578437085e374443480430b7e40846f58d2508023472692cdd106f6173c2e380af086e10bc4348043204237ac32386530c7e1954326924301ea0344023847d1a4a33b46f681550ab61584a79853b260a03b40f28dab04823612692c1550ab6158469294f30a764c1407681e524c534962ad8a930ac23494a7f820503b607946c34deb86f6191c32984830202132c54784891bd6127469b5349864a1b2268ec6530ab6157c31f83790762124a68ac21904fd337e6e88cdf1a2a34746b5855b0abe0fdc1bc80770159347666e921d091235aa68accdf1ba24d246fa84891ba202bc6fa8d150b9e174404d80430c8e194c32a864d0c7e4e2429d8d1d0226490cb0e8065038534760578df51a3a4ea29c4cd25030e33ca68ed38908fa010c323865319b2132c8108101069234740c4818719cd347666b818b1a394e268b880430b8e173c32986550aba01548939111204210c424484bf0225345666d8dd11bea122468a8193069235321bac0430ca6156c2af807b00f20194039816306ea0de29a4cdd1261b039c9868df49a7f127469f4375ad5a0dd268cc0e70086171c2df83b31a322f740ad911d03850dd6329863f06ea124c0ad951902514c361fb80aca557171c2df8d830c4548e62ad855f075e565266fccdf1bf146166f284071bb143d633193c29a3705549c44cdf99be3744329863f1a3645c42498d6b1b6f14f46c8c0ef1aef058c0e14d1b99be37442ad855d0abe35c468d9127074e0de41a788dc9a3702bc2e385cf085e557432386530ab6157c31f8d1b06f2351426584930a76148a6a2c5cf0b7e11f429f8163080234ae07381c297bb03b4323863f0446360c5ee806503860d546354d1b8ca618fc03b807b076253cc2494d198ca6156c2af863f07665cfa680d333099533ee0ad926699bf37442448df499b3191c329805100aa132a667c04f269130c681989c6985b057c60fc3b50a0530362df8c0c982f0bd48874c0d8c7e1b4a4d4c0eb07e202b2485c04f1a0123be07081c284db08541369184905309c4958456781124952289c2191d6910d666f819d033e33ea0f3c55b03ce309c289856711de10d419b8333175659445fd443583ce144c2b388ef063626a4323863f0d7a1574616855b184e171c2df8c330bba198c3118435180a43d448544358c8e18fc4d485a30d7a250c4a285c70b7e188c4148c1f0aba30b49139201182e508421a87f91819242e4a2844708b23034a10881909e6305a477c6470c7e26a435e89450b7e42cc1ab81630b8e16fc31180ef2841159e289855b03ce309c4d485c70caa16fc31f8567216630cc3118eb5043e0b2c4858baa8acf0d240f38c310a26171c2df86230eca3ad4102821f199e0c6c2ad8c270cbe26a46d88dbf1b1236746b88def01b205344778c330bba3f2c419897d0ace0e8c0ef94ee91df156c4778c26999f0c6c2ae81e7185a1a042ad8c270cbe13446c486a5103a46a47e58c3311df0cdc0ef8baa8a27079c1a3863f0b7e42cc619855b135219542b08dcd051a079419582cb1755079e0f383470ba2171c4778d1b03ce23bc6a2833b069217442e388ef2472144c0f389a90caa18fc19c9419059e4ccc68c8d2b199e079c18d855b19b22c445a482971a931774331921499b35c540ce818319b135162ad85612e91333e66788ef0a26079c5f5833b18de2b146bb94191a8a2d4c0b58d4919b60d24163921c9a8b23bc6a28d778b8e174468d4d458a26333c5f588ef0ba2171c91c89a90caa156c2b0863f1a025d241674cdf9a5a068c67f4ccf91de337c667833b1a6729f40b68b1099bf0a942e885c711de48e44d48cdf0f9e346468dc76504fd3466680827b1a35340601f85610abe0244081803099bf0a94a5081e713523df4a574ccf854a144cb3f81e6972705c40b78a2896bf05c498648ef91de144c5ce855b1726177433181e70636337c6678b5e99bf23bc2898b9d0ab62e4c3318a4123fa20cc4be9372999f0cc4b1d8b7a97370604159451383ce0cdc0f3833303ce144c149831b068e0d242b0855b03d2171c2e883430eca09fca0c855b2e2a2e6c6328a7d0cce))))) (q (q (q (ReplayFast.packedGroup 6 0x1244a138496904f0cfc09b8a0700da01bc4138a0d12864d9c48c82fd05c236e2413c33f1bbe27ac2f08137140e197c19d896f064a4d24115882b233e438c41388889a170cfc09b8a071bbe27ac32f89430526342a6efc041008619dc4ebc5e90aed270e2ab91fe9177077c7254137867e010c01f94e5138604dc75d8daf0a1e144432b8889131628342f192610fb620d495e8ddf12312036231880d262104de021803f29ca0cfc29289d7117601b40358889038606c419f8043007e53944e188bb003201b409b9453128548e62319430a44b1274a7b5215807e00f491251f58bc64a628f7c1a31ea11bb629b86eca30b195c24a51718c86125287bc171077e43da4bac5070a12118c1df89749eb705c4779d48d0a0d383e0b78e329bdb383c77f81831de537ae4ad867112d1379632e94589bb324fc48a82e1140137462f292149b7300f4020867113d622240ef8dad814239223ffc5570ffe1d4c91a4dab814222226d4c03f0086139424846718ce2587a6d3c3a72d39365603a8079295243f26c9c0d12a95363e0ce8141296532de65b81b69b1b11d424286589b035c645604d6da2ba29d269fc51f289d343652c867b148a0a4c32d86770cda19cc53a8a7914f6342e17082b0900f1a3c40346398c7219dc53a46399a1629f450b867b148a196c2ab866d14f25ae452c8a7105260b84342812d08c618e2685cd0b0cda29e2685cd0d14e219cc53d867b148a196c93c8a6d2b6e342a686c67714ea19cc53d85dd0cfe19ec5228d0d14de17f419595529a1b19cc53d863f0c7a4bb428c860714ee55dc2fb8a6d22b21b7a685d68d145d333e6678d3f283254ec1f88d0b069e35b2685cdad019e3432667cd3f199e016c1b485cf0b7e0ff49ce8de301a23432667cccf1ada032402d83690ca618fc24a8d0582c615140e14ccf9ada34fc0648d0b2a6e056c32a855b0ac218fc66781291a0a4ef41a982ca9a1735b469f8d81199e0d54682cd0b1a0a03446d44d819a7e0324a9b4d65882a3512667c03d0ac2157c6674d3f99ea34fc6c08d6501aa33546ae80c91a22361e02d83690ca618fc24a4d658c42359268fc6470ca6347c2654d659aca33d26c0cd3f019235dc6b6ccd51ae1359606b8de69a7f33d469f80d519aa361c2a38df49a7f33d406b8cd51ace378c29d8de49a3f0ea4a534d1182b6070a679c15b29e5335668880d31a3e033466a94c304e256446794d11819a34fc6884d458aba157cab64d3f8ace347a69cc271017d34861ad837e83ef07dc0974d1f81b236c202dcdd100b611f46fa4ceb8e0e1c7469f481f81a650149ca8d388e0b0e748dd411f823e1c74a8e405b80b637442ad855f1bea45c41d9837909120f4c1fb8d4504461c14675881f1a42063467647059ba237d48b883b30ab6016c0d594970abe532c3828d1e9a8b37446fa91712e61347e55490f5155d33ae675818d1a3d20a607188289a7f3d6c0514d398306549a69ac18101f2534a698d5d125e534966a881811a45207e97986a1103d34760ce80b89a37053c0a08d349a33127437f4d15809a012c6c94ce9829a36e2671ca5f22e629c205cc0ff1b79016e02d80b91ae13386112911a87630b1ca5040b99ba2191c2e385bf0c7e02e41d883b325561af41aa862299bf14ec6fc47058ab6157c1d9941c817302e4249c5491b2102e623e84831a3a171c2e785bf0aba1004249853f09ca444421580b88927039c6bb43b19ba245c46fa40b9a79e344202dcdd119be02e43828dd100b60ecc1d88489090615742029127230a16fc2e7855b0abe0de468c8400876315742029127230a194c31f83b1092614ec323855b0abe466c982837926d2148c265834902aa070c07685610ab607942ae8405224e33842038da91b8e090c6754ce199d236041248dc4876315742029127230a156c2af83b11a8a0de25eeca4322e629123b5c86110fe45cc42c405b9ba2016c32991710c7e124c077876a90ab04fc9e844c58bc20c948fa42ad855a215202dcdd1247215742029127015e010c0ad805b00a20404262902080b73744241855b0abe0ebc1bc83d32472157420291270c8e194c265805b0e1255345ee8cf280b73744241855d080a449c1d7923919c23764679805b1bd93386241855d224e194c32384cb17bb150429147178a8233ea02dc0cb006a47b4023839f00b656646f5834d1a61016e02d8205073e156c2ae85a50d4234fc27047058aba1014893855b0abe35942038d671ada0ebc8b8923906f233741e9803501965534384871f23da1c142418d69073e4ccc696849d2b32051410284e10d424bca382c6530c7e345c24993e50a7a34b425785228173337c6e880b90e0a359438b855b0abe0e9c1bc855d2222449c05785c70b9e10c425f8d2d17ba0fdc6b54bdd87a6173c2df8cdd08025534244870926f2345a38bcd650aba449c20a8d6c8e0b37442ad855f0e0a0ebc8b880ef0e2e0de2382c0af1ba2010c2e385cf0ab615741d9870500aa449c88884310a324c142d2975d244d1c1605785c70b9e156c2178a930b9e171c057842f0ab637441d980430c8e157443487050b4a5d749008dd1076621a4a7c974b1a711c1605785c70ba2088c10c8da71b2609fc12c8a328173337c6e88d2501721c123b5c5491b1d131668d80ef0c8e194c24184c50a82070a1bac13f2d9502e61bd80b90196) (ReplayFast.packedGroup 6 0xc6c262803f00820f5448a867b0592434c49f82f512d245cc50043d5898a0eec1528530877718e411484c5119e0eec1ea889913ca16343bc89f48fff0a549e64779898a280433f89150bfe24fc6ec82930ef10f5626283bb119e245402081df07aa0d1c80543d5808240521ddd4650c72233c33884c506660eec4848deb052a4f3433f8687125227821ddc6390bfe08a44678333007a010402185e1077623f447481df0ffe39441ea901691d318e411485ff10a623dc47495e8877704dc00d80170c7217fc11488cf0bd60ccc11c86bf0776249642990d511ed0eee2f0803d0082010c0ef87ff201636241dd945507fd23f631c82290bfe23f44a4923511d3473c3a948cfa6ce214631c82290bfe13144c9893f21c225a231cc4c5026e23a49b3813711821314474867111b2077c09b84c511d204dc01e80410c7242944678e4b109d18e609b806d00d6006400b804100de01c419988c90c722142480c32b0bc6155c0ef8901216243044198757124a1faa480c79f10624302262cddf120204dc26288c116162362262c901098a268c860882b2122464449844c580da01ac0378071099e08a42ff84c500da01ac03780711f96306c419897d129a02841ea90b1293125367e5882b212246444198757098a08a42f1825303be23c2492c3d504a5240609b8ddf132624942628ddf1326178c2ff890112b608a44a649019326198c8798901065e2172480c66321e63f2c415909123222472262c9011bbe04dc4c984c5124b236446488c30cc625d2262cddf0bca00f402185ff04521314b138925129b0c947c74925a2f62532262c979098a2522480c9010d8a1e1c49289b1218220c43ef95ae924b00f4021898f130524064cb89b10656179409b89011306593c4674901a18220ac848803d0086589c4809695124926c62f2813700da01ac0378071118224442ff84cf2aa526b632e86651221268e6ef8908932f1b143c34993807e010433d833121a525de14989c292eb1a2cace49358082010c2f88576924317acb704865a182482485848278cc64a3a201c03f007a485471d8eff007e00f4afd4137880600fc021882729ca24844328671136249a44bc83bf0ce2100c09b91750bee24a62c889dc9243100c2cd893090cb100c41388651133166c4f24865904e17944329323064a4d32432c4030b36264a1bac04906e9209e4138865080604dc01f804329ca3aec287851122ba26f44c383bf22ea17dc2c889f490cb209c43281370086100c01f94e51252457449f926912420efc8ba85f70b2224d2435c4372de121960218403007e539409b8865135a45744ea926912ee0efc8ba85f70b222732432c997107a210c1e586f322ba268c2019269008600fca72889910ca498443548998086100c01f94e512ea19b401e816d1132125426885331373060c0c08e149133118492f88989347010c201803f29ca26f41e584630a0e220c0b688b6933f4b6c4154997a11a04da413c827026e1a2c85648278806010c01f94e5105642448cf8137007a24a492989252c4e4984490463982fa05bc7d04403932e18e46dc8677133e27940ef867b0806220c050806d007a010403782fd1bb2392231cc9970cee19ec4cf8403104e00f4020833b0672268c31c895b117623da4d1c9970cf6100c036806b00de01c44d18cb92931268e19d89970cf6100c2f3865b134620ac87195b093474304364832511ed265e4cf89a3132e383c09b49a3932e100c4d18136933f510c41349978806209c09b803f0086265c2888a0122fa178c4cf89c9137211a427292ed092a27c432d918c93931a2423191530cc627224cbc9c9104e265ca218a00932f100c4138da9137221f633192788807209c43e8403130521f6413887d0806377c4bc487d904e21f4201c50f080521f632f81370cfe21f44159443130e1784363487da15604da413c87d132e209c490813722e60cec4a44e0f927e45cc19d89689617077cb674997826e265c43e8b0b0cfe1b8c420883f107a25f43ef83cb24be118432f803f00864dcc35284d1092a36e633d867312292c2e09b89970bbe21f432f937690fb04dc413899710fa28044c186630bbe2c2c9a84d0b871a169243ec8271306265c43e80a1007a01049b3891103be39424cbc9971393377c4f04997932e377c4e449979bbe265a4d1c67f007e010c32e9315106220ac3ef919f0d4a134424a846124bd265e413806f00e225e42d2803d0032005c4cb89e50ce61b5443a83330142256c0be8e0e932f04dc33f806d0032197498a883110561f7c84886a524465a5426889b1132e11a434e838d258d264e19d895a931f589c480d26914020104861890113c1209e09b92690082430c01e80432c4e209c4f08a0112034b2c4cf4827807a010cb1392690082430c41385e5120245ec4c949018082430c934803d0086589c41385e50cba19fc4c786a509a224048bd8996931f197492249018bca197401f80430d8e5b3c418882b0fbe42449119695131e11a40ef84950cf62402413c67f007e010c4ea89e51346197cb4a8841107e25f43ef93730d4a488c48a84d1137a19ec6e94137867e04dc33d86731232342c5064137867e04dc5038ddf13d6197c036806b007a010c0378071104e262cb1389a7078236e45068889268a20ac8cf850902da22fa6dcc06d007e010c03894430a2a)) (q (ReplayFast.packedGroup 6 0x19ec95a4905ab0a05da47ec463253923de34492d291e30f1cb0c48ed8b8a4ada474c67b2b8d1fb624d93ee84471a74a2b40178cce1fb2002c1450009003e00a83b904463232004c2112909001e1eb80090e12028c003800f002d238e081918285a719ec169470581b61c1246cc32f0656295a467c32724e51f1634b9374894b401c940440d88c6129420687b70f8923260b583e091873e0c76f81a1200123064438867262a21fa45bcf8303463b7a453c19f1d2122660ce8f82912b05c49b791c6911f1a743a8488980c6007c87e48838b7a170c2174875825a0df47ba485d80aa014427486970995215e77091db1f09214e11583251951214622383c70c0e157c2ae805b2a620da421794192c4d200600a88dd0446111c30383c71e9e10acabb80e3075a441c31f86530c8e4bcc2798f9109911fde2cd91148f0f0624a6c42cf8cf60b3a38ac4af26151aa60ab8135027213040864429a22e10a4ab9467988c658ba17cc01505f119c691d80c50182117c04986092af115ee00a95248a630674098437f8e2a1e9405b800f06fd133e1d0803b01b6053437d440988320302201c0d301b639b21eac4690d2e354a123c6c3053251b20ebc57b0fee10220e5c015037e479209bc29305c219c2036cf1f031a398a035c3a306d9006e0c1801a808705140984041846602f404d403f8f1e47643ed8837234e142a01ec01523c5007633d834b05920b3410d81cb03c9006e01a80d32a29005e01d83d707424aea00ac015002e0a44b9e867b068a58e200bc017003a198c2ee8137003600f4461822d2426006c1928016807b006c00b83250036007400b8fcb1056438c01f88310fbe00f416e86632b5900fe0eb813711c65aec49c401b8036005c8ae801c8037005400d891d03ae258c342803d05ba005c00e86630aae19ec01f804310621f7c40884610d52134424a403d802a005c00e86630bba006c1238137007e00f402082c9063601ac4b788c9123a2174364883323aa0d1c1a48895243e29dc1ea89550362252a035c015008200fc164831b002e352400ec01b002a0104021806b003a256a035c06d002e0054020804300d6100c33c832512625aec8ec8837099e075c4f044cfa4da005a201c06b002e0c940368403269a5aea201c5e9126101b600a81370082010c46c86790bb608ac00b8325026e230c14b806d100220aa036d1c9002d01ae2f28016803b17a433c401b9326005200cc75710661b3200bc015132614c44b4806d003204d445b8017026e01ac05f801b130e00f400e8349110605d4050816b00e3388c037ce17034237f200ec01d0a62005401f8019002e0104164834d110605d4201401d8a6225a419188828037005401f804100360d1c1a582c8803700f40218531002a19ec49a96270bda091c5068605026e00fc00d801d00de01c43c386230b4a1a64b9992e5071e12dca89849486bb1a442319312802b075c1ae8015063601b403784cf05fa0cf46ef8247026e01b4035803d008201bc03888ed140e250c44491f110a20b840ef8dad1315214612382290a6228342f28531048e283401e80432c4e269c860960b1065133e00a853106710d76123891906ba14c448a89ad11e204dc46080150636179411484cf067a23da267c5312b8224521aec247123223c429889150b360cf448488f70cc659ca00ac01503af14c43c34015808214c409b806d0032006c03780151222280419581fb05fa24e46ef89e103be04d47ab401580da01bc00a82fd11e214c448a806d00d601bc03884cf00de04dc00d81fb00da006482a902b05aa04d47b74015808214c409b806d0032006c037866103ae07ec17e8ddf067a005409a895b12d2247419581df1ead075e2988247141a0cac09b88ed00da01ac00d804100de01c40fd894305fa0b84806902503be07d48f8858d13f500ce1709054802b04dc00d806d003204d403781fb0a62005449f96471185005600b813700d602fc1708685052a00fc01e80330082010c18e95b11eae395c8298f151b6a40947638f650f16075c12088110096020c07b903906ba00541a7871b280e3f82298c53128c9213e8208e550492402a298c3370a611f8e14a86388ef308b45c646718cce4d7a298c31b0a62510c09b806b007e00f400c8017003601bc19e8779068e0d2405f817503f619c444788c1120a1f8c47b467180da006409a8017026e01ac05f94430d8a00fc01e80410ce222546f589550362077c7578e1903463e1a338c06f026e006c0fd801700d602fca21867100da00fc01e80712ca223644e588a70fc706c40b58eaf1f1609647c447798a620cf43388137109e21d4429885d0bc2077c84590e32d76215a31cc683256514c6123853124d2262a298c24726ce246433889eb007a01040ef8dab1ca113160fa8b3c87ab04dc00d801d00e250fc305869925ca146c1c7947c877719ec8694247898a091c1dd8851122a0f540ef8ddf13c90f5612384c5110601b403580410fc64074a79901e87770f541dd4247877600fc01e936707aa091c1208e631c2a0ccc29882ab068a396a298c9250c71091e1dd83d526ce18e4114803d0082394480a82470a62214c1a487e28a63010480a83330ce218e42ff853110ea21748e7908a8a630ccc01e80411ca200fc7878019002e061c0be8fa087ab00f402086ee87770eec18d94650776) (q (ReplayFast.packedGroup 6 0x1d6c421938f23161e3c3f793670ce61b5418d83330eb205ec3b983050b1a18c2182c22b02de0c123b9cb9514ee3bec5f0417b8daa0ccc18d93672316095c0bd858d0ee629dc3aa8637060505ee36a833326ce1d6418d817b0c6218dc643417ba6ce1b5418d83330c621d640b7817a8ee717ac5ca8515236632444358aba8eb7210c9c7875b0ee320d437186e5211a18942d386c7185d1d6e2c88843211a210c3728843106a169c3ad93810dc51d6e421918b18551d6652995b114f11d5653b816f2b622942318cbb726e631820bdcef3060a18c40bd421382de233a0fec21303f91ce62f586228e6f19cc24a45878b0e43ea1edc0a10f5e1d5c85b83da8be749840b7959e89df0dcc0928030855f04a401581e2849b00bc266836683370b544a5401989de0abc18d8039006e0064198819b1226093449e82930b36278c2f986670ee109362f0875a83372cf42cd8035007200dc4398907138e43043328831106a1dbc39d82b503360a4c0d88af68033006412643df8cca1dca00cc2af06360064440896707be282c2fb966b12790f7e19f88e70eaa22d200cc0190b6608ac11488c7067e482c4b640198bca00d401c8018855f0cdc199926b0cd21afc18d803b00b600d401c803707be251c42d88f5077e1eb42f3876f27261eac8cf91bf12a21a5c23492270cb20b7414882ae87bf00d401d803707be1cdc47d816f0bce0664b80939287bf00d401c803b10c60efc2f3822b04a61d641ef4737806a00dc39c873702de066239cc295007200dc3b787390569229633684f710f71a4c35e47c59c4239c424e8e6a8ea7022c0ba456b92f22062277d4430ea613bc2b5875b8b36278a3a9c4ef0ad61d4c126875b287a166c4ca88a52d7224944d7475b8b3627a23a9c4ef049a15ac2cd85f7125e43a4420883d23aa42f490f88d706764c8c4ac456d8cca4a3a277c56b049a277c3a989b72d7215b450241cb8bd2146422791d10b3a072c27789c88adb26dca2189ff251226042f1856d10721eaa3a9c24d0ad6277ca2189ff0eb626748d189810bc60efc23187530ad91d6e49288b08ad7510c3ad85df0ad627fc5f187ef0f6215b22b5c75b049a1f142b5456d806a00ec9c9456ba88615ac347893c8ad7177ca218039007624f42b6866712265bdc50585f70ad645443f4456d8bbe00ec01c856d0fd21efc848921f11ce0cfc8c48a0a8eb70934a21875b0f8a2614b46813d0bda115c47388ab10f6282c343803b00b61b8c420973713420f1c46e86072ae6369243dd43d0a3626844dd88b50d1a21ecae948ab9156569450548ab91ce48c442091d5243e24f243dc1f5127921de35d83568fe30c9c46447c5807200ec819475ba88627fc2ee8be30fe21d6ca2189ff006a00e43e28253065e21ea3e2c22b0452258419d88e08e6b0ccc53b424d849a21da2f9c0390076199c2b6424d849a27cc2f9832314ee0ca4486833b067a50b446d89f912f624cc345909e8be700d401b85f30b5a16ac3e28a7702de066439a919f21c643ba429c637060d1f162f9824d13e6178493f89da8e7318ac3148035006e05bc0cc94a50e6917ce39c8629006a00ec2f9897b077e0f7c3a9d2850f5517ce32d824d13e617cc85285150ea6276c333833712191d4e01a803b006e0ddc8618e651e420b1cae7802700565b4487e4739849a27cc01a8039007600dc3a981990e7225f43d7856d2726276c4bd90a50a2a0ddc8618e651e423ef4163910f00e64942126c035006e179443b832f049a1b2441a873b03321d4e0b688aa849b21dc19785e5006a00e41268a770456094c3a9875721c620cc0b78852849b1994486865d13de21dc19785e5049a266401d805b0d860a643e2923913652cf62ee8fcb24122f8a3d9d3150f6648ba3aac035006e05aca5b88c8849b00d401d8b8d049a25ec2f18b3c849b17945c68035007200ec46e8281049a1d543ab879f106615ac36489db0cba166c4f74be3807200ec331856c971b0cbc43b40198032094a59ec3bf0d9a458c1ef4a0d85aa4e8a4a9c2a92819005600a8952940f0054bae4a01802a51ba4fdc01526b10e2e00a838a93eb00545f149f1802a48124f5c0152b05279600a90e693c30054a3149dd802a4bc2142c0150509275600a9240939b005492149cb802a40821b2c01506c913fe00a84fe939300548f249bd802a463a1e4c0150791133600a84cc936300548b349ad802a441a018c015006101fe00a807e934f051468c49a386920d344d38103134605da4c1c1f51305268e1a68349004e268c165829902f1269e86482c90536268e2cd9748932f398c1209014932702641e8498f8ca65aac02d498b8bba197c8c649878d8258fa4c1cb3d12f345ac92949758ca6192432786412cc925be00a83b523b925a60a1812e8dfb0e9437e496382de5c0a4adc5fb229d25562fc90788e0b013438248538bca214a4a6c0d319d5252e07f8d8e86131a2418442b18cca0ac24a4c663263d23f634888fc91e3181c47848ed8baa23b24a1c6c325ed24fe0238d9292730edc69849358bca4d22498c155038524a60aa94f286c3172c1b049258bf2424a3c3c0f90f0d10260728408879f0e6c6904041879e0102237c0e31a710dc62378370923b032cb7249198cf64bf248ac67b25e90b2e33d82ca85a319ec16842cd8cf60b3242ec46910b924462f690a69213) (ReplayFast.packedGroup 6 0x171c21740b78aea55fca834001809255ac05b80010df12ec607094e9084e57525d5c3f727ad2e962ba911497434f8410c8862972b067c8f74b8d9d363e2c0d08f3296b300ac0128238967b19644bdc97b0bb12ace0b783088eb308ac14a816f060e1e3c3ed8758950b467c92f4979804e25e251cc1cf03fd28c6ae580f294172b8c5839651167104ae0958ca1033a06847534a0586c624f41c949ff83023cb24fccb93162127ce0b6965893df00ac094400585aa00124f4d56f0929278e34586870d1230424efc52f1f81276e4d78fc8938f14bc79349b781c601fa4d9c2d521a10dd60c38374935f268450f816f160d26860b8816d14e526767f3905b0a5e415a4ccc575287526561b4943700b6483a4c2c16b03624baa4c0c3c70c1a10ba4bdc1d1047225e601282a292db014c10c807e92cf3cb40c09002900f0a4c4034009829a00224b0c48128712566115913692a3064c0c88f0488a30cec0bc444b88a2112c03f4921a7fa41f2487c2970456431a481ce611e3a06347f648ff8a7641c2479c69723cd211680986ef20a11fbe19187ee860b00ec01c80351c99006634582d6802f05bc2318ef2802319a42c8945f26ce005c182926b00320044b2885f306362f0c5d0890f178d17ce3498395868a1af2008c019060a005ca2f831b26ce16443348959068a1af433e86930d2e17cc0088ba50bee0e543704011863656ac3c791d90fb621148c59367002229422f9c22b26ce2eac52b8bd3052e17ca1cac22b0bbe155c881884080330c1400b96510bd6517c1a3892124d623cc00c80c911fe188c2e386af0b420d1433486bf12a211cc27e91d312050066a2f8349068e1abc182856326ce50ec2d085910bd62484935834511e6005c3508019063619a435f8959045625449138473072a259c4b0878d06020a4414b86590b8e016c3b28d152c860dacb8a90ff19c9259e5248bc902de0efcad049618bc2155c1de95e32c025c7c5f2833f16b1254618285e1002e08ac479926b26ce16445de8bc312a2586c3c64951a6ce49aca2f801706360c0414b8ba091ff150cb6348f3a6ce4f742d0895108a6256400b936711fe0a5c27e88f3140123fe2d188ff09fa240e2d1801728be0c6c9b38a01293208ac91385f3120525661829651002d23fe18280172ca249ac9b388ff09fa01fa4a8c5eb28be181c7fb4947805200bc11c493d805a00bc1514939a9f2007ca9549138bfa1b84929918b0d163042182c59b06091ee62d585088f234764422939a860b005c9b385910f220c1455c8ab3149e0cfcad88a63245228e2182c01728be05bc182878f0fb60d14283850908c60efc934922718f51e462c880170f720c143c787db0f2249a4ad98c8a8f231e4418247ef8456179cae647b984564d9c5598a4f0ab217dc93495b1150a1e342f39102802f166c00b47b18fb24982030cbed05262eb200bd45f0666164453b9367002e18dc030833f0f6249a48c58841107a25f41e58505077e30ec9b98bac8f632fec1498bba80c3005ca2f83330b2229dc2ac936700c20a4c5aa8bb30bf6487c11492690bc21fd484b83bf17590186a2f83330b2229dc9b385eb173e29645b092690bf62fb41df87b0802f517c199859114ee0c6c9b3866900c21fbc3dc86bd05ba244c8eb8b9f002e2fd2489cb55002e2dd23dcc5910fde517c1998a7706364d9c34992691226462c420897d23aa1ee449c937316aa07d45cf493997ea487c5ba47ef80c2168ca2f85eb0cd21afc30491b3068a1af449c869712660cfc144860928be0ccc2c88a770ab20c6c9b3944324d21494489918b108225f48ea87b90f4207b41bd827f044e562c3f788192bc630da499c27924761762030c93d0512517c19980610b2229dc9b385eb09d213f44998a010ff2462c420897d23aa1fbc40c8c4d26e62ec249ed45f066601842d084fd1392517c199806109fa2804274859114ee4d9c2f5893323161fe4420897d23aa1fbc40c8bf1243e2dc2499d45f06660184357859114ee0c6c9b385eb288649a427484fd14021fe448985232361244e2ac8bfb1776310c34789128fdf2ebc9b98c448f63179c050859b17ea4dccadd87ef16c21ec48c9492f877e17dc8ba49138b36319400b866705ba4acc9138c5490a705bcad185070b72214a428c4572521200640088512ced24360b892c0920f0a6c0f248fb838206fc50048f59ef64ea47fc426383ea17ec116829704c64dc43ae48e78cb2123c1b4805a91c30794178943491b717ecb1a479f8cbe1e7c3ef85690d4e075416e82ca8db31b5c36c86432731235e17c9226919f3dec1eb8e20916b087c11282ce8517114c14580bb1163220c31148ab8bc628c4930487389d213944e7486b85821f3a431c2cb053607ea3d6c0f729b11dce01a80d523751dc607094e68eb705141cf849d09bd1d660b78295063e568c86b95fc8e6b0a844fd45af8b6216bc966470daa520f5c38641f782f61b8c37287db270d004618d80110a0e142431786370b72435c1838734802305bc39a400d8412004438980b5001600340fb475584360b2a381c68b0d2e13a4913846905ba0b640958cc48c6308a4381417ba70605ec2c8863082f705ec421918b211a30aa318c17b10864e3c3b8417b8bd605ec8bf430582de432a0bdc17b0eb6210c8c5878f28be4d9c18d83330b2229dc3aa90b882f7)))) (q (q (ReplayFast.packedGroup 6 0x4022037c18d00dd37fe70b8dfea02706440c78e14972b2e547e4500d9f8e3cac0c38e749fbb004428b4e119c223f72803c91502f13fdeba18fee9fd70b0ca2e4fe1977a17627ecd3f924a13bce3748ef29f9f03340698e06893308b424c4fbd831a3952006cfdf1d723ea47a9800d1fa939967328ff89f533f9c7a982d51fa93e567ef8eb91fce3d4c7998fd49f2707340fd4f8f8302063c7dd4f8b95d20c9456f4f87878e564a4e6c63f0caa194c4e64cfd86720d5a21ac43519f933feb868cfe9eeb49a419c4eb18556389270bc0d91c2d3a9623e83fe9d1f061c0c48e629c9b06347194e3f9c9a38fa71dc2f505950a8e75882a3033e38ea151cea5033a3a3a0e8d10b0546074413f48b7916e3f1a7add06f1f8e062c73a4f4ba00241bc0c28fc69e8702b44044ea1890a3c22745c271222d3a1e10891bc9c8f391c750819f033a3a2a735ce6b1d0e3aa40d08f409d57087c96b4e87833e067474a4b8d971a3aac0cf819d1d0d3aae75581a31e8500f6071803c913322648004eb19e963ac40d18f929e4f118c7ad4e919d223eaa44cc8991f8d3bbe5088a17144e4db45094ca19ff23c9c0c08fc0914f3d847ef412b9dde04ac4538ca0992332448004f659e5640040c08fc68b33166403f4f619e2606047d54f379e6e17945134f3ba5de504279bca25143e28746f28a269e67050c77a4e4185325b52717ce411c5e397c0c18fb69c5f06147174f25a5521b32790d0fb14720b3a78ec5bf0b9e0ff2483c2cd120e0b224d8c6550ca626c278ac9eb05993bd616a800c98cf18449928c669c33012470c4eef82563cf2708cf61033a3ea2648d1451dea060c7084c8d82ca0bf2404c809191a3244b118eee99b701f49fd4cd7a43a3374ba78cd70302336a784cd8d057a1aaa717c1911c5d39067f58e4103163e5a5d9d49b17653c0e0af810727c63632730cf091cc23c0a784d5e50322063c7084e61abc2390271ece611c793bf636095ea8d5b060477e46ab82be4a52312c6ab0c4a1ab277fc9bd085d3bf67119123280934d60a38d349c33013470c4efb842208347844e3d9c7a3b940a18efc98cf0e4c6334ef3862a19621e6c42d07560f32775c3ab24c93ba61e3842e9dcf12ac2c5498f8c7e263a771d66704710e4676383909363044c4d84ec78abe483a742c0491d093a8675081a11e6d0f363088431085a0f341c94eaf8076036c7574e4d81b2393271fce3f1c9939860a38e609d8308341088fce9c7f037471f4ebbab0a00c2757c3a111893a1602580471d0915be2b7877c9d373b147d581a31ec53a4e7ef8ec503423d8a748cfdf033a3d8a73cc1e1006139269f08e792e49380e7018e489cfb00dca6045c98cf616f42e482c50aed39e614d82d09caf036c72b4e3d8292051c09f8f449c7336cc6d886589c0b1c843859532936f013c4db4e039c06067c0ce8e789c073b940d18e7c85d70b541754dff9c063aac0658e38936726cc70280d701a237fa702ce3d01963ac24d9c0d301b603347024997932e26ca735cf9b1d72068c7a94e659daa06847bd4e61829a050477340df809e037c03f4e57819a3b52726cfd925aa3b0208fc147023d380e06980cd1c05392e348909a8e47278c370438b87660d7c6d3858f07210d9e14d829d13d60e2c1b342ef84220bba0a5c14702950bbe0a4872305dd392673d8eef03423b8a119c233249209fa71fc0cf1d610fbe1f795069c77068479d4e23828e06da70cc0471d19385e06780d51bfd383e07b8132934f01244d34e0b83423baa0a5c14b027e3d326f6c141029e3ba26f5c27b27c1133e38e84ce9bbf12fc09d4dd98bda5b626dcc147030250140ce952c9b6b140c24d8dad8f124e849f24dab82b2140a6d4c03b2575366636085248e1b0e841ad870c9b2716fc2e783fe8e331c641e7470981ae1be4280870f0e12547c21c80a29b1f38fc0c58f949b0319ec15f86589adb184c1a14d53a04e082481d4d49838e449269cd3ed015102d60db9181016934c6aee90fd0be254224bac4b912e934866c08a7a9a3305349704ceb842a07ea672d4e305d132f626a9310901332340c8880899731a742654ca985c207d400c4c918312062c7054c8d9c7637b2006c25900192e566468b95033a3a4a646cf99172a3ada005cd990016004c3864c879d8a101c82249979d06101c792484f841e084480540078742001a377c84f0dde265a4d9cf191d063be47768f11028626ca519ca95243e28ca2d7c5af2c65252614c894926ce29ea632c59114ed315617a8c6a92930a6452c894914fa423441e91a90d1635b42f2859b26a629e24a4c29912923136537833f0fd628ba4a4c29914b2285c13a8a71025a313419f8a2f05322964348846314e60a444a48a750ef6179453b8de50b1e29e2626c2990c96313492e8a6e989b313419f8a2e989b0a6c14c864b2362095c52c851b142e29c40598691025a10341bd837d2b4e29da3f5c5e504520f043008c4d0fd61f6441992570c524d12626c6330c4e516a615c3c907fd0936126803091570c944554c1b90c20c944434bd585724432180c325045617945ea8300912b0efc44a4c1182c22fee077857a97cb438c8488cbc857719ec15d4be38bca577a5e9c46909ce12525e4c103273d005602780149787050c07b82a902392ef60e481e297770e9405c45d38b92174c2174bb38b9e) (ReplayFast.packedGroup 6 0x15642fd9102a1cb0284872530d89ee154a609c689182532fe65f9740979f19743328bcea1331a444bb462d84520f04316862f0c664264b26462d8782495cb1787d90c5a42ea97ec5e90c454be610391f8a5231a4494852f78c4e57628abc5ff05264cac8ab440188ae17b420052f586522faa978c32917954bae1948bd097d319745f4866519a543be19690eea5c30efc3f783230a154b561e083bf186949ce18f9272982719fc3458c12a4e71a0c939450b8c4e142a969cfef1cc6060c7dd52cd9cea41bc0c98f2aa597192424a52c78cba1a92960c67f0d123142630c82718c1142e319862d0c6a142a95dc2970cc6484a95bd6950ec64e5a95ac67f27354ace2ca807e8b530c9c2d452a9a1c64c3a94ec7db106a4e5a942c82b233e20c423195f2a4e7118c0b7927323811cde93483790e6d1ee6871919f10a516e60b787b90b7148462f892848b731b24415919f02de142428385b90c6e48422dbc64b0d79142e2db850aa5331a44ab852918cca0cb43649571105616d4afb5141878245048e0528b8cca47d2942c3770cee573a21fc0d1087e4efa184c295061149ce14a86610b6d48c63239230a4db04540cc482d8cc620b2935c0ad21fa3f4ca0883e70bda023c1fe5265a4d257722d4c5a90d9d0d8e34f8362a4c73c5c46e4d51852e3742692cd251ad533be6b58cef1aa1496ea628d62932f3c7c7f781811f7500364cb800ca49348b47ef51dd8b4e1b324b3cff5297d25464b38fc8920725444814e13a3ba41ba4a8c9511c86063c7095245890241ba921d02b27c24052752d47b0bda3a92799c0cf1e654906331946a9e0337b40a58f00a47700dc97c8786a473082c1089022a46b3f3c0658eb89b27016c1b48d92813708dc04d52318c7e195432988e6a45f0d7ca834ee3843a078a04bc0971dc53c5648c95ed1e29277e4ef8f9a924324848015229843e07aa2cfc59f0b3a01fa0e4c1c927790c4ea078313046e044c018521da476187c30c95749f17414473b824320e1382e7058f8aa43341bcb7d904ea42b09c41a14409881200a4aa44fe38d6e1ac432c4ec3abce009c8fb4e0b863a0cac5874bd79c163a023d3cbd71fc63b0a221c7a70885483e0b78fb6a40b4b8c54e4fe3865e2f5a7edcfdb065e0c8c62d480390060d5a7edd561155d3b0e1958a4c97af2abc1948bd68df305147614001aad6000437c871300064eea7e9c0eb24093b0e0a88f449d673b0c7ed8eb31fc63d347998fd2a41745cc51652098a4a420a902d53b25de4fb28ffcda70b1a44428f8c71f023547be53d831d14a9479e09d8166a3cb41bc8f1d001032239d28eed001031e3caa8edc6890d16297a8e9c8d91589473e0818166a393086c03f4ec3a39203640668ec2a3933f6c0678eb2a34f45fc53c51938cde192c864518f88a6113417c918d8c420d5a8c4c325065629128a2ca7b228a2b028c0c27f068545fe32e9376a2f328fcb488b78998745e45a74301a17a46a4180445588b2115403f45cb9986316a1b5c36b21e9170e2e185cb0c4545e6b8b8b0ea2d71fe44b651238c0e111c89188dc88635064055953b011e10c28b3c45901e5427e4ff8481213d458e74592710c45454e7e48e77030e3cb28a2d7191589330e8a28cc29913028464451518d3a5cca85fd17315e93f16530917314e53e0630387389e6b56c485f938e8ce303943384ebb9f02583c7e24d3981d634e230dc61b2bda042475d4e9d9e6a3a740d08f8ca29f0b845565145a2e63072879c5ed21e5449621a884c9baf0e6c6eb4d3780b600ec6678d370092449201ec03d002a188a892c14301fe4a2a891d575085d442e8ec9564a20f013c02a842c9dbb3b740cf8fc49dd3181c77450ff8bda188a87dc3e30c4543cea098622a1df45dc8bc86caa1d302cc1314f19a75639d23c8c68b0f2256aa77acef51e313ef67de9002807b013c01e497992f20f42873c4e709d6545a4ffc9ff24313ef6796818d1ced26061c689809e732a6c54b8a6f22e629724ffc9ff1f910e0e1ad839b07053bd60c68e5a9d473ef478949bd937a57e2746ce8d1d46068479c4e8d833e06747464997932e06047a08fb11d523bd47d2406f830201ba870d51f1d891e263c4837f0e59435e3a38970a1ab1d143a387270e0e544409850d3828206da456c0ff196e04c2298c0ff0a6115fe45e857f115925ee328897aa1a304249cf50cb944a28a450b91731429001e06b8006803b0d1c00e46fd8a5e1bf21fcc3f91fd905f604c817c851718241454531828214c24a6c18d1299431e34695d29f9b04fca0a4bb397663f32707c13f1c1d42e60ad8d2a9bdb051c6f640b7843e02da5cdc665173542de01b969ea15718049aa41d78bf2075a159c6650565429e7ea8f5d03423afa677c18319dd429618781789faf5a3c9284fcd8b9e171c218430f8d860c3a760cfdf1d72033c0064e0581ae3812758cec11f9a083c7eb476b8ed6222a714c147023538267048eb11c51427e7398fc503063ffa84dc21b03d5425eac68e609eab00dc7aa509395d62ba456f8be3158d07ae48381eaa117009c87e5079a4b6400a82dd25b2001415e8008e7503063f1a829caef159a2c645808b1d064a1de281cc2f506ad40ce07c8f40a04b034406e8ec4a04324cc41d4e4d81aa035c824406d80da3fba4dcd2191372393477c4a339466297270bc20f0416)) (q (ReplayFast.packedGroup 6 0x363c7a280411df6503c982833b03f6466c1a78f811e9a149a7c0c34f1df63e746064f4d8c0e49fc7c086d5082a18ecb834f459df6363c0c34f33828605447a64ead9d5a1a143458b509d5b2bec33f8afe9b570ee46d54e9d8c0e176420886229b1f01041998349068e3e747c747b98f72363c7998fa50306394a744ce9d1d123ab40d18f449d13067c0ce8e889f3b149c46e85169f1f3bec82b4d63a97633746b181931a2d026604c81769e03524c6b54efb9f1e016c1b48041067a3bec29396271e013e5619792f09f1f010477d8f499e021b0c19e83171e7755ec2934f01a8ce145a77dcefb269a479477dc30d0081277e4ef8fc2932f265c7c78fe91e0d031e06396d301893ac6a0086229bab0e6c1d18dd49d53188c72ec6030b492f0e38e8bc29c5b3ac41088efb041a06047ce4d8f9d52060c7034d0b80ea01e4a55497b82061d4a368c16f161918f60768d1087f739740dacd8f032206147164041808205e40da83fb095b0d3c1a3880887f706d4020828f015a4bbc87e8105051a0fec935863d0c9e3664873936887f75d446c341b580820d1c0da424dac4e0f1c888912284034e6428b41b580820a3c6888105036a43f40568ef1004a17b419c8fb5025201ec6e78d832a110106100804107f605e498189b8840301041a2804102ba4c041fd81b582f2061e9ac92d2820b1814303852680830414020807500ee0fec0bc818706721afc2f587f90a46149c34d833f0c0a458c1a492f31922459c36884691d8e261c4bc8b3c830f041402083fb06ae061c07781b50dd643fa082c04100e604a4082846d0f9e01dc10083390bd619cc3fc963d0a46149c240869b22024a92100c3fb008201cc03a82af00ee0d5c07792ab036a1b0430286e90e723cec7da90111cbe090481e41b581de170c070807500ee149c29287f92d6e17a46854187a8ca05e40c3404187f601040da8f0102f20ce47d141b580820fec4c740419a22010437486eb06ae0ce41fd85eb0e720edc934965f2afa104479e833f0f9e0d5c19c86bf02f2122c23c8201167a10d42ad8179036908062ae897b220106d66ff87cf040216947ca8079252a35540c18cf4808314943e784690a4e34441ab8339095a4e6c24d84050d7e0fec0bc85eb1f021074208844d082a347c6ff8615099618ec36983430912095c0208277045e573c9bc85a5060a019c102824d01ea06d45c68e4705061d9c3ca83cf1d1a3fcc7a483a32b3106d60bc8a0b036a37fc760922d0f720a0cb0694ac9eeb18ec965498f82f226e2309c4cd1f590fee309833907f61bac4c7953b0e71263e7ba86138c260fec0bc898f21264d7e3608f4b0dd65a3c97780ad282218fc92d926f1f69263e36083570dd6039c97793ab1aee4e4c4c7935ea727361ca08509381ce59b2309d0b91de2365419c93a106ad0fee0bc852727464c1485c80e72cda24c49d5952b004e078c9c9941906723ed46068dcf1b9a3b3c7dd8f6f24420feca8481a30c26424a9d1c52727460ce47c088dd2a754e8e293817927463d2c4d48f80a7470d5c0bc8fb5132e05746ca82fca743057417e52a588d204a495284ca830f145c7da8186a7370e3465c5399ac4e1224b145395960245cc577427984f20d0a759c02525363aca9c9d26927554e26a72838b07a94e1e934965ea7075a3c0565377806e00ec79146698d2e19a49065359a6b25a2c7cd5359830a0644719522b9fce3ec40c18e5a9deb48acac68ef4a69b5b749664ef59dea3f9a915d22b1fcd4c66ac392349f1f3e3c0c48f9aa46b01b4809d0131c8a064c78351f39e5a063c8384fcf9f9e48d4722500588d2132498c84c69fd3061477c4fad86ee19dc24a4fa7a756403267fd3ab22a530367958fc7031241ba4f7ccff1ab9080e4d48f6484030804101807913dd12b635f8485090230342564d299a52355c0c08d72994332846b9425f8bfe097a7d1cfb526b13e4ea3285169e7b19ccb1e4f01869251926ebc5c523e536ee30388130c4534de6dd8dd71a6d1ee67a081831c41172e4e785cb105642443dc938f18b932866ab818319ed0e4625e84b70721003671f8e3d114e00346504ef1a4d24caa772c46926ed1aae2c48202895b12b435548f38f9e23ca614cc291f5912c633f868b0961172e4e793970b953ace6c384950c7a542271bc20d0422082480246f982ba27420dac6f9036a3aca706cf930b1537b6361962a8c83206c963414b9bda052a0c6c18d1c6d044e23882a10225132631d86410991061e72f81871f6d30a679e8ea71f4e3ccc7d144b18d0e30a2254c4b10951052e0a58f01028a3b920c6c18d1c1a060c778418d831a06047134fb5865e4d3237cc14f0df139767f48e5d1f6916661d291f88b2f165c2cc5381a99e358a72ec1831cb94de610f81e2977714bc5dd53778f9e12042645371874a1bfa1c8c3ad0721005e14b80169e77122c9b74f1b81d23cea0c3c1871e354d669ac8fbaa6df056c94a4fe1a876087c2f88fe0a6bf0f9c24853599d1e3c7a129c1df0bc2094a903d6032445442e8859206a6ab0df4632515f88c6457a8eed13f03ed267e8ee8463133d1d661948758a2f345e4196832716a94d4e9d5932b1ec947768ee9154a5d70cbc975534d86520c8c5dc52f591b24bd29a4c407087d4cae05596d301594c960139210a63f0c3464844318c0e50647a78430a627) (q (ReplayFast.packedGroup 6 0x191c31f86bd140e191c31f86bd1b0e0fc417a910c87e357441f8834507d10fc632683f1246134b618c8fdb1b990fc66c3815d07e2016c1b485c70ca616fc17a8eb324aa5cc21f8c3f101d652fc2bd4d258b7e18fc77882c12165281e692807700c603bc5034d25856e191c31f966d0d79345e7808fa31a4926060a8814f1ac1259eb538da0856f0adc6fc48e7a2fa2c521cacd69028a34b21b3c04b009234ba15bc2b70a6e0d9a15bc6470c7e1af41ca815d056e19bc887439580b60da43298dae856f174415b8655063218fc3238394856f191c31f82b71bea14e429b86bd1b0e5cc4074866f1bb91d4e92d94c51a86062468b463d841a08246ba42b7856e05e4677853707d2335c32385bf0c7e1af489a82c106710fa6a67938119ba062c6a143678c9a13dc91842b78c8e194c32a864d0c7e14ec29f88e681bf023413c80410cf6037c36193330d52246206fc279011a4ccc06f899702121d4a06fc17926662022046c27900823d2406f86050c7a0adc14c83192daa023492a903c856f3d2406f86050d820adc07480ad0bda3c5a15bcf4901be18f4020867b04f21b5430286c12472259c34d846926ea0ae47a5851707d250441fb808d056e1d441b3496792ce037c30290ff12ce037c7a494190c7a010433d82790daa02b49fc833f0156009c9618517025620947ed902915a5259e06f8f4904f218f44d48f4a8c7b1814ac695d71f390ade33d863d1ba60adca01495d81d23c6c0564645964e35b457845d39d1a4a9206fd22b1e9209e4020867b01be1b0c14c8319283217342eb8fd30a4a149c88496b681bf498c7a4827900823e1c35f86450c9e19446cc85270a2e259c1f883f71cf20bc417985d301be109c4ae45d38c9e19ec4c085d309560e1c9b485a50586275a73cc371059a0b2c09281270902087c9cd84cb070e4f7c2d280a51cf1460601495309f0f010429282790cf61b547a4941924c60d0c4d480a700c6149c28b80a51f0e0dc48c052a5971a3a2472382111b5600ec949526384f23d2c915cf4902f22f24915523984f20d5a915c27900820eec36182990cf6149431e824708f546064f591089e9309e47a48186a2c70c8c1978b0e9e933d2413c91e49e933d240bc4279869209e23b2c5c70b7e1d9269bc06900ce4bca614d333059d1d96ba6862284f3010413c805b0b8e19542df8345068e188c3b28eb5040a22d4915849b23020cfc28f933322c63df46a28d1f086a120469b8c28a303010413c83470eca0cc429385bf0b8e188c2e8841d230148ae29182790b7e171c1a388dd1efa590c77d51679aee132a808c0a1192d09e61a482789e7718147584f098b1a3ac2760d5310b2a26b26f8d481137137a699989b89a1f56a49fa84329943170cb5b44238846181c20e95750c45263e26084b91229172e1df92e884f3263c76082791bee010419b8331063612043608ca1135237c46b98de90a5e172a13cc041131e0af413c83371a1e010433d84790cb21ba479d4d0f9a1e3b0413c957b20ae40442934d0f80820cdc6878f08a28f185cb7a4f099d8201044c782bd06620cdc33d91470dd23c2432c847920ae3f1ca9d8825135d451e020867b0a4a149c28b910920ae5064055953b011e5ada87dc143029a3d4a77eccc316a534a630292fc931f010477e898f1a521b0413c83370dd6504428b4d6d960645cc5954d29931e09e40208331066e3bf40bc85171a5250446b685269fe71b043028ff2a1cf00a49f44f3b9e76145a7f9c5ed21f61762799c5e927790ff6147859e84f317342ea85c5008219ec13c94191fa6585c79982bd2b36175c2ea85c507fa3fcc374805e9fe7175c2e685d50a4e4d742924f3384f217342ea85c52c2e566c77ecf651d835cb402047b9885e14a213cc279008217544c782bd0b9a1714198867b0dd23bf432c847920ad1b661088283228e0ba213cc0410db2263c15e82c705820cc41a3827902f217549999249008219ec2408ec10a5244241a1827709121ee2760cdd7076e12040bc92490b8a010420a8127091245ac3dcc3051c3248ac6d58dff04220d0c12b92931d1a1ee47604e8d9c8e0e8c1cd8e8d1fe536ae0a68f329b2b12bc6d5498f80820cc44c746d9a0ae010419885cd0b8a1754ac28175020658b231ec4a71ba5010631e86d90caa17440208d95063215742ad925100ea01dc2d24fa380b60da4ae595d71e393656020833d0db218f4020830d06920d1c6ca932b11ba149a6cac5c70b7e34944d486228db3010431e8f451f46365436c90e70c8649bc93150e78d865b5418c85cd046e4bbc78d952b2d253e8e6ca833300813656020833d22ce3d140208fa30c7a439ca07941913524cac6ca83e92b2e484429296b713020e1c2d250e7a2ce3d14020863d21ce265c0738d7725de0c64321865726d1354e91c8d52a4c74eac05695dd2d2548b61948ae8a2cf01041858fa300821b0c873863d020a5042873c5171f450036735800ca07b17b43618fd30c453e8e020833d1f45404630285ed1fa63c5c3114fe989565ada7d1c0410d8618f47a293530a4e17b430392629f3b188c2f695ca9e8b18f4aaa8f449f1f2f247094f4d9dda06847414f45808218f4186958d2d26494277dccf51ae2060c6aa4d8f89164a5231ec63d067a010231ecd8f1df601047a28f4d0c7a056c094926705423e066eb83189e9b) (ReplayFast.packedGroup 6 0x7c42be46539c82061a326cbd71e09191e54596f3154918fe58f8cbf15d518f695e8fcb15c9174692f8b1e8b9f3b647fd45c79d1639aa2dfd5dd137116de79f8e1f03063d422d9caeb16a20b8457f456198162f2c1708ca48abf19fcb87455d8cfe1a24599455b8cfe1a9a21ac9b9273a10d22a4c6430b6d144e5948b3515b22bf44c18b4c899f4e741f88b94886b39ac1f8c1392c0a04ea1f4c00f0d6e1aa21d8c5ff221504660c08118872b441c4de4367852632a2196d67511d1076e0a181da808f011c38442ef8d22203205ac0cd01690bae47081e884db0e7c4d34251865a2e6a0f3d0971e95076e10582ea83af19b44f4409b9f8a273a007c00f1be9016e227852b0a9d00f6227852a801f003c69b8df901360d3c04d800f0b7e18fc02d90b31b060eb43109751188e00f42e88655292e361c17783191fb6371c6e28d4d03ae0fa443541d7abba50641e98d0713424d2202dc09b001e18842ad9751007a016c1b4827906a642bca4b8aa903ae499428a8a831afe077c19b8a4c83af026c01e800f06a65d4413c86210ab6525c1a8898115520c6c140805b155e17747e5883312fa1d5cae281db03ae09440038de683af156c55485dd001e273c2d982290456554c51b8a730682079a04dc1d7013600f431f86d509020d2400785c70b7e188c75a807926ce443c2e3800f0ab616fc3118eb500ea09e49b387cf1a3e09b4199843514262884b288a1683af026c0eb803d02b6171c2df92670c450bbe01e948f07e10ade53b83251579075e0eb800f0eca0d5a0ebc03d0136003c13c85c70b7e188c3b283b109023ad42898d6512ce260403a80791a2a33a47be89a906ce075c99985c70b7e188c0078eb500ea347c1368125139509b620e952283af016c01d87cf067204a419d937b004a02fc21a91bd13dd026e04d8cc7013600f40078d870c8e19341dc8d9525564bcc4d48075270e10747be89cc8137361c04d803d0772003c98292f28137026c6c3800f0ab615741dc950d06ad026e0078d8707724bcc32a88b5007a36542e792ab1efa26c419c89a90676564404d403d807a14e46fc403d872a337c0eb803d2e6242bc136420786960b2a0ebc5c70b7e143cb21403d9efa00f4b988351100a42bc4c08efb00b6379c67a8207000d00f628785c70b7e5902007c4cf007a075c2a4800f04ab019403181c283af095402d83691e3a003c02784cf17660adc0eb887110d2219c21c8de2855b0c946e8425584aa133c0078481056e19542ad82ef21923d1c156400f801e00f424995d1007a05845fd800f899e00f40079730899f18fc32382ef0d790fc66c9851685df0d3401e4255869200f20ebc03d0a7e37ca01ec03d04aa158432a8d4b03ae0194010812904aa4f242b081d7007a0adc15641d783ae13f412a81d707722722136cdcd19ea09246c44255807a21dc0eb403d9bea075c240864703ae09542d184e9076a0adc2e3864d0b7e3df427e803d13524c2c1f8425584da095417784cf0022016c1b485cf0b7e56341ff8516899f13dc0eb42ef8ac20bbc136c5c70b7e42bc3114255856e15840eb863d0aba157c2748c5704da016c6b88de71b12349c6aa8dbf041e133c12a463d8ac20bbe15b86a10c8e194c32a863f1c72349c6df920305dd158635d81d6872b14dc6fc41d783ae5742136ccd704da34520eeca4f14a2471452a41d79b0e057460b8df51b0e05740eb89fd1b3a012ca48863f0c4236c431e82b703ba0d142b083670b7e42cc2e886550632016c01d8c1b05ea28048c787cf01ca35141ca843519d246f44f792928ac3339c6bd82411b450776a63802505ea4a6a0ebcd8703ba242c2ae85612906340c081950b29225d644d9949700b60da42e785bf07fe075c15b855b0ac2157c5418aa910e235fc6e1803103b609240408cdd19da053c3a941dd856e075c66a949703ba174432a83190b7e18fc859886b80b60da42e785bf07fe2a0c7ed8dc283bb525c02d83690b9e16fc66a83ff188e361ca4881d7056e156c160886b149a2a0c554886f199e0e546bf81dd138933566c381d7292e174432a8d25068a34b21b3ccd51aba035466e41d7aba20d9c17d8437056e16fc2ae8621044a474422b89f510f23364436886910ce1a341be83bd03ad33a66ea805a86cf18fc32383670d79271602d803b0df623143838d671a8654fc66e42079b12081c6ce4753988e0adc350805b00761bec8fc87071bc254a467643678ea6311c29682f529221a8402d803b0aba15843e78ccf072a520c1b389c51ad2356497c8d5a938b0adc350805b007606f4462874923da34ec6c282071b2d1d4e29687530b8e16fc4e2958d0c452716350852d1ae2016c4e28dee92cf259cb53820d1af10e5668d8394930326046748d6899af01340238d08988f016c1d083a31bc1002e1d0800a8ea7016c6f783a3056e1a8402d8def1bce349c0058cf487e344944e642b7856e0fc43a9816324ce0fc43a98163056e5cc407681c28ea71d4c67783f08ea7311c66b8d630ea6561c6e48d6b031e348a66bcd1719ae26a46234cef890237d2623cdf907e234bc6238d610b7e057c1dc85c709020494677862323ca0c340ba801f13913586240903e988f0fc415b805b06d212046238f1d273a2eca697cd2f1ac6335e7be8cd69a5f0fc435d922707e20adc29194191765281e10f82ca87e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c2f3862d2e2116e61978b52888311042dc8b29163a17f431e8ad9236617a45a385570fde0cec587463d8bce17462fe862c8b73174433f865d256e42a4589925f0bca0efc2dc8633213a5c722e8cb1b164e17942fe85d1236617a45a285570fde0cec58645d18bfa18b456b444196562d4c5a88b1f0cba0f042f186c923ea20cc4158765233e1744319833b21762b6a0ccc5530a320664220832f0c791106220863d8c7a19fc2e5c5cb18ea05b4a4587db10864cf4601465ba9161f6c421964c8b9705b42e5463d994a05b4b7f948a888311042bbc67f0cba42a4adf4441888231cc0b6948b0fb6210c2aed33d1801110622091b30bd207a464f816d0cc647d2220c1ad03d305b48bb91f4835b178c5c2816d077e17fc11488e923e906662a981990a324bd41978ca719320ef42f3886f2eae1f6419d8247173a58246684199835a06bc64c886f02da02843ec87dd12fa1cf40cc81151ba619ec33b8beb26e633320d7c65d139906b66698c9710de05b48fa80a10fba196c39e926d1ba5052e0078331122a0a64a07869f063216342bb40fb8cce052c0bc85530a561ac431e85530a56101429681e90aba330c152816d01f620143ed8843271e0c8c63640fb82da20143ec87d70fba1ebc39e91d9105e31b46298c4118c64b0423180a12dbe155c32f88112de2065c0cc81af035a03ec08e87bd0881157619787530aba1db432e92e3215216e4582476d968a2c6c4138b328ea705b4878882f2582313c61f8c6118a107a60f48ccd19a62d4c65a8c6f0aae197c1918e4b186507a619781e91056467c43785d108c62cda0f4cfcb03d2179c64746b18bd247442ce89c907e218f67da833905450fc69e2812705e6479a151c99726564b4a0f4c6c91f961974665414b8cce0d8c31e81e91366052c5a98b1d168e2cd4574855d08c6497c3eb897715f9052e333836303d226cc31e85530a56101429687530b8650ec358939d07e24cac0568e3f171a5adc1518e471e1a052cb478e2d0f360e8474281d28d630cec3b6816d22d222ec3f486b08ea7199c1b181e9136618f4aee9259068e1d4a3b6cc99199a2fac050816d03be38923a9c75318261bf60b692e7100907a631e866706c6154c29584052b6a572c4de81e90eda2c745a38b3515d202842ef846303be44cc71a86fd1c9d1db61b18f7d0ed92016284912d077e32023b6d5b503d205a42a9852b0ea6260c8e88805067645a445d876d182a2f4497581371959260e4149197051205a445d92eb1fed22ee231912d2cb21f5c5ae8b9121322da2402d0db199222ec64a475393c2326231ec66706c6154c2958805130626cc4f4831b0ea627cc8e885db0c7a20cc4be917f13f127ce333836313060d1c4f447538ea62c7a4f4c9b313ba27a46eb835706321be48b84983900a199c1b1855302d256d4ae589bd03d2260c2ae8f7d13e527e65a2937315cd27ce6278b1b168a22ec5734983963e4bd45f491f4900b154c2958667100a0d8c4d989f306360d1c8e885db1306304c8bf85db21b642b495e498397d2260a4f9c9e906ae5a3c37c8f4293d357740c349b385320cc418c95bd0aef0bac1038dd686c7003c36185530a56181c2f4858d0cee3e7c2bb84230b3a0d8cae78bbd2b7a27a42ec43638cee1b0c9e2829903c20d8c77f48058d86154c29586672b6a45b44d989bd1009260e8e885db0d9220ac8cf886e900b0cec007855313de05a4361852b0c0e465c402898323a224142c989c90696473a4c1c5db22fe436c332898293df2fa44e6d6c110dd26f600795b50a564f14198809923060bacb5b83bb08f2401c2c2869e9367003c30385e90b1a19dcae784232a624f1477f4667827a199c34b8c6b0cda11a435b94e48ccf199c2a989a18a5619b42c889bd12af0ce44e68342900f144c5a94667936626842c8859b0676199c5cb880715d22c745a3895715b127a61a385c2900f199c5cb872302da21048b7897d0d6332b49b98bd08ccf32d46668cd118662e745f584630cce201a1b2c00f027a0574358950e83af181c2c895b522da075c8868daf08da0d948c195312d6d075e0eb95310206460c77f49e1999a22ec5f549cb877a178cb0895ff0aae2d0a4d9c5530b3614ac4d989cb0cda164419c8805139b04f414483570b421ac417c8a050515272e2a989bd0a5527160938166937b181c17a81d70b42049c4f089c91bae0d0c14580bb223209fa4d9c591134226c62cd88389343166c4c047538ea619943318bde90730cec402c839100a26844d3c6650cc62f024d0c9e3130605b458c8ae1159a2bbc58a846322ad260e8b4882b23f9201658f8c83180a323c5e3816d0bba201241cc8390cca198c5ab8bdf179a27cc572483993060cbc2f1928f23ea1b240b6882b10722cc24c1d2f50ea74a3c3a991f493030cc433782f52b7a0baca144967951a4b8c540490b8cba2a3493c8aa691d318a497b48778a3a146c43b48e1a4f6287243bca7f23822a02438c16d225a522c28483bf18e121be0b6912d291614241df8c770a32320a435cc6d196230bc9838b98857b0af419f84352902031c73542bda78a19ec21a813b08f20af2406cb51163e49ec59b42bd801e1b0473586e9273a196415e8186900b118c948476582da27e23a9c16d166d1c2633686c10d26229435bc00f02ba4afc7f14655801e1b0c48a929483e3) (ReplayFast.packedGroup 6 0x146426084bd1972264c00786c327d250dc8a386230bea1cd43708841107a47541e5948b14651cd65628a8d1536179440842bd890e11dc15e46fd954e2b14546927b1585169e2d380fa8bbf146c2a9400d81f600342ef8179091226e4302964321ce02aa37cc6990c1644042c5833f2589177e19e800c8b7f240456645a982de4b8221acb1b15ce15b459941af865e48b20d6c37303c900360068552831b11dc24386b10a5500362d480fb035e06342d480fb091217440d685190676175c89389b90b7e4e7405580ad004a01ccb47965b026a00320d6c52b086a26e20c6c6c30b5206b407d848908ee121c35885910a5610d419d86f92cb62bf45a68ad903ea06322d4d5cb01f612247be9234857b14ac2d482bc8b4f166c15e41ad8aa603ec0d68179035f12241a181af105d10d6303939d2c8647fc44141af805202ac4dc41ad81f606b40d784350a32169c19d84b10baf164c2c6869d06f2369c0179732896312c42e545a786d2169a21ac48708ee122429585a9057a10d22d4c00f0d8617a42c6842322221a7cb5b86590bae0a7c39a45a79932179c2d441af835a03ec24384770d860da42c886b10b3606bc65786fc857b45b4a1b41af993233342ef85a8835b03ec15e8477090e1b0c3588519091206bc19d832f0b4e17440b681ac8ba30cc472088088b4f05a48b6882f0ea606b62bb85a70bca17440d68c728ea70cc405b83ba835f0da40d78c97202221bc2f196d6857b03ec23b84890df21fbc21a848922da1d4c0b482bd179e4bac2bb91f518fd169e5ad928b17010af615e85a7227e4e3a417d3e92365169e0b4916922de20ac2d385f71f964af45ed858d17c11fbe3f7814b13dd1fbe8b689ef0ea70cc4a8383ba8df316442cd8199107116a664c886f077e16a215ec31b20260af4b85969317551ac600785190d2e489c354838b099516a60509130859f19bc17a864b016e0b3a235c33112310af61988e4124690666198919281f703ec2a98199057a147454c96b9154a47043ee91d9144e29a4487833d14f50af60cc80fb2d720af450e8a1924c20efc3ec91d50aa6147450d96b9143a285419f8a11098a5c7c511858d14410af60cc80fb0aa60af443b87dd23b2296c991833d14d90af60cc80fb057a1ac419e85530a3a0cfc30296b908d61d4c32e85a90e121d4c32e869924c24a3c3ec831b23121edc33d968306f6162c5d086f91c911c266be8a2e88d72a5c32e846a8d635ae419e85f30aa6147419f882e8be7197493d85a994be59cc538446b951e29741ae8a6e87e307d486342bd8bc6154c28e859b0be611842c8833d26760cfc8c48441106620ac8ea919f24ae28ca0ccc0fb0aa6066415e8b1d0a3a5ae443887dd23b20cf4601890f18810af60cc80fb0aa61474b5c8709166a2ca48e083bf0fb247542a9851d16525ae459a833f15fa2b64262971f2d5d06660cc80fb0aa61474b5c833d02f20cfc15e82a396022bbc9848acc83af003c3608ef28333066407d85530a3a5ae419e817907e216a423586b1065e075c3f7833f05451fbe300822911d11ac6b5c86b10aa511ae3028699067e0d142c9890b0df212543f7846b1c925112485c3450cf6122c3f7d35f10111be623c86f9057244022d4c6050bd234a42ce9643051e0d44b37880887e303ec19e8709065e03ec19f81990aa61474b5c83f10b1a075c151876d0cba16a49478b0487e30cfc0bc87ef1202180411483f111d3178c3b6865d0d9220cc4e5882a87e31b0430288e91a5216741f889c908f225d40b343f1801e1b04694859d13ae27241f88eab1879240656b927b15a11fbe5928b03159e15642fd87ee91d3003c33d848b067220244ae83568e1303ec2a996b9067a1ac60bc851d057906660cc80fa8be71c246d742a395a2209c56a41d78a3a559c4138b22833319b419e85f3267605e47da82a281f7154c07d81d7033214643588ac515162b045138a990cfe196c45d8a7a8cb705c432d48bb8bce174419d8a3e8d631ac43de863c905f2a245128a9714f228f455d85e30ab243b23dec5e50f7a1974363882b21225a5479c46b18bca20bc358917b14fd1ac645d867f0cba4a0441590910d621b7a45dca970ba20cec51e482f951a2a6c2f188111a8e2ae41df860104525c7c48087d914ae14240b489b2902328a42f4858d23662afc535937b0ab207d41149356833303ec0eb819915160efc55284630a0a1f6c4218ac50abe1b8a0ccc0fb03ae066440246798cf20d9632e83652d2a20f48d4928112cd19e62af8aa30cf22a5a402c63d0bca45fc3deca250ea735f453c463d94522b0c5468a7d02e2197419291f486cb2a3c93d8a7e86c7242c561419981f6075c1b194490c7a0d940cc917f0e7b0cac5294365a8920d94220882b233e199caa986b18bfe5c4a333ca8924c22a8a32fc33b26f617fc391463d937a26ca0ebc66d027a075c234869729ca1adc91341d79342003c09e866d03ae11a434b94e5289a489a0ebc59103ae2b145458abd125e2a92214c91323162a521b2ca8d1572209c55341d7801e14ac303859b2892164409e89810676075c9bd81990bfe1c8c41e83cb2352110418d89dd1b5e0d942a483570c3a0c6421485d71b4a16e65509261150d11067e586c90cca293a0ccca8d15722a9c33188d9251d03ee07d86670aa614640cc84410b720cbc5948b1d0bfa)) (q (ReplayFast.packedGroup 6 0x28442ac85f9045a178c1de910509890dce151817886cb45b44c942a3867a06620dac1b5001a14e40cc833d130506d6243800d0a72066421b833f24e20d9422e96b9067a115c056817906e60f7432e8df1088206d41e08b15160a2b44193816f0a161b3a0dac3dd0cba11041e091c10fb20a8c2df928f0b6e1edc30090df036911065898b03159e178c9da43dd95f64f2c586437382f237c45ca4365801a14e4ad2819885674ac442b42b1a4e209f43a941e9861a0d5a0ccc1e903322b1400684370a1e2a2c1df845d08b6113c54c82b111ae2b0433f8a270cb629ec37380b32e250ac62278a990bfa191a0ccc50f033207a4006853905660ac422e845b089e235c3de42b38562113c1b282b3144a157c1b942b3889e116c22e859105f25a1421483570b3620f418d9449079620b42dc8a931442249454f42b182f228a453e81711f9106660f4800d0a7210dc227819908d20b3c23b82b10bca45ec8bf8a9685632a345618a6b14ae0b8414985e314ae06348e982b110660acc55c87af022a19dcb3894328333113c21b83dd0cf2113c22d845d0332164417c8429107a46342cd91a90636512422043dd951a28a454d8aa724c21f643db840b2e2507a628783dd03d2003429c898382f23f24211c16d02de2c3a007c00f08452606007898e8c2b003c30a495d801e25724bbc00f228d259e0078ff2849b003c1264957801e363a4a7c00f16790236007808c81bf003c06f4943801e3a72499c00f1fc124560078dec8953003c2544913801e3c6a485c00f26dd2416007926a9203003c7f148f3801e4872474c00f1b01239e00791229177003c7e94877801e3a82438c00f2ca5186e007861a90df003c69c483b801e3b5a41cc00f21490c3e007830e905f003ca0d4811801e4082406c00f200d201600796168fdf003c78145c9801e172215dc00f05751d960078d308467003c1194753801e24ca354c00f0d510f9e00783e68e7b003c4a14735801e4ca2338c00f0ce11bf600789868df3003c6c646c9801e3c5a341c00f2dc5199e007911e8cbf003c4fd4659801e469202fc00f00bd194e007957a8c7b003c48a4413801e104a134c00f04d118c600793e6858b003c162462d801e51522f9c00f26e90436007810c8bbf003ca0845d9801e4fb22e5c00f1075041e0078106814f003c053456d801e4422253c00f094d157600789048a27003c2ec44b1801e19621eec1e9001a0f7422784b1163a14e44d491ae8963003429c85130aba11a423b84b10d3a3b944d48fbc8abb304c2e54513859e164419d8caf0b96144a1eec1e9001a10dc5a9816d089e329ca4587d90f6e102c19d8b9c83d3143c0f442cf801e1b0c92742bd8d9249d441592a916d507a60068539086e0af40bc82cf090e15740f486451f9205bc8be8b0083d305b42bb8f99102a30fc96a8c490bc614243ec87af07ba06440f4455d857a1d940bc800d0a723f22167c2bd001a0b3c22e845b2d0a0be467e42cf8cde192422e8a01024e0b3c6d744a5865a271215ec00d0a72121c2b682bd0bbe15742f984a515c243bc58944a5a2fa2c9c578865d094a5c6a2f9c00d0a72091c19886532b0e45b491a93332ada131a2aec43702da15dc2f98c73129e15722f9c5e3077e142431687d888ef003c23b45df857a10dc2f98b1f0bc60efc2ef8aeb2e8220cc316c7af01420f722f9c2bd02da177c5f485f318ee5b04a4545f397d205b497a91f48bbf003c2348477922a117422d84770b4f0bc417989f4857b10dc15e85a70bbe118c97196f11635177e4738b208b4f15dc43887db1086169a2aec55d18e5169e609908d2c9a302215ec80d10e21f6c41a82bd17d247f215ec00f0a720cc415e891508ba116c23b89a905e2446c481456d833215b447993888adb16444d84487889e003223bc33108d60d5ca14812723910af623c89dd2b0e240a0ccc199066240e409389e4831b430452b40fb83ea429a006c50f031a177c07d818d001a0af42d3855308ee2a9453d8a2702e244b43ee91d9121e29a223bc51d0b82121c23b86f90ada2a042f98aa28adb14742b6865d0d06118c93d887714da28649508a5a8adb2a5c2b68a248b4f063436080fb090e1a4c15e84770912166c16789948adb199c55d8a6708c61f5c3469338857b0cf40c6c00d057a06342b685a70aa5175e52d91731511169e28c85a70f7a2b0453d8a99144e19fc32d45a78c7a2b122b6c18d057a003437e88051a410dceae18a78831b03ec1b985530a3204f40c643738aa603ec2448487057a164416789570a550af607d800d057a169c2a9847706e615b42eb8519153222ec54545d788ee0dcc2b68519067617949bd85ff22fe18b454b456d8a322a6c5148a6b06764dec2eb80b30452256c55f43738dfa15b45458aa5077e118c92f87d90fb625f41b4814b14aa179c8588ab706e616344178abd26f62e5c2ac86308adb1bf40a585e522fe2a245518a530e7a15b22d3c55301f611dc24386c30d62122400682cf0b4e197c5458aa514d2295434484630526497c3eb89c30b362ada32fc00d01f6121c23b86c30d62122416785a70b22166c2f289e30cbe20f49a883cb0c52497c4d345a7954e2b145468a6b14ae1a4423192610cca0a4c3eb95f113862afc2c78ab8857b154c00785a722da05a436180fb090e11dc006833b062a0c5c32c867d057a) (q (ReplayFast.packedGroup 6 0x25e64bc867d06960d1c19f833d069e261c417c1f50bf620ba4c3cb7316e2260e2f28de492f31564302867d01f60cfc19e834f0d820a0413a9441222e037c49a850d003b15e487c834b069e07d48138f2f1d7e429c17080b32666186c5d785e9003924d65bb8c4904521794855454f8332153a41cc6c10a36052c8cb813b1e96343408645d7897e04aa10ac2150bad19f61a3833d107218ec33e86d5161d19f619e88390d3229dc34d86e90cfa18ec1a58347067e0d3c14786d518da2de4629822903ea17ec09687bd0ebe1ddc9c28bb9065a0aca41cc0fb068e0cf41a78935107125861a3834f1e9625742564935a3621c5449a89612d7206648cb8f4b14f5258606f8a7a926b46c4302942b0da2233606f82a290730d3c19e833f068e20e453b92e50c16218c07d88cd161e235e0bc8e6a919b182c97286d528561b440468d0c90c7445c07180bf084e009ca3e4839868e0cfc19e883928ca2de241cc5fb03ea0d2c1a3834f105f487c3fe86f504521ef207dc33f067a0d3c028804f00a63dcc4178a77119a225c07d891e905f0d2c1a3833f069e20bc41c886300220c944a048639ee620e40338069064a250487585a490733dcc1928863107251944754863a8ca27da41cc22d0d1e07d42fd87bd0ebe45342be482f868e0cfc1a782811072013c028882f1fee223241cc89300a20d3c1a3804f1fed20be7b9804f00a21de47fb88ae905b480495789c8820f041c4b047e39f2220ba0dac53b0a6e06d23ded21b06ad1db602892328e1320e434986970a491bb6086813a864316e412e9443190109763768c3704ba0c9c540425d8dda30dc5fe8297162a097463f865d0bca4b44540425d8b720974641869318aa1bb461b8bbf064219942f2822b2b822ff2376c25d067a320a12eca8104ba30dc40a8b1484bb2ff434586ed05020a245be86e317fa08a42ff85e510821d8412e81f518fa16448bf8c7e8ddb0cec5be85ff0dda17a463d86630bca2ff4345870918fe4ad496c831b06562efc14c89088e132ff42c8932f18f91bb6376833b16f91bb658a8bfd0b724744638933d10821d844be85fd0bca08a491b932118fa16442c68c7f18f6554c11f95c48c8f06642a645b9950231e43238c81162a06c428b816d0dda30dc0bc85b906923e5a376c33d0c8e1b9e28b92088db70a54115972e8c8f004463f864719064d9c5df94671e6a30da323c01118fe2a0419e8c3717fa0c8c9b38647177e31f419f82e1155a2df2368c6ed03311b3e34b866d08d212c2346c9f51392188a33cd1731485196e19f863e85470cf4151864714ee0a8c323833f0b7e2a842318a650456472c5114647a88617aca2586050d7e1a64972833f068e16fc39c85950a46250c20a8e0c8c7308b434681f518b10a8e2ac93670bd60cf4008926928960cfc18d863f0bf616fc31c82a30c8e297c8a78a4a8547004454485e70545191e2ac86471486296c33087e28c8f2ab4b5d82e10f1e191c523463994f229645228a6d14e20a4c33086388b7f0cf434d827508d216fa323c7db24c10a8e00882a326b62892151c0110fb21f748ec82a3144918fe517850d148218fc320c50d148228bc36d946b146a19041908a2b145a45cca3b8a3c8c83143452086db145e5bf4516463f947e004431f450d8a1a4dec50882750d3611a42df8709147d16fe30286c10ce649a49b385eb09623b1c4bc894e8a1b28bc5088a2d052e143451b86db146a04b43208a3d09aa16fc9858d3d05dd16fe3208a3d0a1a28dc51a84d5145a2844517829726f61b6c0bc85bf1a9e0bba320ca11145a28d4336859114761564231812d0d2228bc14b86db101e4c5c3ba84d105b20b7443d450d8a1a28d45088a2f0db60d74516450d945e16fc9bd81790a1a290428d8fc88a1b28bc508850d145e511c1908a2b269618fe9058a3c8baf4f8443145d18a1e0f1c200850f078e17b47fa91d101d2423c27c81bf10a116fe0b78171142116e6193920e89e71a5c33784f3140116de8c491ee8abf3c14740819f1ded0dfe068840706fd133e32e9246890f0664272814a886b05e47e48363972634ca15ecdd704fd094629b81988297066429b82bd067a150c1ee84f90a1e120423984f51392121c12885b70296304c26893dd06ae0c6c21a865d0c81094619e836315fe28a458f8b370ba2178c23193dd0c7e2bac2d98293253209446af4487ab6a07a49ee8331077618f434f858d05d50d8e19e84cf213e0d8a15ec1990a8614dc1ee86c509f2143c24084f502f227242af85b90b7e0af48d892e51a52192c243950d116a33f215ecb5114522c7c588865d064e178c5c982bc8b7f4c2c5ca834325ca121c03a80948b730cfc2dc8b5115fe28a459b8b111d5a197414b9285126916e60bc85b7a61641e22afc4d126161b741a18c130dba46cc2ed85e90abe432c197876d0cba3c922afc17920f1142e98582b2812b031405f8029012a319a159c2b320f1121e1dc8f3a87bb13dc0cc4395889e0f720fcc47103f20e5223bc685270911062eb8a6c87bb14742a943db8c4610dc1ed41998a2206621bcc16d0da10dce98c8996854708b49b28635220506660cc800d036a0dcc15185392362192431d8457089e1814b5c845b25ca1b0419f927107ba2e54999813b004a00ac016923d092a0de42f482390a250f765138a23142e287450d8a19142a) (ReplayFast.packedGroup 6 0x96e0288e6a82ff115c28784010b8600cc22b850f09ee152c2f695ef02fe2174295417f89ee23ec42840b18c0a00ccb62400d801a155204ac22912a900ce01992e50162025400e8347067e0a04ad29465072a0c8c1cb40338162007404a829701f60d2c1a3834f0dd220b4a3280330a36037c513817f144900ce12d80fb0066148c146834b068e0d3c27c8199094a27d42aa425b868e519437480fb069620b437580330162025400e833f067a0d3c1408e0b0c3a0e54140882d04b61b041b096890e9e00bc01385130a4613e442883d084b75194705851b00820e542c68a1314425a64512424f9d7e0b5474a4033855a0d2c07d801d012a02c40198275068e0cf41a782d7049e1294a328e0b04b60b66310923e84b70a5c12d424f869e03ec16b82ad067e0d2c00e8095016200cc3088347067a0a040af82d901be182c1cb8281144e0a5ca1791d9106e0b6c116878d0eae179412781d505923bba1cbc325144d0e5614b942f23b220dc16d877916964e5c5a642db95ae4e5c56c42d9852e1b049729129100218ec32586d5059a414c705942f23b220dc16c877915ae4c5456c42d996964c545a642ad81f60d3c15682d789f20e52156c0fb13920d2c00e8095016200cc14b8347069e0ab406f82a3069603ec00e8095016200cc1a78347052e272415680df04ea3cda156c44d22520ee431d89210daa096e4e78b3f02ff197415640b181f60d2c019834f01620cf41a3944b0b7a1a62058c605067e0e5c1a7833d068e0d2c07d801d012a02c40bf82d9235a069606f850c82ff0a0413a869b052e08b49b2878d0f161d843bb9321034a0b6464e82d704b607d4651817f0cf9096e14b828126ca1e2c3bb822d0f1a1d8499082d7194a1a140b882db04b606840bc8f8885af329434281ed042a158416b42d98a3613942a741a5845a0a5c9b2878d0ec24c840d28c9d09ca06620d2c22d052e4d943c6876126421e3c3a087db02e2471c2d8914b02f22a640d88f8d05aa0692058c0b10eba171c3088397003a025414b833f067a0d3c36083fb05b22e2c65593650f1e1f6c9ad85b908ca4fe42f6883b2c511196223882485b305c414b8691025a118ca5187750f820b64988886b08c61a8c26a95f5171d0fee1a781ce816303ec1a780b109f20662058c75d072e007404a8297067e0cf41fd80b110d50fee5c78cab03e705c49b1912c81631d741cb801d012a0a5c19f828107f6135426e84db171626fc4dd822d26ca472c3c6878f08ca119c3b087db238e16c41e2914b276e07bc0f980b087f71d742e38611072e007404a8297068e0cfc19e834f0d821d7c5c593650f1e1f6c9ad85b9122605e4552896109020fea3afc0950d0a007414b812d02e246dc23194a30f811d761a783470b8e0cf430886988da301047e446998d8250ac4ae8179030e0a8a305c6c128562574240817910120a8a2e3c60b26160cf41a781790b8d182e07d8347067a0d3c34c8523033215540bc860b22c20a8ca9d8e2e8c170cf40bc834f067e0e5c04a801d068e0a040b8886b0da2182c5c38b8b0a1a49cc5ae460b852e08b430592168da30cb42e34699869e0cf419f8699067e445c1a78857232e03ec2a7833d13b51a6688b852d0a4605e45ca930b0c422482305c78d0f161d843bb9321193632945e585b7825a11da2d5cfb50b6d13e627c84f513910e5e00e8095052e0cfc9a7850d04270a5c11691cb0c5205c4851921710561e3c36387db0b56471a04ac01d067e02541cb8d7d15f61974564822d042628521e6c10d05d90e5e34980fb069620b204bc34b244d0256147801d01f60d1c19f834f0502025c29696b9072e2da457e8c15045a05c4231860b181655a42278395287e02541e6460ba6420f043ea875c872f18143054097869e0d1c1a580fb00661a641a7801d067a2bf460e8171012e1ba45348179268d025e1a5834f01f600cc8d880df14d1007607d834b068e0cfc19e834f003a0e5c04b8bf900221a6636a863b119a46c204bc39717e62bb45b08281051e0a3411485e5012e2fdc32e86c7106620c43b087df26422fbc13a922317e1025e2cd809717ea2e7c860832b2845025e2cd80968cfb188441243978c0a0e5c5fc860b8daa50ac31d86d0872f2d8411496b917e22bb4140814b039e2fbc990875f072e45341958b9f042a0d8440c8a76872f2d845768bef0166445c76741cf889e14742a8417fa5ca182c7734097a676241c0af8a00803b03ec00e834b00671a4c416401d81f60d2c1a3833f067a0d3c360867d0c0a007453b92e50d32218c019817f0b16164c0e7911312ee025c7358b590275073e34c86050b164b9443184bf11ad05fe34c860525ca218c3609689039e009c015839701be05fc73589751a1a12c21cbc6990c0a4b94431883911ad0d8634c86050d82162c1b08593071e251c4bb4033867a2c3400e8a770d320a3414786050cfa1b141a58347067e00cc10a858b0b1a26b4093890680672b7c7058032803b0d2c1a3833f067a0d3c00e882f15950076147867d01f60cfc19e834f12f25ae400e8b71025a0e5c159930b0a9d0e5e19f833d16e215e407d8347069e1ba428e883916de171c1be95ed072e3dda00ec9790af243e42ac86050cfa03ec19f833d0d820a040fa90370a3a445c00e893492f315e487c867d068e0cfc19e897916ee29e40fa832f2055)))) (q (q (ReplayFast.packedGroup 6 0x50648278ec501123eac005904b035636ccac3904920a24e7c088810f03ae0d5c18781b30d661ae4258430f8a721014ac08c8683af022428341b381123eacac390490016412c29c809120a211f482183a129f63d8c2408f13019a3f6424d84ab0f12411207ec0891f56002c825904f09023a8c3ad9050811303f406980cd011103f6827800b2096120404886ad1e2502262338e548017002c0449051036610fc048838b1449002e21f80910a72002c82795870b01002e00580fd23f5002e005830f2091002e72a81d71e26022407e843f20a214bc0059043254e0e9c7b1430fa0a2075c789843f01220c3c9538dad1ec50c3e29c849b2cc218520ebc0fd0356075c7d58bc910061bba0ebd04f087e024429c8a1f01fa4104048852f20920c3c4d481d6861f022421f8091144a03f40d5903883af05a40d586ef06ae3b8c7f5940f21d6382a044c5390d4203f4820843f20a2024450f84d5143a02247898dad1ec606cc3568fab02f24a9c4c0903b0552284a044c43f012228742348539143e413c297904920a2154c999848b1ec6075c29887270e8a448472a8089036d075e82785391f56561c47181791caa3b140eb8a290a4e3ab49748405077e4f4a07ec43f012214e418883851caa034c07e8a1f2666289426a8f63061e14c4283cf7d1f550c3e2a98091196d03f67898311063610fc82880910a72287c51284d5143a11a46d68f6309821584714940501fa3eac0bc830f0ce6141c94e8a268ac30e1472a80d3087e154c048952c8113033476280890ac11606824852f143d0c461888385887e024429c8a1f0a5e0e1482443119caa034c188838b8a72024421f8a1f209e14bc824905109a236cc3368581143a1a5c913846907d21adc24a84cb07d610541c54581887e024429c8a1f0a5e41247d590510936160478993330c2b3d8c24e9045082a148a2c0d051012214e4a02871b0e1e148c202841d277e3b12188c43f20a2024429c8db3143e1c240bc852f02220c4482480990c2910fe82884d1035614e421f8e5524921a640c8904104f255bc384443fa09e414429c875b1f563d840c2904104f226a48248479087d10962c0842527ed10fe9998f6328323b1482880910a7214bc1d28bbb135e126c29285230d26101431e843f07a64caa3adc539273e2f240888f13031e410413c87098cda1c223a7ccb729e91d0624490428dd7126c45646c98e3a1d1c71146b182824f02351c1c729691a6672a8fdf1d4649240c8950b2081182e20e86708b8f0d2482041498a72052482480ef12610e164d4904e82930d24aae8fab26663c4c0aa81ab0a7241043f9903b02921e1c38d873f026a4ea4015849b20a212fc2579045209601341cf93050386466c06480e10b8e48ec1c295391aa5171e2028c8720a2553c25f96cc8a7314e482742e78e920b9c3e645398d4614e47b1805109a2182c0cc4539a09e171c824853920a1171e34c904b074a1ac476285c71fbe0244827852d03320154822849d0f5236f234cc699209d1ac62e3904f009e1a640cc46a3a0961a6629b90508cfb01f4102838f06b236a2305c53b20a1171e828853b209d16e61e983d72a5e39522d8c80d2db9160e20a85c0874f053c0488e5501a606e43a491ed0eb641143a2870f074e0d7c2c1849b0b8253a420290e08b07053c0488e5501a606e43a491ed0eb6411486a83d3245e1bba060c7470e3a4f92048c1ab01823a4474980912832238c7514091a09e06ac0608e930b6203040d58e911d26238c0488f12894b00bca9a4091894a06ac0608e931d223d8c8289283209202442b0855301ee4f9438e8747037a14b4297904b02ca1aec775847d208a548482144a5818206ac74985b90b0640ec0d580c11d223a4c2dc8f6320a24a0c82484a50122158402780490aa614bc825904f09023df47898f1520821eb439093eb2376402ca3f8d528b7300d42d8d4191ca9160e0608f6320a206ac7498e91012215842a9903b2506412425280491a32402c4628deb1aa512961d2839d0742412c82290430203109c25585c0818341440d580c102024ccc453939f1d45040606081ab02023eac9258f7d06ad06ce06d80d3019a412472a949f1d8904062d88101097e4114260849b0182067c762924b0b061294825839f009a16e40d98d348b73412c1cf80f91add160e81d82051aa6213c0e381ff04f6160ca3e4101827603062d8904b0356009407a81010212229c7d5819f1d8a1584060841d084e4124822852f009a16e4a2881391e26412c03980bf04f6354ca7f45b9a0960e940808f1301ea16e2060c1091f56067c76281ab0202229c78980f5004a16c482580c100e60394824852f074a04e42dcc49b1add16c638a90508ac3032406d80c1083a41222a9c141028e3d8c252d3331e25119ea0c8ec488cb03dc9f582ab2db5100611289ac87f70aa41058e7c87ab11fc23981d687a3271c7944397ad921b521cac1c1037e01fa1b0c6210aa90b6e095830d2bb50ab62cd869709da05fc09e866d18d611a41568da70d620f52156c4690cda1a5c27686b71ba505fe058817f08ae04f415686970d5e0b5c16d852b0aa50b5e2f686070d922372156c2d709ee11a415642d78a1e0b5a16dc17f037e039c2d085a32ea50b5e2f684570b2213dc2a5881711e2115c27b854b016214aa156c17f027a19b463586b726d1) (ReplayFast.packedGroup 6 0x1d441dc91870432114c03f45398cee050a29bc4d524c21f5c8cf87c30fc2588425045319a7e13443124507a39a1b2a275c69122bd139e4a485f289930c945d4446788ce2f9c2649269178913263788bb715ce294c0b5846717ce436c05083d30d7e16a40bc85f5100a38ca233cba70de22edc14b934f14a510fe29d8250887b131c26484692d4a4b22210c17126b643744ac43e981c203b4229860700ea01dc758838d11610d4e1a48f98845f510c007c00f0a4e074619f85be801f0414a3384690ce6003c25e841508424d9c2f586bf2366253a007c51f1e7a519c23486730d7e074425886cf094e130408285eb0a2a19cc35f86d526ce09e4402800f219638641a48347068a0d0c4a18dff171a3a2412b822f0ba608446d5828326f212243b38e030e3e046c9f2958901f23cc20e8c1050bd611a4339864b0daa07448cd8353260a1ce43fc89f122cd074635f85eb001e041479e85150ce6201436a851f0c960fa49b3804128ce10f4234843f0996139c24084eb068e0d14701916b171a37fc71e8eab1c6e0d0c12b828303a21d9c07a91f0887f192c086834703a20d0a1d8c31d07610fa623486bf09d2132c1f48668887b192c28f8469127a10fc21e8040887f11a4865843d89d2166c2d08d010e6d0ec65148a17076218fa1fdc0e11a210f3690f95af14a10e9e00882a31562519c04d439b8fb22104867438b922a21c21c2c4692d650c467b6819d1fd90c3e35f85eb0cbd0abe5ca93330abd076e7cc8fb9031e064477b8e312666076a14ed3670365076ea0c8b9483670cf4020817913b5050e1e684b5261503f60a18b41067e2b4c07e833d160d03f657a8a1f01fa5aec3c691d5052e0bfc90f8b3b0b1a282c9b3934f167d050e0a18b0703b6273c14e8b3f03660cec56941b3943e0cbc32e81b325190a760a19467160d076e00881db143e2cfc1978143160e3f2c419897d055e0a7459642af8d2e11a431e937315c50a769208b3e84ef0cc414c8e3a836720ac84881b283b7166c59c41d78d9e14920d9d19115e9050e0a18b3f143e0c8c57a8149ab56476441b93ae8287004485f89ce822316d4a3940fd86520cbc5719367167d017e15f805e808f0554009d333026a0a7416640039112000c764834500063b247038ecf0696090c000400381fa000c74180511d2a0444029824f1c1e050c75f820b19c9000e0d9811100a601441278ebf04163a540a180551da6018c00f84bb015205241e981d70e5e1e74099800300261c041b680471da23ae4aa28e5683af03f40298051049e3afc1058e95028653aa0d9c0fd00a601441278ebf04163a5402a8ed30976381c01a814924ee027c42c414987360e7c76884831db503f60118067054a052415280fc822301940108111054a46d408882a50046019c155814983c63af2088c0511d2a01547698ee1093a3b6c24d80531d7e0194034811102921e0c0ed86a10a0614dc76f414980aa3b4c76a839d00a6014412788491d2a3b8424e8edb1d7e082c0a184bb0e0a46ec75c853f125a10ec21e89271dd2248a088c05300a23a5402a8ed31dc2127476d849b1d7e019429e8c1f0d42076c3bf871d1f9a3a0c087c4811dbd03f60328021290d02461d281510e01011e0ad80e70386143c76f400ba832061a000c00b1fbe05247b185390002011c74d8fab069a40ec0a1905101c201246d9919b069234446bb94190c164104789904b1caa412472683a52476354c6f5884e808f4144827800b1fbe05247b180911e2604fcada8539260a05e4023904501fa03bcac38db7250659b472a904b1d8a40ec23580cb073e11940f1900a81fb002c7ef8179209203f419d947881fb011c822839d00163f7c0a48f6301223c4c09f95b50a724c140bc80491b6640941a683492a86114418a903b08d6410436781fb1e8a0fec8114091808e41140058fdf02923d8c38b88e30912120482490432096321c2dc9224808f413c0058fdf02923d8c29c95431efa114498295b5093612ac25e84b720820d3482585b1207607ec0a28f132046354c15482d519ca383a000c00b1fbe171c828853900163f7c0878f132172395418d8047209e3444070815b24ce062c7d5848b08f202448259049074a3b14064930502923d8c0a2804902f256f419d86550dd21fcc0fd85272076408c6a9840505aa0002023c53900163f7c0878f132172395468880e11d8a020c048904b02b6499c82483a5006a05247b18145143e1bbc023904f02220b0c6a981c701fa1c4438395290e8104460058fdf0a72056c98282ae821f002c7ef85390122412c0a48f63021e41040888e550326287c0d982a9069a40ea0d9c115142621548c984d5144904460058fdf0a72424c81d810f20820aa4073811502220b24509925103123eaa088c00b1fbe14e4849903b02923d8c048810f2082044416a90231b660b4c9f0860f0b0e0cec19f82770d7a432c0c4904f1f56177ca97411181ee25a45e18728821f002c1a48fde81fb020ca82891d208a095c355409180163f7c29c8163209e070c0738e5509023c4c04881930b8d02460058fdf0692002c7ef81491ec6058c29c919b1b6a070c07380912076410437782a9141a1fdc811409180160d347ef4089996e535a005c0891f56002c825809127e23d8a048c00b2096413c2408f13021e395406980fd012203060608e22821f)) (q (ReplayFast.packedGroup 6 0xc2bd4195800633820bbc003140105d600189f481f7000c4f540a98006279204fc00313b902560018284811b000c4ea407f800613fa038c003139101a600183c880cf000c2664031800600c2032c00300fd015600182f880a7000c2448125185501469779408809f3dfc7a9852f1ef5011629384c680470dcc709401f801e1492002c53f0a8a420a001c065003e0154029804f00a20d341a780230a7e14ec2a080030002354c067907b20fe40d483b8f8320ba101c0024023803e01141a48023065e41c2032c255003d018e37c82cc803f257c00f40218d3e18f200fc021008a0194031801f009e01440338069012a22fc04680a9131a02840b68070811b0194033806300d2008404a88bf011a276400f817f21fa027c07d8117ad1a5ca207dc0450a1e38ba04fca09128a0194027805100ce0bf448d82e11d11025612d88930046011419793b1105642445f29191112e0cec446408d80420194031804f00a2019c034808d1cd622fa046c08d008a008c34385f70dc220f48d493b0811b0114011852d00420194031804f00a2019c0348095011a2e5475688bf115e22cc301888f0cba228c40d9222812b013c02885911cd622ba010c06500c6013c0288021012a070c4af8e6a812b027c0108095008a019403180510386023204fc023008a0cfc19e888d1126225c2cd822d052e52c44544021812a3dcc02280550042007c28d851d02ee0cf404f88af1146227444b837d02de3efa04fc01f004205dc02780511cd63dcc04a860500ce01a42a0853f0dd203ec1a68c691d61025604f96b900aa013c85a95a50c0a008c362833f01f65b1404a409f80ca018c0e1915b0eda56947b98055009e014404f8b9503a603f445788b309aa41d444e853703dd027e010801f067a05d2037c6050a25008e02a802300ce01a4037833b013e0044199927f0daa18ecb9985a4813f01bc19e8a0f00de0cec4758117140619fc2ff80550046027c2c691512e66279c4e0864b0bc24594420897d26e6245c1988908813f250445c804500c6007c87e88eb00a6013c02889f70b7e027a08bc04500c6007c87e804f00de0cec475805300a2164419e89f7141e25042df88b9013f48dc4d28ff5131202847008e1b0346257c713406f813e0044037409f847201be13f88eb013e0114031801f21fa25ac191822d0042013c0288175117205ac464878d0eae1d8408b89891fea269405993211d3e37f412083491d323a5c163806f1cf5045e0228063003e43f4029804f014257a46fe82591c4d027e0228063003e43f44b583231096019402a80210046013c03381290672245c0f1829502ea22e44048f0b02d606ac0e18fb7032a07647158e9f1f6614b42a3853b022e027c12080b3210a12b4823423984fe4d9c0228063003e43f40118067047200840ba8065025217ac35f8069095a0d0c7b986050b4a3cec28992b921d6202c1a489fe84ff011403280630042007c03382890c1243f40ba827f12d6247c39c801126ce259409482fd11f20b844dc8e590a8e070a13fc0450042007c0ba806321fa0cfc032802300ce09fc50785d300224d9c0b581291236078c17e8e090142183213fc04504fe1a8400885910b8e22e44fb868b219909fe032804500c609fc0e1804f0042007c0ba8051011a183c5ca936711663cd4448427f809e0a24029860904fe17142dc91350c1d16e6144804f00a6182413f85c523a2089c00885b91349183e4a0896b22e6280a0e9c04f00a2074a2c0d0c50dbd09763449630812b3dcc04a889d115e223444d88a30bf2156411485e7228102567b9809513ee26944e085bf218d02567b9858112fe09744b9860f11a2179404a45818bc61604312861511a6264498987b08c2b15642f185f922821854b2e892a8c4b013c028899b136a24dc46f812d0c0202cc67c91408b03160411488d28b03013c2c0861591aa49ec472460f8642226c09689228c1b49a44c645df84b200022dfc5bf11d5174e032806300ce01a445f45c7927600444a045bf93ee07d44a045b98b2227dc2ac817f055a26244e095e31082494a290c2292625135e30482bc83df3fd444d41d3972a228a022c045110e0a8c00881d306661daa0e9c045110e53f40328063038616fa022c1d3008a0194031804f00a221340e1885683a7213442c8055009e011485a886900a2074c2c882ad10f221d443641d38b720114027876b0676177c77040458b72211c02a8053008a013c02885bf0b8e21e42c886030ed621fc447885910da148429685410a7e000c426812d0fda0cec7bb8f5d1ef6135c26c864103de101c06881d28b8f16e444585f70b7e171c4348ff510ce174cb79886c8ba7019403185190385171e2e3886d10ba174a2efc0b30c8116fe2df884c8b8f16e42b5888a8a43174c42e85c70b7214822e3c5b91116171c43c918b107a3fd47bc88668ba71b142dc888b0b8e21e48c5883d235223047fa88690bca45ea2e3c5b911161644301887f111e1974a35886c8b7f257c12dc04f04b516e67b988790d8a01940318053009e014442c833f0c8207d419e884d0b72070c85345b990c23dcc43c96b910da306c31c45818166000a2b0c90113a1157e6f490788aa71a3c46d453d9fca3d9c0ce8fae84470ee48c382190d3a18343a884692d02056403f853d085a02ec111453d88d25a040ac869d0c1a) (q (ReplayFast.packedGroup 6 0x4f6a216c2f1286a0b2a052c3c70cee0ddc8d18531014a193c24a9627088e166c21894190aca5adc87e84ab23010296052807306ee589c977865286e717c433b83771f3e0dcc86140a58be219dc1bb8f9f218602941b9cbbd0ca50aee0c68ac4814b0ddc2f886771f3e1124b1294190a62468c86183c703c20aec05283ad17a610b421786110a4902961bb85f10cee3e7c22496250a62468c03280a506e61aec2b24449876e112403242bb8be219dc1bb8f9f2346589415d919b12710aee2ce83770be2589486181e10a6219dc7cf91a300ca5d54052837300ce159435782bb06ad15962f8962528320f1c9fc8fe9086114c62f8867706ee3e7c2ce96270a620a14baa87f88a6301cc093932521f912d625a85f2893f0f4c05b440f82b601920d6c02f03590e9e35387df0f690e0ea7a8731093a0e0a0e6c35f082e0fb4a5a8589039a103c28942fb805a53a204dc66d0d52489a00cc019013618fa00cc019067e2ac204dca61013629cc14b8a1f0a620bec555858d1552198c1d38a9d0d225ce21d3c53105f62aac00c8ab10b1a2aa42ee8557013629cc50f827521da2a4217dc09b14e600645588a61143e0e9c17d8a9d04ea43a454842fb9fb618e204dc019067a2ac200cc019139e026c526938f28ea14c204dc9cf013629cc298833b0c7e0bec123920485f729849978aaa8033026c53986dd0032287a04dc2ff01361a8429882fb153a1a24371830110790bee4e78697027a19b42348873244e164417d8aab0d06331200ccab114c2127c52682932e261a2c2b286e3107e1ddc8e18019263a2a7224fca6105ea09dcab1833b244e4f84999863f153a149424f856583ea164455544918a2e1242126c5f1049914c61d38aae8a1b388470381a11c890526273850d0292299a286c65d0d9620ac871850d26462982286c8310fbe197491144e789ce2a94538832514e2139c55283b114be0a5c5af44e785462a9c6718011154510ee2a38198881b05fc72e96c487d3004423343df8a325a6a150c46d054212c2126c3c70e79064e8388f2d032639da11dc23b2c0d0076126943d0039093619f824c803b007462d424d834a0f7c1268bf887bf569434986c1057b146c2dc424d98962c3c0598c530d2204b49aa840c803b56942cd8c630d261b0400e8b0f17f20934625827511ba314c620846324c21f5c3e1909926222ee4268933a849b14b420285b883ab29142738a70817705dc22980bb0516446415e41a583aa2dcc0d28b710c7e2b2c12684d511fa2d82172c01d23a107560ea863f159605e40b6967d036a3f220ead61316aa07545b781a516e209342e88b6d288649ec5bc41d5959606945b883c10c7e05b4a3987d70eee06945b8824d0b6e2d820d2c1d516f606945b98acb0a365b9c31f41a585ca2b2c0d28b790a5a5b9c007c179001d0f6634d91b126ce0102172c1d50a1a2dea0eac1a516f20754a218b7283ab06945bc863f049a14b40ea8b6f0d7e1a849b38041159620048ce83e9015a34440bc915283ab06945bc81d516e60b941ec863f03622b2a1ecc24d2d2a210c37990d90b7d0b960d28f3d16f107560d2944316f106960d28b732d72171c5bd41a588d207548ae882b233e20c43ef85c716f6093432e81a5254629dc2988b6f24ae18bc35341a5849a171c5bd81d522ba20cc0d288350de625f446588c72e4209d45b78b61003a14cc29a82e50002136c21d9292834b1a6c296824d0d4206ac0d291b083ab2dd42e981d510661ebc33b8b6d0b8e2dec29686c50a2e0f642b285a687b311a42f1869b09a2123c97f836907b22dbc28f966883ab171c5bd85d310621f7c34d86c1049a197423486770b1a430c37e8a7703aa18fc14886810d4a13447d6811511d20f7c5aa45d3add209322e3c24d0c7e15dc56545bf8a2a2db2126cb77068616fc5b7827516e216fc5b7824d16da166c5ba801110fa2de2126c5912b4a184436085ed078e239c46e824d12ba205a2dfc5bf16e65ae45658b710b22249453b45bf8a5a101434986c12b4a16e6336852308d213a491385910d52132c33783908b4f09d45b743fd95be45cc56e418983123fb2072c0e510210bf62c9860305fa01d41fe459f86fa375a2cbc519044515ee54582a31519153e330867f2b71088e1c682228a6f17342e280e50b9513e6147817687630ec4513843f145213e441590910a6e0ec451384f91056438c50a93230676285a29bc63f232228521d8d3671426519c50b8295087e0ec419d843f0022432a27cc4f92dd2166c51244f9a2ba288221fc4f9087e286401988dc887f10fc27c851f143a0a8c51392610fb247542f1851d142a03f46f28a25067e18fc90f8591144513fe019862289f30a8c5138a1b067e1fac31f443fa5ca288ca208a1d09f2466421f44f9a8824b9427c82a3144e1b044008a19144a510447044f9943a288c21fca1b27ee46aa001c003087d13ce00184f884a3000c12844ef8006153a006c00300190e560018394861f000c18744cd8006191a0dac0030369121e001848688ab000c279444b8006169a1fec0030d19052e001814a8333000c0cc43dd80060f721e4c00307f90df60018c1086e7000c30943138006165a17ec00325650be60018312850b000c2cf427f8006115212dc0030c350956001844a8473000c47d41ef800613ba0e5c00303950766001896e83a7) (ReplayFast.packedGroup 6 0x50640364131806e534c8dd80410e4254f2086c0071ede006c78f80f7027e126c255813120ca1cb41ce837e805f00bc6c88fee805f00bc7dd906f1352398c00d8f1f103e0f4c7c9402f9b2200ba07ac0f51cc500be017849b000e3dbc00d8f1f01ee04fc06081310e4e1d147f780f512e2398a07ad58720dd03060038ff7250641c2017c01b01ea00bc08680c120e104361da801127e503d66c8802281834a0c0038f6f00363c7c07b813f1fde3fdc2b28042805f41c494180071b6e3fbc7fb802f20dd01ae0038f6f0036030478f40438d92046a017c01b1e3e561c28b8e6307a6253486b401b803600bc83380ef021900be02180f51f76061c064801b01da00040708ecf01ce398c01a924520d60e94134840500ee101c832838f005e001c7b781a300ea01aca6d950304ae07ec815406b8036061c0738e63008603d47dd80c901da00040708ecf006a491483583a504d2101420390650b8241841eb8077071e0d64389879900d509a60038f6f034603fca8087130e565664a7a820920ca074e88c902a830f006c086d06f19e641c2026ce8b04f6013400040f5a0de006c021954320e1010e00d80f5248a010cb6e867b259223fc00d815b008603d492296dd0cf64b2407c955508d2070c070907102f216c419e9467097a149c28b88832c4903e62a39266808741c400d80f91f76061c832906f097a12dc0038f6f01fe03d4830924520d60e8c24d801b02b6373c4ab810d0cf623a4021856d202a1cb415c905527d6032468841879f7603d4830835b000e3dbc07f924520d60e8c24d801b021a010c6de87290e5a1e5c3d2806b079e0f4c202843920ce0576077965e821b006c0038f6f034634440708ece81f314ec837401b80364914835401b8036418407ac48920dd006e2688fef20e2159400d80071ede05041d180f9208203a407a810d20aa057420081d320ca48fc24e835b1a3a130c7dd83d327ad043600d80e91b9e083c10590152056071c1378765222903e67f780d901ea084407c905481eb134400d80f520e215c40038f6f007609b407e90652a8e3fda07cc20d0412405481582c3021a4a6a00dd071000e3dbc7f781411cc6034c8378481091241ac83083a301f248fc1348fbb030e03fc0ce82d305b2006c3a7906480370004246801b04121624815401b800e006c7b742d9a0de120416c80f885a7398c1348fbb1fde001c7b7819d030e034c0a086ea84d341bc24080f9247e1224830906b1cc603d4838800711c63b3c7fb82690a460b4c1d84269800e3dbc20a955704d10b4e838906f0902122c07a8dcf05a641942b68bd5244e037a169c00706f64cfc34b80de84d3101420a951f0e32419207cc0f5000e03e407a8187003103e64718ff701f903d6838825120dd030e2c19060815310b4032408581b60214833409d81a60e0c731408581a603340428e631d9e11149ce40859b9e036406980cd2082398c767939d01860f941f98268800f001c83840579d1e3eea026c209205500b62a2906e800f1c54003802d009a398c06a834f208100b60168e63009b001c04e906e805b0bec82a906b02a20d7c07c8fbb000e05540269065097e1124aa79481005a03d478f93d920ce10bc1eb906105a60b9ca69404d85f641548358151073e00d4026805723761c841af8fbb27b64ccc78f405786be3eec04280f905f64154003815504220b9c82080570152419a1afd55d000d0bee1a6800681f3001c9998f1f1f763034747809d81ce24a202bc70d20c1001e04e9451000e14c41d84007813a465c7f780070e2a48fc6e78fbb033e3b3c4798356800f0274a28835f20ca02747f785650a6241540a682fb20d611241d5842729be10249e7948120c2419c73180f900ae001a1d5c35f20ca0bec83584491fde02742b285310976520407c42fb9fde41540a6835f20ca02742b2853129f63eec17d81b90e8a1c3c1d58ecf277e101425943ab875653a401694f085f753ec7dd83ab013a3fbc0cf94f105f63b3a1afc715013a5204835839f1fde013404e85650a62514407ccf1f01f241aa173d055041e0d7a07ccfef006e053c46290551fde053c0de82e7023d02767f785650a62126c25784bf20d641940a7804d073e4ccc78f80370b0e03e4731809d13da1bfa1afc35f20290276835839f009a48fc3108fef20d648fc82a8f1f029e000404e82110ee64a0c39093db1f7503e62c3905526663c7c01b84af20d612fc832839f009a3fbc0a785650a6203e491f949f20de3b3cac38fbb033e3a1c2cec621208103e678f906b073e126c6b780f501f24e7c7dd4587895e14c47f78587247e4a9c7dd83b1033e492c76780252a81161e29884af20de066400c4571a47e26a4837456581b6034c06690671cc6527c7674531a666265c868923488db1a84152804088930e9410c93d920cd02767678fef20aa0004224819f1fee41c47dd809d2056096408494f120d600d425d82111fde053406c8ddf20ca0e7c949409d813a1bbcb5891148893020c04e8001029a02d412b825920564f84377438381b60334837906729923b3a1afd05504162e9481542d3809a12eca6f9064858b15c4ba44219873e0e8c832835f20c104362c381c705a608646e780f50c6204347dd8f6f058a11b42588a3927ba52d42bc8ddb20d641941c18161033a3fba162cdcf0b0e11b4162442f9c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x192c14c925d068501761a4821680af418c0c58e68809b33c40c58dca80871a5c906402f9cde062c834401b80363872016c3b912d9006e0c58f6a800f001c00d809d1fdd006e0038dcf00363b3c06880cb019e419c731904120de18644ae401ba832001c73180d720ce373c838841d0a82466c3384007805a41ac017804320ce41c41d2852d000e3dbc00d8f1f01ee04fc024804d0936127426a906500ae046c08e82a5008201b482a805d00d63d52036c02f005a010c1a6923e80bb00b400d82dd041648842a488212055015e016906b000e3dbc026849d20ca126c021906720e20e9400d8f1f027e00dc0248dcf0e4246ec02b905508ca082c1089015205641040e385890d561094162908704ca144a02bc0071ede012400d8f1f006e04fc016906b0086419c1d287212376013424e9065093600bc91f8355000208240e9404d805a41ac017804320ce41c41d2923f0a5a001c7b7801b1e3e03dc09f80490182013438d87250e4e1f4470784e105c64e9a026c0071ede012400d8f1f027e03dc016906b005e14b40219067074a41c4060923f0236047415280410d4213843e487271c1e0b7c9d34043a0e2015c0038f6f00363c7c07b813f009a3fbc7fb802300850136017852d00da017483283a9005a41ac0038f6f00363c7c07b813f0092373c077845f07a6013424d84d30b820e3c246911320c20d64301867d06da01943c981610e4a047415289332441013602e9065075201b4017852d01de117c1e980571d9e001c7b7801b1e3e03dc09f804d1b5a046c0d187211f761c2caa680f4809b00bc29680ef005a41ac0038f6f00363c7c07b813f00920134060966d20aa08442ce405d80da015c017852d005a41ac0038f6f00363c7c07b813f00920e7c24e907101820214077805d20c2030c0ae83d30866343c3cb82a50f96010435084e08187001c7b7801b1e3e03dc09f874d07a6597a042c01b1e3e001c7b78ff7004636b2036c057000e00b48358f6f00da419424e84051d9e006c78f80850f123fdc0779071005e14b407b813f0092030402e9061079e1e8c39f871d0f92046c08e846d09c1030601b938d0d4204c2042c02d20d60e7c832806d882a41c202bc05720e101761d7806c80af00bc296802d20d6373c02b8399074a182c8334057805e00b402e9067247e015c228947880af03847dd94191cc6015c1d9805700363c7c0038f6f06ea01b610282e702c2019202ec52d1b9e0edc3054057800e3dbc00d8f1f027e41841eb842e805f00b4835801b000e3dbc017805d20e21274832806d030e006c78f95470ee2015a036c02f00ba126c003907100da3b3c7b7801b0182068c7dd95430109030600d802f20e201b407e8003181a0216aaa92cc80db006c0038ff71c26094407e405d805e00b483580071ede006c78f80f7009a01746de806d069a3fda036c01b04d2506483880e1259a14ecb36405d805e0134016906b000e3dbc00d8f1f027e00dc02486ff20aa00b483580071ede006c78f813f09be1f243e587270e3a383c16f95a8809b00b483580071ede006c78f80f7027e0e941d1839f0432419c830906500460df482a804d02661ca438e805d24423f3202ed50707de0fac966404d800e3dbc6e782d5039a40aa017c02f005a41ac0038f6f00363c7c07b813f1b9e35bc08d8dad074a0e8c1cf82190e36419c830906507da1c9c20b8e0f039a40ac16a905501ca0df47fb402f805a41ac0038f6f00363c7c07b813f0092126c838849d20ca046c390802f29fe53740619066805f001c7b7801b1e3e03dc09f811b0e4a1f44016906b093a4194838849b00ba138c0178fef009a53540038f6f075a2ec476781a31f76550c837404d85c641541aa80c0805f001c7b7801b1e3e03dca7081ab005a41ac0038f6f093a41948388ff7033a109c7dd804d252d00b60038f6f00363c7c07b802f0a5a00b47f7808500da5384017802d0036384c001907081830004104820d20561a8c80a406d805e00b47f780850a5a001c7b7801b1e3e04fc01b80491fee06741348fbb1052000403688c5005a3fbc0038f6f033a3eec060906720e23fdc1ce83a120ca0404830406d841208348158deb202900b6016802f805e41c2035c2d503a500be0179067000e3dbc00d8f1f01ee04fc01b8049038609b4035816328f234ac76780d120de53cc0bc95b5260a03b4a3380010a2e11f41e99061074207ec81582090df604c4377956306dd01ae13681c3005e419c0038f6f00363c7c07b813f006e3fbc0358ff70f764a5c1348001084e046c83287210e0a0824106924280d700bc833826d003601ac0368e1328323b3c086817907aa1492035c02f20ce3fbc06d806a84db00bc83380071ede006c78f8fbb04da3fbc06d8db884db3eec0e1802f20ce006c78f816304da0ec46958e8e84db001c7b7801b1e3e03dc09f804903463b3ca6893a5069e0d347318e8f084e000482a80d720ca0844b8441c3800e3dbc1368163038611447dd81a304dd070e0e183b084df23bc76741c384da006c78f81c31f76303474780e71a09070e1368163005e419c0e180e104de0434767426d805e419c0038f6f00363c7c7f780db1b723eec1368ecf1fee0434137c17906821492136c0071ede006c78f8fef01b6095c07b813f04d2046c390876904e209ec000902b04120a0a134c01b030f) (ReplayFast.packedGroup 6 0xcc481c4017827a0044349833f0b360cf400b834d069208e42c8805700ba01840d2801d14ea343452c887b046629144a48062803b0cf42c88011067e005c1a4823900ae0174030801d07a64eac19780a10a2e397a030c061064a030a030c09700c229a41118abc80c301844c28c1c812f18fc4c28b8e80c305ac89c878f0fb6428202ec591067a0cfc008843f00ba018457e8ad9169a108cb31406180ba10fc02b83d3067a166c19f8011064e033c030805d80ae10fc19e859b067e00440d2801d15da2c242f180970cc61fd48d4914880af005c11c8605067a1a4c03f801100ae007407d8b010bda188c0778d770cde017207dc017067a015c2d1834d0d26181403f821917da17b407d862284330cf40088057003a0cfc0d2859b0b22025c53b87f50ff61ff42fd81f52352477c37a8219048230ec33191fc84830cf40088057003a0cfc0d2801704721a4c302859b00fe23742f68623086e03bc6bb866f048231142d58fca848302cc89d421980ae005c11c834d0c0a0cf403f8a6d1a1a17b443d8d910c45015e00b834d0d26181403f821900ad088e14b822d04a1015e11182970482015c116859b002216441278a8704a317ec0fa921f2cc61dec3fe81a32d79093e14b822d02d6598c64994b11915088e12080570b3600441118c0317fe198c2ee92cf14b5090602b822d002e08e4302859b0d2601fc008824115fa2bbc57b86630bda177431180ef1aee10fc3379705052a2b72120c057045a166c008829704462c7458b86630bba5c141d84223802e0d34349860500fe08662f686230b4603ee900827e80af0cfc008805715b22b24030c297269e10fa02bc33f0022015c14b806117064d3c31f406180ae0a5c00b823906920d340d586930c0a0cf42cd833f00fe00442f686230b22168c2d0965b01de27c46bb863f0cde05ac8bc83031ebe1e3c39d8197287609047ab40578b360cfc03f801116c62da45b388dd0bba2d941e089630c7d005e07d833d0022015c00e859b002e01845fa82190cc64a3c5f840978b220e22030c017077e0cf40088057003a0cfc0d2859114ee15642fd921f2a361fd200bc33d00ae005c04b8bed0446018499d947709a20c8447e8a6c8447025c19e8057002200742cd8c3b0cc6155c5f6833f034a005c1118bad046716449b98a770fd21efc90f4223a67651dc26882ef0641015e19e807f0022015c18d90390b5503ee19e807f063640e400885aa80af03ec02b8017012e0cf40b8822326fa1e3c3ed850904320efc1904223867a0cfc0088219171503ee00b8097067e05c406190f107c24c3c5b140c38bc643da02bc011067e166c04b801700ae030c31b829701f612645b440fb818618ac008833f0b36025c00b928f00ad030e793801680af015c60193071705015e02b964916c5015eb248b7f0cc60d7200bc097067a166c19f80110186033c02b82970432005c07d42198d2646c409e851f057903ee5978b3515a2198cb3d401780220cfc2cd833d012e030c0678057002e10fa02bcb01161e015c58488271609033e57e8ac915de2bb457b822d0cc6178c7e59213105618dc54240c3867a01fc008831b2072382a04bc07f0c0a17b431184590b4201541ab869302fe46c446e833d0022148c22a833880bb0cf402e407f80660a34144809704321644061834f051e0d2c03f813d0022149440080c5068e033c11180fb046613e40b391970f4e3fb4766819f1f7108ce98587a707f103ee28580fa84470044403907101ef0cbc1d840d781ee254a067c3470c420a3c144813d0432025c1a7828d069601fc2928801018a030c06780112902088c07e80d701f5088e1fc848112421e9a10cc0cf069e0a3c146807f1fb9085e73583b081871884146834b018611ac09e8097069e0a3c03f8525019e185c4ae80d702f224844ff80188187049c27c40c18182030a007c51b001d07c697a91d283a74c7c730411b88b2046a086c30b021907468f48870839b5ae41ec41c7863a1b6a0e1c68f03e1062e0018516830f038467941638baa14da09fc6c3054104ce0ce86b08263088ca2741298a8610ea08ec59b1e11046e0738ea4821b0c5c17c4101849e3b2207dd18d124103d62cd890681af13ec27e8064819f0d3c147828d00fe025c904407f80fe06641b040cb819e1b1419580ca819f2fe418e8ba8819713245cf40c394b20c9453440c186460cbc5fc40bda5de241204ec643230902162d5800680db0c948a2406b826a04e4238810b0df901763628e0b0672001a02bd44100ae074458740578a3e2c0c19f87eb034901361a686bc803750647e3801b20ad00be20f87530a6e104a00dd00d00360174070815b069201341a78d11274a591419f827d0052009411981290cf600bc29f8056805f00bc02bce73031641b2017c52b27d24b2200dd00d06924ccc00d806d010a00bc04e842700ae0e7c24e80e11a2214b4035409d81c240340ad8349005e4ccc00d834d1a22152c12a8419098e015c24e821f059650ac975906c810b03840ad8349009a01b437c863b0dae344429f834d09ea0e5410f82cb0252009405f833b1f6a41b2036c0e106920134999801b069e3444321864b0cae242c92e863d11d20d0c05e806d0a7e2112036c0fb0c8614b401791e100ae0e7c24e806b82da02e202ec0e102b6344413d93a5017e009c012812900ba)) (q (ReplayFast.packedGroup 6 0x4d0c4d5948122221f1202fc0350076399c06d815b0072394415f82c719ee0ecc2ba821f0b4a017c09285852aa2011c3e289aa849b0b1c85c835684834ccc7b2423382f20de47e441e7a1424e4484441db82f622920e8d34f0761060e112840c82fb1294a834167a09a39cc121906c8247215c1d8407182be0ee4038410980fe0d3c049817d09e6037a037c6c100dd024e049828d00fe0d3c0be80df0aaa187c22b953b0c3205d408481230242076c146834f00fe05f406f80930aaa05d430f84572a761864084812302420cc40e8905682130d3c0f38c9106a247a40b3810901320e2a091c28d069e01fc0be80df012615540ba861908ae54ec30f81230306076e71791e90ab9060e146834f00fe05f406f80930aaa05d409194430c32115ca9d861f06721b0c2ae905682fb420c049c17d01260d3c03f822f1f7905f61a7807f045e56344a8809381260d3c240819901fa01fc1178921069e01fc117817d135239dc7e48183200505f68f48093069e12040cc80fd0902040c1a7807f045e248430f861903320d1c0ed862d02fa0f8cade8365061e145a0edc31703a1024e1a7807f045e0a24147809326660aca049c093069e56341a39234831317b4ada91e9020612249ea80690c5a0ffa049c34f00fe08bc0498b9526660d3c1a389968303076c15781810311024e1198289051e534405f9117004e0094049830f040212b2119c34f09e60662117c00301bd05f6490817d0c59088e48c82a901f507de1a48c0c838714fc841417b847204bc22e845b00a904be0cc8554801b13dc00640db890239d206ac0dd01aa39b2018c03102f6036c0e1812f03ee084e19d80570c7d07de2878019158619749a2883323aa0cec31f8a6b13062a9c123921f157d070e09780fb0cca00c428a817b057620ac8cf81c3154e118c8df85b50fce29aa0e1c03102f6036c09780fb11b2145415d81c3158620c43b786650d861b3c148829f24222ae443281df06d20ad408a94e4838720c43ef81c283bb04dc53541c3ab5e29aa0bdc33d01b504be28a80db00620cf456240db825e139c231851501b629ec11583b1239629a2097c51501b600c4562812f04ea2a62097c51501b60f0453d812f14d104c68e390dd26c104be1d891c721ba243a06dc12f01b600c46268a7c81b7036c0978a790cba4d14419883123aa1f0c0188a7d076229e4686850f0032296465e84e70a3e11a419f81310cce18fc53b837b0aa504be6be83b081b701fc46e403183ba036c097817b006217948bd8a6f0466070c53a403182f604bc06d85e522f600c42c78233152a4cbcb89403181b605ec2f281c322f604bc5498031153e51ac0e58665063603ec13b813fab7a5d22018c6c30cda1a5c1b886cf027e0a7c01882370ca5070e33193b282f704bc06d817b0c7e070c36187eb14ba08cc531866322ba51ac4158a5f21221b3c8c5829f2c6e29920e1c1dd14b105ee0ee833b14b104be06d81dd025e05ec31f85e522f6296436182310ca629720bdc5ff14ce1974a389488825f1a2c06d85e5025e18fc8c8883d235245749a286270cba427455a83c1152e05ce2c680a4825f077406d85e5234e45ec9d9917f0cc62a5c1268ab481b714540ee8a7b067614540ee81f7107e18fc06d8ac1025e2a9423196eb153208cc55b8a6900ae426407d412f8a2a077406d8ac114f607dc420897d0d8611a434b86cf0c7a0a7c07d921126e62ada06dc5ff0a2a29ec28780191102221406d8aa514d214540fb883f0fbe21048ea921f2b5e2af412380fa81b719fc0fb884123aa05ec3e386f308c65bac12e917509aa12841e283c309461604299839d028203fc06d88f702e61ccc3ca872b0a020e040e1812e83bb14540ee8a69211a20f485e817b0fb64c9c1d841dd921a0ec20e5c689133d03ee07d83e902d7033c0b540fb819e291407d8a570396292452a917b0bba293c2cd8240819f5c4c0e58a4901f6295ca338a55073645ec8ea85dd149e166c2339695107e16343ef80ce839707740e58a4483bb03ec52b81dd1496118c34492db1056084c523824f14aa4b8c8ae825108cd084e07d8a5703ba292c231925f0fb6210c8468a4283bb03ec52b81dd0762072c5228179121a08bc52a41cb839603ec52b82230d86519c52a8517078e1cd431f821326d5094652782338b1e02920eec0fb14ae072c234813114a2462c41e90bd07960ec41118a43264e2914a338517014a07720e5c2230a2208cc52581cb148a03ec52b8a5525da294434395c3076108ce111823308ce00441298a54846703ec52b92e30a2229520e5c25101f6295c1298a4b055a119c0e58a4f0466262c52841cb84a6072c525425381f6295c971946b08ce198c2cd8a4e84a3519c52a424f81f6295c00882418cf2119a111cdf7044508ce9768a4b0b22119c93d85d1148d088e07d8a5703ee084c79e8a5484330b5cb144213907a46a48ae9159149e0dcc523416b81f62f7452b40fb85460cfc52a83b10c7e0cf452282131485033e1e68a42812f06fc0e08284810b0f4c33a80850356033c04281ab20ae025ca1540cfab963bc47b240c58456071c37b8252810b02840424097866605e2042c3d31e324002031c3390109018606286070b95015e17a807f00ae0d5c4d18239002e095c1a1846b0532056c18c805da4ce375a02bc2570662005c1a1401d80fe) (q (ReplayFast.packedGroup 6 0x1f405480db0ce604845e08b17038e1e2c3bb80e50da616f4007808d0b6e0c82072c07d01b6048458b80110a2205e4642804101c9048618d80a9002249f402081b302f24b9419f812101ca2b8458c914f1599048657780e582de06c41a940dba1d62f0418f800680fb0cdcb5f942d187601f4151406b816e0a8c2b180a900221afc9b385eb0c0a04240e68739076e49a419094430366010426a92e5072e46c42d2950d0692039431d807919b601ac2e78aef15c20b8482c40b7a4d2510c362857b00224d9c0209467086902a6934946728ca00440548a89077e29e4115831b066e119c14a8131076102a6a33801128864d9c0208232801f003c8d64099a0064eac73b40318062145a049c16d02de2c22046c08b184a02346138a630022308c33f936728ce2e8c3ac8bf4811b298c0458c2500be303c00881cc8117022c5fa8d7d15ed022e57b833d184e298cadf80678fb620d49d8405f8116309402f8067184e298c344808d1846197496e92df15ed02360458c2514c60cbc0458c2500ce309c34491550bee16446104067802e019a045c01100cf308c02f84d501162bda02fcc1915ee017ca218c2480bf017c6138067002e308a033c65d00be309c033927917fd019e30280672d89022e23187d314c501f6191800680bf017c61182ad181e1a240bf96ef17fd017ea218c2500be19745ff927922fa45646078c0723164bb461040678212298a02fc17f184615dc531404589ca14aa011c519071a165cb1b84c7282e1332010c5e72139007600a8021003a008c6eb80db05e6271200ec015004204bc19e8299004601f46eb83190b860cd4033801d0c06091c2c98623241201942f695cb031603cc02280a905a1011600a82990cf61b0c23c84b10b0a5c8c04c401d802a0084097801d0532008c6eb8319066a19ec36185a500ee0ecc1d6805f008a11e49999251096243cc34f818b098d011614c804505a1019e0108299002a008c6eb83190b8617a414286230ff2196494b80f30116023416682d103c215d40338f750b91023614c80150046375c5e4831880fb01f403a80931169008600e801500460a6433d83b90042057c23a809300ea02348808f3a811b0a6400a80230042375c18c81032306023204cc33b252d023601180210902420c14c80151bae0c6436186f90cf6129c046409380ca0654503408d8a5645b4a058ca08043008c1dc801d053200546eb83190b8619ec36182cd116a0594953806500424fe425384a92e460cec94b812323e6400a010c299002a008c6eb83190cf61b0c010808d0aa211cc8b6940b0961023614c8015004622d401084e507720b44212811d008b56f417540218676392400a80231bae0cf42728299116a0ee4166816500ca007418c804500060084324852b0c0e162c7584021853222d4168867b0042125c17e81ad27d1011619d85c30aa25c8c28792971461008e022812706960114999829905960424147833b066a00540118319256201c4097808d006202340c58122811b209400c405fa5924822022c29906960b32011c3c90391005633d86d5067a008c02f8015088e1b9a00ac33b24e2008c19e803d065a0a6400a804501de0d3448c82cb076e087c2074045800e400c7e481850245005602f8023067a19ec36a8299011a0054179827f0dcd005602f8023067a00f433d86d5002a24645e48cfb241207a40c48044811b4c14216405f80460cf401e80150532116c22584ef0596087c1ca403d807a1492022c4ef2329008e19e801500460a6418c804508ba114c22c833501264934293851708790116049829900460c649268015008a0bc421689190e2e499c07c844f08790116049829900460c64926801502ea01941d4844d0089008e0498299046a008c02f83c903ca081a011c29901260edc01180ef069a281c03240238532024c011842d02e9008e14c80930cf602341db869d004601d404c4023853208d41db867b0daa08dc011801504fe0d5ca8680b705a207bc4eb40b7858602a605b849081330a640548093813208c40b18015062e0bcc235815302b60d5c049821681330a6418c86c305e611ac0ad81e9013218b206dc29906324a9c0a9891881330bcc23581210131008e01182f71232056c00e402382ee03bc00e40158532036c86483b50532036c166816505a2087403280ef002a05d433d86c30a06129c25a80230245036e1da82990cf61b0c0af812501b612040be806502ea03ac61684a702cd05f614c941f0859049602f81d881b7507c00e405f84421d52005c00b1cd500de09280370072017c787937702fa00d401b805f1c2a036c9bb4125806e00e402f8f0f26ee00ec9b389d30aea30c206dc3f71e55017e01a80390076036c02f81251cce394412682c7091200641a791e4849b00e401a81251ca200ec4cc8e66824b093406d805f007200ec09290172bba0fdc80e41258cf603a4ac682c7057e4bbcaee8007063249bc7ed40db807200ec09282c3202e0b0c06d4125824a44343e7834d01fa50647354125807200d472882c30076399c2448019069a443482b405f806a00ec1278e67024a017c4cc424f80be093607e941921721f3c5e48e6a824b017c01a80391ca21f3c7ac80fd217250647e881a11d79017e01c803b00be405c06dc4892039017e1268035007200ec7338e51058e0d5c06d805f2682) (ReplayFast.packedGroup 6 0x1f453c81d50136198c12f41d5835a177412f409b94de05cc53e807d14f21a4c3608d0d035a516ca34846109ce0754ad2809b09d20a942658591072101f6537817314fa06b411a8a6d00fa1ecc21f4235846a1a1452c423594de06b432e83b10bda05cc53e898309ce1a6c36081d5067e296431f823505c210dc1d3840a82e7097453c867f04aa097453c81ad02e629b498a882b212209749c78a7884bb06b412e8a6d22b2462c632425f8b3629d212ec25d02e6095212ec68718c905ce0d6852d02e629d4331915d28d620ac2739091231629dc1c6801111e109560d68a6f0bfa1b7c41e91a922ee4d12088c17f14f219fc0888a6f2c9a21041e0968d0c7e06b42f282292e3e580453a858d14ed04460bf8a790cfe06b422b88dd069e04bc2f28110816302c400c425384ea139a128c519152d093e33d8142838f2a8c59981c7049e2e241288c51102a0cfc659425184a2093e59981c7049e20ac87187f118a242449b5833d1965094619d8b88849f4ec40e3424dabae58b2120c2292a365b0a0a9c30d003a443a090c011210502960528a9a815302a45f640238242008a054c0a9188642341208c3b2cf2054a120c2410b3630fa120c1530bca02a4621865d0d16163453b85f725b20cbc53641c3a8d60c82054cb0103860c841208c3917da093461a824f14ee4b9419f8003034a02cc0548a6c849f0fc403e424d97da090461c82e50a3a50fc19f844f102629dc0d280af0452256a120c017187e070c19081530cba2c045f68cbd255a4d120e1d6b916020504b3e8a6c808b5a1c022885080b70ab402d812e80cf019c1d840ed838601dc0ad80ed0382140a076c4810386039c24280ed048237dc43b87ef0ddd090627b84810d2648220d1cfc91f0a068c770423b82fa260c56141c39a0a070c6bb403b9f4e3d92006c0d121050026a9d90012bba00049ce84bb0a5a41ec2aa800d090641cc01d83a1001241741608d0b191908d630284fe82cb0ee40b28064801f0c447dc400d801e0032031c00f00c506be00781ae8467003cbab406d801e01b2060c00f0181088600784228197003c065421f801e458a10ec00f228906d600781b48413003c2d54207801e0ada0f8c00f03e10806007820083ff003c7ca41f9801e330a0fbc00f2e2107be0078b5c83cf003c59a41e1801e2ca20ecc00f15b107360078afc8393003c56041c7801e32c20ddc00f169d06ce0078a688363003c55241ad801e29ea0d3c00f157906560078a988317003c5454189801e2d4a0bec00f158905de0078b6882eb003c619416d801e2c3a0b5c00f1699059e007833882c7003c5744153801e31020a3c00f168d05160078ab68283003c28b41319c86387c0ce8e3081735cac6eb4093801e3bf2033d6b901a2019c0bc8fc906c6003c0b7842322fa45ec58085dd2512024a033c0d10262420c0948067001e034483e9083093614b4272850f210206641d28141169e5a5441e83cb291605a405c4141a2fa45ec2ee8097162d019e00780d1210604a483e8405093614b45a9806702d21394287908103320e9405cc0b91f0a4ccc67f413181a20b3a095c331003902a6084826102da02a43ee8ea70e8605e47be81a71d9606ac0c781e9003a443473f4123803604aa068c00f0a3206d429681230262150429f8f7d01a2434499992cc81a33df4098955b097656d40bc8f8320fe3b7c83d814501a2555424d92cd1cea5b7401a8247069e4dc40008205041207fc81a413182623df4003413186363e3c8f1406796560f0403385088247003c0988123036a3e0c0a3800f093604c40da81231f063f1c07f801b1dbe14b480080cd295a05040dd41479f8e03fc24d852d0a8214fc83d907f074a36f2098c00f024606d4092c01b116d048e00781b504824ccc0fb412187be461c1c6851903f1044626884ce801f510c00740e5a256097a06dc5e70a4100be01782b0818b188c9ff843a816f05c418440a9a52e006a04cc2930cc21a14096846308ee1dd41e58111101d0226aae93f109dd00fe36586cd0c5218ac2d6803f060d01f619f81a480d70a646144031874a566200fc14701110046018800f80d6519c0bc800f26ce004403e400f803e519c054800f24d24e5200fc01f0152519c9b3800f01320ff405b82e1002201041e980110142417c9c18e76816f02a4007809928ce4d9c1fe867f15da1d6400f4099813222540074099803e519c05b8bf307a64d9c00880410362028404c40b7801e423441e83cb214201aa042c67f25d101ae9349467001e007c0088440803f007c93f801f0bde02a4007867f26ce03ec33083bf00d60ec444a85e7213a18fc14491b30b1a000421b8a770bee462c42087af0476440a035c6330c6a16ba00fd3670152003ca33806b015205ac00794430dba05e400f943b03be407a035ca7522e6298a007c08500d6519c0078a7d14d610841d8406b801e01ac05b8085001e0f4ca338c5d0ce603f49b385eb02122f641918c89018a071c11585a919761e342fa83da816f519c9b380110a5a05e404283630da10216008808505460a7400794670bd6181408481cd28ca188c18d84370bce02840f396070f56467c871926110a62c12042c00f054601ae2888084801f519c03580b724d2003a03ec16d0da1003e151807d001e30ec8758b01002249f461c804102f206c40b68352801f)))) (q (q (ReplayFast.packedGroup 6 0x561c2408183133a04bc07e408987620d2c0448e5b069e3f9c2b38ec9033e3ec41a5834f030602248688e5a81130d2c6e0834f1fce00cc044852d0762060c82f8715133a23cc764819f1f62149c2088189062e18b20c4c34f0696267482f80330a5a3f9c6e088f31d92067c7d885270836060c30f825a81130d2c1a780890762060e7b48fe72e7606744148fb081130d2c1a380070492403c10d8033266607acb42891923ee4b5c015940f0306022400c41838276370425c84c10ae612c20bdcf4d1e0d02360468eb882e7009405f4171867a01520b5c3e72bcd058e1a48318829f06fc7604147825a062205bc14f0372110c3a540b180b602c4011800d1636073c2f180b701d902c61d8805b001202bc0e780ed0bca02da057cb1f210649ec0688b368013197402d867f07624cdc0b48f4b1eca002482b405b87620cbc1a4800680470ab435080b100b5003602d82ad16a200340948487012e2d142ee915d22f620ac07690910046462c5a5400d801a0ec202dc0af16a208e427b83dd00b502be0a381290006121c0578097038e49045a241478762051c11c84f700b5051e0e3832f039502de05b865d067a5ae419f83b128d22c14579964b15a102de058833d078202dc58641378b864a1c0c14093831217fc0b681d9025a06240e68149012606ec33f86e1107e1dbc3bb83b102d6058c0d78367026e051a0b5c001025a06240a481bb0cfe0cc414c8007048a4cbc3cf814782d616340a3416d82120ec20a4c1cd025a06242c8816b0292489c0f3918b1082475490f81f7052e2acc1d84149825a06242c8816b05ba0bd40b1829323ae07640a4816d107e1ddc381416d825a06242c8918b02d5052609681890b2205ac2fb8723107a42f419d95b102d904b619f833d02da07340ec83b1025a44e43c787db2d525274076827503cd04b619e822081db05c40768149025a0cf42c8852709e105c659081710292078419e946b165505c60b981e082932c0c0f08af102922cac99a83b082930cfc5678af103c205240b881738cc61974591859b164d05c6581850703c10526581832503c104b60a480ed825a03b4322414982fe0ab45898b210b2202c4592892f165504b6578833d16060a5c0e881e081db0cf459582ff03c22bc4593865d2e3a464441e91a923fa0ec205bc963076102c627b81da807f44bc01f40a9858a188a04dc91901f5023676d852f1da9022e10591b880ab01542734087810e02d203ecedd1ffd01b6119814880af44f45354055809a01f4192913f00da015c02a80a924a63ce202bc0570ba2113c03e8063054a01b4344804d17c60c9431f8289016e00048b9865d251a20c43ef92c70d4e134426c812f0db24eac06a407d80aa02a410e405580ae01b4058844f00a901b60548a6b015205f4119807d15861974946882b21c601b203ec04d045602a40be85e50b3629ac95d8ab880db56ac026405780ae022c054849b009a01f418d823300da0304104805f00fe423417a80012072192c34a82432192081c02380ed050e42e41bd87c480fb02a4026808d0b3601f4331817d2d2e06ca046ca672d2e2b0a03ecab92d2e023202bc08b015201340b8863f00ae01f409685e501362b0a02bc0a9009a01b4192805682e30a24054804d02e208cc03680c1064a166c8468001028a2104122823f12fa15a20b8c04d015204b40be81499aa229aa096d69703664e2c061c7632519022e05486a1043a4b8c11d801880ab126c026805f047201fc058869508b6117402a83570636166c214883d217a46a404595ab0365022e7e59323011502de0269657089e46cc2f480b115122ad419288268163017c11c86af025d02be11c930c81530ec402680a903660a5c19f81f30c7d02a632d80a9003200cc30296c5076201340578a5b0182030a057c3b1006601340b883b1045a44dc0d4878b0eee177c98d40a9809a14b424d80a9064a0522054c69300bd01f60be87910365017e03e805f00ae013405484e728ee03ec2cd9651028902a600b817d036601fc05480fb0cde16440d3918b108220f48ea90bd10321e84ad5819506f60c6c1458d77207102a600b817d016e0ec202bc01702fa06cc345804d0c7e015c07d82090ffd017e02f84e728ee018a02fc01700be166c55c85dd009a026c31f806305ea457400b8591157e182424d807f1066475440c920101762a6a04dc05726da03ea02fc04d01364e2c41e91a922ba166c02f409ba11a20f485e932280fb13dc0bd8c6a809b343403e8019013602bc1ee80b1009a29f4360869302f20ec43f18898809b02c4273809b01521a5453b804d0ad629ba054c07d0032026c054811189ee05ea058c07d00320ab404d40af813601f411c80188153026c03e8c6b0031013603e8019013613dc03e80190136013427380a90d42217c42d812f035606fc1a7834d14b204e41d8812d1ed223d400087ed02a2084406e8598809b02a403e80190136343427686970a32013426640a980fa113c00c409b80fa02a405780b1013629b2057c1ad14f201f400c8a7d022229b42f1917e815306b403e801914de02bc53e917d022202a2057c1ad14f2197403e80192d7202c4273927914d9026e03e8019067e18fc52c81ad05ca1474a1f844f102629dc05785590bf607d41df824080fb05cc53e807d002e29e203ec1ad130605cc53e8253035a) (q (ReplayFast.packedGroup 6 0xaa40848033068e0d2c04d83428063007c01a803126663ca201ac089003e00e46a4820b26663c42018c031033e0334044814d069e0d1c084801f007212ec01a8289069600dc77c8f2d03062464926804b009206f2025c07300f60c5c1e88f2b101618b2024c74b29ba26647914037a666007a01acd73033e47aa009c15905da004cb7640318072007c6a4821b021202241a3800700660d2c1a78eb91a263afc0a6820b006a0cec99981eb1d060aa429c8edb00623f3c08f8e56806b022401c801f1a923afc105834f1d72053410d8109068e001c019834b006a4ccc1a181eb1d06246415491f7006200ac1768eda806b188472b4031897615d476883a31cf9007e01c8289006e35040308089006e01247ae820b00960d3c7a9801f1c42034c01a90fb02123a5401886fb118a1c1caa68621009e233c7b8847d1f0500c601b803904360d1c1a5828f00620162030c0e3017e01840138f3280b318847bd404985124f8401c4037851200e49f080890092082c02c8037003e00e4084834f1ca61884817806b214e3afc86980830e8e1c1ca9480a3093e40b2035c0890092082c1448d9f01c6187430b85ca809300dc00f834f011243ec01c8347069601fc92c9115213601ac16a8e530092067485388291f49012606980351b36012401c821b02120d1c003834b069e434cb5a87450e8e0e64387870700e23afc48e951f2a9a092c30083bd047a16ec37a87bc80e3049c4db406b807201fc92c82a5006e007c1a7808921f60424174877d0f021c9c3a4813300d6434c8908fcf105238ca035c34f011243ec01c807f24b20a941748785277a009c1a58347213600dc0248289003e04240d08081017e01c40358fcf0a1a3b6c30f803501223992040c34f0192038c07891b9021e023203fc03700920a2400f834f011243ec01c821b02120d1c003828f0bd201ac16a93e11ca600d4069807f21a65ad43a383990e3a01943d68f1102be40c41d28621205d01fe6cf8061214d01ae01b8289003e0d3c04490fb02120d1c00380d700d63f3c03f82e923721e043a481b7034205ec0388621011901fe01b8289068e001c0198281065607340bb817503424dac11480e480d70a3c01c8089068e001c414806b05d20a948fb940f019501ae3be87270266355c03040378512007c1a7808921f600e41a58d7300d600dc071807f010217a4030408181c60d3c92c9115277a0a947ea8027038a15bc1744037869e00e4044803700ff082c9f08fd4806f0d3c7228fcf0c423fe475c8083009200e40848089068e001c06b8f07006e0e941d08ffd09063fc201bc0350df653b438382a52a5226647f8403187320e941d080651efe3dc40af85752451007e1a7808921f604241a580e9019e007c12b827304ce09ac13880c1020200c401b82d50342021cac68fa4806f12ec1a790fb1eba3dec10581851a8203340db80b50e960204aa5816b1ee100c687d80311a82176443793d7010239ac05a403185aa06846cf80b5010221ba00fc0cf007204240448347000e0d2c2b380ff003e4f840808621019a01fc1a7808b05aa068481790d30e8e1d2438e87ad1e2201c409790310a5e00dc4e782e30061022e25d834f21f63d74105808b009e01c4776958d05523d04735811881173dec75785751ee1007e01c856701fe12ec067834f011243ec0848347000e007c74a80cd0c423dec2c681fd1eba082c04591b91d5e0a947b883771d85022e1a7804f00e23bb4ac682a92066503200fc039019e042404480ff2b1a0d3c73586211cae252c045801f00e23be2045ce5712963f041a7808b054a3f0c4ef8ec307a602da045ce570b1a252c0fe8fa513be022a07fc0e921164ef2067c34f011243ec01c834b1ea601ac06085671d7256347cd8e6b01fe25a43978785019e496488a82a51faa082c17440cf811225a43968039069e033c2ba86211fe224fc7fc40c1868e001c19d80c0819f082c7ea858d03f901ae6a48fa8807301ac1a58347069e00e416482cb05365a2406793331f51033e1a3834b00d60b2c14c80c1000d01ae044834f00723f441a38007054e042407d4039821202241a38007019e0a9c07d834706960b2c14c803303360d0c1a3834b05960a64164806b019e04240448007069e09c40c88095266625ec1cc803883370d1c1a58127059100e625d820f007205348de82490a1906461388109068e0d2c1a782c92666085a0c4c299059501ae069806b04e2159c20195911ced01ae0b6834f1f9e395c0668089019e0d1c00382a7021200cc08f806b030b5634735406b869601ac07d411f9a260d0c13988ba819f0a2408f90090112385c0848347000e00cc1a78343030a0a3c09581891d7a033c7ac82d5034207341958adc819f0d3c095808902120d1c0039333019d06260258d8b1052445c2b388f3017e3e842028e51203200940cd80351eb24f1c176901a823f0d1c1358ceb0322503c4148ebd069e0614015834b042a07b40848089000e00cc03f811f08ce0aa41958f0f03764ccc0d08f58823f0a040c481a11eb24ccc1768f0f20360aa431090190a5e047a0c4c5b303120b8419581cc83132b1c95a85ff031106461358182831308a48a14185819a06142b38ebc819f3c3c15480ce830b3f440698e50830700cc1a14089868e001c1a5834f1fce022477a905d030a06447d88e5b2666) (ReplayFast.packedGroup 6 0x3ec33d8079003200444c190f5099e0e1455340798ab200cc31f85fb00f62a6c2e88a8d077e01e203dc5fb0ab20f0403cd51b0fea487c5354033801a2b0c32e8033067601341198b9323e901b62f2800d158615642bc865d00da0cec31f86c70bf608a441991032c360294546406d801a2b0c32e806d00990036006821301f6166c5858ab8809715541dc804b026e28c2035c54100060934941800326661504461800880d3004c023804500c61b0c18b865301a200f4001916d2b960cec02f81d3038251e40a78ca0800305e400040658176168404a405b82f2003a023c33d00125ae4360817900c60154007867b00061ba43768124806f048c004402f8b2a164c032402b86aa167a007c001001e0d3c1a492fb004a54ac7c5400f80020d2403540019bf600042778009001e01f4004800f006e2e52007c00f266600aa007c02f001e000409496a0805f003ca128000801f5064004802f008e016c0988069001e004c1218e1080d3002400084cd068a15440a5853d137203ec0d982e109ee072202dc04700024c2c2664047805e018c03480010252416c004402f8002011c02d854d2832324402a8299005e1714b934069867601ea02dc0470cf600240a1905a808f002483c8001049e0662000c05b0002011c999895080b7016c0008069008e4ccc84180550032018c33d814108d212541f5892080d3016c031867b000237ec0a1405b867601a419880472106004402d9083002200040a0804726663d3ca0c89b880d30cf419d8069008e0004004807b241206040084069800237ec99980692496055c08582cf00f20eec127824708f64f1203cc09f0ac101a601a804780024c141a7919b02aa27c40238349026a042c7c040478002018c1a68349008d0006015800100c601e403492670926049c0b082cd234202741f5814080d300ac03c834d069e375c2e193050002018c004806907f601fc2f6808280ff46cc037834280d30b34483864b236217a40344079869200aa034d1b3068500060049079000200241a4940f00f201fc6bb8081022601a4041c1411d7501a6034811a8103120475d407f80020d2400993b9063201fc02ec15b00b901fe2349005021901e61a4919b260a0cec07083fb1aee02fc03c95c880030004035c013001201ac0d14079869a004c2a491a1013a05041f5837707ea3aa2035d4191f150006198834706760d241a28000805741e40044001801241e4000905f027601ec09c802b004a0abc03c807303f6078c87e8f2f0abe03ec31f82ab04b23af2033c01303d1017e88696dd03d1016e02f80c700b5017e004805b0f9e215a02dd00312a23df48f94015861a0052003c01300b603ec14c8331002a04ac6eb834d06320b3400380011792090c73b405b8c7e2a6cadb8194809f0ca419781ee808b149c068852a807319b42474033ad1a2a32011c21d001b015434b805e801300e40048033009e01ac058803900125ae419e806b02960ec41a4807e801300e40358009117a0ec40228b1f0026008c000800d0cba02bc9408129090e20d404b81ab000a1cec5a496cf041a4eac050832f03be4eb406a8e71032e0dac85b4045807217440224009807201ac011800d00b6174400480130072016c22791d10bd2176c2e186070ba201ac011800d0cfe1974000852d0006121ca3586c7099e0ec4218842b037e0704419883101aa0dec6d389ad27be1ebc8ea87df060a08142ca87a10ab615fc58c815126e2439202dc06b0072008c006865d01da45f402280670385011601c850f008900e601c805b00d62bfc0408aeb218220c43ef80832b5e2d42041c08300b601ac57f808115d6199414990c109d62cdc419897d011219ac1a2804281132bac9b98b48810f250c293408180b600e40408b110662020e03580f7000d020617f805b00722bfc03583b1064e08ac9d8882b21c60d8c84a403980724b941d88017067a09e403fc21f000d00e603f833f04ea03b403587eb067a01ac01c81a480ff01fc07e808101da0cfc0418685067a01ac0438b0516622b442fc81f50afa0c043fa408780d6197419e9223104620748ea8819060229da041c017067a01ac58681c716962b5c26287f5217a0c94b5d4081802e0cf4009806b11ba020458681c711562c6a040c01311ba01fc19e806b0cba1a140408b3114ee2c6414b915f2501020603f80fd00262374035808113060c82040c68500d6197400980010bc64a042678833106220d426d84d509ba47543ef86f3113e228490f8bb501b2037429a407f802e004c07e806b15f22bec32e808115e601fc91180ed103a23748d4931515dd020619e8aed00d609d4076803980720ec203fc06b002e2bec32e920680b7016c8ee806a80b703dc035404580d6016c022406b80fe0524035407f825a0cec04981d880f704e409d807302e501c62a0815c80d707e40a3406184720f7202cc3310029013e30296c4809708940b24021877e17fc372883d07961414319862f004101260c6817c807f1f949b5403987820c9c0b7803f2b4500de23f8142806b004c1ab40318d224cb4371402780224822006c00d0375007e2358342802705b400f803900660d1c1a5801308de009c90a9333123247da009c039003e0d1c1a58013069e0d1c00380890212007c1448033069600c4999834304463c1a018c347000e02241448031022a))) (q (ReplayFast.packedGroup 6 0x54a0c831b00e603ac00d86b5025e005c0558141004a04d416d40178032002c00f800f002a005c075801b0d6a04bc009813d0bda021a00dc00b068a007c00b800f0086006c0bf85248037007c039813d0d06002c1a2804300ee03ac2c880170026003ca0c80ab00520e4c650852900c2006a010c01f027a005c00980192832001417a95630686029cb5180750b223c8200ad3ab01ce54ac2f6817f011e01bc00a84550a49007e00f83490015007e00f8023025e00842a88715006d0086117800e803f00840028202801700140058809001e0064013933100260d3416682c90ca20a6c00f802b06861824054854100e24c144a185e9120d007e0098019000a011c00f89672019002e0078019004e4cc400593ab2a5617b4047806f00570d0cb4696570a4d009e00280630022265a00cc5cd0baa006445d80b880330064010c0051371006600c8005004e0d2401040278022018a010c239260a00ac07a4019800a004c0108027003209e40208dd70b3e03bc16682c9245215d46bb809c8033008400c800522a5009e01080130b9a171488e800e8043004c2e685d50b8a001401180c50042375a011c0df001d006607392ee800b008c00281b5001d0016011800f08f2001411780270a4e008c00c94190401009e09e8693090219b463484b10572041a00cc009266639ac002c00f0012008c0ad800500c6006400b8481268214a430380650685006600480052336008c240930502b603e41a7800f030e4ccc6eb801912ce050200cc5c30686182426b91b31d6204743cd888300324cfc29440238046009c85c8047004e008c00780d127561744295402780124ccc091401b801e034402380090246006c2a080451942446426b80050685008e82b83491eb5008645d8c90803f050401d401582ce004600280088017265c999800700160022002c0130692001400880152aaa211200ac005001d00460028011001e56d40e081bf050a5d22008c01102b642e40028013001e4c14ada805f24ce079484181410be2014a008c33b069a0cf400f8005001e4c14ada81e2800b001c002801106920d3400a818900d2010200ac00700220014009802100820054ada8105015100861a48097027d0046003802101a24ea40084021800e00141a6801300820a64235805d02c5006634e85850f7100460da8124800b0044007834d067a00149138524800b00441a6833b067a06fc00281c12ade1524003800f008a058c18980030a82034447691110071004611c831500221b0c3674011802209dcb6e800706925184aaa819280234c14008834d06760cf400c801f03c500664d196dc80230d24ade400d800e534494b81d311ba0502003c00700420724008817f031600340be82ad0362118c92f87db1086462c2c881a68023001c01081c9001a05f400c86c3002200cc31f81210a4e16440d3918b1082036c0184021800e00340be8021032a17f401185272912003c41e81691981008e0038021032a0f04006817d0cfe0024b268841107a1edc1e58023006618fc205971f086e05142728097025d008e0038195078200340d8852b007a51ca010c007001a05f400c86c3004605a400780270a4a00449c78841005e194c0c580212e2500ce19d8018805f00643618007001a05f411382310c7e17fc01781450aae178488180318432062a017c019046218fc11b800f0012001c2c681a701b6062cb1488f1283254ac2eb4027804605a40078007003200340be8519000606c4013802f0b8a08c431f85ff2716210401881450b1a069c06d8033031500c600385570bc2440c2e8818a805f001c006817d0cfe1b8c00380190d86194c0c5802302d2003c28c81b108c64a7c41e4027803208a4b8940238d4200643618023005e00c4008802711e23764223865300a20e1c1c683772c2900c600984e50a32113c097800f28f236ea017c0190d8608c43298027800e062c1df800d010a05f2011c02301f6002400381b1013206ca011c007003200340be802303620cec0d9863f0062069c01780268047001c006817d00320cec12381b30c7e4cbc0d34019800e008c006c171000e003413a8194801b0024006833d00990036003833f0c7e06cc059973504c605142c681a6800f001c00686dd0032009a01ec169001d001e00c80552e2600342ff801900aa001c19880fb0cca0c6c8ed80c30dc1001e00c800d0012015419d863f23b617fc371883f0eee001c095803501f60b74088854f038e4dfc5334007801a006402a86dd23b60cec31f8013001206ac01e800f02d251e4aac8007089e36ea01ec1c1001a1b7400c80552b7a004c361852b007a181c05480bd0ddd00fe009804b006900ce40b88f0803300cc01f80192e260ab4006936b0fca05a42f287eb001e45fc128403f807e03ecb8995b7001900fe2968011001a1b0c17f86dd0cf6084c4a4833b0c7e00fc62f8169001e1794293856d22fe23c4544400d801a00ce0268d7d0011003619e800d006601b455f8ac30cba163455c85dd22ba20ac8718049009a08cc1158056809320cc4be80130b1a2ae400880490662016409592190b8624449d540498b1a2ae407d81df28764072019c06d157e0034561858d157200cc01780fb03e20124418876f03b900be09581bf038200ba019c04d046600cc00496490c7d01b60068ac30d0217940368ab91616) (q (ReplayFast.packedGroup 3 0x74004800100060104033801300be0cecb4792a72562002a001c003000a0c3400e831523d2002400080670026017c19d92a703ae002e1fc864d009e063c4818eb7086202cc0ff4003800a0c3400e80011052017c19d800c8003002c0018001000a06647be801d27ba00d2005c0050016040c00a800f2df100560058005002a25ec02d83432d0a01ac26b80f3025e057c01640158016003e002815302be13bc035812e8017002c002801303d204ac0e981111fad002e002805b00d6018cb1680052832572c08b803e800b002c1a480051372007c007813d002a02b405e817f02090056005802100c6002400f8019001e) (ReplayFast.packedGroup 0 0xe000c002833d00010016008800382f20012000c005061a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35771 : (runProg 6 (evenMask 217) (s35771,get4 s35771 0) p35771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h22 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h116 h120 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s35771 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z968 u91 91),Z4722,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1974,(R Z5451 u91 91),Z1974,Z1974⟩,⟨(R u53 Z2822 53),Z6718,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z175,(R Z4041 u78 78),(R (R (R Z7847 u47 47) u64 64) u128 128),Z175⟩,⟨Z1182,(R Z4840 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2175 106),Z5678,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3001 57),(R Z6898 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4270,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z4967 u79 79),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2287,Z6046,Z2287,Z2287⟩,⟨Z3357,Z7077,Z3357,Z3357⟩⟩,⟨⟨Z653,Z4501,Z653,Z653⟩,⟨Z1788,Z5255,Z1788,Z1788⟩,⟨(R u116 Z2645 116),Z6374,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3583,(R (R Z7287 u46 46) u47 47),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,Z7568,(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R Z4745 u78 78) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2014,(R Z5494 u91 91),Z2014,Z2014⟩,⟨(R u120 (R u116 Z2904 116) 120),(R (R Z6763 u64 64) u128 128),(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩⟩,⟨⟨(R u22 Z248 22),(R Z4087 u79 79),(R u22 Z248 22),(R u22 Z248 22)⟩,⟨(R u121 Z1280 121),(R Z4871 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u47 47),Z5741,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3052,Z6924,Z3052,Z3052⟩⟩,⟨⟨Z469,(R Z4322 u91 91),Z469,Z469⟩,⟨Z1507,(R Z5003 u79 79),Z1507,Z1507⟩,⟨(R Z2448 u109 109),Z6150,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3417,(R Z7148 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z710,Z4545,Z710,Z710⟩,⟨(R u4 Z1831 4),(R Z5315 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6450,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3642,(R (R Z7319 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R (R Z7651 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1088 22),(R Z4783 u78 78),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z2055 u56 56),Z5530,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2933 121),(R Z6789 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4190,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1326,(R Z4901 u78 78),Z1326,Z1326⟩,⟨Z2234,Z5851,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6976,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4364 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u95 Z1594 95),(R Z5041 u79 79),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2489,(R (R Z6232 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3465,(R (R Z7187 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u96 Z804 96),Z4616,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5357,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2739 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3718,(R (R Z7387 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3996 u78 78),(R (R Z7747 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z1154 u31 31),(R (R Z4806 u78 78) u91 91),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2083,Z5574,Z2083,Z2083⟩,⟨(R u57 Z2950 57),(R Z6845 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4241,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1398,(R Z4940 u79 79),Z1398,Z1398⟩,⟨(R Z2266 u42 42),Z5978,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4409,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1698 65),(R Z5208 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6306,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,(R Z7235 u47 47),Z3540,Z3540⟩⟩,⟨⟨Z899,Z4682,Z899,Z899⟩,⟨(R Z1950 u46 46),Z5409,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 (R u22 Z2760 22) 53),Z6654,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,⟨Z3758,Z7434,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R (R Z7500 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),Z4728,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1998 u47 47),(R Z5461 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6732,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4046 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4846 u78 78),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u106 Z2180 106),Z5692,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3011 57),Z6906,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4290,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z4973 u79 79),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6074,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3375,Z7084,Z3375,Z3375⟩⟩,⟨⟨Z658,Z4508,Z658,Z658⟩,⟨Z1802,Z5282,Z1802,Z1802⟩,⟨(R u116 Z2649 116),(R (R Z6398 u64 64) u128 128),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3591,Z7294,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7593 u46 46),(R u65 Z30 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R (R Z4750 u78 78) u79 79),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z2023,(R Z5500 u91 91),Z2023,Z2023⟩,⟨(R u57 Z2917 57),Z6768,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4100 u79 79),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1300,(R Z4883 u78 78),Z1300,Z1300⟩,⟨Z2217,Z5799,Z2217,Z2217⟩,⟨(R Z3076 u52 52),(R (R Z6931 u64 64) u128 128),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4334 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u22 Z1517 22),(R Z5010 u79 79),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2452 u79 79),(R (R Z6168 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3424,(R (R Z7166 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),Z4552,(R (R Z731 u31 31) u47 47),(R (R Z731 u31 31) u47 47)⟩,⟨(R u68 Z1851 68),(R Z5325 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),Z6470,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,(R Z7340 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3914 u91 91),(R (R Z7677 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u22 Z1093 22),(R Z4788 u78 78),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2060,Z5539,Z2060,Z2060⟩,⟨(R u121 Z2937 121),Z6795,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z334,Z4198,Z334,Z334⟩,⟨Z1335,(R (R Z4922 u79 79) u91 91),Z1335,Z1335⟩,⟨Z2238,Z5860,Z2238,Z2238⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6991 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4374,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5046 u79 79),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2498,Z6246,Z2498,Z2498⟩,⟨Z3471,Z7195,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),Z4650,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1903 117),Z5364,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),(R Z6554 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3725,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4008 u78 78),(R Z7759 u46 46),(R u68 Z163 68)⟩,⟨Z1158,(R (R Z4811 u78 78) u91 91),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5579,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2973 121),(R Z6865 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4246,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1415 u32 32),(R Z4950 u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2271 106),Z6002,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u95 Z3256 95),Z7048,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z599,Z4414,Z599,Z599⟩,⟨Z1712,(R Z5220 u91 91),Z1712,Z1712⟩,⟨(R Z2582 u52 52),Z6330,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3548,(R (R Z7247 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨(R Z915 u86 86),Z4689,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1959,Z5416,Z1959,Z1959⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z6672 u64 64) u128 128),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3775,Z7448,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R Z7527 u46 46),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R (R Z4734 u78 78) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2005,(R Z5476 u91 91),Z2005,Z2005⟩,⟨(R u117 Z2846 117),(R Z6744 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4060 u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,(R Z4852 u78 78),Z1235,Z1235⟩,⟨(R u106 Z2184 106),Z5699,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3015 57),(R Z6913 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4302,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,(R Z4978 u79 79),Z1481,Z1481⟩,⟨(R u106 Z2386 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3384,(R (R Z7106 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z666,Z4520,Z666,Z666⟩,⟨Z1814,Z5301,Z1814,Z1814⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6410,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3596,Z7299,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R (R Z7626 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),(R Z4772 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2027,(R Z5507 u91 91),Z2027,Z2027⟩,⟨(R u57 Z2922 57),(R Z6776 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z289,(R Z4109 u79 79),Z289,Z289⟩,⟨Z1310,(R Z4888 u78 78),Z1310,Z1310⟩,⟨Z2223,Z5814,Z2223,Z2223⟩,⟨(R u116 Z3087 116),Z6940,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z515,(R Z4346 u91 91),Z515,Z515⟩,⟨(R u96 Z1527 96),(R Z5024 u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6190,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3430,Z7174,Z3430,Z3430⟩⟩,⟨⟨Z762,Z4598,Z762,Z762⟩,⟨(R u68 Z1859 68),Z5331,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3677,(R (R Z7352 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3984 u78 78),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u22 Z1100 22),(R Z4794 u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2065,Z5556,Z2065,Z2065⟩,⟨(R u121 Z2941 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4208,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1339,(R Z4928 u79 79),Z1339,Z1339⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨Z3203,(R (R Z7015 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z566 4),Z4385,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1643 96),(R Z5055 u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2504 u128 128),(R Z6278 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3503,(R Z7199 u47 47),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z854 65),Z4664,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),Z5388,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2748 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3732,(R (R Z7410 u64 64) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4024 u78 78),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u95 Z1163 95),(R Z4817 u78 78),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u121 Z2125 121),Z5654,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2977 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4254 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1431 96),(R (R Z4955 u79 79) u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2276,(R Z6016 u46 46),Z2276,Z2276⟩,⟨Z3331,Z7055,Z3331,Z3331⟩⟩,⟨⟨(R u45 Z615 45),Z4420,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u106 Z1743 106),Z5226,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u116 Z2599 116),(R (R Z6346 u64 64) u128 128),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3568,(R (R Z7271 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z926,Z4698,Z926,Z926⟩,⟨Z1965,(R Z5422 u91 91),Z1965,Z1965⟩,⟨(R u117 Z2785 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3783,(R (R Z7467 u64 64) u128 128),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R (R Z7556 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z4739 u78 78) u79 79),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z2010,(R Z5488 u91 91),Z2010,Z2010⟩,⟨(R u120 Z2895 120),Z6749,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4074 u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),(R Z4857 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2188 106),Z5707,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3036 121),Z6918,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z461,Z4310,Z461,Z461⟩,⟨Z1498,(R Z4997 u79 79),Z1498,Z1498⟩,⟨Z2432,Z6114,Z2432,Z2432⟩,⟨Z3390,(R (R Z7127 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z677 u46 46),Z4533,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1818,Z5310,Z1818,Z1818⟩,⟨(R u116 Z2701 116),(R Z6440 u47 47),(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3635,(R Z7304 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,Z7633,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4778 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2032,Z5525,Z2032,Z2032⟩,⟨(R (R u57 Z2929 57) u61 61),Z6781,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z304,(R Z4116 u79 79),Z304,Z304⟩,⟨Z1317,(R Z4893 u78 78),Z1317,Z1317⟩,⟨Z2228,Z5840,Z2228,Z2228⟩,⟨Z3094,(R (R Z6945 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4358 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5036 u79 79),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2482,(R Z6222 u47 47),Z2482,Z2482⟩,⟨Z3455,Z7181,Z3455,Z3455⟩⟩,⟨⟨Z780,Z4610,Z780,Z780⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5338,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2735 53),Z6514,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3686,(R Z7359 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3992 u78 78) u91 91),(R Z7724 u47 47),(R u4 Z153 4)⟩,⟨Z1135,(R (R Z4799 u78 78) u91 91),Z1135,Z1135⟩,⟨(R u120 Z2072 120),Z5569,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2945 121),(R Z6835 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4230,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1364 u31 31),(R Z4935 u79 79),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2252,Z5962,Z2252,Z2252⟩,⟨(R Z3208 u128 128),(R Z7028 u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4397,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1659,Z5203,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6294,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3533,(R (R Z7214 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨(R u22 Z875 22),Z4672,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R Z1945 u46 46),Z5402,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2752 117),(R Z6642 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3738,Z7428,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4032 u78 78),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u95 Z1169 95),(R Z4823 u78 78),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u106 Z2169 106),Z5673,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2981 121),Z6884,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4260,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1438 96),(R (R Z4961 u79 79) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2281 106),Z6033,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3351,(R (R Z7067 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4490,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1761,Z5233,Z1761,Z1761⟩,⟨Z2613,Z6358,Z2613,Z2613⟩,⟨Z3577,(R Z7279 u46 46),Z3577,Z3577⟩⟩,⟨⟨Z956,Z4705,Z956,Z956⟩,⟨Z1969,(R Z5429 u91 91),Z1969,Z1969⟩,⟨(R u53 Z2818 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3789,(R (R Z7478 u64 64) u128 128),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),Z4724,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1976,(R Z5452 u91 91),Z1976,Z1976⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6719,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4042 u78 78),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4842 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2177 106),Z5679,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3002 57),(R (R Z6900 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4280,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z4968 u79 79),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2293,Z6050,Z2293,Z2293⟩,⟨Z3359,(R Z7078 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z654,Z4502,Z654,Z654⟩,⟨Z1789,Z5256,Z1789,Z1789⟩,⟨(R u116 Z2646 116),Z6378,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3585,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R (R Z7577 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R Z4746 u78 78) u79 79),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2018,(R Z5496 u91 91),Z2018,Z2018⟩,⟨(R (R u120 Z2909 120) u128 128),Z6764,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z250,(R Z4088 u79 79),Z250,Z250⟩,⟨(R Z1282 u91 91),(R Z4873 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2212 u47 47),Z5745,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3068,Z6925,Z3068,Z3068⟩⟩,⟨⟨(R u106 Z470 106),(R Z4324 u91 91),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u22 Z1508 22),(R Z5006 u79 79),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6154 u46 46),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3418,(R (R Z7151 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z716,Z4546,Z716,Z716⟩,⟨(R u4 Z1833 4),(R Z5321 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u116 Z2710 116) 120),Z6454,(R u120 (R u116 Z2710 116) 120),(R u120 (R u116 Z2710 116) 120)⟩,⟨Z3644,(R Z7328 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R (R Z7666 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1090 22),(R (R Z4784 u78 78) u91 91),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R Z2056 u56 56),Z5531,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2934 121),(R Z6790 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z330,(R Z4194 u91 91),Z330,Z330⟩,⟨Z1328,(R Z4902 u78 78),Z1328,Z1328⟩,⟨Z2235,Z5852,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6977,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4366 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R Z5042 u79 79),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2491,Z6234,Z2491,Z2491⟩,⟨Z3467,Z7190,Z3467,Z3467⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4618,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5358,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2740 117),Z6538,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,(R (R Z7391 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4001 u78 78),(R Z7750 u46 46),(R u68 Z160 68)⟩,⟨(R Z1155 u31 31),(R (R Z4807 u78 78) u91 91),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5575,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2951 57),(R (R Z6847 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4242,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1403,(R Z4945 u79 79),Z1403,Z1403⟩,⟨(R Z2268 u42 42),Z5982,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),Z7037,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4410,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1700 65),(R Z5210 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6310,Z2560,Z2560⟩,⟨Z3543,(R (R Z7237 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R Z911 u86 86),Z4685,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1952,Z5410,Z1952,Z1952⟩,⟨(R u53 Z2761 53),(R Z6658 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3759,Z7439,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R (R Z7511 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z4729,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2001 u47 47),(R Z5462 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2843 117),Z6733,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4048 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u120 Z1218 120),(R Z4847 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2181 106),Z5693,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3012 57),Z6909,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4292,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1475 95),(R Z4974 u79 79),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6078,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3376,Z7085,Z3376,Z3376⟩⟩,⟨⟨Z660,Z4510,Z660,Z660⟩,⟨Z1805,Z5283,Z1805,Z1805⟩,⟨Z2665,(R (R Z6400 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3593,Z7295,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R (R Z7596 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R Z4768 u78 78),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2024,(R Z5501 u91 91),Z2024,Z2024⟩,⟨(R u57 Z2918 57),Z6769,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4101 u79 79),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1302,(R Z4884 u78 78),Z1302,Z1302⟩,⟨Z2220,Z5800,Z2220,Z2220⟩,⟨(R (R Z3077 u52 52) u64 64),Z6934,(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨Z493,(R Z4336 u91 91),Z493,Z493⟩,⟨(R u22 Z1518 22),(R Z5011 u79 79),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6170,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3425,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z758,Z4593,Z758,Z758⟩,⟨(R u68 Z1853 68),(R Z5326 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),Z6474,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3671,(R (R Z7342 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3966,(R (R Z7681 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u22 Z1096 22),(R Z4790 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2061,Z5540,Z2061,Z2061⟩,⟨(R u121 Z2938 121),Z6796,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4199,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1336,(R Z4923 u79 79),Z1336,Z1336⟩,⟨Z2239,Z5861,Z2239,Z2239⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z6997 u46 46),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4376,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5048 u79 79),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2501 u128 128),Z6250,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3472,Z7196,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),Z4652,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),Z5371,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),(R Z6556 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3726,Z7398,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4014 u78 78),(R (R Z7762 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u95 Z1160 95),(R (R Z4812 u78 78) u91 91),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5580,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2974 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4248,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1418,(R Z4951 u79 79),Z1418,Z1418⟩,⟨(R u106 Z2272 106),Z6006,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u95 Z3257 95),(R Z7050 u47 47),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z602,Z4416,Z602,Z602⟩,⟨Z1724,(R Z5221 u91 91),Z1724,Z1724⟩,⟨(R Z2583 u52 52),(R Z6334 u46 46),(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3550,(R Z7253 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R Z916 u86 86),Z4690,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1961,Z5417,Z1961,Z1961⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6674 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3778,(R Z7449 u46 46),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R Z7528 u47 47),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z4735 u78 78) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2007,(R Z5478 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2848 117),(R Z6745 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4064 u79 79) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),(R Z4853 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2185 106),Z5700,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3026 121),(R Z6914 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z436,Z4305,Z436,Z436⟩,⟨(R u95 Z1484 95),(R Z4991 u79 79),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2388,(R (R Z6100 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3385,(R (R Z7117 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z669,Z4526,Z669,Z669⟩,⟨Z1815,Z5302,Z1815,Z1815⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6422,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3613,Z7301,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R (R Z7627 u46 46) u47 47),Z35⟩,⟨(R u117 Z1065 117),(R Z4773 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2028,(R Z5508 u91 91),Z2028,Z2028⟩,⟨(R u57 Z2926 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z301,(R Z4112 u79 79),Z301,Z301⟩,⟨Z1311,(R Z4889 u78 78),Z1311,Z1311⟩,⟨Z2224,Z5815,Z2224,Z2224⟩,⟨Z3088,Z6941,Z3088,Z3088⟩⟩,⟨⟨Z517,(R Z4349 u91 91),Z517,Z517⟩,⟨(R u96 Z1530 96),(R Z5026 u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6194,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3445,Z7176,Z3445,Z3445⟩⟩,⟨⟨Z767,Z4601,Z767,Z767⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5334,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2729 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3680,Z7355,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3986 u78 78),Z7689,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u22 Z1101 22),(R Z4796 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u120 Z2066 120),Z5557,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2942 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4212,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1340,(R Z4930 u79 79),Z1340,Z1340⟩,⟨Z2247,Z5872,Z2247,Z2247⟩,⟨(R Z3205 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4388,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1646 96),(R Z5056 u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2505 u128 128),(R Z6284 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3527,(R (R Z7201 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z859,Z4665,Z859,Z859⟩,⟨Z1924,Z5389,Z1924,Z1924⟩,⟨(R u117 Z2749 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3733,Z7418,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4025 u78 78),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u95 Z1164 95),(R Z4819 u78 78),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨(R u106 Z2163 106),Z5660,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6878 u46 46) u47 47),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z384,(R Z4256 u91 91),Z384,Z384⟩,⟨(R u96 Z1432 96),(R (R Z4957 u79 79) u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2278,(R Z6018 u47 47),Z2278,Z2278⟩,⟨Z3337,Z7058,Z3337,Z3337⟩⟩,⟨⟨Z620,Z4472,Z620,Z620⟩,⟨(R u106 Z1746 106),Z5228,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 Z2601 116),(R (R Z6348 u64 64) u128 128),(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3570,(R Z7274 u46 46),Z3570,Z3570⟩⟩,⟨⟨Z928,Z4701,Z928,Z928⟩,⟨Z1966,(R Z5424 u91 91),Z1966,Z1966⟩,⟨(R u117 Z2787 117),(R (R Z6690 u46 46) u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3784,Z7469,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R (R Z7560 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R Z4740 u78 78) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2011,(R Z5491 u91 91),Z2011,Z2011⟩,⟨(R u120 (R u116 Z2897 116) 120),Z6751,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨Z225,(R Z4076 u79 79),Z225,Z225⟩,⟨(R u121 Z1270 121),(R Z4858 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z6920,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4312,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1500,(R Z4999 u79 79),Z1500,Z1500⟩,⟨Z2433,Z6126,Z2433,Z2433⟩,⟨Z3412,(R Z7133 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R Z678 u46 46),Z4536,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u4 Z1822 4),Z5311,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6445 u64 64) u128 128),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3637,(R (R Z7306 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R (R Z7642 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1079 22),(R Z4779 u78 78),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2039,Z5526,Z2039,Z2039⟩,⟨(R u121 Z2930 121),Z6783,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z317,(R Z4118 u79 79),Z317,Z317⟩,⟨Z1319,(R Z4895 u78 78),Z1319,Z1319⟩,⟨Z2230,Z5842,Z2230,Z2230⟩,⟨(R u116 Z3098 116),Z6946,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4360 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5037 u79 79),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2484,(R Z6224 u47 47),Z2484,Z2484⟩,⟨Z3456,Z7182,Z3456,Z3456⟩⟩,⟨⟨(R Z783 u32 32),Z4613,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1871,Z5339,Z1871,Z1871⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6518 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3689,(R (R Z7361 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3993 u78 78),(R (R Z7726 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R Z1150 u31 31),(R (R Z4801 u78 78) u91 91),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u120 Z2073 120),Z5570,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2946,(R (R Z6838 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z352 4),Z4233,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1367 u31 31),(R Z4936 u79 79),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2259,Z5966,Z2259,Z2259⟩,⟨Z3209,(R (R Z7030 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z583 68),Z4398,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u1 Z1663 1),Z5205,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6298,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3534,(R Z7224 u47 47),Z3534,Z3534⟩⟩,⟨⟨(R u22 Z877 22),Z4673,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R Z1946 u46 46),Z5405,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2753,(R Z6644 u47 47),Z2753,Z2753⟩,⟨Z3739,Z7429,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4037 u78 78),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u95 Z1172 95),(R Z4824 u78 78),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u106 Z2171 106),Z5674,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6885,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4265,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1439 96),(R (R Z4963 u79 79) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2282 106),Z6034,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3352,Z7069,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4493,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1765,Z5234,Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z6362,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3579,(R (R Z7282 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R Z964 u91 91),Z4706,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1970,(R Z5430 u91 91),Z1970,Z1970⟩,⟨(R u53 Z2819 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3791,(R Z7480 u47 47),Z3791,Z3791⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3808,Z7490,(R u1 Z7 1)⟩,⟨Z970,Z4725,Z970,Z970⟩,⟨Z1977,(R Z5453 u91 91),Z1977,Z1977⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6725,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4043 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1213 96),(R Z4843 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2178 106),Z5687,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3003 57),Z6904,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4286,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z4970 u79 79),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6054,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3372,(R Z7079 u47 47),Z3372,Z3372⟩⟩,⟨⟨Z655,Z4505,Z655,Z655⟩,⟨Z1790,Z5265,Z1790,Z1790⟩,⟨(R u116 Z2647 116),Z6382,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3586,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,Z7578,(R u65 Z28 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z4748 u78 78) u79 79),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z2020,(R Z5497 u91 91),Z2020,Z2020⟩,⟨(R u57 Z2914 57),Z6765,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z258,(R Z4097 u79 79),Z258,Z258⟩,⟨Z1288,(R Z4874 u78 78),Z1288,Z1288⟩,⟨(R Z2215 u47 47),Z5750,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3073 u52 52) u64 64),Z6926,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4326 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u22 Z1509 22),(R Z5007 u79 79),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6158 u47 47),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3420,(R (R Z7157 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),Z4548,(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨(R u4 Z1836 4),(R Z5322 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2716 116),Z6456,(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3645,(R (R Z7331 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R (R Z7672 u64 64) u128 128),Z88⟩,⟨(R u22 Z1091 22),(R Z4785 u78 78),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2058,Z5536,Z2058,Z2058⟩,⟨(R u121 Z2935 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4196 u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1329,(R Z4903 u78 78),Z1329,Z1329⟩,⟨Z2236,Z5855,Z2236,Z2236⟩,⟨Z3158,(R (R Z6981 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z555 4),(R Z4368 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5044 u79 79),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2493,Z6238,Z2493,Z2493⟩,⟨Z3469,Z7191,Z3469,Z3469⟩⟩,⟨⟨Z811,Z4620,Z811,Z811⟩,⟨(R u53 (R u45 Z1891 45) 53),Z5360,(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u117 Z2741 117),Z6542,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3721,(R (R Z7392 u46 46) u47 47),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4002 u78 78),(R (R Z7753 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1156,(R (R Z4808 u78 78) u91 91),Z1156,Z1156⟩,⟨(R u57 (R u45 Z2100 45) 57),Z5576,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u57 Z2953 57),(R Z6859 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4244,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1404,(R Z4946 u79 79),Z1404,Z1404⟩,⟨(R u106 Z2269 106),Z5986,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),Z7038,(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4412,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1703 65),(R Z5211 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2580,Z6322,Z2580,Z2580⟩,⟨Z3545,Z7238,Z3545,Z3545⟩⟩,⟨⟨(R Z913 u86 86),Z4686,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1954,Z5411,Z1954,Z1954⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z6662 u47 47),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,⟨Z3762,(R Z7441 u47 47),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,Z7512,(R u1 Z13 1)⟩,⟨(R u4 Z982 4),Z4730,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2003 u47 47),(R Z5463 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2844 117),Z6735,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4056 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4848 u78 78),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u106 Z2182 106),Z5696,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3013 57),Z6910,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4293,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1476 95),(R Z4976 u79 79),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R Z6086 u46 46),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3380,Z7087,Z3380,Z3380⟩⟩,⟨⟨Z663,Z4512,Z663,Z663⟩,⟨Z1808,Z5295,Z1808,Z1808⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6402,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3594,Z7296,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R (R Z7611 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z4769 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2025,(R Z5502 u91 91),Z2025,Z2025⟩,⟨(R u57 Z2920 57),Z6774,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4103 u79 79),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1305,(R Z4886 u78 78),Z1305,Z1305⟩,⟨Z2221,Z5805,Z2221,Z2221⟩,⟨(R (R Z3078 u52 52) u64 64),Z6935,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨Z512,(R Z4344 u91 91),Z512,Z512⟩,⟨Z1519,(R Z5022 u79 79),Z1519,Z1519⟩,⟨Z2454,Z6174,Z2454,Z2454⟩,⟨Z3427,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z759,Z4594,Z759,Z759⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5328,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2725 53),(R Z6478 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3674,(R Z7349 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3976 u78 78) u79 79),(R (R Z7682 u46 46) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u22 Z1097 22),(R Z4792 u78 78),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u120 Z2062 120),Z5553,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2939 121),Z6798,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4200,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1337,(R Z4925 u79 79),Z1337,Z1337⟩,⟨Z2240,Z5862,Z2240,Z2240⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z6998 u47 47),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4378,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5049 u79 79),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2502,Z6254,Z2502,Z2502⟩,⟨Z3498,Z7197,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),Z4654,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1909 117),Z5384,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3727,Z7399,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4016 u78 78),(R (R Z7763 u46 46) u47 47),(R u68 Z165 68)⟩,⟨Z1161,(R Z4814 u78 78),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5584,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4250,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1419 u32 32),(R (R Z4952 u79 79) u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2274,Z6010,Z2274,Z2274⟩,⟨(R Z3258 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u45 Z603 45),Z4417,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R Z1734 u42 42),Z5223,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2585,(R Z6338 u47 47),Z2585,Z2585⟩,⟨Z3563,(R Z7254 u47 47),Z3563,Z3563⟩⟩,⟨⟨Z917,Z4692,Z917,Z917⟩,⟨Z1962,(R Z5419 u91 91),Z1962,Z1962⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6678 u47 47),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3780,(R Z7450 u47 47),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R (R Z7530 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2008,(R Z5479 u91 91),Z2008,Z2008⟩,⟨(R u120 (R u116 Z2891 116) 120),(R (R Z6747 u64 64) u128 128),(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4066 u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),(R Z4854 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2186 106),Z5705,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3027 121),(R (R Z6916 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z440,Z4306,Z440,Z440⟩,⟨(R u95 Z1485 95),(R Z4993 u79 79),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u106 Z2391 106),Z6106,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3386,Z7118,Z3386,Z3386⟩⟩,⟨⟨(R Z675 u46 46),Z4529,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1816,Z5304,Z1816,Z1816⟩,⟨(R u120 (R u116 Z2699 116) 120),Z6426,(R u120 (R u116 Z2699 116) 120),(R u120 (R u116 Z2699 116) 120)⟩,⟨Z3620,Z7302,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4775 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2029,Z5521,Z2029,Z2029⟩,⟨(R u57 Z2927 57),Z6779,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z302,(R Z4113 u79 79),Z302,Z302⟩,⟨Z1313,(R Z4891 u78 78),Z1313,Z1313⟩,⟨Z2225,Z5816,Z2225,Z2225⟩,⟨(R u116 Z3092 116),(R Z6942 u46 46),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4350 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1533,(R Z5027 u79 79),Z1533,Z1533⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6214,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3451,Z7177,Z3451,Z3451⟩⟩,⟨⟨Z771,Z4604,Z771,Z771⟩,⟨(R u68 Z1862 68),Z5335,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2731 53),Z6493,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3683,Z7357,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3988 u78 78),(R (R Z7696 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u22 Z1102 22),(R Z4797 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u120 Z2068 120),Z5558,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2943 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4220,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1349,(R Z4931 u79 79),Z1349,Z1349⟩,⟨Z2248,Z5954,Z2248,Z2248⟩,⟨(R Z3206 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4394,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1649 96),Z5194,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2506 u128 128),(R (R Z6290 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3530,Z7202,Z3530,Z3530⟩⟩,⟨⟨Z864,Z4666,Z864,Z864⟩,⟨Z1931,Z5400,Z1931,Z1931⟩,⟨(R u117 Z2750 117),Z6634,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3735,(R (R Z7422 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4026 u78 78),(R Z7824 u47 47),(R u68 Z169 68)⟩,⟨Z1165,(R Z4820 u78 78),Z1165,Z1165⟩,⟨(R u106 Z2166 106),Z5661,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2979 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z387,Z4257,Z387,Z387⟩,⟨(R u96 Z1433 96),(R (R Z4959 u79 79) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2279 106),(R (R Z6026 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3339,(R Z7064 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4478,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u106 Z1749 106),Z5229,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u116 Z2602 116),Z6350,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3574,(R Z7275 u47 47),Z3574,Z3574⟩⟩,⟨⟨Z935,Z4702,Z935,Z935⟩,⟨Z1967,(R Z5425 u91 91),Z1967,Z1967⟩,⟨Z2806,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2806,Z2806⟩,⟨Z3786,(R Z7470 u46 46),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z4742 u78 78) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2012,(R Z5492 u91 91),Z2012,Z2012⟩,⟨(R u120 (R u116 Z2898 116) 120),(R Z6760 u46 46),(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩⟩,⟨⟨Z228,(R Z4080 u79 79),Z228,Z228⟩,⟨(R u121 Z1271 121),(R Z4869 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z5736,Z2198,Z2198⟩,⟨(R u121 Z3039 121),Z6921,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4314 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u22 Z1505 22),(R Z5000 u79 79),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2435,Z6130,Z2435,Z2435⟩,⟨Z3413,(R Z7134 u47 47),Z3413,Z3413⟩⟩,⟨⟨Z706,Z4541,Z706,Z706⟩,⟨(R u4 Z1825 4),Z5312,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6446 u64 64) u128 128),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3639,Z7309,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R Z7648 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1084 22),(R Z4781 u78 78),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2045,Z5527,Z2045,Z2045⟩,⟨(R u121 Z2931 121),Z6787,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z323,(R Z4119 u79 79),Z323,Z323⟩,⟨Z1320,(R Z4896 u78 78),Z1320,Z1320⟩,⟨Z2232,Z5844,Z2232,Z2232⟩,⟨(R Z3101 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z546,(R Z4361 u91 91),Z546,Z546⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5039 u79 79),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2485,(R (R Z6229 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3458,(R Z7184 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R Z784 u32 32),Z4614,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u53 Z1874 53),Z5352,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),(R Z6524 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3691,(R Z7373 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3994 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R Z1151 u31 31),(R (R Z4802 u78 78) u91 91),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u120 Z2076 120),Z5571,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2947 57),Z6843,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4234,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1394,(R (R Z4937 u79 79) u91 91),Z1394,Z1394⟩,⟨Z2261,Z5970,Z2261,Z2261⟩,⟨Z3211,(R (R Z7031 u46 46) u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z586 68),Z4400,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1668 1),Z5206,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6302,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3538,(R (R Z7226 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z879,Z4674,Z879,Z879⟩,⟨(R Z1948 u46 46),Z5406,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2758 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3741,(R Z7431 u47 47),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4038 u78 78),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u95 Z1175 95),(R Z4825 u78 78),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R u106 Z2173 106),Z5675,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2999,Z6886,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z396 1),Z4266,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1444 u91 91),(R (R Z4964 u79 79) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2284 106),Z6038,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3353,Z7071,Z3353,Z3353⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4494,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1782,Z5249,Z1782,Z1782⟩,⟨(R Z2635 u52 52),Z6364,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3581,(R Z7284 u47 47),Z3581,Z3581⟩⟩,⟨⟨Z966,Z4708,Z966,Z966⟩,⟨Z1971,(R Z5445 u91 91),Z1971,Z1971⟩,⟨(R u53 Z2820 53),Z6715,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3792,(R (R Z7482 u64 64) u128 128),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3809,Z7491,(R u1 Z8 1)⟩,⟨(R u4 Z973 4),Z4726,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,(R Z5458 u91 91),Z1984,Z1984⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z6730 u64 64) u128 128),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4044 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1216 96),(R Z4844 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2179 106),Z5690,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3010 57),Z6905,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4289,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u61 61),(R Z4972 u79 79),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6062,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3373,(R (R Z7081 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z657,Z4506,Z657,Z657⟩,⟨Z1796,Z5266,Z1796,Z1796⟩,⟨(R u116 Z2648 116),(R Z6390 u47 47),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3589,Z7293,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R (R Z7587 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4749 u78 78) u79 79),Z1023,Z1023⟩,⟨Z2021,(R Z5498 u91 91),Z2021,Z2021⟩,⟨(R u57 Z2916 57),Z6766,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4098 u79 79),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1299,(R Z4875 u78 78),Z1299,Z1299⟩,⟨Z2216,Z5752,Z2216,Z2216⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z6928 u46 46),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4328 u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1510,(R Z5009 u79 79),Z1510,Z1510⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z6166 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3422,(R (R Z7162 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z4550,(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨(R u68 Z1848 68),(R Z5324 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z6466,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3647,(R Z7339 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3894 u78 78),(R Z7675 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u22 Z1092 22),(R Z4787 u78 78),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u120 Z2059 120),Z5537,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2936 121),Z6793,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z333 u79 79),Z4197,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1331,(R Z4921 u79 79),Z1331,Z1331⟩,⟨Z2237,Z5856,Z2237,Z2237⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6982,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4373,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5045 u79 79),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2495,Z6242,Z2495,Z2495⟩,⟨Z3470,Z7194,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),Z4649,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1900 117),Z5362,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),Z6546,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3722,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4004 u78 78),(R (R Z7758 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u95 Z1157 95),(R (R Z4810 u78 78) u91 91),(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5578,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u57 Z2955 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4245,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1409,(R Z4949 u79 79),Z1409,Z1409⟩,⟨(R u106 Z2270 106),Z5990,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),Z7042,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨Z595,Z4413,Z595,Z595⟩,⟨Z1706,(R Z5216 u91 91),Z1706,Z1706⟩,⟨(R Z2581 u52 52),Z6326,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3547,(R Z7245 u47 47),Z3547,Z3547⟩⟩,⟨⟨Z914,Z4688,Z914,Z914⟩,⟨Z1957,Z5415,Z1957,Z1957⟩,⟨(R u53 (R u22 Z2763 22) 53),(R (R Z6670 u64 64) u128 128),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,⟨Z3763,(R (R Z7443 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R (R Z7521 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z4732,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2004,(R Z5475 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2845 117),Z6738,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4058 u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4850 u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u106 Z2183 106),Z5697,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3014 57),Z6911,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4294,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,(R Z4977 u79 79),Z1479,Z1479⟩,⟨(R u106 Z2385 106),(R Z6092 u47 47),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3382,(R (R Z7094 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z664,Z4518,Z664,Z664⟩,⟨Z1813,Z5296,Z1813,Z1813⟩,⟨(R u116 Z2694 116),Z6406,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3595,Z7297,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R (R Z7622 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R Z4770 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2026,(R Z5506 u91 91),Z2026,Z2026⟩,⟨(R u57 Z2921 57),(R Z6775 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,(R Z4104 u79 79),Z281,Z281⟩,⟨Z1309,(R Z4887 u78 78),Z1309,Z1309⟩,⟨Z2222,Z5809,Z2222,Z2222⟩,⟨(R u116 Z3086 116),Z6938,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z514,(R Z4345 u91 91),Z514,Z514⟩,⟨(R u22 Z1520 22),(R Z5023 u79 79),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2472,Z6182,Z2472,Z2472⟩,⟨Z3428,Z7173,Z3428,Z3428⟩⟩,⟨⟨Z760,Z4597,Z760,Z760⟩,⟨(R u68 Z1857 68),Z5329,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),(R Z6484 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3675,(R Z7350 u47 47),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3982 u78 78),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u22 Z1098 22),(R Z4793 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u120 Z2064 120),Z5554,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2940 121),Z6801,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4206,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,(R Z4926 u79 79),Z1338,Z1338⟩,⟨Z2241,Z5867,Z2241,Z2241⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7000 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u4 Z564 4),Z4380,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5054 u79 79),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R Z2503 u128 128),Z6273,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3501,(R Z7198 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),Z4662,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1913 117),Z5387,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3729,Z7400,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4023 u78 78),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1162,(R Z4815 u78 78),Z1162,Z1162⟩,⟨(R u121 Z2123 121),Z5586,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2976 121),(R Z6874 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4252,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1420 u32 32),(R (R Z4954 u79 79) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2275,(R Z6014 u46 46),Z2275,Z2275⟩,⟨Z3317,Z7053,Z3317,Z3317⟩⟩,⟨⟨(R u45 Z609 45),Z4418,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R Z1738 u42 42),Z5224,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u116 Z2598 116),(R Z6340 u47 47),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3566,(R (R Z7256 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z922,Z4697,Z922,Z922⟩,⟨Z1963,(R Z5420 u91 91),Z1963,Z1963⟩,⟨(R u117 Z2784 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3782,(R (R Z7452 u64 64) u128 128),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R (R Z7545 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R (R Z4737 u78 78) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2009,(R Z5480 u91 91),Z2009,Z2009⟩,⟨(R u120 (R u116 Z2892 116) 120),Z6748,(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4068 u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1248 57),(R Z4856 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2187 106),Z5706,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3028 121),Z6917,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z452,Z4308,Z452,Z452⟩,⟨(R u95 Z1487 95),(R Z4996 u79 79),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6110,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3388,(R Z7124 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R Z676 u46 46),Z4530,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1817,Z5305,Z1817,Z1817⟩,⟨(R u116 Z2700 116),Z6430,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3633,(R Z7303 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4777 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,Z5523,Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z6780,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z303,(R Z4114 u79 79),Z303,Z303⟩,⟨Z1316,(R Z4892 u78 78),Z1316,Z1316⟩,⟨Z2226,Z5838,Z2226,Z2226⟩,⟨(R u116 Z3093 116),(R Z6943 u47 47),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4352 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1539 96),(R Z5028 u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2481,(R Z6218 u46 46),Z2481,Z2481⟩,⟨Z3454,Z7180,Z3454,Z3454⟩⟩,⟨⟨(R Z779 u32 32),Z4609,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5337,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2732 53),Z6494,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3684,(R Z7358 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z3990 u78 78) u91 91),(R (R Z7722 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1129,(R Z4798 u78 78),Z1129,Z1129⟩,⟨(R u120 Z2070 120),Z5567,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2944 121),Z6829,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4229,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1363 u31 31),(R Z4934 u79 79),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2250,Z5958,Z2250,Z2250⟩,⟨(R Z3207 u128 128),(R Z7027 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4396,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5202,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6292 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,Z7205,Z3531,Z3531⟩⟩,⟨⟨(R u22 Z869 22),Z4670,(R u22 Z869 22),(R u22 Z869 22)⟩,⟨Z1937,Z5401,Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R Z6638 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3737,Z7423,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4029 u78 78),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u95 Z1166 95),(R Z4821 u78 78),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨(R u106 Z2167 106),Z5662,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4258,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1436,(R (R Z4960 u79 79) u91 91),Z1436,Z1436⟩,⟨(R u106 Z2280 106),(R (R Z6028 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3341,(R Z7065 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4486,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u106 Z1755 106),Z5232,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2611,Z6354,Z2611,Z2611⟩,⟨Z3575,(R (R Z7277 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z938,Z4704,Z938,Z938⟩,⟨Z1968,(R Z5428 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3787,(R Z7475 u46 46),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z4744 u78 78) u79 79),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z2013,(R Z5493 u91 91),Z2013,Z2013⟩,⟨(R u120 Z2901 120),(R Z6761 u47 47),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u22 Z242 22),(R Z4085 u79 79),(R u22 Z242 22),(R u22 Z242 22)⟩,⟨(R u121 Z1279 121),(R Z4870 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,Z5740,Z2204,Z2204⟩,⟨(R Z3050 u91 91),Z6922,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4316 u91 91),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1506,(R Z5001 u79 79),Z1506,Z1506⟩,⟨Z2444,Z6146,Z2444,Z2444⟩,⟨Z3415,(R (R Z7136 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z707,Z4542,Z707,Z707⟩,⟨(R u4 Z1827 4),(R Z5313 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u116 Z2705 116) 120),(R (R Z6448 u64 64) u128 128),(R u120 (R u116 Z2705 116) 120),(R u120 (R u116 Z2705 116) 120)⟩,⟨Z3641,Z7310,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R Z7649 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1087 22),(R Z4782 u78 78),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2052,Z5529,Z2052,Z2052⟩,⟨(R u121 Z2932 121),Z6788,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4120 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1322,(R Z4897 u78 78),Z1322,Z1322⟩,⟨Z2233,Z5850,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4362 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z5040 u79 79),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2487,(R (R Z6230 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3462,(R Z7185 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R u96 Z803 96),Z4615,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5354,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2738 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3692,(R (R Z7382 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3995 u78 78),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R Z1153 u31 31),(R (R Z4804 u78 78) u91 91),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2078,Z5572,Z2078,Z2078⟩,⟨(R u57 Z2948 57),(R Z6844 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4236,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1396,(R Z4938 u79 79),Z1396,Z1396⟩,⟨(R Z2264 u42 42),Z5974,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4402,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),Z5207,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6305,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3539,Z7228,Z3539,Z3539⟩⟩,⟨⟨(R u22 Z882 22),Z4681,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z1949 u46 46),Z5407,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2759 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3756,(R (R Z7433 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4040 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1178,(R Z4838 u78 78),Z1178,Z1178⟩,⟨(R u106 Z2174 106),Z5677,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3000 57),(R Z6897 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4268,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R (R Z4965 u79 79) u91 91),Z1447,Z1447⟩,⟨Z2285,Z6042,Z2285,Z2285⟩,⟨Z3355,Z7072,Z3355,Z3355⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4496,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1787,Z5252,Z1787,Z1787⟩,⟨Z2639,Z6370,Z2639,Z2639⟩,⟨Z3582,(R (R Z7286 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R Z967 u91 91),Z4721,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1973,(R Z5448 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2821 53),Z6716,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3801,(R (R Z7483 u46 46) u47 47),Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35771 ok35771)
