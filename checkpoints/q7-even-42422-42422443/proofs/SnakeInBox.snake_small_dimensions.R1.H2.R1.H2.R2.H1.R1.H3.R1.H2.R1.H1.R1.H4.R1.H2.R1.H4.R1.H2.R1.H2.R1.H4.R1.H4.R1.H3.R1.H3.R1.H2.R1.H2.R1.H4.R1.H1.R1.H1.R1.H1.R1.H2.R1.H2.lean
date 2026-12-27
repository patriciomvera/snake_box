import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s19372 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98963563315252) (lf 90117) (lf 90117)) (node (lf 34637770743823) (lf 6789140486433576091660) (lf 34637770743823) (lf 34637770743823)) (node (lf 122610110882003) (lf 1153030368606601272) (lf 122610110882003) (lf 122610110882003)) (lf 3195157)) (node (node (lf 9961448981879765196810) (lf 17046683738) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 103366442524836) (lf 1153024868229808142) (lf 103366442524836) (lf 103366442524836)) (lf 135805324288167) (lf 3424599)) (node (node (lf 1269787) (lf 124809468690452) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 7674584209669826576410) (lf 12819325103) (lf 12819325103)) (lf 7449731119) (lf 1105964)) (node (node (lf 55528357437477) (lf 1022424879901212728) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107537483) (lf 1153035864554209312) (lf 6107537483) (lf 6107537483)) (lf 141303956054201) (lf 139646903238780))) (node (node (node (lf 7158066364012550996100) (lf 1144013269855338548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 7674701295563557027852) (lf 1450033) (lf 1450033)) (node (lf 12765696389844703002698) (lf 8560226102284798001212) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178789)) (node (node (lf 1140973581) (lf 9150621013826612281444) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289616048152) (lf 140747823333396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 136355080093924) (lf 3408231)) (node (node (lf 12684894349) (lf 1022408385615937568) (lf 12684894349) (lf 12684894349)) (node (lf 4094107681) (lf 1153025968546758682) (lf 4094107681) (lf 4094107681)) (lf 974931) (lf 12080701492)) (node (node (lf 11745419427) (lf 1044959920737026108) (lf 11745419427) (lf 11745419427)) (node (lf 100949364644900102929465414) (lf 8191210142822503530532) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1711436586065690684) (lf 10604118046))) (node (node (node (lf 598057) (lf 125351037190220) (lf 598057) (lf 598057)) (node (lf 97318457376912) (lf 7674539167076483022862) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609976598687) (lf 1153040265822011472) (lf 122609976598687) (lf 122609976598687)) (lf 3178809)) (node (node (lf 14026940557) (lf 1022424876948422668) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559987) (lf 828753594659684372) (lf 105016045559987) (lf 105016045559987)) (lf 2056429) (lf 3408249)) (node (node (lf 6375596059) (lf 1022420480512458788) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 1153012774809681952) (lf 55530505183301) (lf 55530505183301)) (lf 8121131109) (lf 13825515598)) (node (node (lf 11879653543) (lf 1044959922079203408) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 7010591507102250238000) (lf 1712209) (lf 1712209)) (lf 9445881521099734106302) (lf 622636))) (node (node (node (lf 1812062219) (lf 13825441870) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286629) (lf 7969732108252646506510) (lf 33538930286629) (lf 33538930286629)) (lf 59930430971973) (lf 3260741)) (node (node (lf 152834129723410) (lf 936826794463068174) (lf 152834129723410) (lf 152834129723410)) (node (lf 4094074925) (lf 1044938474622779412) (lf 4094074925) (lf 4094074925)) (lf 7315693645) (lf 3408255)) (node (node (lf 855771900802187406) (lf 846773493613166640) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1035941177349128326) (lf 7674692299359418548256) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17114783959) (lf 16644087928)) (node (node (lf 12550791339) (lf 738667307118788620) (lf 12550791339) (lf 12550791339)) (node (lf 1761491) (lf 8560172052492199690288) (lf 1761491) (lf 1761491)) (lf 3178761) (lf 11677564974)))) (node (node (node (node (lf 286739) (lf 963869284625989684) (lf 286739) (lf 286739)) (node (lf 97318524510351) (lf 6789194529629104635916) (lf 97318524510351) (lf 97318524510351)) (node (lf 1108007568621101266) (lf 8560289150480558047288) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3326229)) (node (node (lf 9961593105864873598986) (lf 136354743648356) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16577405095) (lf 7674728318260832927758) (lf 16577405095) (lf 16577405095)) (lf 1908841) (lf 3277145)) (node (node (lf 12550660251) (lf 1022407285701640218) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866543) (lf 7674638252865355120666) (lf 140200551866543) (lf 140200551866543)) (lf 17114718415) (lf 136348368306220)) (node (node (lf 88255274414891845003001860) (lf 140752723574840) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197963) (lf 1153049058693939232) (lf 13893197963) (lf 13893197963)) (lf 1153058410315055288) (lf 86869740453918))) (node (node (node (lf 303109) (lf 12482986042) (lf 303109) (lf 303109)) (node (lf 3288719377) (lf 1153035863212032012) (lf 3288719377) (lf 3288719377)) (node (lf 104576584825607806998102042) (lf 1153049060572987452) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3309861)) (node (node (lf 2214731789) (lf 1144040757645934694) (lf 2214731789) (lf 2214731789)) (node (lf 16711622809) (lf 828750296124751892) (lf 16711622809) (lf 16711622809)) (lf 136355080077480) (lf 3391851)) (node (node (lf 103364831690892) (lf 1022420480244023328) (lf 103364831690892) (lf 103364831690892)) (node (lf 1441185969646010416) (lf 8560289133987883630618) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 679987) (lf 98964972994612)) (node (node (lf 1384489) (lf 936853182742134846) (lf 1384489) (lf 1384489)) (node (lf 122609573945543) (lf 1153035864822644772) (lf 122609573945543) (lf 122609573945543)) (lf 69826975096895) (lf 8486529181489698734110))) (node (node (node (lf 1384583) (lf 917580) (lf 1384583) (lf 1384583)) (node (lf 3959840803) (lf 6051252710184853962766) (lf 3959840803) (lf 3959840803)) (lf 122609909481630) (lf 3391803)) (node (node (lf 7674638256168252850316) (lf 1022439170599796748) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9224227824150620029098) (lf 882802288551657492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1958059) (lf 3539321)) (node (node (lf 52231030431759) (lf 1044959919126413348) (lf 52231030431759) (lf 52231030431759)) (node (lf 15369543875) (lf 7231916398394055458848) (lf 15369543875) (lf 15369543875)) (lf 7852564533) (lf 14362402902)) (node (node (lf 12416524453) (lf 140753059471464) (lf 12416524453) (lf 12416524453)) (node (lf 62127843418129) (lf 8560118009296671146032) (lf 62127843418129) (lf 62127843418129)) (lf 17249059064) (lf 737324))) (node (node (node (lf 13624254603) (lf 125358687682646) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 6936768483318561112078) (lf 64324987297813) (lf 64324987297813)) (lf 130307766132933) (lf 3260743)) (node (node (lf 270361) (lf 140754333843470) (lf 270361) (lf 270361)) (node (lf 12685107381) (lf 1044949469739221012) (lf 12685107381) (lf 12685107381)) (lf 7315497005) (lf 927828393717252126)) (node (node (lf 999903581552459918) (lf 1022425978875985968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5436416071) (lf 7674701306558673305632) (lf 5436416071) (lf 5436416071)) (lf 2023639) (lf 17046683653)) (node (node (lf 33538124898317) (lf 936825693675880460) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134419) (lf 1153035865627951152) (lf 14430134419) (lf 14430134419)) (lf 3293449) (lf 963865985285799982)))) (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (node (lf 131404458762415) (lf 1153018271025725452) (lf 131404458762415) (lf 131404458762415)) (node (lf 1549287205854838808) (lf 8560145037491505184828) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3277079)) (node (node (lf 113811198697611) (lf 15436054630) (lf 113811198697611) (lf 113811198697611)) (node (lf 135252682408114) (lf 1153035863346249742) (lf 135252682408114) (lf 135252682408114)) (lf 62129454243913) (lf 3473755)) (node (node (lf 102815008776331) (lf 1022424877887946778) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325151) (lf 7674674281662374150170) (lf 17114325151) (lf 17114325151)) (lf 13577312605488510992464) (lf 11678031918)) (node (node (lf 1026913085091496068) (lf 1022424880169648188) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249124497688531386380) (lf 8560081973902582349860) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1040507) (lf 837756400431480862))) (node (node (node (lf 1613957) (lf 12483166266) (lf 1613957) (lf 1613957)) (node (lf 7583703085) (lf 693632409685622798) (lf 7583703085) (lf 7583703085)) (node (lf 52232909938719) (lf 1153043563148984382) (lf 52232909938719) (lf 52232909938719)) (lf 3375405)) (node (node (lf 5436088337) (lf 1022401787203895308) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 972865486348091412) (lf 1531963) (lf 1531963)) (lf 892971) (lf 3375473)) (node (node (lf 2214846479) (lf 1022439171941974048) (lf 2214846479) (lf 2214846479)) (node (lf 1597507) (lf 6936714450018637217824) (lf 1597507) (lf 1597507)) (lf 2023603) (lf 102263507779642)) (node (node (lf 7046766631) (lf 1022435875822960708) (lf 7046766631) (lf 7046766631)) (node (lf 122609439694991) (lf 1153018272770555942) (lf 122609439694991) (lf 122609439694991)) (lf 14093884496544365527102) (lf 95662612267052))) (node (node (node (lf 1253521) (lf 126451354222668) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 7231844330904412749838) (lf 12148170915) (lf 12148170915)) (lf 843875) (lf 3522875)) (node (node (lf 12013756563) (lf 124804099375118) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 140749299908628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1663147) (lf 3391869)) (node (node (lf 122606352326811) (lf 846767996055027750) (lf 122606352326811) (lf 122606352326811)) (node (lf 56630687948871) (lf 8560081971703559094304) (lf 56630687948871) (lf 56630687948871)) (lf 8523800679) (lf 1089626)) (node (node (lf 15637881001) (lf 6493893502061884063756) (lf 15637881001) (lf 15637881001)) (node (lf 1712334) (lf 7674692308155511570480) (lf 1712334) (lf 1712334)) (lf 2105592) (lf 1015852))) (node (node (node (lf 13624369291) (lf 14362312790) (lf 13624369291) (lf 13624369291)) (node (lf 103916265447603) (lf 1153018271159943182) (lf 103916265447603) (lf 103916265447603)) (lf 1044961022799544484) (lf 3408207)) (node (node (lf 3825410069) (lf 124806381305876) (lf 3825410069) (lf 3825410069)) (node (lf 4228341791) (lf 140753058463764) (lf 4228341791) (lf 4228341791)) (lf 8523751535) (lf 10604290078)) (node (node (lf 10805829777) (lf 1022439173015715888) (lf 10805829777) (lf 10805829777)) (node (lf 5973286981) (lf 8191237162221244547104) (lf 5973286981) (lf 5973286981)) (lf 13872496543863466033208) (lf 1035953267681312868)) (node (node (lf 33538124849165) (lf 6051252709085342334988) (lf 33538124849165) (lf 33538124849165)) (node (lf 1777861) (lf 7674692312553558081592) (lf 1777861) (lf 1777861)) (lf 3260685) (lf 11677958190)))) (node (node (node (node (lf 1597579) (lf 139650057355316) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 1153022669072302092) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564384921) (lf 1153029269363392572) (lf 14564384921) (lf 14564384921)) (lf 3178785)) (node (node (lf 7600842263877932630150) (lf 17046683760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 720660604922314772) (lf 1515577) (lf 1515577)) (lf 66528037642281) (lf 3514795)) (node (node (lf 1319067) (lf 1044959918455324698) (lf 1319067) (lf 1319067)) (node (lf 4228325425) (lf 8560136011600552755226) (lf 4228325425) (lf 4228325425)) (lf 958563) (lf 837768495663366196)) (node (node (lf 1324083581899038754) (lf 972880880249536572) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 52232238784583) (lf 7674692301558441803812) (lf 52232238784583) (lf 52232238784583)) (lf 2056379) (lf 117658348077086))) (node (node (node (lf 204817) (lf 1144016568390123578) (lf 204817) (lf 204817)) (node (lf 97318457376912) (lf 140747017977870) (lf 97318457376912) (lf 97318457376912)) (node (lf 69825364418639) (lf 1153035867104346182) (lf 69825364418639) (lf 69825364418639)) (lf 3457327)) (node (node (lf 11879456911) (lf 1022413881831981068) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550665754) (lf 882795691481792532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 614443) (lf 3359091)) (node (node (lf 52229017165839) (lf 1022408385884373028) (lf 52229017165839) (lf 52229017165839)) (node (lf 14161600707) (lf 1153011675298037792) (lf 14161600707) (lf 14161600707)) (lf 1859763) (lf 1105996)) (node (node (lf 3825606697) (lf 140754334285892) (lf 3825606697) (lf 3825606697)) (node (lf 8781587041621250719886) (lf 8560226090190170095654) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 141304358756543) (lf 837768490630152236))) (node (node (node (lf 1138699) (lf 125358150811726) (lf 1138699) (lf 1138699)) (node (lf 1466515) (lf 8560009904213916385294) (lf 1466515) (lf 1466515)) (lf 1892579) (lf 3473729)) (node (node (lf 1243006692703223812) (lf 1022413881966198798) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8389107771) (lf 1044936275599491092) (lf 8389107771) (lf 8389107771)) (lf 8389533805) (lf 3506557)) (node (node (lf 105014032031887) (lf 1044959919260631078) (lf 105014032031887) (lf 105014032031887)) (node (lf 118211393151171) (lf 7674674284960909033504) (lf 118211393151171) (lf 118211393151171)) (lf 16712130791) (lf 15436128358)) (node (node (lf 3959791659) (lf 8190993956846249820172) (lf 3959791659) (lf 3959791659)) (node (lf 1712272) (lf 7231979457584931782704) (lf 1712272) (lf 1712272)) (lf 3416479) (lf 139646433460268))) (node (node (node (lf 9887797121270329483268) (lf 15435874394) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 846777897163571364) (lf 1153022669206519822) (lf 846777897163571364) (lf 846777897163571364)) (lf 108203214782563847118798918) (lf 3178833)) (node (node (lf 5973155865) (lf 124807723646996) (lf 5973155865) (lf 5973155865)) (node (lf 8523341855) (lf 7674566195271317061658) (lf 8523341855) (lf 8523341855)) (lf 7449927759) (lf 95666437472300)) (node (node (lf 12013838499) (lf 140749300523056) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 8560181050895361425440) (lf 7047159881) (lf 7047159881)) (lf 136905775456473) (lf 8926494832)) (node (node (lf 26941189349415) (lf 7674566187574735667212) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973401671) (lf 1153025970560024632) (lf 5973401671) (lf 5973401671)) (lf 3211535) (lf 102266661453876))))) (node (node (node (node (node (lf 155659) (lf 113261777895476) (lf 155659) (lf 155659)) (node (lf 91276186993368266130636814) (lf 7674584201973245181964) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122610110881991) (lf 8191291218610912624696) (lf 122610110881991) (lf 122610110881991)) (lf 3227925)) (node (node (lf 9961593097067841052682) (lf 139646433460314) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12819308723) (lf 7674701296663068655630) (lf 12819308723) (lf 12819308723)) (lf 9076870068535266394310) (lf 3178841)) (node (node (lf 50031738740763) (lf 127558583386132) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 1153012774407028762) (lf 12819325087) (lf 12819325087)) (lf 17114718439) (lf 125353251864620)) (node (node (lf 55528894341157) (lf 936849884207251512) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107553867) (lf 8560262115688654241824) (lf 6107553867) (lf 6107553867)) (lf 136904835801273) (lf 783713199668428830))) (node (node (node (lf 1089541) (lf 12482871354) (lf 1089541) (lf 1089541)) (node (lf 3288719405) (lf 7674728317161321299980) (lf 3288719405) (lf 3288719405)) (node (lf 12765696389844703002650) (lf 1153035866433257532) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3195173)) (node (node (lf 2214731791) (lf 9371981942711529554020) (lf 2214731791) (lf 2214731791)) (node (lf 12416622761) (lf 738678302235164692) (lf 12416622761) (lf 12416622761)) (lf 128108541542568) (lf 3457383)) (node (node (lf 1319053) (lf 1022413883174158368) (lf 1319053) (lf 1319053)) (node (lf 4094042145) (lf 1153029267081691162) (lf 4094042145) (lf 4094042145)) (lf 974899) (lf 1026919680013271092)) (node (node (lf 15503515811) (lf 140752723607612) (lf 15503515811) (lf 15503515811)) (node (lf 100949364581849158054887438) (lf 7674728330355460833316) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 14020088513050675347516) (lf 136350046027806))) (node (node (node (lf 9740205152083657228292) (lf 126450683035724) (lf 9740205152083657228292) (lf 9740205152083657228292)) (node (lf 11879645328) (lf 8191048001141289992206) (lf 11879645328) (lf 11879645328)) (node (lf 140202699579551) (lf 1153043564356943952) (lf 140202699579551) (lf 140202699579551)) (lf 3277113)) (node (node (lf 11879587985) (lf 1022425976460066828) (lf 11879587985) (lf 11879587985)) (node (lf 105016045559963) (lf 828759092217905172) (lf 105016045559963) (lf 105016045559963)) (lf 1941707) (lf 3424633)) (node (node (lf 34636696870927) (lf 1022424878559035428) (lf 34636696870927) (lf 34636696870927)) (node (lf 11953832472922519257092) (lf 6789194540624220913696) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8121131061) (lf 13825531982)) (node (node (lf 12416524455) (lf 140752723771472) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 7231952435987167510576) (lf 62127843434573) (lf 62127843434573)) (lf 9445881521099733975230) (lf 13825065004))) (node (node (node (lf 9597722763) (lf 139651802185806) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 8560027918612425900046) (lf 33538930286613) (lf 33538930286613)) (lf 57731139018789) (lf 3342661)) (node (node (lf 1252047977422454802) (lf 1022431474152505358) (lf 1252047977422454802) (lf 1252047977422454802)) (node (lf 8389107765) (lf 140750105313300) (lf 8389107765) (lf 8389107765)) (lf 7315693613) (lf 3441023)) (node (node (lf 999887088878043278) (lf 1022420481317765168) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1035945575395639430) (lf 7969840204539308245024) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2089207) (lf 16644104312)) (node (node (lf 11745452171) (lf 792710503452540940) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 1153029268558086192) (lf 1728707) (lf 1728707)) (lf 3211529) (lf 95665028431918)))) (node (node (node (node (lf 9518817198302440800260) (lf 12080332852) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 105015240155303) (lf 7231916387398939181068) (lf 105015240155303) (lf 105015240155303)) (node (lf 1108004270019068102) (lf 1153043562746331192) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162391)) (node (node (lf 113811198713999) (lf 139653278580836) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819259559) (lf 1153029266276384782) (lf 12819259559) (lf 12819259559)) (lf 62129454243941) (lf 3342681)) (node (node (lf 12550627475) (lf 1022408385213284378) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866527) (lf 7969786158045244817434) (lf 140200551866527) (lf 140200551866527)) (lf 17114718383) (lf 8926494764)) (node (node (lf 88255274414894044227608580) (lf 140754334187576) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 42336231399437) (lf 6789194542823244169252) (lf 42336231399437) (lf 42336231399437)) (lf 1121531562716496056) (lf 95668115193886))) (node (node (node (lf 565253) (lf 102262903619642) (lf 565253) (lf 565253)) (node (lf 7583703087) (lf 1153040261258608652) (lf 7583703087) (lf 7583703087)) (node (lf 1826911) (lf 7674737351848366751806) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 3288473613) (lf 9372063008604333998182) (lf 3288473613) (lf 3288473613)) (node (lf 136901614280873) (lf 846764694902669332) (lf 136901614280873) (lf 136901614280873)) (lf 909421) (lf 3457387)) (node (node (lf 1302559) (lf 1022424878290599968) (lf 1302559) (lf 1302559)) (node (lf 1441185969646010400) (lf 1153043560733065242) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 111830139851395718072385586) (lf 12483338298)) (node (node (lf 2751782949) (lf 140750239850558) (lf 2751782949) (lf 2751782949)) (node (lf 114912858267791) (lf 1153049058962374692) (lf 114912858267791) (lf 114912858267791)) (lf 14093884496544902529118) (lf 9150611968144450551838))) (node (node (node (lf 1187973) (lf 16643981388) (lf 1187973) (lf 1187973)) (node (lf 3959840787) (lf 6493974567954688507918) (lf 3959840787) (lf 3959840787)) (lf 139652943757470) (lf 3440955)) (node (node (lf 172051) (lf 1044959917515800588) (lf 172051) (lf 172051)) (node (lf 9224227824150620029082) (lf 936845484885409812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1859787) (lf 3187075)) (node (node (lf 86441664369572614550798350) (lf 140752723410980) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125357547602052) (lf 7674638256163890004000) (lf 125357547602052) (lf 125357547602052)) (lf 8523817079) (lf 1026938371710943318)) (node (node (lf 15637749925) (lf 140754334580840) (lf 15637749925) (lf 15637749925)) (node (lf 12396576851988690042896) (lf 1153022671488221232) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249059064) (lf 15301640236))) (node (node (node (lf 10403045515) (lf 126458199326806) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337380) (lf 7010555459613533536270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 130307766132901) (lf 3342663)) (node (node (lf 466969) (lf 124805307432980) (lf 466969) (lf 466969)) (node (lf 12685099188) (lf 140751447654420) (lf 12685099188) (lf 12685099188)) (lf 1941732) (lf 963857190736281630)) (node (node (lf 1318945) (lf 936845486160740400) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 1153025968949411872) (lf 5973286983) (lf 5973286983)) (lf 2039929) (lf 17046741118)) (node (node (lf 33538393350181) (lf 1044912086343385100) (lf 33538393350181) (lf 33538393350181)) (node (lf 1777875) (lf 1153040263674527792) (lf 1777875) (lf 1777875)) (lf 3326217) (lf 11677679662)))) (node (node (node (node (lf 1138823) (lf 12080513076) (lf 1138823) (lf 1138823)) (node (lf 131403519221903) (lf 7231952416195958210572) (lf 131403519221903) (lf 131403519221903)) (node (lf 12691900403601495359512) (lf 1153025970828460092) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326231)) (node (node (lf 113811198828687) (lf 139653412798566) (lf 113811198828687) (lf 113811198828687)) (node (lf 135252279705766) (lf 1153040261392826382) (lf 135252279705766) (lf 135252279705766)) (lf 66528037642341) (lf 3490139)) (node (node (lf 837756402512576650) (lf 1022425977399590938) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551768223) (lf 1153022670011826202) (lf 140200551768223) (lf 140200551768223)) (lf 13577312605488510992432) (lf 95666438012974)) (node (node (lf 8412526037914533249156) (lf 891816086956720188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124496039062568972) (lf 1153018272636338212) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1007707) (lf 86867459014686))) (node (node (node (lf 1171591) (lf 136351925076026) (lf 1171591) (lf 1171591)) (node (lf 62125695672337) (lf 720654007852498958) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825364451407) (lf 1153035866970128452) (lf 69825364451407) (lf 69825364451407)) (lf 3440941)) (node (node (lf 5436219409) (lf 1022405085738827788) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399027) (lf 1044923081459761172) (lf 34638710399027) (lf 34638710399027)) (lf 909387) (lf 3408241)) (node (node (lf 4228128799) (lf 1044959918857977888) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 7231862355198526914592) (lf 4765294659) (lf 4765294659)) (lf 2056419) (lf 1116994971095728186)) (node (node (lf 3288670245) (lf 1022439174357893188) (lf 3288670245) (lf 3288670245)) (node (lf 122609439662223) (lf 8560118003799113007142) (lf 122609439662223) (lf 122609439662223)) (lf 115457101795695841518534718) (lf 963865983540641836))) (node (node (node (lf 1384593) (lf 117661569302606) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 7674566188674247294990) (lf 12148170899) (lf 12148170899)) (lf 811075) (lf 3350935)) (node (node (lf 14161240211) (lf 1022405085873045518) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 846777889042399252) (lf 1548349) (lf 1548349)) (lf 9224444023323630321834) (lf 3416479)) (node (node (lf 105014166282383) (lf 1022424878693253158) (lf 105014166282383) (lf 105014166282383)) (node (lf 12027664488512367419458) (lf 1153018272367902752) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 8523800663) (lf 1106010)) (node (node (lf 8560118009301034123428) (lf 6789041407241773760524) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027440272) (lf 8191201142220318539824) (lf 14027440272) (lf 14027440272)) (lf 3162371) (lf 17046683692))) (node (node (node (lf 7453250302387237781643) (lf 139652339056726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 7231952417295469838350) (lf 101716973740197) (lf 101716973740197)) (lf 1062975421309026468) (lf 3440975)) (node (node (lf 5972893717) (lf 124806918242324) (lf 5972893717) (lf 5972893717)) (node (lf 8523341883) (lf 6493974574551758274586) (lf 8523341883) (lf 8523341883)) (lf 7584211023) (lf 10604306462)) (node (node (lf 88521290481808) (lf 1044959919931719728) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047028805) (lf 8560172043696106668064) (lf 7047028805) (lf 7047028805)) (lf 141303956300009) (lf 125353251962980)) (node (node (lf 90673421238059478307651620) (lf 6493974566855176880140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14497235140) (lf 8560136028093227171896) (lf 14497235140) (lf 14497235140)) (lf 3293453) (lf 139649654702126)))) (node (node (node (node (lf 1335443) (lf 1026919679409291316) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 7674692288364302270476) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16711884953) (lf 7674737350748855124028) (lf 16711884953) (lf 16711884953)) (lf 3211553)) (node (node (lf 7600842271574581174406) (lf 16644014200) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825639465) (lf 792718200033984532) (lf 3825639465) (lf 3825639465)) (lf 108807751456828358694338600) (lf 3391845)) (node (node (lf 12684845197) (lf 140752723329050) (lf 12684845197) (lf 12684845197)) (node (lf 4228325409) (lf 1153024869035114522) (lf 4228325409) (lf 4228325409)) (lf 958547) (lf 98961147199493)) (node (node (lf 1324114368224616482) (lf 999902478013808700) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 44535523106831) (lf 8560136017098110894116) (lf 44535523106831) (lf 44535523106831)) (lf 1711436586065756268) (lf 10603937822))) (node (node (node (lf 335889) (lf 13825065036) (lf 335889) (lf 335889)) (node (lf 11879694504) (lf 5903651735997144842254) (lf 11879694504) (lf 11879694504)) (node (lf 69825364418591) (lf 1153040265150922822) (lf 69825364418591) (lf 69825364418591)) (lf 3375413)) (node (node (lf 14026940559) (lf 846753702403866636) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550600218) (lf 936838887815544852) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 109412288176133264657432618) (lf 3424627)) (node (node (lf 52231030448159) (lf 1022413883442593828) (lf 52231030448159) (lf 52231030448159)) (node (lf 8338874188302428700867) (lf 6789149504627947126816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1728691) (lf 8926494796)) (node (node (lf 7046832169) (lf 1022431477910601798) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125297806) (lf 1153035864956862502) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204310257855) (lf 98961147199532))) (node (node (node (lf 1006739467) (lf 126457662455886) (lf 1006739467) (lf 1006739467)) (node (lf 12550824099) (lf 1153009475066789902) (lf 12550824099) (lf 12550824099)) (lf 1859779) (lf 3522881)) (node (node (lf 10182836929063844724740) (lf 846754801915494414) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064504365) (lf 140749836845076) (lf 33539064504365) (lf 33539064504365)) (lf 7584194637) (lf 3539325)) (node (node (lf 122606218076303) (lf 140752723427366) (lf 122606218076303) (lf 122606218076303)) (node (lf 127007486173379) (lf 8560118000500578123808) (lf 127007486173379) (lf 127007486173379)) (lf 16712130775) (lf 15436144742)) (node (node (lf 3959808043) (lf 1152999579327774732) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 8560145030894435418160) (lf 1728595) (lf 1728595)) (lf 3514795) (lf 810743595539005486))) (node (node (node (lf 79174300680324) (lf 917594) (lf 79174300680324) (lf 79174300680324)) (node (lf 103366442524850) (lf 7010609502809062080526) (lf 103366442524850) (lf 103366442524850)) (lf 108203214782563847118798886) (lf 3211601)) (node (node (lf 12416458905) (lf 124807857881108) (lf 12416458905) (lf 12416458905)) (node (lf 34638576082975) (lf 8191075029336124031002) (lf 34638576082975) (lf 34638576082975)) (lf 7449927727) (lf 102263507337260)) (node (node (lf 12013854883) (lf 140754334122032) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1153030366995988512) (lf 1663051) (lf 1663051)) (lf 136905775325369) (lf 139646903238768)) (node (node (lf 26941189349391) (lf 7969714092754625363980) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839151175) (lf 7674728341350577111096) (lf 5839151175) (lf 5839151175)) (lf 3244303) (lf 8412553066105004310580))))) (node (node (node (node (node (lf 286731) (lf 927840487606960180) (lf 286731) (lf 286731)) (node (lf 91277957943850287122169894) (lf 1153011673955860492) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804653084887) (lf 8560226100085774745656) (lf 135804653084887) (lf 135804653084887)) (lf 3277077)) (node (node (lf 9961593105863934074890) (lf 126459138850916) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12819308711) (lf 8560145012202737745934) (lf 12819308711) (lf 12819308711)) (lf 9076870068535266394278) (lf 3211609)) (node (node (lf 50031738707987) (lf 17181728788) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325179) (lf 6936768489915630878746) (lf 17114325179) (lf 17114325179)) (lf 16040911055) (lf 126452763508780)) (node (node (lf 88253503491431971867082756) (lf 1022431476971077688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521035) (lf 8560289137286418513952) (lf 6107521035) (lf 6107521035)) (lf 1153058410315186392) (lf 837756396002181150))) (node (node (node (lf 106501) (lf 113262180548666) (lf 106501) (lf 106501)) (node (lf 62125695688749) (lf 1153029266142167052) (lf 62125695688749) (lf 62125695688749)) (node (lf 12765696389844702937114) (lf 1153040264479834172) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3227941)) (node (node (lf 3288473615) (lf 1144039658134306916) (lf 3288473615) (lf 3288473615)) (node (lf 16711622837) (lf 747685501624123412) (lf 16711622837) (lf 16711622837)) (lf 1117020816129425576) (lf 3309929)) (node (node (lf 1548449) (lf 1022418281220735008) (lf 1548449) (lf 1548449)) (node (lf 3825606689) (lf 8191291202118238208026) (lf 3825606689) (lf 3825606689)) (lf 811091) (lf 1035926879268028468)) (node (node (lf 15503581351) (lf 140754334220348) (lf 15503581351) (lf 15503581351)) (node (lf 100949364644900102929465358) (lf 1153029267752779812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2089087) (lf 10604216350))) (node (node (node (lf 1187975) (lf 15301640268) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 8559982882616152113166) (lf 1466419) (lf 1466419)) (node (lf 140202699514015) (lf 1153049061915164752) (lf 140202699514015) (lf 140202699514015)) (lf 3309881)) (node (node (lf 14027071633) (lf 1022431474018287628) (lf 14027071633) (lf 14027071633)) (node (lf 103916399648923) (lf 846773490995822612) (lf 103916399648923) (lf 103916399648923)) (lf 1958115) (lf 3449251)) (node (node (lf 4228112399) (lf 936838889090973732) (lf 4228112399) (lf 4228112399)) (node (lf 11953940559313576148996) (lf 6936768493214165762080) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8389566565) (lf 117656804606038)) (node (node (lf 15637749927) (lf 140754334384208) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434513) (lf 7674674293757002055728) (lf 62127843434513) (lf 62127843434513)) (lf 9408965512754617893054) (lf 14362001452))) (node (node (node (lf 10403029131) (lf 1035941171509903438) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 7674593210272011567118) (lf 31339638464533) (lf 31339638464533)) (lf 107598678076773038304280644) (lf 3162439)) (node (node (lf 152837887819794) (lf 1022435872199081998) (lf 152837887819794) (lf 152837887819794)) (node (lf 8389107757) (lf 140750642249748) (lf 8389107757) (lf 8389107757)) (lf 8389501005) (lf 3473791)) (node (node (lf 999903581619609754) (lf 855780692867924016) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1035945575865442438) (lf 8560136014899087638560) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16577781975) (lf 1089660)) (node (node (lf 12550758563) (lf 882782497342128140) (lf 12550758563) (lf 12550758563)) (node (lf 1728659) (lf 1153030368069730352) (lf 1728659) (lf 1728659)) (lf 3227913) (lf 113261375242286)))) (node (node (node (node (lf 1138821) (lf 98964368736308) (lf 1138821) (lf 1138821)) (node (lf 97318524477583) (lf 7674638245168773726220) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553951430) (lf 1153049060304551992) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211543)) (node (node (lf 96217938911371) (lf 15435956326) (lf 96217938911371) (lf 96217938911371)) (node (lf 104465954128038) (lf 1153030365788028942) (lf 104465954128038) (lf 104465954128038)) (lf 66527500755045) (lf 3359067)) (node (node (lf 12550627467) (lf 1022413882771505178) (lf 12550627467) (lf 12550627467)) (node (lf 12819226783) (lf 8191147086930162090010) (lf 12819226783) (lf 12819226783)) (lf 16040714415) (lf 139646903238700)) (node (node (lf 125906229436579) (lf 855787289937690684) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388872717) (lf 6936768495413189017636) (lf 44535388872717) (lf 44535388872717)) (lf 1153058409375531192) (lf 98966650126366))) (node (node (node (lf 1155205) (lf 125356808634426) (lf 1155205) (lf 1155205)) (node (lf 3288703017) (lf 1153043559793541132) (lf 3288703017) (lf 3288703017)) (node (lf 52232909938767) (lf 8560226103384309628990) (lf 52232909938767) (lf 52232909938767)) (lf 3211559)) (node (node (lf 5435957261) (lf 1022395190134030348) (lf 5435957261) (lf 5435957261)) (node (lf 136901614280857) (lf 882793492458504212) (lf 136901614280857) (lf 136901614280857)) (lf 893027) (lf 3506539)) (node (node (lf 2214846491) (lf 1022425977802244128) (lf 2214846491) (lf 2214846491)) (node (lf 1441185969645944864) (lf 1153049058291286042) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 2023651) (lf 12483354682)) (node (node (lf 3288670247) (lf 1022425980218163268) (lf 3288670247) (lf 3288670247)) (node (lf 122609573945487) (lf 6789194543922755797030) (lf 122609573945487) (lf 122609573945487)) (lf 14093884496544902529086) (lf 9150620975343705309214))) (node (node (node (lf 1253509) (lf 1015884) (lf 1253509) (lf 1253509)) (node (lf 1482931) (lf 6936696425724523053070) (lf 1482931) (lf 1482931)) (lf 139652943691934) (lf 3473723)) (node (node (lf 1812111379) (lf 140752723214348) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 972874282441244692) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1859755) (lf 3219847)) (node (node (lf 88521357615247) (lf 140754334023716) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630279) (lf 7969786161343779700768) (lf 1630279) (lf 1630279)) (lf 8121147495) (lf 117656670568534)) (node (node (lf 12416589993) (lf 5682236762817187397644) (lf 12416589993) (lf 12416589993)) (node (lf 12396716465226540187664) (lf 7010609521500759752752) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2105598) (lf 917548))) (node (node (node (lf 13624270987) (lf 14362214486) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 7674638246268285353998) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 128108474179749) (lf 3375437)) (node (node (lf 729113) (lf 124805575901204) (lf 729113) (lf 729113)) (node (lf 1564735) (lf 140751984590868) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 86870479028254)) (node (node (lf 1297054836638023696) (lf 1022431476434206768) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 7047028807) (lf 7305793446681575456800) (lf 7047028807) (lf 7047028807)) (lf 13872496543863466164312) (lf 17046757502)) (node (node (lf 26941055082509) (lf 140746883760140) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352197) (lf 1153043562209460272) (lf 14564352197) (lf 14564352197)) (lf 3195149) (lf 11677859886)))) (node (node (node (node (lf 1204359) (lf 136351522422836) (lf 1204359) (lf 1204359)) (node (lf 105015105872015) (lf 7674674273965792755724) (lf 105015105872015) (lf 105015105872015)) (node (lf 1549304248486395928) (lf 7674728343549600366652) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3162395)) (node (node (lf 6420178585566483398790) (lf 16643981424) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135252682408102) (lf 1153043559927758862) (lf 135252682408102) (lf 135252682408102)) (lf 62129454227529) (lf 3539291)) (node (node (lf 10805797005) (lf 1022431474957811738) (lf 10805797005) (lf 10805797005)) (node (lf 1144019321196232862) (lf 7010609509406131847194) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 13577312605488510795824) (lf 95666438111278)) (node (node (lf 1026919682161262724) (lf 936852083230507068) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 7674674287159932289060) (lf 1695823) (lf 1695823)) (lf 1007675) (lf 10603823134))) (node (node (node (lf 1368199) (lf 12483264570) (lf 1368199) (lf 1368199)) (node (lf 7583703081) (lf 828740400520003598) (lf 7583703081) (lf 7583703081)) (node (lf 52232909873183) (lf 1153043563551637572) (lf 52232909873183) (lf 52232909873183)) (lf 3457325)) (node (node (lf 9731956877) (lf 1022407284762116108) (lf 9731956877) (lf 9731956877)) (node (lf 33539064487963) (lf 140748226035732) (lf 33539064487963) (lf 33539064487963)) (lf 909355) (lf 3457393)) (node (node (lf 6375612447) (lf 140752723378208) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 7674584212968361459744) (lf 13356277955) (lf 13356277955)) (lf 2056371) (lf 102263507877946)) (node (node (lf 3825541157) (lf 1044959921273897028) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125297862) (lf 1153024869840420902) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141304358953183) (lf 11677319212))) (node (node (node (lf 1384601) (lf 13825163342) (lf 1384601) (lf 1384601)) (node (lf 1532083) (lf 7969714093854136991758) (lf 1532083) (lf 1532083)) (lf 811043) (lf 3375425)) (node (node (lf 115460667555987) (lf 1022407284896333838) (lf 115460667555987) (lf 115460667555987)) (node (lf 4094124085) (lf 882806686598234132) (lf 4094124085) (lf 4094124085)) (lf 1941613) (lf 3441021)) (node (node (lf 122606352326799) (lf 936839988602601510) (lf 122606352326799) (lf 122606352326799)) (node (lf 12027736550504451858498) (lf 6936804522011184791584) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7986798679) (lf 15301910628)) (node (node (lf 1400875) (lf 7010402336126691033100) (lf 1400875) (lf 1400875)) (node (lf 14027440272) (lf 8560136023695180660784) (lf 14027440272) (lf 14027440272)) (lf 3195139) (lf 8322416684))) (node (node (node (lf 9887652990688889487364) (lf 8486529212276024311894) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915996995749) (lf 7674674275065304383502) (lf 103915996995749) (lf 103915996995749)) (lf 1892455) (lf 3457359)) (node (node (lf 3825475609) (lf 103360737280020) (lf 3825475609) (lf 3825475609)) (node (lf 4228243487) (lf 6936696432321592819738) (lf 4228243487) (lf 4228243487)) (lf 7584210991) (lf 86870344990750)) (node (node (lf 2617548835) (lf 140749300326448) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 1153029267484344352) (lf 5973352521) (lf 5973352521)) (lf 141303956299993) (lf 125353252061284)) (node (node (lf 90673421238059478307651596) (lf 6789122472035066576908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1761367) (lf 1153024871048380472) (lf 1761367) (lf 1761367)) (lf 3326221) (lf 95665834033198)))) (node (node (node (node (lf 1597587) (lf 1035926878664048692) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 8560136003903971360780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 136354006220952) (lf 1153030368875036732) (lf 136354006220952) (lf 136354006220952)) (lf 3244321)) (node (node (lf 7600842271574514024582) (lf 139654620758136) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825639449) (lf 855768595756695572) (lf 3825639449) (lf 3825639449)) (lf 136904835916005) (lf 3424613)) (node (node (lf 1269901) (lf 140754333941786) (lf 1269901) (lf 1269901)) (node (lf 4228259873) (lf 7674701303260138422298) (lf 4228259873) (lf 4228259873)) (lf 958515) (lf 963869285229969460)) (node (node (lf 1324114368627277863) (lf 1022439173821022268) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 52232238784527) (lf 1153024869706203172) (lf 52232238784527) (lf 52232238784527)) (lf 14020088513050675347516) (lf 125354929586206))) (node (node (node (lf 598033) (lf 14362001484) (lf 598033) (lf 598033)) (node (lf 97318457376912) (lf 6493947546356924235790) (lf 97318457376912) (lf 97318457376912)) (node (lf 69825364353055) (lf 1153043563685855302) (lf 69825364353055) (lf 69825364353055)) (lf 3424565)) (node (node (lf 10805715085) (lf 1022420478901846028) (lf 10805715085) (lf 10805715085)) (node (lf 94905178115550791936065562) (lf 1044925280483049492) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1958125) (lf 3252619)) (node (node (lf 2080595983) (lf 1022418281489170468) (lf 2080595983) (lf 2080595983)) (node (lf 1613893) (lf 7674593220167616217120) (lf 1613893) (lf 1613893)) (lf 1126035161941164210) (lf 963883579015348302)) (node (node (lf 7046897705) (lf 1044959921408114758) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125265038) (lf 1153049059096592422) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203773386943) (lf 12080021548))) (node (node (node (lf 1812045835) (lf 13825343566) (lf 1812045835) (lf 1812045835)) (node (lf 12550824083) (lf 6789140487533087719438) (lf 12550824083) (lf 12550824083)) (lf 1859747) (lf 3547567)) (node (node (lf 1243022085866012676) (lf 1022424877082640398) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 68723570860085) (lf 882808885621522452) (lf 68723570860085) (lf 68723570860085)) (lf 7584194605) (lf 3359103)) (node (node (lf 122608365592731) (lf 140754334040102) (lf 122608365592731) (lf 122608365592731)) (node (lf 127008023109831) (lf 1153022670414479392) (lf 127008023109831) (lf 127008023109831)) (lf 2040055) (lf 1089648)) (node (node (lf 3959775267) (lf 693631310173995020) (lf 3959775267) (lf 3959775267)) (node (lf 6107619411) (lf 1153025970023153712) (lf 6107619411) (lf 6107619411)) (lf 3547567) (lf 98967723868206))) (node (node (node (lf 1171471) (lf 16643981402) (lf 1171471) (lf 1171471)) (node (lf 101167217918116) (lf 7674692289463813898254) (lf 101167217918116) (lf 101167217918116)) (lf 108203214782563297027211302) (lf 3244369)) (node (node (lf 14563942553) (lf 114355853721620) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705583) (lf 8560009910810986151962) (lf 69823216705583) (lf 69823216705583)) (lf 8523735119) (lf 117656670355500)) (node (node (lf 8338730055520019054755) (lf 846777891659677752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302231115) (lf 8191291205416773091360) (lf 5302231115) (lf 5302231115)) (lf 141303956185305) (lf 139647037456496)) (node (node (lf 26941189316623) (lf 8560009903114404757516) (lf 26941189316623) (lf 26941189316623)) (node (lf 6376054855) (lf 8560172056890246201400) (lf 6376054855) (lf 6376054855)) (lf 3260687) (lf 12080218164))))) (node (node (node (node (node (lf 548875) (lf 117659824472116) (lf 548875) (lf 548875)) (node (lf 91277957943850287122169870) (lf 7674593209172499939340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804250415303) (lf 1153035866164822072) (lf 135804250415303) (lf 135804250415303)) (lf 3293461)) (node (node (lf 9961593105864873607183) (lf 15301738596) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 16577454265) (lf 1153025967741452302) (lf 16577454265) (lf 16577454265)) (lf 9076870067985174806694) (lf 3227993)) (node (node (lf 10404368998033136959498) (lf 17181925396) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015911243935) (lf 7010555466210603302938) (lf 105015911243935) (lf 105015911243935)) (lf 16040911023) (lf 8926396460)) (node (node (lf 88255274378863047984037892) (lf 1130517868027969592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198019) (lf 1153043561135718432) (lf 13893198019) (lf 13893198019)) (lf 1153058410315186360) (lf 10603560990))) (node (node (node (lf 172037) (lf 117660227125306) (lf 172037) (lf 172037)) (node (lf 3288719401) (lf 8560226075896518934540) (lf 3288719401) (lf 3288719401)) (node (lf 12765696388194831515674) (lf 1153043563014766652) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260709)) (node (node (lf 5435957263) (lf 9372063007504822370404) (lf 5435957263) (lf 5435957263)) (node (lf 16711622825) (lf 792721498568917012) (lf 16711622825) (lf 16711622825)) (lf 136355080093864) (lf 3359083)) (node (node (lf 1548429) (lf 846764697520144416) (lf 1548429) (lf 1548429)) (node (lf 11806195463340117327904) (lf 1153035864151556122) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 811059) (lf 98964972896308)) (node (node (lf 8486285992611741450374) (lf 1022424880303865918) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644899552838074382) (lf 8560226089090658467876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826975227999) (lf 139648580960286))) (node (node (node (lf 1253511) (lf 15435874380) (lf 1253511) (lf 1253511)) (node (lf 3959857203) (lf 1153006176531857422) (lf 3959857203) (lf 3959857203)) (node (lf 139652943757518) (lf 1153043564893814872) (lf 139652943757518) (lf 139652943757518)) (lf 3359035)) (node (node (lf 14027202705) (lf 1022435872064864268) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276699) (lf 855780690384781332) (lf 105015911276699) (lf 105015911276699)) (lf 1958091) (lf 3473785)) (node (node (lf 6375596047) (lf 1022431475628900388) (lf 6375596047) (lf 6375596047)) (node (lf 11953940561512800755716) (lf 7010555469509138186272) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8389566517) (lf 14362386518)) (node (node (lf 11879653541) (lf 140754334498910) (lf 11879653541) (lf 11879653541)) (node (lf 62127843418185) (lf 8191183127821809025072) (lf 62127843418185) (lf 62127843418185)) (lf 17249059064) (lf 117655261069356))) (node (node (node (lf 11476770955) (lf 14362034262) (lf 11476770955) (lf 11476770955)) (node (lf 33538661720085) (lf 1153012773601722382) (lf 33538661720085) (lf 33538661720085)) (lf 107598678076773038304280612) (lf 3211591)) (node (node (lf 204821) (lf 1044959917650018318) (lf 204821) (lf 204821)) (node (lf 68723570810925) (lf 140750776483860) (lf 68723570810925) (lf 68723570810925)) (lf 8389500973) (lf 3506559)) (node (node (lf 999903581619609742) (lf 1022424879364341808) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 4899528773) (lf 1153024869437767712) (lf 4899528773) (lf 4899528773)) (lf 2023655) (lf 1106044)) (node (node (lf 12550758539) (lf 891789696731086860) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 8560226095687728234544) (lf 14430134467) (lf 14430134467)) (lf 3260681) (lf 117659421818926)))) (node (node (node (node (lf 1204357) (lf 125356405981236) (lf 1204357) (lf 1204357)) (node (lf 105015240155279) (lf 8560081960708442816524) (lf 105015240155279) (lf 105015240155279)) (node (lf 1777753) (lf 7674701321951836094524) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 113810124955787) (lf 136354877866086) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974287270054) (lf 8560226076996030562318) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 66528037642343) (lf 3391835)) (node (node (lf 102815008776339) (lf 846761398985261082) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325167) (lf 1153018271965249562) (lf 17114325167) (lf 17114325167)) (lf 62129454063665) (lf 837765197128482862)) (node (node (lf 810740302977712260) (lf 882808887701962812) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12249124497688531386436) (lf 7674638258362913259556) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1024123) (lf 102265185058846))) (node (node (node (lf 1351813) (lf 126456320278586) (lf 1351813) (lf 1351813)) (node (lf 62125695672361) (lf 1153049057351761932) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825364451415) (lf 1153035866567475262) (lf 69825364451415) (lf 69825364451415)) (lf 3309863)) (node (node (lf 3288604689) (lf 124803965157388) (lf 3288604689) (lf 3288604689)) (node (lf 1116994424494424216) (lf 936836688792256532) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 893003) (lf 3285391)) (node (node (lf 18144022454287) (lf 1022431475360464928) (lf 18144022454287) (lf 18144022454287)) (node (lf 1441184869865881632) (lf 6789140497428692369440) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 2023635) (lf 1026922978548154426)) (node (node (lf 3825541159) (lf 1022431477776384068) (lf 3825541159) (lf 3825541159)) (node (lf 122609439695047) (lf 8560081975002093977638) (lf 122609439695047) (lf 122609439695047)) (lf 14093884496544902398014) (lf 1144001175227334686))) (node (node (node (lf 1384581) (lf 17046683724) (lf 1384581) (lf 1384581)) (node (lf 12550840499) (lf 7010483402019495477262) (lf 12550840499) (lf 12550840499)) (lf 827491) (lf 3506491)) (node (node (lf 221203) (lf 140754333827084) (lf 221203) (lf 221203)) (node (lf 9224218816401005428890) (lf 1044931877552914452) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2056395) (lf 3375485)) (node (node (lf 105014166282395) (lf 1022413883576811558) (lf 105014166282395) (lf 105014166282395)) (node (lf 56630687899719) (lf 8191147090228696973344) (lf 56630687899719) (lf 56630687899719)) (lf 8121147479) (lf 117656670666838)) (node (node (lf 15637815465) (lf 5903597691702104670220) (lf 15637815465) (lf 15637815465)) (node (lf 12396716465226405969936) (lf 7231970450385677025328) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 17249059064) (lf 16643981356))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025196665124454420) (lf 8191147080333092323342) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1062977070778040516) (lf 3457357)) (node (node (lf 2214797333) (lf 124805710135316) (lf 2214797333) (lf 2214797333)) (node (lf 4228341807) (lf 140752387293204) (lf 4228341807) (lf 4228341807)) (lf 7584211047) (lf 10603446277)) (node (node (lf 10805829785) (lf 936845487771353136) (lf 10805829785) (lf 10805829785)) (node (lf 5436416069) (lf 7674728328156437577760) (lf 5436416069) (lf 5436416069)) (lf 13872496543863466164280) (lf 1035953267547095140)) (node (node (lf 33538393350157) (lf 1153006176397639692) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728709) (lf 1153049059767681072) (lf 1728709) (lf 1728709)) (lf 3244301) (lf 136351119769646)))) (node (node (node (node (lf 1204363) (lf 12080611380) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 8560117989505461846028) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711885015) (lf 8560172059089269456956) (lf 16711885015) (lf 16711885015)) (lf 3408159)) (node (node (lf 7600770206283894702214) (lf 1015920) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135252682358950) (lf 1153049057485979662) (lf 135252682358950) (lf 135252682358950)) (lf 66528037642313) (lf 3318163)) (node (node (lf 12684894363) (lf 1022439171539320858) (lf 12684894363) (lf 12684894363)) (node (lf 4228358193) (lf 7674692296060883664922) (lf 4228358193) (lf 4228358193)) (lf 974965) (lf 1144009971790233646)) (node (node (lf 1368103) (lf 1022431477239513148) (lf 1368103) (lf 1368103)) (node (lf 44535523139599) (lf 8560118002699601379364) (lf 44535523139599) (lf 44535523139599)) (lf 2089211) (lf 113260301500446))) (node (node (node (lf 1630343) (lf 139650460008506) (lf 1630343) (lf 1630343)) (node (lf 7583703057) (lf 1044913185855012878) (lf 7583703057) (lf 7583703057)) (node (lf 69825364451359) (lf 8191291226307494019142) (lf 69825364451359) (lf 69825364451359)) (lf 3408175)) (node (node (lf 10805715087) (lf 1022408384273760268) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124558541550665770) (lf 828752495148040212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 811051) (lf 3482023)) (node (node (lf 34636831121423) (lf 140754333990944) (lf 34636831121423) (lf 34636831121423)) (node (lf 13624729795) (lf 8560027928508030550048) (lf 13624729795) (lf 13624729795)) (lf 1859795) (lf 1089612)) (node (node (lf 7046766629) (lf 140752723673156) (lf 7046766629) (lf 7046766629)) (node (lf 8191291231262545068174) (lf 7674701309857208188966) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 141304358887647) (lf 95665833492524))) (node (node (node (lf 756688309946728580) (lf 113258019897422) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1466531) (lf 8191075022739054264334) (lf 1466531) (lf 1466531)) (lf 1876195) (lf 3408193)) (node (node (lf 10182836929063844724740) (lf 1022408384407977998) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4094124077) (lf 936849882931986452) (lf 4094124077) (lf 4094124077)) (lf 7584194661) (lf 3473789)) (node (node (lf 122608365609119) (lf 1022431475763118118) (lf 122608365609119) (lf 122608365609119)) (node (lf 12027736550504854511682) (lf 7231952427191074488352) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 17114800375) (lf 15301927012)) (node (node (lf 3154485291) (lf 7674485122781442850828) (lf 3154485291) (lf 3154485291)) (node (lf 14027440272) (lf 1153024870511509552) (lf 14027440272) (lf 14027440272)) (lf 3260675) (lf 139646433361964))) (node (node (node (lf 9887797105876965343236) (lf 15301640282) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447589) (lf 8560117990604973473806) (lf 103916265447589) (lf 103916265447589)) (lf 57731273252903) (lf 3490127)) (node (node (lf 5972959257) (lf 124807186710548) (lf 5972959257) (lf 5972959257)) (node (lf 8523341871) (lf 7010483408616565243930) (lf 8523341871) (lf 8523341871)) (lf 8523735143) (lf 86870345089054)) (node (node (lf 11208532131) (lf 140752723509296) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 7969885240535582031904) (lf 7047094345) (lf 7047094345)) (lf 141303956299961) (lf 1144039658604183652)) (node (node (lf 1433647) (lf 7231844329804901122060) (lf 1433647) (lf 1433647)) (node (lf 6376071255) (lf 8560145035292481929272) (lf 6376071255) (lf 6376071255)) (lf 3162383) (lf 1144009971320356910)))) (node (node (node (node (lf 1597603) (lf 1144013269855240244) (lf 1597603) (lf 1597603)) (node (lf 8781505959233624260750) (lf 1153024868095590412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232909840411) (lf 8191291220809935880252) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 1187857) (lf 17046683772) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 882790193923571732) (lf 8120639541) (lf 8120639541)) (lf 136904835899561) (lf 3457381)) (node (node (lf 1548443) (lf 1022407286104293408) (lf 1548443) (lf 1548443)) (node (lf 4094107697) (lf 8560145018799807512602) (lf 4094107697) (lf 4094107697)) (lf 974947) (lf 12080685108)) (node (node (lf 11745435815) (lf 1044938474623098940) (lf 11745435815) (lf 11745435815)) (node (lf 52232104501263) (lf 7674701308757696561188) (lf 52232104501263) (lf 52232104501263)) (lf 1711436586065756220) (lf 126454441230366))) (node (node (node (lf 598041) (lf 737356) (lf 598041) (lf 598041)) (node (lf 11879694480) (lf 7010456380421731205134) (lf 11879694480) (lf 11879694480)) (node (lf 140202699579599) (lf 1153049061244076102) (lf 140202699579599) (lf 140202699579599)) (lf 3473717)) (node (node (lf 11879456909) (lf 1022421578413490188) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124557991190806554) (lf 140748494503956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1941731) (lf 3375481)) (node (node (lf 4228112411) (lf 846766896543399972) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 8560036935707285307424) (lf 55530505150531) (lf 55530505150531)) (lf 8389599349) (lf 113258758094926)) (node (node (lf 11342766245) (lf 1022439175163199568) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092016033906830) (lf 6936804530807277813808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445881521099734106334) (lf 12482723884))) (node (node (node (lf 5033271307) (lf 136353267253326) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 7674584203072756809742) (lf 1482805) (lf 1482805)) (lf 1876069) (lf 3195205)) (node (node (lf 1243022086067363844) (lf 1022425976594284558) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 68723570860077) (lf 936852081955274772) (lf 68723570860077) (lf 68723570860077)) (lf 8389501029) (lf 3383707)) (node (node (lf 122608365592719) (lf 1022418282294476848) (lf 122608365592719) (lf 122608365592719)) (node (lf 963883583311200390) (lf 7010609512704666730528) (lf 963883583311200390) (lf 963883583311200390)) (lf 17114783975) (lf 1106032)) (node (node (lf 3959775243) (lf 720652908340871180) (lf 3959775243) (lf 3959775243)) (node (lf 6107586579) (lf 7674728336952530599984) (lf 6107586579) (lf 6107586579)) (lf 3383707) (lf 102266258800686))) (node (node (node (lf 43433863667727) (lf 1015898) (lf 43433863667727) (lf 43433863667727)) (node (lf 103366241173668) (lf 8560136005003482988558) (lf 103366241173668) (lf 103366241173668)) (lf 135805324288199) (lf 3260753)) (node (node (lf 14564139161) (lf 124808529051668) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705567) (lf 1153009475872096282) (lf 69823216705567) (lf 69823216705567)) (lf 8523735087) (lf 1089580)) (node (node (lf 1351717) (lf 1022420481854636088) (lf 1351717) (lf 1351717)) (node (lf 5167996995) (lf 8560226086891635212320) (lf 5167996995) (lf 5167996995)) (lf 141303956185273) (lf 136348368339064)) (node (node (lf 34637904994319) (lf 1153009474932572172) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038939215151174) (lf 1153029269094957112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178773) (lf 1026919677798481972))))))
set_option maxRecDepth 524288 in
private def p19372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16fe2cb85be8b8b165c2e24b418b2e312a0c8c02f03210b462cc82d082fb11740be433b88b60cea04cc03301310276019809c890f1164243409b8066026a04ac0330129025e019809680f700b403d447188ae11c2242c4590909120e22c8482831f00bc0c74193805e064a0cac02f03290d2e018834a8593166416442cb8b320b2a166c59905990b3e2cc82ce85cf163c173447388ae11ca415c58f1055220e2c788828d4f00d43534b0380622de2502c1ef03d628122e9c5d300150f361b483cc80db01b426940d78086035c30085e294cf2c0c5a0812f14cd1fd65de850f17751f5654b812f16591ede3ea822b04621eda3eac7f504461f5219cc36308b60ce429e4d278a7a035469343e9899a079c0f2853d07ce0fa40104d27899a132c0398ca89a4b2d9c5fa832517ad11ee27b847a9057164c2ca882a99a3138c0c181f2997b09541818cbc9107164c2c888829817302c1928b8685530aa46684d238ab6105c2c44d218712023c0394cd1854e015a323c58f19a116b62c785ac8bbf177c3234c8b8a8a137c2cec58f0b3918fe31f86358d6e18d22cfc58f0b3d317e0ed8c5e8b5b167464585ac8ceb1adc33a470f85ee0bcc3874d1f885e16aa68ec02d001e0034089812899a333443234d1b8db617741944cb78b1e32dc2ce4633830618ca68cc02f049e0ba413f469f84d61a7c35b863e8c67152422784e30446075c170846703e61a7436286329a2f18e43264d15805e344e12682a504f934460d5895899fb33f40214d0f8412083c1684d0d98da1952685c6b70d3d19f64e289b9071a233a23cc4f708f1179635e85e500850f361e6867d008534262a284df089e09f413d817f05a6119c2ce8d078d3a1b1436a45f78bee1b2c30c816c9a0b082c0d34d038806059a341c6830c171b2c3054c8981f632222f3c5e7008518760b6861d0c1d340634286018d9a180267fc04300ea33f62f685e299f7262c4bd8cf9864a24da67bc0cb01c533d667a8863085a21ca67ac42f0866214a679c88119e3215421c886699df00d414b46bb8d8a1aec2954ced8d9617da343c16d0d0e187635e861c8cf719ec2f6c6cd0bd9322606180568ff70b8c16c87fa8eaf1d543ab80568bcf179c06c86af0c091a260218c890d1119f62f286bd0cf9189635e862499d702ec02b4cb181fe015a328c2bb0ca210a232ec5970a1632c2328c6510cba1a52674c5970abe140c2e04699818605ca340c6c50d01191627983c3097619141d046778d3219da673c65d0ca11a8e35b86a28dbb088c10345ad8dba191c2c885ad0a460ada672cc6d0d9d168e2ca82f10206338415c84b90b45338e06383d899c30bc4629447d88a211f266fc55109ee16aa66ec0b9012d336e0e682ae99b30b94111832c8c2b1b2c30a46a99912010a338c1cb094d191635486d30ce118c634b86448bbf177c3184cd789e216aa355c6ab097533562b085be8da3163c2a985ae8bb317643684cd38786145264bc255192d32762c9838109ca3272668c5df0d9e1672667c1e109a533362cc81e10612142c2e2853105a1332e04983ba8d1b1b7c34645b18b2216c2664c35d1899331e27e85b08caf1b443698656998b0f842044cc383ce04446554cc1821232ae1818599195532fe2cc825506060b2a11fc3e307ca008211dc23f00a608ea65ec569052d32ee1c48387004132e62c8859b196f325465ac5910aa213dc2d64cb388b214141ae8565090d32c618485c098d70c3c2e046a788b211740d346938bbe1a9c25d45db8bb61a4a32dc4e508661644635859b0d9e177c34686dd0cb531ae219838309fa164428b851b0b5631ac2104caf8da61a3a635cc6b0d1d32b61188512995709541684ca988b611740104ca78aa610e42d5466f8d6e19ba652c3c10775328e2898ca18da21b4c3594c9f87c2102a64ec6e10bb21a3c36e85df0d9e166c28d8420993716442d64c9984621452647c2550b320c0c0f08c8e992f15a41484c9599161b7262bcc57097511f61a8847c992702fc1204c9189761a4435b86aa8b5716442d5466d88420e4434686df0cd9323e08482d0991b1a34645c6df0d9d18e635b863899131abc2f34c878c021b3430d4c85849e0b22641c24d052131362b38c4c99031004202853c98ff31fc5a181bd16a131fe0dc81bb16b531f60bb819096f3115c22d834a96db31f45b9836f16fd0ebe1d78b7906ce2dca1d7c36d06e62db219bc3af066e0d7a63ec37706e62dba000c00700020d0a63dc0350386015a63cc3a907ad31de01b805698eb2e24639c50f170131c622c85970abe14f2311c6cd0c45199607d81728c971b2c332414b85f601fc0a545a38a52109a256c4ad0b461b3c2ef86470d720adc25b852a895b12b4258852b056e1aec362864a98df14341df4c6d8dbe191a635c5d90dc105960b2820f02c511be22b846e98d315a429e465b8b2213f41c185ab0a4210822eec5dd0cb5319e2d084b1056d0b9e2a384e705ce1672632c59904aa0b22631c5910b5e16c428b84ab0b39317615c851d18b9318637086498da6192262fc247056d317615d84b10b39316e2c8868d0d1e177c2ec86cf0dc2166c25585aa8cf317dc365867898b312ec3708c578da61aa262ac543053e15c2629c59302060aea628c6df0db9313e27382e50b41313622c8507034a121a625c5630b89312602880550485) (ReplayFast.packedGroup 6 0xca2719c5970ac638c6126853c9c5f076415b4e279c4e1b9234dc69b0d651b0624984670ade1a6c3604e2d81fa38ae06281729c53314464d4e278d2e144a712c52f0b15388e2ae82a5190538862a382dd0b39387e1e883d901760efa704c5790a79359e13281848bd3128c6b384a886870d9c19980d91c120d0a0ccc60b0bd203840cc812b03ee025270ec0a9004a032c2f343bd8cbe184a1dbc3b70779386e28185c49c330d0c2fac6530be9385e2538e1580aa1072709c5630622170a708c0510839366602a8d989c1f1ae411d4e0d846201d2705c5630ce5382632986089c0f160c2534ca389b2328a702c0c707ad380e26c854705c61672700c5670a0e06942424295836a00a407586a8851b0a54298828c9bff07442c184a89bfb03cc06583f901c9156620e85590a790fb61f6853c9bbb039c6ee40c181820f626fdc0b51b9d37e606083d69bef03646fac6030bf50346068853c9bdf05e40c945f388da12a201fc03f007a01040c286290c0e17cc001c0db000601d2002c03f007a00140048dee9be7032c06c4df180a6128a6f7c0751b3a03626f6c3ab1bd702ec1ea4de9819a03626f3ccf70c1a379630080d88c43066c2f486209bc718a43034de18bda17e26efc0db1b52038a042c05b010937760a380cb010636fe6df85fa9bb7018c05a80969bb314e429682929baf318415b4dd5838e064a651cca30b35374e2ae828e9ba3030c332460f826203a46e180cf0bf6183c0714dcf80c601ea6e6c42f1aa5372e11f83f29b9310bc43b4dc78a460ada6e2c0a501462d2a6e1c0610105370605880a7149536fe30780e09b7b009c0158029157106760d6819c9b77159c2434db982ea066a6dbc1cd047136d606a80209b67076c10346e38d161b8a6d8c175030936be10780b904711ee617282d905c61ee26d6c59904aa31a26cbc2551b2d026e05b809a9b57036c6d4c6010c19293e09e8a4e9b4f18f41364da584aa0a425ddc1e11775368e0db86a89b4309541828d7f1b010b2e16582cd0a6213242e04d9f84aa0c141654d9d8be218126cdc24705aa0ae26ccc0510481365e1808d9583c20b426c9c813110e060c3e64d918a9616ba6b8c55d1ae1363e12a83011add36360d282969b1713942d04d6f83c235bc6974d8985d2361e1528d7689571b9c36c85b10b5e12ac28b859a9b0b24d429e4d83889214246c0c563060a17026bfc4c905a11af616c86bc8d2b095429e42bf8d2a176c67386e7057d35f6282856506ba120a6bdc1830a92119a15fc2ff0b6216bc25a8523057d35e616e86b49aef093413d46b98ac6142c35c4d758a9a1aea6b9c257034d35c6152858897770ba45dd4d6585d235926b7c11f05a135b627288489ad7155c2e14d6980c600826b3c559090d34a62728d289acb093c1654d6380fe1404103452b8a561b3a6b0c5e50bf5357e25c84289abb01441ec4d5b849e09ea6acc2d703b20aea6abc0fd083935561788d3c9aa7152c29f8c5a9aa3137c2a2859a83cf07940f3823e9a9f157c28185be9a9b139c172859c98b7316c21084af0966166c64a85aa9a97314421084b30b553526244834d0905351e64a859c9a8b05e40c74d43817608726a0c24705ba34f269fc33506bd34f62ce8ce5057134ee0e284a89a7332bc2104d378686194c0214d3580d60252699c0ff083934c617482ce9a5f07841644d2d9a521092695c06b013934a6646859c9a1f17542fc4c4b80d6312a684c06b012d34162858cdd8aae16fa5dec50b17793356272859a998f14fc653c4e518ce32342cd4c898cea1a42642c509177931ae201841c98cf0f7462fc381084131760998a5a989f0e0c21046df83b60afa369c1cf094d1a062ab86738a1216fa1ffc6730d020ffa366c0b901350ede26383b68d970cd41b146c58b1e3422328c5950ca119161be86448cdb164c33644ad8b1e12b2361c58f18cd1af62c78c5c88f7114423d46b98b2e31aa35bc5991a1d1ad62ca8c5e88f3114423c46af806a3412356c1cd19111aae2c78c4e8d4b02fc12142bb8b2a0aea232c44f08c9061e0148186831300a40c44185805206121a1c02b06850d16015834480eb009403a4077804a01da03cc02500f1036e01380da81bf009c06f434780560d1a0c5c0290315037601380dc81b3009c06c45af8b2216ba34dc6d30d3514ae36f852a80171abc00546618d5e1982313c6af0c4d17c635785f08bfb1abc2fe467f8d5e19fa334c6af0cd1183e35e860e8c071af4301469d8d6e1aaa34bc6b70d691a2e36286c28c7b1b1431e46638d8a1a72329c6530cc519ae329868a8cbf194c335462f8d2e1a92315c6970c5d18a634b86288bab1b342ea45eb8d9a197a2e9c6cb0ba517a6365862a8a571ae429544bb8d5a12ea021c5eb0085178e2f480428bc3178c02145d78bc2010a005c5d7001517562ea800a8d1f10dc17f8103057214a42c882bb0972148c25a85b30dc21b4c347842898fb164466342b78b2a0ada15fc595057d0ae62ca82b8857b165415e459b8b1e166a2d0c58f0b4116ce2c885b2884b164c21244298b2610a2210c5930841108e2c98422884f164c2134467889e119a625c03319b92ef62cb8cd489fb13f46534bbb8b32321219bc037066d2de60df8c7c834f00d40d34363806e0d8a1b0c03706c10d7e01b835e86cb00dc1b245c38b2e170a2e0c5970b81)) (q (ReplayFast.packedGroup 6 0x34408947898f220b5c3c44f17969e05045794f1589d21a726cac14714a1334e2798cd28d830c246ca44d789ae1b02364c5dd0d9138ee27a85129a5f0c04697469b89ae122c71d869b1af53c4e0e782429b1b159c6c648a3891e228a788c019012d3c3e08482cc9e1b31942648b4083eb13740fa4f0b8172090a368c2f908761b42665c50d19953c260f0830705a134e668f83dd085e34e43704f07995a1a4c3584f059a161a5c23381eb0a253c0e0d285671c020a3c24482990add3c0624485129c4f08ac7134eff89263b4627a8ed09caf07442544e2789e2135c72b84931c4d3bf6170822303ae334276dcd8109923b6a77dc437020616c42d784b5096614843284d2d870234b277ccd47193538be7108ce51af10b6e12382db1c5d156622c855898b3164462c4071899e01c2758c0e91d61104e0798412833706c40cd4e8381de3a0a1f4c59907d10ce601b83388c8b136c322466d870219b22fac36f0be93b4e26c8ed29da313647684dbf827a36fa30ec0cf0c3917ae1b585ea9ccf033c7334ea380c23a8a6e5c0e91b9538760748e1c9c0f07447034eed81da3bb2770c0f11dc118ae078862a9def115c7184e73835639ca77ac0ef01b1359e0da8d669ddf02fc77745f3839617ca6d8c1ab1b613a260ad8e88810b02840424ef3838e06426e2c0a71b8937060598dc09adb13646b6447b8aa211ea67bc0e719ed11e62a884788d5f07043574e598622396270dc55f1c352de60178b789de31434049821e98b3114462c8cb480e3034403881129c6b0b541158e349a370b8c1158d1b1c053b6e1828c6484a7094c76d4e3585de38d474a416f82e205bc02b4cb1839a32c2777c1c7048517d6056838d068e17d403c4eed87f2033c0724eeb88de0642774c1b108c605d40c3421783c6085c0364ee781760eb4772c15b1a113b8e28683b89d4b00ac2f24679817234d21dfc0a100b60e747528679079500fe26484d1077d0016002803e9dc3099406f4edf825e257a269c07100de134a76ec0c507b13b6e1288020803f007c0c84deb875a37aa1c7c4e507020e3a76cc50b0626170276bc10d021632a276ac37d071d3b4e1188d4d1943328428a4ed18456144a750c52f0b1136fe75080cf1b7d081e27a82069d9f0c0c6b24ecd893a380273ac7970886214a697c2551a5d37ce0658e7486bf039c6f940d386be37a41b140d181a60342765c05b014201da733c025016203a40968e670bad38661d981551bb53796354861f8c3e05b26e5c12d02d91a1602e80ad19fa3b1200dc38d1c323b1200bc09f0bcd003e00b8015001e006c6e543bd877a0d522f5c3330bd637f2209c4131bca1a12728ce5102d93b2607f8eac8bd718342f583449d8f03f47634de78196039c1fa8de69d8f02dc0aa81729d8b02b41c680769d87017403b4ec181de04d47584ebf8ac210fc74b461d81d204b430e80e29d7b074402b4eb99d7229a275dc0fd1d7302dc0b94eb781fa05ca73ac0e71ce93ad60a881729d67016c05080829ceb03642ff860b1ce93ac60658e82850f0a1c141853c9d5f072c63b4ead83a20aba755c60301bd3aa6007801500ad3a9e006801300ad37a6282848480d303bc6f4406780ce01a4269434b88da0d2a752c39d0272020a0dfc1bf1c9d3a8e09e81fd01013a8609e8dc28bcf009c2f34e9f804e03cc1ba85e69d3b056469a4e9b87c2103274cc0c704853a5e28485c49d2b0b5417786b49d2714fc2ce4c85887e3212315c0cd04ca036a0cdc36d08ee178c315819a9d2300a407683791b453a3e0668d0181e6036468084109d1b0ecc1af4e8b835605d40c44e8987663422743c3e1082e0fca742c0e7019605046f34e8382da321c06c4e81876634fa73fc02b06e21aa24afc061010124f649e8963064a25fa49ec3210646257a307c0a30c1d23ce01a8dd891db23b449e897f04ce23ca73ec0a311c539ee287892e9cf3098c07880da9cef039c73ac0cb01c13446296853902a60a5a4acc959136a0dbc4e04939927234444a4400980120612739c2671b6139c630280d8812b02d403180949cdf02a4736c05d00e9375622b845d1ba939ae0aa821e91db39ac47b826111d939ae1318265128124e60db81b1127125661bb8373135d253e05480b11189000e2f285e10bde180400148ef898a132c1da88ef120123fe47f8973035a256247fc1bb0362253a47dc61101c523be22c890311fe23c4477850f11f621961cc847710c939a60298051055d1a0e07186830821399e30580e08327115c22e81929ccb3994442849311193996246848f110d398e231892a881714b429b845908b6102c20483a906c13986296853908b211740d3830f0521397e22c845b08060d8a72ec299065133c624589c889c3115c22c80490945064e0e481928727169467a8cf086ff24d44c4832512ed0cfe270833f06fe0e4a72dc45708b201542514e598a1211145a04e5789e2152c64d4e55885e209a344c6890821394e538832514f1394630d860101b5393e0bb818e8593096c0f282c89c9b0c145a04e4b88b21594724c3e10a7934a66948c669c8f351c2d54a4d828a2932646cc8d084d39162cd8c8d189d390e6a68ca11959390636b86970a21347e2a98d1e9c7f157434a4e3d892615b234ac5990d2938ee24584ef195938e664d84b5056d32b626e8cac9c6f040c6cd4e359a1a) (q (ReplayFast.packedGroup 6 0x147444d842389b2167220fc6b911390fa61238e3885ef080c41982f11cb21e8a12dc1cb0321079612d81e505a1080e2118d9704060c0c44d87ef07d2227427f85910b621f3c0eb842305ee139c2e58b2113560ba42d9881505ce1b5c43e841f0d390fa61018f35040621f42c9830b0fde0fa43e7822303ae0bdc40a8637053239a472c8db710be259419486591e52137444a463784060c2c3f787cf0446075c17b82551cb2158c42f828f0a02065c10286370bb20b9c44d45b18406108c65f43e998fa1f3a101c42305ee1f3c6cb87ef040605ac1f483051aca195a1f4c7cf0fde0bdc44e86551135080e44787cf0846365c3f781d704aa1e8c17b87630ec2226c1728203102a0ba469883e91b3e21bc44e85cb09fe1b4458d86e5025e18e436e42038f9e0b9427384231b2e1fbc11181d70f460bdc2a382e70dae1b6c31a86390bba07cc194829904ca080c44e84ff0b6204e436e420384aa0c142b1828f032e080c0978a9c8caf226c40a85470cad195627f8cd90cae195428b8e28911f1f3c2118d970fde088c17b823b168e0c142e78b52884721f417b87cf0846227444788950ba208c47078bdc9a8f3ecc2b08fa894f729ec0988b5e98fb0b9444d488f88460c1444e46ab82622a02211c423086e04243d1442382020bdc3e7889b08461aaa2d9c7cf1136139c17b82d305d220542a385b19a8e31f42d885af19be217c27f8553111e1fbc664886e88471a346288425084612cc29085b29f0f314434683dd085e3e1c68f46ab8d9e1aaa17bc2f70fde365c08487a305f222742e88fae88fb13e423e42f78ec60bd43d1876105ee22742b1810f04aa0bb408482d103ce1a5262dc42f0aa6316a7dac1c505193ebe17a8fae9f6710ac21a8e9710bd3ec60ec82d7056d3ebe35c87ee9f5b00bc13e478384621e0a36fca7902622d72310c1750c4236c230bc3dd020610a20a5c1030706052c30b8caf0c9210a429486de8caf353432b8cd89f230b4c6974f7f8b2a3dfa6a5cf910d9d31863468d4a8dc7152c7be86e318c1325664a85b09b8f16c42d784b51b8d3eae0ed8f289f5310c44374fa7816237927d2c6270c851eb624587ac9f4713c42d84fa18862319a7cfc2d91e46339474947918dae1a5c76843b586c60ed2269c4d30f213e7606182429f3736741af4f9980d6044a7cbc13115293e5622286809f2708c46694cd78aa6335a7b6c3111ed93e466288f528103016c0404bf9863a2fe206bc0f3019a035a166c1e102120b327c7c431194d356e1748d5a9f1b0f742168c4e871f0dcc1c74f8b86e20dd41c74f7b8d2e1932347c0cb0bcd0bfe17f868e9d47115c7bd4e2785ee389a6bdc0a51d45043e266810e89c7138c6bd4f8981de179a241c55f090531be0498c6e9bbf032c6ef4f8583b60ada669c4db19a53cae2b28f849a0f341c2cd4e6b82ae39aa341c0ed0d053bee2728f2a9c7b16540ec84dd0d3931862a08e3c8d1f1a3c6308efa9f0f12cc2144f8586ba10323cfc48f0f3d191e32382b69f0713642cd452b889e14ac6a84f8186b20cea6d3cda70da935261be85111a920e827bfc1db1eed3c561be8f149efb152c66b4f7b88b212844e44f318ace3cc27bcc07d043d3dde280837d0d253ca61c18f289eeb158c2e1c5c10b863dce28484489e3f114478f4f71885e1e62164cd2f0592069a442c49311093dbe123852b1c413db62b18f609ed7134c0944f69816e025a7b3c84d10c20f0c44b4f659eca1ff212cc1790a79095e12b82589ecb204c1e188029ec709d429e4f618ba2170a6d5c6391b553d7e017827e9ea70bdc7a94f5d968e04c45354f5b861a05a215fc103086e0afc2114f598876219a7abcf410f9a088c3f64f559e9e1fe417188349933137464c4f5389fe326a7a8c43b0f353be627884d91df13d367a68f51087a10dc42a4f51910210d44314f4f85b20b5440b4cf999f2205c17087d099f30b8c17287bc931733e44c54f4d8f4e1e6c21987969d9f04247674ccf8b2e142c6674d1b853e346a7a5c5630b813d26613814715013d1e2dc82d09c6f0bc471b4e759cea1e5c21f87989ceb04ac2228e749e8b0e0c08182f1086a19427a1c31116813d06118822b0f693cfe0b085b902c5038606580e701c11b262228e96865f1b241974467853e119a241c503090538ee1158e3a9aeb15842858d749e7b08ac79e4e35853e38d26bac4431ae93cf627a85149e7700c4017847288cf0b842334f3586163cd279cc42b1e353cde2858d7586261712088c4511ae9043e2968255060632ac0888cef021e32a21f4c56907d13cd60848d649e6731b425b4f318a0a120a25bc4b70a4e0ada33dc3770cf53cbe2ae82a50b1519ee056867b00ed34c61278d30859b0c1c1664f2d8a62162a795c37d0d393ca6280869c9ac3370c07a8d609e4f00d401b84869ca308ac27a8f231b6604bc196439187020e426d5c2f51ac519ee33d83ca81c336ac0704e4d819a03bc7284c87990e05b22a6c48f0a9a15ba6bfc255060a35fc7264f0d860a3c326b0c3771ac11aee22886ba9dab0f0c76a4f25861a3632791c2ef03b60aea790c45109f21a7278fc4f90d25096612c80208d3f0c7c1928b6489af14341da446789ba060c24984d708ce148c34f4f1d85de2f3235dc5550d751216281855f09093c6e285830f16813c661dd837b0d39007600e81128f23) (ReplayFast.packedGroup 6 0x237622b84591cc9230622c845b06c50676460819d13622602460c8c1135e06744c080f10196244406d88dd016617a44b34911833a260422b845d04be26ca46ec0cb135e06744c080f1004e116422d85ff0c0a182c3548369135a0d8c1fa80e48d4f070410686a6918306744c080f10a72265c48880cd1182097c13e80db04f217fc4b38ced1256237422b8d7b16f2254a495c19d0a72230413e827912ce260422b845d01760c9418c892b134e054c0b98055032123060ce8981118224ac4a488c11256265c488819d1302264446e80611285264618d89b7134d250e460892b132e2444066819d130203c44da80db0bfe33b4051812f01060e5470248c1833a17a45038943132e2444066819d130203c44da80db0c0a17c44b38991118207b44e0499192ce06744c081211321281e22b845d0329264618f8990938301740558074936b06744c0845708ba26ce13281951285265e4cb81191255265e0ce898108b2117418d8325134e259c357899712a526c622b8459035206f425189b4833b0674300835e92af016c03a434f841e3a7219cc0cd12ad0676306819d050a269c73b8133027e24ac08c8910833b254c316860d004e14b429c853308b20a5c07380cb1cee03941fa8b4712ce06b462c89b31362270404f8a070672178446e89ad03fa0d3c0ce49c1825627040b988dd026224aa4d8c0e7019603941fa852d0a7214cc22c80ff067226c46fe89ac940f14b429c853308b2027c05d8339140e17824e0c12b02e624ac057812d0bc2244477389af1d12270262cc3f508b2116c1fe836313592d1e0e68b471b5e23725a3c12b026237444954a9d83621782503c9af13830da44d649bb81d636fa4dbc20f0475265e14c81971bb1255e07780da92930c944b34947814602bc46c493d83b2191a486c6331e25242648489ba915722ac4964909938211dc4ab48ab924211dc49948a9839a3a62453c9c9136e118c4a548a58b9224ca167c4cd0a720b3a451c1530cc9222e4a388b5071a250a41cc8bd13220e344cb481f825637ca3fbc8b3124607b448f47d7816e19923d7c1c5034d1df6484890d03da22c2331c4e30cc61b5417341d386d2179a0cfc19f03a51a6e29b83f2859f3b5c16745e98a5a14e422c845d05221abc6ec45c99cc6247a245c1cb0f4617a2232cd0708c909ae12382dd04d5023624585c90b9e0a94046845708b21a6a2e4c48b08b2115c2e484a1054a023434dc88b1126206434d87d28b93023422b8459111633c4449448b8a5a14e42e4848a8c7f252c4bb81ed119918ee29685370a7214cc0a78d268c67115c22c8df089df13bc72145df85423e946d8454988b2116c1b0448b811a173429684590b0e27242a48493091622aa2a4c45708b2228c45342bd8a1e25da147c93d1252249418f892284f3115c22e8ef2832724cc73d8922811b0a3c04685cd08ae11642a481cb094502361478193103e023441c853905d209e2147c193103e115c452845911520a9415e419384be0a3c0c985cd08ae22943eb818312950a3e2e6808d1072115c452852d0a7215242448a07051e0c043fb86330fad02362968539011a17342a485c9940e0a4a2a4c457114a1164454852d1539096e22b845d04b50236046822105322d1c22b88a50b920a9440f87d7048e15240ec818319a218fc13545c988ae229422c88a9057b080c24685c8811b115c4528459115202342508203091a2522046c299168e115c452877d0ef6131429b84cd0a72117422d82a5103e152412387d70bbe07640c187f704d618ec63682db057a0bb41788101043a1ebc0468db49293115c4528c590326207c4a481830fad316615285c98b923a8a5a3c2d70fad2a762c38203091a2722503c45708b2071425149ab88ae22524b2cb3913fe07b45a9489d89ce3a4a447c88f021e225244dcbe9175207b4514489587c236b2447c04d006232f41818c9703863b3c74382ae9113088c118871290fb369c2ce486f85b2168242fc25718d1212e1ee8dcc90672a441cf8c38902b310c61e839b15291fbe1f0856908191b762b083e10db9157e281855f1e4d1f3e1b18c6e8f4700bc7574763940e28841428a148dbb00dc20646599a1e020a32bc1971ef11956370864905e60b6a2efce950bbe3bf20a5c2f1086a052c1c181db02063d1421483231b561a4231bc4ff0569172e27b81d909d231622d9c3831f1a32241d345b18a8e329a28fc51d0b3911f62aa847c840721f4101889a884f076c6b18d1718a5109626e8f068407107c101884a85ef16542ce86d70d9e3ccc7d542b38a4a146428f85270959080e101883305b213941c082b30bb6080c41982f70f46040c21284271a8e146c29482ed1a790bde2d884e5040620cc15985db0a3a151c2a2881511121f3c0ec85b310de3e3442f82f7056e339c36d85a08b67165c2b083e11ded16c6272820310660b642ce86cf18da16c429483dd10de110c2b08d751ec21fbc1768f848b630e0415985db084210ac2d8886f0ac20c447b045b18566176c7c685b28b5b3a547bd8e3a894b116422b84a4872313941c8441f912a2274101883309b213c43e781d905be0bcc15ac5ad056a14746eb42b59936145c2d642b391360acc32782031066174416c87cf03b20adc17782f3083e1fba159c64f040620cc2d882b3056a35643e745b39cb2217a2d8c6d9112a)))) (q (q (ReplayFast.packedGroup 6 0x1d6201fc1e119be32d423c847b085610dc176834d032e00fc37842cd891212346be8758849f15040f080310702152c1f983db0a760f843a3842f1a72318421084f70d7e176c3ac86e70b5e0bb4781423384aa3632117c203049e07842d2804b005a008c01780310a961d5439b84730b8e1d94261875d07b214fc37f84f119463534110822f04661b54367889b0d1631441e183c70ada15bc7be874101f21a24215843b19961bc2127c489006200bc238875483c31dac0f08761049e14bc1a182cd08563cdc37842cd8eca093c1f087470ea2331c39b424f83c20d0c026803107e610746ba86f083c3142c2ab846106263cdc3b28751085600c474385490e560b340f085c90e3d07860f0804b009e093c784824302b608722e4c5470e8e34a439b42cd85a60b322a4c73709ca21bc367868d18ce1d1a230c3430de1103626c85a0868704ac026804b02e6103421c804d0096013c230834305a6023c10187510e561d9439b81030a7e139469644c78282295a23bc38d1d95118621c812b05d6347221ecb2f04ce2d5221cc30904aa35ba206cd8f0e56345417887510eca1d7438f8f4f020613642a382471a79102e5278af6881306dc1fdc3731c390e4e268821e807f024c01f8ef0864f137c27387028473139c49e416780b6028447c8080811f08e40478093061a10ac7ad811902cd023e047805706c2023c193805686c31d4421987408473023c02b82390ea10d0e1268f5e8473023c02b8239064f10ac78d876a847310dc378408f88563c6c047876c829f00d429d852f052d053601a803309a2131c10f4107864e34346cd408f811e041c0a6873d085e1cfa0a6c4390e91041e01b8035085615a4206853b052e0c340838437087a1cfa083c6e908661bb2047c037006a00cc215850d007e087c18687ef011e10ec21b8744811f1bac21786ec811b359c6f1862a81130994570403d807a047434d803d005a0ef401c809f033a0cf429b853908ae117406a8089011a23ac46980cb014a248c779890d19b2247c4528921024e24a413380db1bc63a2a046c12300790226016845d08b6244201ec69b007a022405680ab12da028447186a7077a24bc04f852d0a7202344518296811b022405680ab0bd225b201ec09f07ae067404680890156028446c8c9712d20ccc01e8395075a25c41fe83530cce18041af88f0811b0224050809f011a023c64b890d11ce00dc2f480fd013e067422b81cd196200bc46a84630ead023e07e810702e604ac04786a71321023e486808f11ce237c23b88d6820f2434083814d0bd1041e0ce845708b21a9c66c88e7005e041a0a6c0fd02e6073426284cb099a0f5c1208e6b18dd041e3b7846311a9023e07e89a6811b022405580a1077a027c4698923011a0eb41eb408d992e0ef448686a7115624cc496819d067a14b429b845708b224c420683fd10ea09e42e44089820e230c1de88b30686022472f8155115a029c462840b118102261a1812b020e230c01b83bd1166027c22c845b11820fd4457836119ee0e5430885fd011a22b405288b9011e18ec0a7804f1162018404481f70471023e08c8168811b00dc1de88b30a5a1314266853908ba116c0a9814d132e023c04988bf05a21714010870f01190d0e29b819d067a041c46183431192397c1f94343820e230c1de88b3013e14b429b842b11823adc2044107833a14b429b834d066622bc065810708560ff4206834307260fec4568147073e26c21fdc3fd033a0ccc01c803d013e34241ca83530cbe184c072439386860ff445881410f310d0e1fe842b033a0ccc1a683bd116614b4262812b1362259c45681530b8a0e4c0464107877a22cc4648107115a05541a1819d067a14dc07e83f286870ef4459809f02e5041e08383bd1166029445c88af0072046409288b1117a04f46ef825f04ce375445a4107814e029445c890d11960ef445988af019606741998039007a0fec08c88b1027a01841af83430bfe181430a8661020e0d14230866c877b1524054803d129e028c45689470d4e22dc48688cb192e230c23b8771116204b42f5819d066600cc04f88af077a0fe465e88c68ee3067464b88c306663b9c45788c9026a0ff41dec3bd19ed17ae0ce845708b200bc3b784631169152604f85491b9e26b22a4c45d128e115c77980a3033a243464488e711aa118c2a4877111ca237c0ce85eb11a11dc60518c890a92237c0ce8947121a239c22e84571de62354231802d013e116466c88d708ee1dc465e469b833a0cf434d4cd9806a32f24d8c039007a26c22a4c947013e23042a483a9006e00b42968537081232f665885e8992f0eac2a44c89823a018c019802d195214dc29c80d49363038c308866906a5251e4a38dfb136131f6054806918d336747614c59819a04bc7414b4786d21aa2503c36d0d510d3e05c834e936f03342f349b588ae116425141c3898a133422c845d0386069c63d8285018e350a4d9c3f9082126c605780a91171190e32182a0935f04bc2fb8ede935b02c473e49a79a2205ca4cbc5370a72053406a49919be623424c0c0e71bbd0e4e1ca839292cf230c1cf88c892a706ec347c0e70d1d25260628664833b2c0c0ce49438b721132495c4df0a8a32da15ec9c9057a270a232c54509be119247ccde100e906760ce88f88c3b02a430e48dd91ba080a488c0331ad1) (ReplayFast.packedGroup 6 0x95a087c00d021d094e006825283cf00340f3459b801a349a154c00d0551164600686ac8ae3003465d423f801a08fa2b6c00d195115260068c7a8a87003463b4021801a008202bc00d00ad14060f685008a8307bc0f58a028a57287c0f68b9c8a4738441ec4515992a108a289c14518b9109e21685b285f70bec21344678a8a119a135c54704d5144605b88a28a0306ac31044e981ce037a1c4c0cd1cf1080605d820080970e2402544dd85ca2272119c301046513560518ede87cf0f9c7c0408181420202246c2fb1ca1119e2c7852a87fb164c79442498a86119a038c4cb00e1008e26d8ed4800f0e3475285ef00ee001c011418581622d1a0a4c38d030904ee0a380e701960ff412488fa82731e2416c82e50f0904de09b8b6b170e052452d4137827230c409b8a94827304ec09c8a868907176432482471c4212c415b447b8ac6105c2218cc488c300340878cc3021238fc0f2823e883f13341684353806e156c20b8c9e869b12f426183b8811b05d404642b5849a0ad2193c1ef13810b360068ebc856b15a472440e3825a038a134c0a318b1092e05189ae849317f43348083000e0d4a11ec33306ce0d12114c36f005602c407a85e0844f009405085d684030eac04b41fb80a6129a0fcc28d1ae60a420d3c57701a106160548ec281b7009c01289de80ff13cc34b867507863522039c1b901e226da027c04f16d60c645ae404f864a2fe2026c0291b45012e0f1809100e500c61e18824805f1a3463685a2805b003402b8cb1039e161a011c02b071a0dbc69b400d859a0034025804d0df50036026800d00463454384402380461d94017803109aa11cc19340238eca14fc17782d903b60134006825f005a008c0178e931f3e1b5436786db00fe1a2c63685dd0452089c15b82450a4609241258fad05320cac2b7857106f203dc35485e30bc2181431485ed01b6061473789e0809b1d94172804b001a013c02682ef0e5e322c68a86d70e661a5c77f873080ff003436786db18da177415b8329048a0a647d6404f809e0bbc026404f84461d9417284e700961cc427a841f0d6617642d0404d801a088c3b282e509ce01342ce86db049a177472e8fac809b00343b2853f1a2a080a025cd19001900fe09889cc801b003439b40118f22380a006c04d0e82003401f871309e61c7c38a854707863b4c37c400d802207e4025803f009e08f402683d5001a026438f802d03f6089403f81ed034e275a0fdc4e903ae012c01f804f047a14041be804d07aa1c7c017896f15962e3c4b5826904ce315c78a86b30dae14542ce877880231c1c008870a83f30f0c3ae41a7805a00bc4f48a03141a09940ff81fd0ec501fe3bc84e50e3e151c2c78501009601341ea82b5001a00fc04c802f128a297c03f86f519aa1b5c3678efb1efe0804398830b173d004626d871f0b1e151c2cd83c309b614041be804b009a0f5415a800d007e026438f8011009e1b5c36786750d2e1454288848903f60e8c470834d1eee120c0fc81a714c907ee1e184db005e07fc0fd81fd1eee25544d488fd128a0a141328982809b013415ac2b50ef61e0401f87170e3e380c36b86971da21224017803108c211c43bb4461856a00fc38b87811c061b5c31a8efd0e19013623d8461009911ee026803f11121c1a026c7650e3e00fc171804d0aae1d7426c8e030db6177423d832905321c4471784790e5511ee026855705da1b2401f871105ea1bc2026c71f007e012c0278241009a0abc101829f0ba22f2a23cc3051b490e2e02d8cfe86c32f5c50881f1172502260448bf304ce2b6215ac38b007e012c017804f056a09041b08b92856b0ad43bc846184560b321c5c2b50ef20b3411582b508c23454394870b06c20ad43bc82cd09fe164401f804b005a00c402781d709ba060c11e877517c628444ba841f0d661cec1c58c5688c30ad43bf854b056a1de416684ff1c4e3d4c3ba86e50d2e107e01780311e7611c426a8f0086c316942e643439d5617ba17ec26515a10b3601f871081130984044424f85fa093a15ac7370eba13c42d28031056a107c7438747045e1d4215ac03f0e221d742a5853f1a963e0a127c1db0c6d078616f82b4811f0bf46bc403f807e07840188e87049e1d3c2a982cd06861c2c01f8d150e52013c026804b011e07842d2802f0caa060c39a8d970602042437b844b05f22e821a1c24f03c200c401f8e870e9e154c16686e50d2e00bc3ba877908e211cc278848909aa144c118870a859b013c026804b011e07842d584f10ef1093e018803f1d0e093c38384d9059a34541a1859d0a8e1c7a1a1c2d31a5e1ee2166c04f009a012c04781e10d9e314466f8705059a335c37e42cd809e0134025808f03c21d342a985af05da0bcc1198730849f00fc0188e87009e0134025808f03c20b341278cdf0eb1093e018803f1d0e0b3468a81e1005e1b9437086970bb20b9c39284f7049e1c8c2388489195a1c9a127c4e7007e34542a28c8b1f22093a166c4e7007e3454027804d0096023c0f08ecd1c02122416686e50dc2176417387270e4613c42a28f0519150b3616686630e4e335c38e42cd8ee6335c3a5424f85ce167416f8718845f0e0469c403f8e6e1d44117820303c2093c207803f06c21b8c3ae403f809a08bc101824f083a103c2a081e10a960b342b686c70d7e1a8c628803f1992)) (q (ReplayFast.packedGroup 6 0x1bd4078825f01be181c3188325063a06ec38286f118e51c1637a80f104be037c30285f1064a0c740608d77023e1c144ff8aff015608c4736470581e2097c06f86070c6206ec378470393ee1bfe1b9868e8dfb38cc2e646fb81760f6237cc31f16c11bd6192831d0a1e1be40928edd0de91be655a88eb0ba217342ab858b07d638ca37bc5ed1c191bd618f8ade863b1bb437a8b5b15b202bc606831d17ee17342dc8ec118111bd6376825f037203ac1928b8915660d7c30386310de317442b582a08453180411446ed849a049413d46eb8bde180c06e46e98d1e2aca373c0ef136d13f627e88188dcb379c20e46e399ee36a41af468586de1a12365c6cb0dc606ec0d68bb28dc71b2c5d681b117911b2e0d781bd03722eba364c1b1037a2cea363cb3f035e2d6a00dc36f00b6006a361cbc71806143c60446bf95ee04c451f46b5827e04b420546b3825a131a09dc39f0275131e359813d098d1ace51d814715f51ab602e805b1475026e0a9809a8ccb19940b980fd0b111a4e7cd80748d1303c42f3466d95ae2b7c18f8aca873b155c7ca839d0886140c1b245bf827a37ca2d8c39f0b610e762df81570b810e6640a839d07322a32295ca3907362b9a1b0c361140a14aa28fcadb147226ec55042b785be0764273851f056d196e081868d18da357c62945eb88b2159c71842cd81f6031416641e183b207822e5c31919a1172601985c88b63028409d40f981e603dc07c8aa888db132c26283b880df01ac037821c8007009c001401f88da007c1a545a9816e055474683b31e21169e1fc80cb082515be2c78f6e85670bbc16a82b28aa328f40988af28a9f3a841f9441586ea10522a0c0b900ad137e26f87a710e610c44404527806a0a320e2c035038a015a0bcc17903290afe2a082be89fb202c217880689bf137c7ac879a89bf10dc7b844ad8fda0f0c3f2446783e2118623187ca884320c4018c03110450ffe5878b270a1e2cb215fcb9903da286a127ccf519e508be0988a4283430a942c34111824e04944ff8b75071a2e02047c1cb03a209f2017c08f113e0f6c1f283e307c20fac441808f045e093c21084610eda213c41b84e507020b641ff86d50d9e1a34636802f18ce1e9c2158cf509be20643e981d9057e080c29f84670a4e1a4c0888893034213ec3f941118eda1da40888899040a1fca233c2d90eda12b435d82ef08cd137e3b68547048e3a5435d84678fe604444494461811e2202210c24f011e227c3b6884f110213940f38cc10f4e3e842ed86d907fe0b943e943ff8b42227a1f4c30308c10c361b88344845f08bc127c3e1011e21ca0d0c7cf061a13442b881a11de108be2a78203011e227c2aa822f0a2e023c1f583e10a5e213c44088930b9a1db42c284891132329c008843119ea1fcc08887a6845f023c1f583e1103221cc2a783e8811f13f4127808f07d60f8429783db0406220c210856f0b9a1614244849d07fe119c4058811045e1ff2233c54705c6167c62d86d510f621e435d8011048e1fac6c7882887ff201c436886b09e200442a883ff0b95108622784df0a8a354436b86cf0d1a31b42d88749107a219c40383810cb617f42108853020210dc3cc84670aa216a42d3886b0d3a04440ea87e7195635e441344679aa21b3c62884671ea6091c2e5c7e71b1e209a2d8cd510d9e31442a2855308ce3d4c62d87eb1016363c12388288adf203c4348877108a37242d844fd811e0fac1f4c2bf040508be27b822e857f17346b8424f87c221c443f884d070234e42788896811f023c1ed853b07c221c415f824f0dc232bc12b42bf885e21fa12bc87f18be2132127c54b09fa21843b3887f085e347c2f585af09fe224417687f11ade20d415f81110f49023e1f0808f10ce152c29d82571ea61fac1278d6f05da0c1c7a885ae84af14fc37085d919aa20fa127c4fd0a7e152c42a88290ea620fc27282f30b5e32e421d88790f3604460d28256811f14fc2a5888307c214ec1ed8d531096093c21b8799107a201c66a85fd0daa1b3c0808c5118da023c4138f091ea61f9a047c68b0a7e152c047824705ba0fa43f3811105da19b2127c53f10960f842a583db107a335436a868b070213946a984370f3214ec2b78d5b04f63954169824f0f8a1f9c17985cb061a19b6781886a8adf14fc42583e10a960f6c41e8cd50d9e314436a868b09ca354c14c856f091210dc3cc853f0a963b3c7a98e550fce0bcc16c8cb71c0221aa334c4170405199e2b485670d95198e0f68e6e8cab032c73c4645804a02ac354436b81da0dac4d9463b815a3b0a31bc45106a219120a1c14302cd120e16e84828577076471e864d0575188611882230fc517de22b853c8a0b055c34c4081814217dc04042578a0a36ec1ad8093061a087c0f182571e49185629482b8840b0bbc10242f785de0bda102c2d9040918460548e828bfb0e046468cd4872f0f8479542f785b20bda159c32d1a1a1ad2102c2b303b6163c26c84f50456168436b86cf0db618e434b869d18da177410382051e7a38ec791848d065a0ca40538397036235822f5c4f71a3d175e2ab858887ff0b641798c9b0dc219242ec859f0a3a1b0a1d0c25d0ae1070e2aa835109f210b41c183dd07fe0e82006c00d038517260068cea8b67003476b45ab801a18ea167c00d059d05be006816e8b47003442f4257801a) (q (ReplayFast.packedGroup 6 0x19c129433397e228540f78332864f08c4193433395ae285438b8a74864f0c9c18f8ae3143e1c5c540432795b6286438b8a78843b088410e401b986a30f454a8c43145a0ccc00d431d8a0e3c9a151cb27025a2e0213ac24f088e302a10ecd2504370c8c18f8b5c8013036c00180090b12153c298827d011e007a004c0db0012085e01786b91e81002600183f30be600220f5c0490692094a0c5c5311e4e094c19a83491a76121a06dc00301b615fc2e840db800600147a08d77001209d42e68597000617442b980db07ca0f8c29b84890442142c0f182310e02062c235818d00da00820f1c50b0b2e00d40bb8b79004211ac0f18217061e08720c5c7cb0d8a1f42090ca3102622a62036c1e300da086a07dc4ad0fc103de0528a528013093413e40058afa1742001c22104be0c74004800501ee0ffc00180fb0a1e2bac51480cd0156037430285f10c6239b413b889a81f7097c5178af10156033406e86050be239b419381ed175609dc61440038012001411080f707fe0c7400180fb04be048405e82a30a1e06ec5758027019a0374302862701ce07ac0e48543031630e20f5cc2315d607ac5d442a3800602f40908009000a088407b83ff063a03ec12f8af1019a03743028627188a02cc1bc81c90a8630fc1b4868f035a0a8a1bccc2915e22eac0f5c1eb1ce60a8e2a487f4831708dc50340db87e62c0c29e40058232000e00486070442000c1ff8c75015e0c7412f80050a1e06ec57583390c0a189c06d827717521a3c24a82310315036e004860718ea000c1bc800584420ffc63a80af04be2bc419c86010c36372a001c0090c0e31d405782a3063a088412f8625000a143c0dd8aeb145203bc06f86050c4e000c13b8ba91136036c0c5400395d603bc51481bb015e097c61183f103de30cc1b98002800b31d412f838b04ee0012312c0090c0e046c1c54005815e28bc57880ef046208d4001800517550e2e1c58c748c0f0a8c388831c8b930ad470842a38546002418e822104be03b463a80af0b9204a41ff82770c0e143c0dd8aeb1452310444d80ef0de9181e5178af1067218142f8866317551726004831d054603b463a80af04be047c2e4850f03762bac5148c23188203bc0f786f48b930c7408f80ed0de10e2e37883798a1e0c8c61142a38012047411080f707fe31d412f82a30a1e2bac3838c40854704b4057871515e103de18e80ed854a1742004c607024a002206dc495000500261bc831d0c0e036c38880ed156a09dc110825f01ee2e240dd8a5b167227fc4b280a500b601d42f786030c4a002406e40ed8df603b412f80ef01be18142f8802706f202bc18e860707a2036c3888277023e0fc415181bb0d520dcc5918a250cc62e92076c379063a181c1e880db01fe1c441ca827701da02bc55f8a3913da04c402d81ed0e3d0de60938606854703bc06f85ff19da02bc1ca872481ef03fc076c2a30b91036e1e8831d0c0e09dc12f812707b2027c05d80f701b603b4073871d01be06ec2ff860519da047c38c86ad0c8a0de44fd40ed81b62a8c55889df156628cc0db81ed06f203b41c540f787a20f6405d809f0c0e0e5418e827704be03dc01380ef01be17fc302860119da189c08f870f0e5206ec39183a90bc20de424a8c47026a08c4115818b010e298207bc3d107b202ec04f8607024e0e5418e82770e26047c07b472981de037c2ff8ced0e4b1f541158087152d03de38781bb154227b45768abf004a198c07b837919f911860f684608e3b27f4055871c8e2702bc4f58abd146e1c4c0f681310e3f23e47594719872a1c641d484c7010629547488a4881cb032c072471d966e27f40d981ed000a1a3a38cc0e7004e06ec503871f16ed1c560778c8701bd026679b80988c0f3b7430346eb84621f2a303c31d04be030430383f107b2027c05d87110dd61c5439481bb0dfe2dd238ac02701de1bc406f81bb0c0a1aa41b98c19144a1c6454547118b021742303c0c104be1c3c38883d9013e02ec30380db156a1c7438a4607815e181c01380ef01be181437881bb0d520de45158c250e322a4a388c70f01820f4412f83ad07521c9406d8ab50e521c4438e472996ca29644fe80a50e311c9e0988a968e4b02bc303802701de037c30285f10e4628bc6148a9703de255a391c1bb140e1aa41bc8c3a8e3b06ec38e8a550e3f0de4347471d837619141bc89fb16c61c660f7871780b61a4a38acb85170629641fb81471301191607380df0c0a1aa432280a5139d1c4e51b805b13d51c460528a5a8e1f3cbc2e8470d8dca2bc2378cb89064630a2375cab50c0f0c8c571431d84be0c7428786070de2046409181251dba2b5c5888a1517e2033437583268de3181c18e850f04be1bc46038985130e2b5c5ac80ef01be18142f8870d023e049c2e685d1162228542ab858b0cc60fac7b18b948e1b2d641918bf08de3181c18e81bb04be03041e886f1072a35dc08f870d16ba2b6c50c8b1301de009c19c85ff0c0a33b42f88a071cde30041128ded010a29e2386c5cd0ba2155c2c583f107d60f64029870b9c661c2622e84bf0a723bac13e470781de037c3008027015e06ec1bc85e08e0b1bfc5ab46f586f2000a378c0af015627d2303c31d0a1e097c37a80f101be18142f886070232048c0928edd04620c7c50d89c1162d18c628782211452308c19383fe8c0f) (ReplayFast.packedGroup 6 0x7dc12f802701e203bc06f85ff0c0a33b42f8854f04ea1aa40d486b908961c540958281026e113402581eb0a0e1264101428184be082c140444b8b121634298801f04f90a060708a67035e1b7a13ac375078e2a4c7658a2a8497092c518808113b909462e88e230b9a0c3c11d41a1824e3bbc140418b827e39da0acc06b02b2044a06ec18b0405001636486c68003000c0008edd07b2338c05d80050342160c06e41a18e2209d206ec0050e220682002c00107b202ec6718edd0006001413a800100063b7400280dd0223047c6c340dd87b202ec6718008800b0f6402983eb07e21734002870a818728244f18a0f0896282a000c3eb000614d438880c304a2030c29a87110222046409183f10006097c5688a1107fe033406e86050be219840008be88187044409280c308fe090a2a1c36f06890e265eb8be917962f8c5688a11161e0e24056838d18d115065658be717be112c5e245358dda0442283ca9709aa2cb222fc32115890d1e07a80df0c0a17c41a3807500b62a3c54481bd07f50d1e513844b144509ce1908adc839700cc2a04191813e0de4019805682230fac001811103221c440e582519c0e25ec2f541cb83221c4408883f10006097c0e58be915a22d4c07780df0c0a19842f88a1100032fbc5f18377071a000476241cb823a37ec00441918222000c139800515a2044400183f104e60014283825f0a6a03bc06f86050be2150c13d828104a2072c0c88be908be03bc06f86050cc200145088be306de0e341a34543800a047c5f48149961e28440a48be28a6b00145a945078006049c28044779d4e01ea139c11107e2000c139838b077e14ac07784770a0e28445f78be91796150c5f1447780060fc4088827307160efc29583eb023e11da295cacb159e278c5618549159111de1df825f01de037c30285f108ee28441ff805d17d23b145f14477877e17442e6870b08ee25b471944778352105c12f80ef01be181401381851c66116c22c836312d111a601a8056877f0e2c5a58b4916da2d0c5538c7f08d227ca139c1271aed04461f8823b1892036c3528f0b08ee1c44088890d0b06381c20e82b5189a271447489b90cfa24dc467840306de0efc4e3411188ee1c4406d86a50222090c295853513da241c2ac8711120e0fc41f5857904e611c45718af115ca119c55f45358e22027c1f8825f004e03bc06f86010a6a15641f5857a8a6b130429a846f04fe2de44e589c512ba0ddc54e457b849a15e613f82790a7914ae23b871101b61a94088824313fe24dc29585598a5a15ec2e4452b8e2224dc1f883eb1b0a09cc2388b8916ce2dd42338b3888ef04446bb40f196ba27fc5c08a5b01e20d0c06f446981e2001a225c1bd0dfd0d0e2ff860519da17c423480848223036c78586a50476047c2258711023e07dc1f885590e22047c1f8825f0686033406e85ff0c0a33b42f8854f02210d0e57f847701de0d0a225cf0b0d4a08ec0fb83f10896001429585598ab22a822b9c12d027a28ca2accab515d627b451c8ae509aa37840a4452b800a07dc12f852b01de037c2ff860519da17c42a7c47709aa2a44545814913b511de59389ef148e11dc591452b800a097c4ff8b5d16ea2e0457f805d01e20d0c762444b8486027c35283f107d61c24225852b156a2b6c5788ae515d627b42a4c0f50a8706f41b980068a570fac37e4481955e2db455489df15662ab4075848088971c24121809f1e161a9411d81f71892097c295824d04fa150c095854914ce082c5bc813708de13047b18c81083a155c2254549804e152407787d501be06c430286a906ee0dcc619454996da27fc5ae8b75170203c40d78006822327fc088863b1701150e38a8aff019a03742ff8ced12be296a295c7090df9147e35a81330d7d141e6c385d08a032d4c5eb8321179512b62568c4506da30e2256c37706d230fa252c0a1015a29b2250c377037a1a3a240c1bd000d11fe0e381cd050111ae2ff860519da17c4759846987863b2a1f2c9e313a2283c50680a704d10f161e483c510750e2e1c580a9016228321c5c9f3015a2d2a1bcc379071602b405389ce871727e40508a5286f302a405880a313ad036e12680da869314ac28f431d95fe04f452d41a18aba068213acb5315a229c40988d5d0dc909c65a58b5104d30ddc3474253826204d4537421797920c6c5ed41ef82622a420d2cdc51b8229b20c5c48f1109036e0e381cd04f901b65258147169d019e5388b5315a2028c0988714801329c45a98ad104d22c3a001c009054a000c06d821680070934033800901b6000c09281231dba09fc2f983f31bfe381c6ab845f1c9626e446789a5138a07bc2fa40679e82000c00480db00ce0fc412680ff083a37fc7038e4b098224dc239827706462692033c003001207441f98b03094e395c283846900da14d4138818b00ce3daa036c3f3000600240e884a708ea17cc06d825f04fe049c2f581a5119e2534280895c801300241f5806c831b08c4380406d9aee04940368f40811f188411587b080db35dc001800901b60fc408f806d0836348c4c5824d0af2023c2ac85f7094501b6126822104fa023c25284a9094e11ac0c68c710a0e262c725853d083a120423f804700da0354010833b070e09d20f5c5f304fa062e0c584a103d6129a0c5c5070315019e29885350952129c1a48507063a))))) (q (q (q (ReplayFast.packedGroup 6 0xf04042838b077e1a3c295406781ae019a07ac31f182903860bc819501bf117429e40d78352393c365408586de0ddc5f04067836a06f45c8405d800a16042be83f100ce021402e80d701822b5a06bc32501822b2a02ec05d01ae02bc06080db97f630141b9895281af03045e2405d824e030402e408587e200142c0857d18fe02145a18aa916b608dc382408580ce00142ba857d0b2e000c1f580c10326035c29e406787e200142c0857d0006019c06d80df0162039c042850f17fa032c1b785e7035206cc3658e4f172d02161e080e080cf019c0428325024e117a042c1270109019e1e0800318fe2db408880f50166049c0334111954e143c55940f587821ba4287827081c302c40658ec11d061b0c09985b91781037e561850f15b1036e5a1850f16b5035e5a58aaf06be17fc30586f902362be4175818b05822da2042c03901621282033cb4504e2098c06f405d86420c945e840398d3e0c845ea40058aea000c002803900ce0174042857d0aea019c2c083f119c62b5c6028bfb172a102450a40858836160405f811080cf165c1f5817680bb00e4002841b0aea160420b857d0ad6165c00183eb07e2338c2388dbd01c2019c04281c11cc2072c0c8853d01ae05d45748c21144e07c402e40d782f600d408f8f3f05d6097406d408581ea000c06b808502eb06d41908adf14360fec60a40d7823e035a033c0f500cd0386093811d02ea2aec5cc8b0104c603820bac32115be2c5c13280e1825a0382088c12104760c3c14640db84760bac2758ccd199e15c422440859842289c0f8808481af08ec17584eb199a1b041848539199e0cdc18d8c2d01ea2edc5108c2b02ea02a40cd4085836a30845dc82610bbd019e55d8a0317462e9c06580a906e606f42f3405d84ca0d1a01cc0050aea16042be859700060fac1f88ce302ee11c45578b5916fe2cd45b7826508c6203a007c22719da0212002c41b0aea160420b857d0ad6165c00183eb07e205dc002800f007206a406d81cb00ba0d7c06b81b714ba019c50040d794ee285c033c13108d500e60588dbd0072035c1b780b101d2019a01cc0b11b7a03d401c836f00cf001c34785e3008627ac4f0862f0ca6118c24d8345047a11d4198836313cd00e62388039078e0ddc4268465108900e607a80b10d1e2ae44f28e67153e047c033400f8006165c1f583f102ee049c08e800f017e04840588dbd0072035c1b780e90d1e178c56c8ab71582092c56940d795aa09a45fe40399b7a00e46fd836f01ea02c434786a901f2187a01cc2510071019e56e826101ad00e6058868f04e5001623883c116da001401c81eb16b606dc597403987822db40338039049a093a033c3c116da1a3c2404005824e047405f8005024204445518aab15322a940ba8aa901d6033c13080670542018c0cc8640849718a4231824a84b304d4099813113aa16e44ec403f825a00fa128c3770642305a127c9f1166602b4003424d815a0f244fe89f708c62112125ce8b05c23ba20f5c1b5037a2cda0bbcdd5038e09640c74121806a070402b4111822210f4131826516610446347800301bf0f243fe40db81b62b640db8ab681b706d40de8abc81af0a54321406780ce2aa45598aa301d60ddc026864280cf029c0588a3280bb06d40de806714c5007e16182ea801f06a43524005835211a40024003801e036c000800301be1bec08881250246046406b802f07e604845f58ad117d228445878375015a017434786930352007c1b041218ad62fac5688be906ea032c2d3841317ca0fd41fb8e8117d9035e12f800301b6000400780df0df6044408c8125024604845f58ad117d228445878375004e0d7c056805d01ae181434981a90be20d847628be3003f080c00f849917dd048605b85570bae199428881551ad5044606f800f01b60004001825f02220e2c5f58b5315a22fa41ba80cb1a021c541fa83f707f204ac5f68be507661122088c0df01b6000c12f811d16a62b445f48b0f016203b472640df801e1bec2e881210ba215ac06d80010006037c08881e303d60d7c304866b01ce05da0f5caa7025a2a6a0f1cb4b025a2c220bbc177082a04b45a64177882a2c2a06fc00301b600040078dfb0ad60e2c6f98acd1596037c553412f827a0514583400f801e3b74097800f0232036c0018177034329c409e8b0e82ef04bc007812301b6000c5f48ad114e22844235835e825f003c2e88121824a361a01dc03b094a0f92079cb53026229c2076c12d16a5019e0988df2801f000c06d825f00ce03b42e8800101e60fcc01783e30a6e14bc29d800f01b6162c13e812102ee078c5bc849d0f5d04861f9853b0a5e0a4a079c00301b6097c033833d033a0fbc37e40f18a262a1c0988b6a81b7036c0e68f9d01b6073478580db1152094400080f107e6383c01740f181e208ea06fc0e901bd03c60fb833d033a0fbc07880db049a0944000825f024214f47198287056a199c14480f31dc614341c940f3849e111c6238a95145a04dc5778b8701e60202090c907119e23a44e2834309d103c612680f081f315cc09040f1824e3bbc13f40df8d0e105206dc6ed01b5028605680a11521036e6718d77000209440d0811f01be036c78540df847607dc12f80df164e2e045488aeb067237d426a40df847607dc06f8aed156a28e455080f9025e092a06fc3790476) (ReplayFast.packedGroup 6 0x29040a28b1c814304f40d2402d8f3e080a004c009000a07fc01680091c223adc699819f000a08fa016c19f005a04a41888160805b355c004c0fb000a067c050812900121ae404a4009833e028409480c10836155c0028009017e00b402484768013093c004850f043a160c37840fb833e028409480c10836155c00080051f2a3b641288005049e3d9418880051db2093c07d82cb037a00c2050c3f102460fac76e841b0aae067c002859701423adc22485c31d761a6404f80b702ae160c193838882af0a1c2c340a19dba048c2ab83f1033e00147ca817102aa055c1ce8ed9059607ac6198c3914522bac126836701421a3c0d4824083d705ac00081ea82c337ec0b04251817e324c024802c849f2e04611832317d109366118c2f062e2fa2125c20f0d9908fe10e8500847b066409683fe844f1ae40ba4225825a04cc5904217800a07fe35c808883f32b44578850f15d507c618e812d0262291a0e0c45908ae128c15e41af804a28445f18bcb161e06bc34241bf8aa204b409e8a4a80f701ec4fc41b7956a0c9456d40ed81da2c3a0d2c13f1505067e00280011b420baa0cccc7516a5064e03883b8810f01c41dd407b810e07b459a406580ca01ea0c7c1c5042a03220b7cbd3026a2d1206ac5390a6e03520a1c79507861e5a07ac0fd1d6901760c9805d01b704d40968b0c81870ebc492868911d502de72f846c810703a404140899b321072002c711000a00ee20b85d0801f3aa47538112800b05bc061800501fa000c0db81730d32027c06280b7017a022424281bf07d60fc408c8471028619b401d818f01b6003c15f80f50f961eec1a0868e828712140df8cf90332085c2878a7f17362c646088a1d03fe07b40a14089800a03f406181f102e602f405b80c5013e011402986990aea06dc0b7859700060fac1f881190b36351404480670b72067c01d818f057e1ef20cfcd4519f205d40fb82170a1e29fc5708b9b17e628741a18ee081130d94224819f04aa3d9401882d501122e345df82651589067e01d8333063e08920b7c1250009038608182ba8187001407e80c3088606dc22285b902a203840d281f902e20f5c0958003051a149c65f81bf02de067c0e08df30cd9070600181c0842f29a458285bf158907e600280c30b7203f40b88074834b000c175852707d1038600280c30886355a061ce59018600142e881f90aea105c2be821702460d940b883d71e6e05ac00180e102a60c2c1f881eb044a1ee43db803b80761502070c5c509923c3c2e284bd1e6e05c41eb8597081e000c1f583f108de03840e081a4844b2b7c60d8c21183e29f450d836d0b61085e0028003022e35fc17541f98ba215d479b823a83e3355c00240898a1e02220d2c18f034a1ee45f88c0f06322f420f5cf65084203ec7a082b28387008411f833a83833d9421080fb037b08ac16a8f1c836f15f420e418f836e063c56f8265173106de0c7826304c22aea044c089173506ce26c8e410335021e0438aae834b201440e880d038620220cdc5470845063e5ca8ad704ce2fc2012c027005600944f240df831e37bc06f4029833600a2041c0e7010505ee0bd868e833702bc1c54029871602cc05589f8803b009c014802513c1006600c801c833312141458c70832704b409a8b2880bb143c02e4191914a1fdc3e5418b833a22e44b1897308ce24ea0bcc1790f56123c3d4417b892a125c24888a08073147c01c417989261eb20bac56303f104460dc81ad167503de1e3879481ab03542b64005800a174206bcf1b0ac6035c03140eb827e2bd204ccc490839018e05a80630132376a02ec12d00b9035e72c80948187140c7a14087967a2d6457c808d16690216115878280eb048414640678a120eec1db838706c5017609a8b24809b02bc0d2403988161ad40a28a3a800f001c0d24017819a3a0a003c0b301ed0016001857d0b0200141f88017001e017401c80070099003e0dd81b30372035c5cb40078b0215f4003806706de0dcc03a83d901760c9450b800f14ed01d61928c0480cf01d41ec80bb064a284c539800f826208c41158166800f019c01580e90d1e001c1ec83d101760e54042800f064a28d2042c0e90bca17ec12c83250456021c4e940078d1e03a40428007064a2b5a042c325142a143c50b406780ce03a403a83d907a202ec1ca800f064a29ca03ac32517f6143c5fe4067864a284a026c05d07e2005c01c80050b0215f463f804d00ce2db41d7837307a237b41d489fd14b20e545c2805b1bba2aca033c57d0b0201741f880170072001463f804d00ce31fc3478075010703ac55440758d1e001c55783d907a202ec1ca800f1465019e4fe870313bd01364fb8b7316ae03ac2878b6f07b20f4405d839514a2016c00783af07522dc46ca80830dee17e2007c05b004a179400785ef044a01d201cc09f015e02cc05583d913f1005e1f8805d000a16042be80030222005c5618bc31792039c1af83730c0a1a3c02680d71715005e002805d02220fc42ba85810afa000c03380170186021422f868f064200e41b98bce81870bac16282c3052102165538b490dfe2d4200bc57d0b02019c08885750b2e04a4042801701860fac2a083d9008a02ec2cd831b02ea05de16082ea82eb085c5ec83fb158d044604f83d90715005e1df8aa716922bcc5a883d901ce03341b98016810b)) (q (ReplayFast.packedGroup 6 0x1c0768073044a005c145853c800f020c014802501a600fc07b8006809f159420c83f500a6003c07681f108063d040278219031e121a029c143007d012e00280030326001420b80ab07a20f640fd83e10aca0fc40bb8c85008a1bec0298cfb009606ba029c005082e106406983d107b207ec1f08f2b00a61bec1fa800319f632046a280bf019102ae093812b082e106405580d38dca2ad2055c3f108320f8420b8005015602260e88ead04ee0222055c41907ea0524055400782da379430d8235000d02fe118822b01a502ee2b884d68157284430e8b0e807f28a45c08be901c62c9a00ec01d010602fc01f404b82ba012a03dc0e9098e04d4117403f80f6078a00bc12d123900160928005002e047c09d4017800a0f446be803b07b202ec1f88419082e030408f8003002e05e40df80f903d602ac01f401787b2014c1f0846f08e212f426084c31a8a320429e84071c3d00160938005023e049400b41eb801e37ac18e413b87b20f4405d813a836f038c1ec83d101760e540db40e3819e038c30685ed046239ba0e7cd03076d06ee46e8ea282f705ec033c1eb00cd05ee7a681ce815702ac0f781bb02f507be54b813d165907ae09a8f96839f1b9457741c1853e3d920dec35f0bfe182c072417982f21c320dbc60f14e102663078a9680c7018c0a08098835f00e41d683ab1d350696278851482a7054c2d540e982021aca071c0e901c5067e0d58db881cb039c07241998ac611e20c9c5831d9105de1c383e6820f0b5408341758a8e21f20b8c8630786213a0b1ca6b027e28f20b0cf5d028a04cc525415d8b360b0401c404b862a012c2d140c99726032417e8bca82b32604483415782120baa0a4c12b0dca06da09dc44102c5036e11887c081af0c1c17540d39ca60c940b38a18819326045684005882e00142e7407396f62ad45ae8b8115fe0da403940b79be62baa040c0ef0101029622d8459099613141da4099970a2d3c2878b7c811312a42538473098217aa031caf315fa143c57c4031845608c43d9400f801e2bfc0a08b86803302ec69a400f825a00c2003c5ed029100060008099001d000600280070002155c682800f1b320942007c089001e018c70883d4801f0014003800100c6034c00c8d4f1c2e035c00740198112018c70883d3000200646ed8005000e353c1b280631c2e050c05281f880c7018c00280070d0237e40004063800e001434080010aae018c06980c903e2003c08d8583016d032600280070d0200042ab80631a9e0d9400c868101921e5a069c019000202f475b40c9873220cc40a40a5895a2a4461c8c4317d2029409d4067970e051c52d400180ce000410b406780ce022600280071c15019e1e880190192019c0008005000e353c7088e170112005e11e801681131ae469a4067800a001c6a780011c2e001406480071a9e019c1b28019001e050c04440c98002355a00bc029033207e400b83fe811312b45148aeb1872310c2d88a9080db094c0364031826a2caa00dcd171b65000600080c9000e001466e80891ad6006468286811a56155c262859701a2353c1b2801f07d60fc429e82c7022601641e88379003600c45488aeb18720e7c6ee4031828600c47b282d50011032608c80898002165c003800519ba13142ab83eb0a7a022409481771ad50226003800519ba131400c84bd1a9e35ac2ab859707d614f41f88eb700a6055c6a28473094501c606d8f168033001c0028e1280131aac5b34007819216ec0038e1500e2148c00480050b2e00641a781590382034200cc0071a66064c06980710012001408f86b901120062064c007000a33a470a80c8827311bc0bc40d3800e3854004800502ba33a4064cd33044d02160998bdc80e305840028d82801f066439380f30a1e01c2003c00f0182001a007c0c9001e00140048557000e02142e185bd0b2e034c1ec84eb0c66134a069c0050012155c04280c90b86165c0cf400f800e02142ab8009000a03242e1849f1d32165c2c1841b1dce067c0078001018a0bac00c4085800a001c06980850aae161c454859707b2014c00083eb07e20a0c0ab85f701be062c45386ea810b032400380050aae161c45480091dce045c35c80851e8203ca042c085022337cc56840d382220326003844507a1001e06980068033349400c8138816f349400cc21b01e5001e2cb8009000e05c40c9819f0b06155c0028019069e05641bf80d08033165c0048557000e03240b885bd033e006422480b702e9006622b849d01a2056400c419f858e0fac70484e10b65064e08c800882eb13ac2694019889200642698363069905c60038583000a33a47da822682c3042400440c98aae001c004800502ba33a476c858302c20024003815d0836056c0a88583019207141464161839e05d2069c11d001101c60f78b80800f00140b08007001211241f58071016e0d3c15e40718aae165c068853d058e155c2c385bd08920564038801907720a140694161800e04462ab80050b85001e00280090aae056c76c812b022208ec00381991e823ac4568411182220024002855702a2045c07e8505057a16f42cb85871d76055c1f18edb050a034c0c984488223001400481510aae170a07dc0fb046a0c9450c8bff0d0a2c4a07dc1af176102fe5ba89ff16a62bfc0888684809b14e429b859a800f013400340a18142) (q (ReplayFast.packedGroup 6 0x760dd800d8d360074006858111e5003600e800d11e500a616f8238801b00a40068123005a1a6a00ec00d006a0314266803b01fa048c00e81211c5a0f5c11d81531de1007600e800d0052117429c827b08ae048c0ca82cf007600ac2be818b1eaa04e2015c01d005214e413d802a807700740068035018a02244da80c107ae015408c803d1c5500760068035018a00a434d8581003a00aa01ac029059e003434d80fd0a5a131429c8119024600ec026827b04f223b434c8153006a17147aa899d082e13f2026c591001900ee0068123009a117422b853904f606547aa803a809b1604016c583025e00b201dc53904f6067419e896311ee250445e8839007625fa01ac52d0a6600d201ec4cd1a42035201ac155009900a6092800d801a17a4014402b859e00aa006c2a5001900b60ce845713462724466846712950036014869b0b0616040068dd5047634bc0ce833d08ae268c482894b114e1fec133881a80573d544d140298d3600a40068581051d00a600681371269003622c845b0d36003420b8363098a132c70f8127023e003429685331bd6046c026400d8d3614b4262845908ba116c016841706c600a413c80350002049c00685c50d5e03ba006c02d0a5a00342c3802904f214e413e811f027500a622c845b0d3614b4006802d0b0e105c1b1819d067a256422b80b3023e049c01a800100562de447f803d014a23bc01480c3122a242c48988651231030e0ce833d019a1b9c061403d8a7216e46e9402b801a00d434d84170002049c29c827d005500d6016852d001a17342c3402d84b6047c006869b0afa067449a89c31296241448d8989036a08a4315402b833a0cf422b88491b26222a006c11f0d36160c06f80ff0b02116422d802b001a105c49c8363005a00f449a89050dce246a015c69b0b06037c2c08127028600d449c802a81df067419e845708b22124446888711162424231838d119500ae0ce802b126a270c482891b119a03bc34241438d36160c2c0819d067a115c05982bd0322067419e895908ae1f3442488870efa222c23181810dce240a09dc4cd0a720bac7a385cc81bf14b429b853308ae072413b80de8273067422b88bd128211844d0413792ee0c8c4d1412f833a0cf425f845d03923baa059c3bd125e02cc49140358a5a14cc01a86a70099046e02283d8821f15a464140fb8f4e0bcc3c740f9871a0f2a075c0c518f103a6074813301d503a65af812d16290016002800081c7143c61440dd84461f1a010c5671e6237a41ad8020817f0d4433a86a3074e195c23e40b9885a164c27c835108a20f746278427017e1a4403e81d50d4602e410f40d78c9a007a069c07f0d2103262ed86d91b1502fe1c18c911f19024e1818255021e024c2ae8cee817730941fb8c2680ff136c03f40b9832e11f205bc5470add02ae216885c8133024c29c841e812738fc048c25503ce0b42046c33506950226296858a8107053c154408181961a0a03ac0cb1f1101ce2a38d3c80a719242ec82b6803b0ab400e404f80061f3201fc5db085100ee13281ed0f7500b60ce837306ce26f2014c19d119224c44808917137e0e3463e402183460082012c30f1c45007e1778f84803b0aac02b4005800a115c22c84170ba203747514005800a00fc00e801f080a100c20c8003004a00cc05c83b1039604840e3823b0412024417585990052042c162817d07da070a014c0330d6e079412e83f10385009601f801f080600740028029023e000c11d8ee309a2053417581e507420b4200fc03f003a3afc2e68005004a012c01484190006007c01980b9039604840e3802d00d619e410482eb02160b140be80bb06b20082016c00500963afc2e6801f0006020c11d8004803f106420b8005076e04dc1ae86d3005a1c3200ec005004a012c01f839507ea013c2028403087e173411d820f0076105c00186d3003e07c4016801c809f0014012804b007e0e5401483f5082e000c2e8823b0a1a083c10583b7077632cc20384c3099e1b4c175801f00ce0b0400e83ed0271009601f8005004a00fc2208029009e073c08b8168809f00140018072807f105c2e88029000a014c2028075007e092c02785c1089900fe002802900a601d40258405082e106400185d10102046c11d82eb03ee0b0c32e80f1007d020602585d103e2050c3728aea80eb105c20c80050006336c04080b902be01d2040c00302ae04ac2018417083200140018cdb0ba202dc1e28df30691014e00184170ba20014029808901022ef411d408998961b34041c2eb04aa1ada040c053082e1744002804b0832105c0bd4053882e3db4001802902ae04ac20b80050006174411082d3081e014c0b580b702e23d9410181c10a960cbc62a407381ae08ea029c00502ca08ea027c2130d99012e07e8698807f11347a68b87152a28b40408aee8077084410584868053338c0024025812608ea00ecb8901322cb200bc4d919421032002c03b000a005c15e80c1024a047c1fa891b119a06dc49a4017823e001422c8e5b0c66071422b84c50916381c093898912b6252c48d89050c7e0232002c1250009001e0978162800b047c01d8127082e00141f0841907e2022400284170156012c1f8841907ea005c0fd8671038a001c0418025054603ec00e4017800a105c055804b07e210641f083f50aca013c1ae8cb30052) (ReplayFast.packedGroup 6 0x2bc493800b11760454030890e8017010c4cc88f5006603740578927018a02fc00980cb010202dc22a845308a20d7c00585ff00b2016c32588db040202e404b40bf82560372009c3f50066004c4c783f707f2266c032899280c302dc22a80cf004e114c005806111b603642ff864b00b211443718e850256266c7b48e1901730e541ab8992806700cc4cc804380260fc44c74033932a00cc4938043017223d41ba8e8e8103009c47a4043808600cc493808111b604f405cc119121d010e0198927132a010c47a408187ee02e44cd40438026263c01380cb0086266c04083f507f202e44c988db1a7e029c1ca80bf00b6018445d8115121d02fe22a84530cb102061ba8cf70c2619ac05f404381960dd41fb8682806726541ba80b111ea00cc4cd83f7026a0202019c027019222ec758812b0262010c46d865f1bb600cc1d989928193032c064813111b602e468040c98196009c05b845508a605b430c860b0ba633dc02d88db0173004c4c783f507f23a044c9403388a611441fc83548027004c4cc844f08a6032418640138192114c227834501ae265406f892701fa031401981a911ea0dcc1b380d3133e264c31680130f46188c4be80b9127d037e06b8995015e03766f988f481af0324229844f0a8502be0968131026a243c46d8ee71335010e05b812d026204cc48788db131a0d3c4b080af008606e40d6897d050a2542069c45106e20dbc1b98367133226544cf899301fa03140e287a312a2067c49f40c98ca618241af88f4817f02dc20840b988aa113c1328188816f039c47a40b5854a043a005c00b1ce1024e2188616811b2f342dc8bd2804720d478d808d104e165c215843f104a20a41f080930cd220c401185470121008e66a86d70cde008c19e83f28127209c272853f19aa391436a85210d16024c62a80890ff1024e29f8cd50dae19bc2728e4507be14a44138f8b1a0202243fc8f55053e05d2046c093040620a40468cc7085a396441240938126005c418882900f202660018f54812720c42ab84e50a160c4c72c8f371052209421580b91f1a034c417409180061fe2046c53f1f1e005a041c53f0405015e27c8f2103aa02fa023c231008d0156215839709bd0126219883a801b15a400640478476017a022c22b00bd004e00982cc8073004c048403780260262019c0570027046c009875f008a0124121818d00bd005608480928027173404685b70b72032402a8047008a05cc01b803306a611241dc80170072134400a801301690156064808d0ece16e422185270b6a1d4c2af875b0e921144022855507ba1d7c26c8e230106015439080b70e59032604685b50b72165c293804700920abc0a7800c816b044c08f8c64811b00cc01b83b70e861d4c2e68037016a10b40468748816b17342af80370eb61b743a48351186e1ce41e1875e811b158474d408581ba1fa203ec22b05b213642ca84f503b60bbc042859d0a32147400d801f00fa193434b869d1e7a0dec652408583b613d42ca86d70d9e18e434b8c6d040e3cf425b807d07823c6203cc0c91f4100fe1c182d90206033417886cf0d7a108c327851b007d01de09e8a848053105c00040178f421e9403c878f00061e3470186cf18da1e6c74a878b00ee1e5400b80fb1e72021200bc7951c061b6c2ee86cf18da1b5431e86d70cde01e43c782dd048e01dc26c86ef0c8e00a415c84b503be0774082808d016a0ca4196801705360a747d340b5846e08d405a826d04de0a742f085ed0c4617544e0833f030d02d674186890655023607b838f036502163c587a50f42380c36b86970cea19bc65380851cea3c6a042c38109e60f0c7c983a502ce0e4203cc78700f200f41ed8085011a1e343cd81010f4a151c2fe879480f302343c682030f4209243ce89ab0f3202143cd81010f4a174403c84dd1eea1b3c7c387a6811b000c3d04085810a1e1c37981f704461e8411d80790222024401e85d0810b365c3c540798f4a01dc001878d05da0b8c03c83050f4d01e677c8553006a1e6203bc54700061e32035c7b700bf017c5a9812515a2017c5a9811100ee0684587813f17ba14445e58bd70caa17fc30580e507ea017c5a9811100ee2c3c0a08bed034201ac75d8beb1dda16a45f2407780be04645a940698bf6180c034406b82560442032c3a91a7d017e5688df3025605ac07680f3026a2fb47738be901be01ac06b8ad101963e2456880cb00ca2844077816b01e604d45f680ed1dce2fa406f812b00d6035c042897912ea047c5eb80ff17de3bd4302860900be19ac1c68be300ee02341f88be506d62faa03bcb93035602d202fc5f10cfe01e41e583cf00ee07a4279805f084903fe0d880b5850a2ec2032c16b01e603b405a806481df05ac076811f047d037e1ba836906de2fac5f28be30766100c69f40d7813e02c404b83ad17d1035616c84230dae1b3c36d863918da1774246401b85de006c00f40d188020002066cc6d02060bc430a865a81870b640ed82f70a3214741fe80d68183000c3de40219e6200dc01040b38ab60f8401d40a587ba10c432d406788a213ec25d40198032019a006c00d1c61022600682b480c700340d3405d801a034202ac00d0d2901360068e32807b003471f403b801a14f201ac00d112900b62a385450ffd00ae03d8daf00ba018a00ec4e703c1003600e800d0ba1)))) (q (q (ReplayFast.packedGroup 6 0x1b6006806d0b9a0c3c7a0407194f604cc526406d8b9a39644a48017002a165c2e885771d2e020c036806300e1020e063830f1b6d017e2ab80290b11011e0198231008e017c1808d97191e045c00b8083039a3c2c0784083802e0a3410680f080eb1734040406b8ba201aa02dc015001a173402387b480b300343db8231006901462dc82ed00b202340a3814100a229a474e8b0480b304ac5e9816f028e3ae2022c1f7008900be01b892a804b00dc2064013806e3a4a006c02f1132003400a8830801b00bc006881300262262006c0a5048e225c2a3887b001a040c04d8d54802702940098d1302fe0094006812b0142076443d8075001a04ac050809b0c9a18d47ab81f28027026c2cb80890ac60034095887b112e174404185c30d72028c1768059002500be006887b086e225c17c802f193a16bc29080a6805f0034017887b01360bfc411402f805e1b842ec889710f6003421b8c9d006e027444b803701521f8c27f800d10f610dc09580350146016c6c480828153225c01b800d10f610dc0958233060221445dd84f700b600d204ec517014500be006887b086e169417c809d005e00f2053c4ab0bb6317a02dc89709ce391c2a38800801b016c00b800d013f110c23d8f6c801b016c00b809f001a223c2e38032801b016c1f0825f013e171c1fa81590019027e02d809f054a1734691409f802e016c447808a80b7005c43d889710da02941ee884900b622642178c5f0bb61b6404f405b90f6212443683dd1cb2016c62f85db0db2225c04f80a59ada225a051c59f112d028601a8896813f00dc2d0409d9b22080a04dc037112d018e0318f98810b174402f4073806e0022027c085086a20a43f580d510fd010e1748008806b010c00b804f0fa600dc01a87bf05fe1f22027c01700861f4c01b87c50da21b842ec80730f99010e00b8043009e1f12039c19b0181013e3e4803700f21f02021c597002e010c0598245006a1f2401b87cd0f7e136400182f1020601cc3de4043802a17442cb8089006500de67c82e5009d008617a87de8033120c37082dd1b8e33946314015887200542e8823b00850056182823b0ac600547868e971afe045c0868109013a3d5c0b08016802b00d400a8199003215fc1828563054e00dc2248255052e04340858021023e0b2200cc3051b423d2c0848f72801f006400740138ba2004a04bc6970c6a08c425c84b307060e140fa8c990cf632b204acd1b0d721f7a045c5cd006501de0c182e303b20b6c2e5826a80b721ec055886c800f0284003850f00b6051409f8a4480b7001c050850f00ee016a042c7e5104a218406a885c8103000c019403f8b9a00fa009c23b002501d616b81d919c1008e011882280d71ae4023406981b6017a022c23b008901960ec80e10a4a1942009c01300bd008e01187de80c3040c16c8431014a1b3c74984b1095e194202dcb1f163a143c5834059814a1b3a02ac55700021612025c5d119d1010641e843b085e1e4a01fc23b00d500ce1758f55001100c602a8f4c804f10d401f401380620212004c009002601845b34013804e309400980bb07f230740208a811c3200ca020c027184a004c1fc8c1d0176002405380eb184500ce0048a1f015a37ac61140098012004e0de8ae28013009c6128ae30196039c1fa80bb07f2307406c860500123a7c73f8065184500265718027184a0fe460e80bb07ea00245b38df30b522a0409e801280132b8c0658e8302d6009c61283f9183a02ec0958009025a04cc1d98b1b1826016c695402795c6207c0138c2700662d9c09a801680673aec0138f49002d009e0258119009601040198c2315c6032c073802716ce01640958009026619e46958c1300be0ecc06c8c1d0c0a06140d681b9176a0a145fa404b95c62c6c025806916cd012e58d80410066308c07e805915c6032c073812b027a04fc5408c13012a026c2828511143e0ecc02f8bf5015a30740dc81d2808307dc571807500962d9c0208b1b00d304b46f9404183ee01d4020808100962d9c0198c2302b6016403481330116016c60940818096025a02ccdf315c5012e0408ae30196039c7638a81009604ac0a88b1b1bee257a020c075010200cc6118ae301ce010407e8c6b183a3b1c540839b009605446df8b1a80972b8c0258eb700be02f41168717143d010604b8059010201d45b3803318462b8c6f9804115c6032c073812b025a04cc06c8b1b1826181408e805b0cfe287c1ca80f880eb02040198c2315c6032c07380750bce0da41b78c1d1832100c7408d5700123a0c5b340818066308c058809f16cd01d60198c2315c6032c0738075013e02042f3409f8066308c04f80a71d6e055454040758ad600cc6118ae316ce02c403a8eb106d20dbc0048669183a3a0460c408186de0162034cb670266304c004812d16360d3c02f8e9d042a2ed40d68135184e3a2460e8ee5072a02c457180e7004e08fc1e6858301c500ce5718081163600cc054816b02520f441ca8dfb1502028c0348dc281533b745b34033828204f40198c268103020405480c501e902a6773809795c600246f94081823a287c6138ae3019604645b381350c21016e125821500b6017a032c0651831018605480a3143e37ec540405b835a2ed202cc3f11831010e7ab805e806737ac540401382322c6a005c03311ea010c4cc801301ba) (ReplayFast.packedGroup 5 0xb2008c01100320be400b401980220bb400381090072323c01e808f04760212008c011002e001c009c013191e08ea009c5a50b9a01a2008c0111f461b842ec8003109a380c3fe40118256001c4d58040800f208c17980071046213400880190ff90046009883d104610ac0088847072e012441f4011909a13dc0084013802610bc41f4013904621342a985af0dc2014c3e04011803a1f02007c03710420b843ec40018002001401a806b0019001600085d1000a14246c0883500021ae400682030fe238d40018816800b003c00280010b2e080c008853f002602242248f1b002e1fac06a800c802700440008203001e005c00282f10b2e004c026808907b6018442940138002080c0088037002e001421a80cd0d9e137401a4011801e00142cb801710fe2184026808907b611240a58f1b0fe1003e00280010562174401940058002003400a88350406174400a809109b2004c36a868b0a7e005414f854d105e33a417680948003001c0028037001a000400b80350022006c0cd8ce5001d006e40580271005004601a8015002e008c118801505d600cc01b81f705ea1fe411d8547009e0232007c2f105b5001e001800c800b003400a8001106a001c78d80050856005400b82f110c213cc43f8f55070601943e84007802e218443f87b7002a20d43f8801501320bea002c449009a02d406889431ae100060068001000a3afc2448003002a3d5400387f9106a151c0cd86d71a161efc27784e3105e127441640079eaa005c0038017001e201c40580790ff9003e26c801705e2091c71086cf18da3ec401a40079eaa205c43f88711c6e193432785db01260e0404b87d0800b122400180150a12005c176830f000a017c2dc800f000e026c26d884c800f136403e8006801f1f7c3fc80111069001618782ed0006005400b82990afe0bac00240078fba1fac08185471a81001603987f1102e20d443f84f50456091c08181071eaa04c400d4001802a000c1758005087e00042ab80071e5a020c2c64007800a000c00a85090aae165c153800f0b72005c7aa80071f3a3c2c03840078042001c02e806f0225001e00b80e912921f5c0034021802e01645e682f10041003e002843f00a9001600185571d2e19cc78d803b002a001401485570ce63a5c2848597002e014403682a7001e021c092807a801f005c0318511001e00aa028cf2d052500ee00a8017047601647aa80508053155c74b828b0b2e00ec2ab8e97050a00a4712409b902e1fc42d6883480cb040c03240838b720a42036c00f00da2522007c00f002e01b6006806d0135003e006806d0256020c007409b86060202041c3010101)) (q (ReplayFast.packedGroup 4 0xc00580070022004c64780070115004e02d87de80231734022400b8006001c2e682b10065001e01b858f002a396400180070016200c41285470336091c36b86d50d9e18d431e8c6d003e1f941898d7510a60f7435d885b00963b3442c80770f85002e72c8854800f000c00884f3002a00dc2c782eb0f92002c405882905ce076436b8f15000d0046012838309e6000c00a803709b2163c36b86cf0d1a00cc17585d10016155c34e801103ee35d479b80230856001c0ec8c670f89004600880c303b21ed2008c7df03ae1efa002c0010ac600140038e5906223d9c009842b1056005c41a887100221fc40ed86371122140c03f864d00063a5440b401190fe21c41ee80070022158c28580190d22095a00cc4db00ae01fc44840179cb22182009c3111cb22d0478d84ed10c2386c1be84db106a21c43f888910b2a076c228835100ce3c7c62b86770d621a841d18cd303fa11f2002c09f000900461be838110ad001e4268011000e213a008c00d0002396441d8011002e3e0c3678c6d002a208c00180131d2a1f8200bc0151046151c00180138fb61c6c10240118022151c00187fc802335d441e8f830d9e1a347c6883e800f00340038013002e004442685a5006e0be400c88410a8a00bc0d280311085006617c884d006e004421b81a50006) (q (ReplayFast.packedGroup 2 0x400187d08003000c00480010b4a173401f8f910086001a001c005000200d401b85a50006173400340098002169403a400180060014000808b000a005400480370b9a001c01a4009802a17343ec800f000f011c0044005800e00142e68c8f0101001e00387f10016001600380150009002e0fb803f000f) (ReplayFast.packedGroup 0 0x1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19372 : (runProg 6 (evenMask 217) (s19372,get4 s19372 0) p19372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h11 h32 h48 h64 h74 h78 h86 h91 h96 h100 h106 h110 h112 h120 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u75 := (R u11 Z493 11)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have good : Claims4 f s19372 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5359 u102 102) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1143,Z6795,Z1143,Z1143⟩,⟨Z2216,(R Z7717 u64 64),Z2216,Z2216⟩,Z3413⟩,⟨⟨(R Z302 u3 3),(R (R (R Z5822 u48 48) u109 109) u112 112),(R Z302 u3 3),(R Z302 u3 3)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z7000 u64 64),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,Z2648,Z3719⟩,⟨⟨Z599,(R Z6158 u74 74),Z599,Z599⟩,⟨(R u91 Z1590 91),Z7314,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u53 Z2822 53),(R (R (R Z4164 u48 48) u86 86) u112 112)⟩,⟨⟨Z877,Z6502,Z877,Z877⟩,⟨(R u53 Z1879 53),(R Z7478 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3097,(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5417 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,Z6850,Z1182,Z1182⟩,⟨(R Z2316 u46 46),Z7757,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3488⟩,⟨⟨(R u4 Z335 4),Z5854,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1418 u27 27),(R (R Z7067 u64 64) u74 74),(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R (R Z2713 u100 100) u120 120),Z3786⟩,⟨⟨(R u78 Z692 78),Z6298,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1618 32),(R Z7369 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u57 Z2921 57),(R (R Z4288 u48 48) u112 112)⟩,⟨⟨(R u91 Z954 91),Z6562,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1998,Z7536,Z1998,Z1998⟩,(R (R Z3182 u46 46) u64 64),(R (R (R Z5038 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5681 u102 102) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6926,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2445,(R Z7836 u64 64),Z2445,Z2445⟩,Z3581⟩,⟨⟨(R u68 Z373 68),Z5998,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1474,(R Z7096 u74 74),Z1474,Z1474⟩,(R u117 Z2739 117),Z3859⟩,⟨⟨(R u11 Z718 11),Z6362,(R u11 Z718 11),(R u11 Z718 11)⟩,⟨Z1724,(R Z7422 u64 64),Z1724,Z1724⟩,(R u57 Z2948 57),(R (R Z4526 u48 48) u112 112)⟩,⟨⟨(R u68 Z1002 68),Z6666,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,Z7634,Z2030,Z2030⟩,Z3259,(R (R (R (R Z5131 u48 48) u86 86) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5736 u48 48) u112 112) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1299,Z6954,Z1299,Z1299⟩,Z2572,Z3637⟩,⟨⟨(R (R u11 (R Z514 u3 3) 11) u27 27),Z6077,(R (R u11 (R Z514 u3 3) 11) u27 27),(R (R u11 (R Z514 u3 3) 11) u27 27)⟩,⟨(R u32 Z1511 32),(R Z7135 u74 74),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u53 Z2759 53),Z3882⟩,⟨⟨(R Z752 u75 75),Z6453,(R Z752 u75 75),(R Z752 u75 75)⟩,⟨(R Z1814 u100 100),Z7447,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z3037 121),(R (R Z4662 u48 48) u112 112)⟩,⟨⟨(R u117 Z1064 117),(R Z6734 u74 74),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7665,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3351,(R (R (R Z5251 u48 48) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5388 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1158,Z6818,Z1158,Z1158⟩,⟨(R Z2238 u75 75),Z7730,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3420⟩,⟨⟨(R Z307 u3 3),(R (R Z5840 u48 48) u112 112),(R Z307 u3 3),(R Z307 u3 3)⟩,⟨(R u91 Z1376 91),Z7010,(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2666,Z3729⟩,⟨⟨(R u78 Z628 78),Z6238,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1594,Z7337,Z1594,Z1594⟩,(R u117 Z2846 117),(R Z4178 u86 86)⟩,⟨⟨Z888,(R Z6530 u64 64),Z888,Z888⟩,⟨(R u117 Z1913 117),(R Z7488 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R Z3101 u122 122),(R (R Z4919 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5559 u48 48) u109 109) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1190 32),(R Z6873 u64 64),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2321,(R Z7768 u64 64),Z2321,Z2321⟩,Z3495⟩,⟨⟨(R u4 Z345 4),(R Z5865 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1430 91),(R Z7071 u74 74),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2718 u100 100) u120 120),Z3803⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z6310,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z7395,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u57 Z2928 57),(R Z4306 u126 126)⟩,⟨⟨Z970,Z6577,Z970,Z970⟩,⟨Z2008,(R Z7556 u64 64),Z2008,Z2008⟩,Z3230,Z5042⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R (R Z5689 u48 48) u102 102) u112 112) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1253 57),Z6932,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2449 u109 109) u112 112),Z3591⟩,⟨⟨Z384,Z6018,Z384,Z384⟩,⟨Z1495,(R Z7110 u74 74),Z1495,Z1495⟩,(R u117 Z2745 117),Z3864⟩,⟨⟨Z725,Z6394,Z725,Z725⟩,⟨(R u106 Z1746 106),Z7426,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 Z2955 57),(R (R Z4596 u48 48) u112 112)⟩,⟨⟨(R u68 Z1010 68),(R Z6710 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2046,Z7641,Z2046,Z2046⟩,(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R (R Z5165 u48 48) u86 86) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5796 u48 48) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1308,Z6972,Z1308,Z1308⟩,Z2598,Z3647⟩,⟨⟨(R u11 (R u4 Z551 4) 11),(R Z6100 u64 64),(R u11 (R u4 Z551 4) 11),(R u11 (R u4 Z551 4) 11)⟩,⟨(R u78 Z1532 78),(R Z7161 u74 74),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2763 53),Z4080⟩,⟨⟨(R Z757 u75 75),Z6466,(R Z757 u75 75),(R Z757 u75 75)⟩,⟨(R u4 Z1825 4),Z7455,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4669 u48 48) u112 112)⟩,⟨⟨Z1084,(R Z6742 u74 74),Z1084,Z1084⟩,⟨(R u121 Z2125 121),(R Z7677 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3357,(R Z5281 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5398 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1164,(R Z6828 u64 64),Z1164,Z1164⟩,⟨(R (R Z2264 u42 42) u48 48),Z7739,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3427⟩,⟨⟨Z323,(R (R (R Z5845 u48 48) u112 112) u126 126),Z323,Z323⟩,⟨(R u91 (R Z1390 u75 75) 91),(R Z7026 u64 64),(R u91 (R Z1390 u75 75) 91),(R u91 (R Z1390 u75 75) 91)⟩,Z2672,Z3738⟩,⟨⟨Z639,Z6262,Z639,Z639⟩,⟨(R u91 Z1598 91),Z7347,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2880 u64 64),(R (R Z4226 u48 48) u112 112)⟩,⟨⟨(R Z913 u86 86),Z6538,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1948 u46 46),Z7510,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4977 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1197 32),(R Z6885 u74 74),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2414,(R Z7795 u64 64),Z2414,Z2414⟩,Z3527⟩,⟨⟨(R u4 Z352 4),Z5966,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1447,(R Z7077 u74 74),Z1447,Z1447⟩,(R u53 Z2725 53),Z3826⟩,⟨⟨(R u11 Z710 11),Z6338,(R u11 Z710 11),(R u11 Z710 11)⟩,⟨Z1659,Z7401,Z1659,Z1659⟩,(R u121 Z2938 121),(R Z4406 u120 120)⟩,⟨⟨(R u4 Z980 4),Z6610,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2018,(R Z7577 u64 64),Z2018,Z2018⟩,(R Z3235 u64 64),(R (R Z5061 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5698 u102 102) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),Z6938,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 (R u53 Z2518 53) 57),Z3596⟩,⟨⟨(R u65 Z430 65),(R Z6030 u74 74),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,(R (R Z7117 u64 64) u74 74),Z1499,Z1499⟩,(R u117 Z2751 117),Z3874⟩,⟨⟨Z735,Z6409,Z735,Z735⟩,⟨Z1782,Z7432,Z1782,Z1782⟩,(R u57 Z3010 57),(R (R (R Z4622 u48 48) u109 109) u112 112)⟩,⟨⟨(R u68 Z1016 68),Z6719,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z7646,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z5176 u48 48) u86 86) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z5800 u48 48) u112 112) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1315,(R Z6981 u64 64),Z1315,Z1315⟩,(R Z2610 u122 122),Z3682⟩,⟨⟨(R u4 Z560 4),(R Z6122 u74 74),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1556 32),(R (R Z7172 u64 64) u74 74),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u53 Z2808 53),(R (R Z4094 u48 48) u112 112)⟩,⟨⟨(R u78 Z786 78),Z6482,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1833 4),Z7465,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z3075 u64 64),Z4676⟩,⟨⟨Z1093,Z6779,Z1093,Z1093⟩,⟨(R u110 (R u106 Z2173 106) 110),Z7691,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3376,(R (R (R Z5296 u48 48) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5402 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1175,(R Z6838 u64 64),Z1175,Z1175⟩,⟨(R u106 Z2272 106),(R Z7747 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3469⟩,⟨⟨Z330,(R (R (R Z5849 u48 48) u112 112) u120 120),Z330,Z330⟩,⟨Z1394,(R Z7053 u74 74),Z1394,Z1394⟩,Z2684,Z3763⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z6286,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u32 Z1611 32),Z7360,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u57 Z2916 57),Z4258⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z6549,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨Z1982,Z7525,Z1982,Z1982⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z5022 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5583 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z6900 u64 64) u74 74),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2418,(R Z7822 u64 64),Z2418,Z2418⟩,Z3540⟩,⟨⟨(R u68 Z366 68),Z5982,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1470,(R Z7087 u74 74),Z1470,Z1470⟩,(R u53 Z2735 53),Z3833⟩,⟨⟨Z714,Z6350,Z714,Z714⟩,⟨(R u65 Z1700 65),(R Z7410 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2943 121),(R (R (R Z4488 u48 48) u102 102) u112 112)⟩,⟨⟨(R u4 Z987 4),(R Z6628 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2026,Z7621,Z2026,Z2026⟩,Z3247,(R Z5074 u86 86)⟩⟩,⟨⟨⟨Z175,(R (R Z5732 u48 48) u112 112),Z175,Z175⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6944,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u121 (R u117 Z2544 117) 121),Z3617⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z6054,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1504 32),(R Z7126 u74 74),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u53 Z2755 53),Z3878⟩,⟨⟨Z745,Z6442,Z745,Z745⟩,⟨Z1802,Z7438,Z1802,Z1802⟩,(R u121 Z3027 121),(R (R Z4654 u48 48) u112 112)⟩,⟨⟨(R u53 Z1032 53),Z6728,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z7652,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,Z3331,(R (R Z5192 u86 86) u126 126)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R (R Z5818 u48 48) u109 109) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1336 u122 122),(R Z6991 u64 64),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2634,Z3689⟩,⟨⟨(R u4 Z566 4),(R Z6138 u74 74),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1563 32),Z7301,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u53 Z2818 53),(R Z4122 u86 86)⟩,⟨⟨(R u65 Z845 65),(R Z6491 u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),Z7472,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3086,(R (R Z4714 u120 120) u126 126)⟩,⟨⟨Z1130,Z6787,Z1130,Z1130⟩,⟨(R u11 Z2198 11),(R Z7704 u64 64),(R u11 Z2198 11),(R u11 Z2198 11)⟩,Z3384,(R (R Z5333 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5366 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1150,Z6800,Z1150,Z1150⟩,⟨Z2220,Z7720,Z2220,Z2220⟩,Z3415⟩,⟨⟨(R Z303 u3 3),(R (R Z5837 u109 109) u126 126),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨(R u91 Z1368 91),Z7003,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2660,Z3725⟩,⟨⟨Z615,(R Z6162 u74 74),Z615,Z615⟩,⟨(R u91 Z1591 91),(R Z7331 u64 64),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u117 Z2843 117),(R Z4166 u86 86)⟩,⟨⟨Z882,Z6509,Z882,Z882⟩,⟨(R u53 Z1885 53),Z7481,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3098,(R Z4904 u86 86)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5525 u48 48) u102 102) u112 112),Z35,Z35⟩,⟨(R u32 Z1184 32),Z6857,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2318 u46 46),(R Z7758 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3489⟩,⟨⟨(R u4 Z339 4),Z5856,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1422 91),(R Z7068 u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2715 u100 100) u120 120),Z3789⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z6302,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1620 32),(R Z7376 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u57 Z2922 57),Z4290⟩,⟨⟨(R u91 Z958 91),(R Z6566 u64 64),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2000,Z7540,Z2000,Z2000⟩,(R Z3183 u46 46),(R (R Z5039 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R Z158 u3 3) 4),(R (R Z5682 u102 102) u109 109),(R u4 (R Z158 u3 3) 4),(R u4 (R Z158 u3 3) 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z6929,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2446,(R Z7841 u64 64),Z2446,Z2446⟩,Z3585⟩,⟨⟨(R u68 Z377 68),Z6002,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1476,(R Z7107 u74 74),Z1476,Z1476⟩,(R u117 Z2740 117),Z3860⟩,⟨⟨Z719,Z6370,Z719,Z719⟩,⟨(R Z1734 u42 42),Z7423,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 Z2950 57),(R (R Z4528 u48 48) u112 112)⟩,⟨⟨(R u68 Z1004 68),(R Z6670 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,Z7635,Z2033,Z2033⟩,Z3260,(R (R (R Z5141 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5737 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1300,Z6957,Z1300,Z1300⟩,Z2576,Z3641⟩,⟨⟨(R u11 (R Z515 u3 3) 11),Z6078,(R u11 (R Z515 u3 3) 11),(R u11 (R Z515 u3 3) 11)⟩,⟨(R u32 Z1513 32),(R (R Z7136 u64 64) u74 74),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u53 Z2760 53),Z3883⟩,⟨⟨(R Z753 u75 75),Z6454,(R Z753 u75 75),(R Z753 u75 75)⟩,⟨(R Z1815 u100 100),Z7448,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4664 u48 48) u112 112)⟩,⟨⟨(R u117 Z1065 117),(R Z6736 u74 74),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7666 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3352,(R (R Z5254 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z5390 u48 48) u109 109) u112 112),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1160,Z6821,Z1160,Z1160⟩,⟨(R Z2239 u75 75),(R Z7731 u64 64),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3422⟩,⟨⟨Z317,(R (R Z5842 u48 48) u112 112),Z317,Z317⟩,⟨(R u91 Z1378 91),(R Z7015 u64 64),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2667,Z3732⟩,⟨⟨(R u78 Z631 78),Z6242,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1595,Z7338,Z1595,Z1595⟩,(R u117 Z2847 117),(R (R Z4182 u86 86) u126 126)⟩,⟨⟨Z890,(R Z6532 u64 64),Z890,Z890⟩,⟨Z1931,Z7501,Z1931,Z1931⟩,(R Z3102 u122 122),(R (R Z4930 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5564 u109 109) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1191 32),(R Z6877 u64 64),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2401,Z7776,Z2401,Z2401⟩,Z3498⟩,⟨⟨(R u4 Z346 4),Z5867,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1435,(R Z7072 u74 74),Z1435,Z1435⟩,(R u53 Z2721 53),Z3806⟩,⟨⟨Z705,Z6318,Z705,Z705⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z7396 u64 64),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u57 Z2929 57),(R (R Z4394 u48 48) u112 112)⟩,⟨⟨(R u4 Z973 4),(R Z6597 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2010,(R Z7566 u64 64),Z2010,Z2010⟩,(R Z3232 u64 64),Z5044⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5690 u48 48) u102 102) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1254 57),Z6934,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2450 u109 109) u112 112),Z3593⟩,⟨⟨(R u11 (R u1 Z389 1) 11),Z6022,(R u11 (R u1 Z389 1) 11),(R u11 (R u1 Z389 1) 11)⟩,⟨Z1496,(R Z7112 u74 74),Z1496,Z1496⟩,(R u117 Z2747 117),Z3866⟩,⟨⟨Z729,(R Z6398 u64 64),Z729,Z729⟩,⟨(R (R Z1761 u100 100) u102 102),Z7428,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u57 Z3000 57),Z4598⟩,⟨⟨(R u68 Z1012 68),(R Z6712 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2052 u48 48),(R Z7642 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z5172 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5797 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1310,Z6973,Z1310,Z1310⟩,Z2599,Z3651⟩,⟨⟨(R u11 (R u4 Z554 4) 11),(R Z6110 u74 74),(R u11 (R u4 Z554 4) 11),(R u11 (R u4 Z554 4) 11)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R Z7162 u64 64) u74 74),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),Z4088⟩,⟨⟨Z758,Z6469,Z758,Z758⟩,⟨(R u4 Z1827 4),(R Z7460 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3052,(R (R Z4670 u48 48) u112 112)⟩,⟨⟨Z1087,(R Z6746 u74 74),Z1087,Z1087⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z7681 u64 64),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3359,(R (R (R Z5285 u48 48) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1165,Z6831,Z1165,Z1165⟩,⟨(R Z2266 u42 42),(R Z7740 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3430⟩,⟨⟨Z327,(R (R Z5846 u48 48) u112 112),Z327,Z327⟩,⟨(R u91 (R Z1391 u75 75) 91),(R Z7030 u64 64),(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,Z2677,Z3739⟩,⟨⟨(R Z651 u109 109),Z6266,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1599,(R Z7352 u64 64),Z1599,Z1599⟩,(R Z2881 u64 64),(R Z4238 u120 120)⟩,⟨⟨Z914,Z6541,Z914,Z914⟩,⟨(R Z1949 u46 46),(R Z7511 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4994 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5569 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1198,(R Z6886 u74 74),Z1198,Z1198⟩,⟨Z2415,(R Z7807 u64 64),Z2415,Z2415⟩,Z3530⟩,⟨⟨(R u4 Z353 4),Z5970,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1448,(R Z7080 u74 74),Z1448,Z1448⟩,(R u53 Z2728 53),Z3827⟩,⟨⟨(R u11 Z711 11),Z6342,(R u11 Z711 11),(R u11 Z711 11)⟩,⟨(R u1 Z1663 1),Z7403,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2939 121),Z4410⟩,⟨⟨(R u4 Z982 4),Z6618,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2021,Z7586,Z2021,Z2021⟩,Z3237,(R Z5064 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5718 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),Z6940,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 (R u53 Z2524 53) 57),Z3613⟩,⟨⟨(R u65 Z431 65),Z6042,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1500,(R Z7118 u74 74),Z1500,Z1500⟩,(R u117 Z2752 117),Z3875⟩,⟨⟨Z739,Z6418,Z739,Z739⟩,⟨(R Z1787 u3 3),(R Z7433 u64 64),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u57 Z3011 57),(R (R (R Z4624 u48 48) u109 109) u112 112)⟩,⟨⟨Z1018,Z6720,Z1018,Z1018⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z7649,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,Z3317,(R (R (R Z5177 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z225,(R (R Z5801 u48 48) u112 112),Z225,Z225⟩,⟨Z1316,Z6984,Z1316,Z1316⟩,(R Z2611 u122 122),Z3683⟩,⟨⟨(R u4 Z561 4),(R Z6126 u74 74),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1557 32),Z7295,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2809 53),(R (R Z4096 u48 48) u112 112)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6486,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1834 4),Z7466,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z3083,(R Z4678 u120 120)⟩,⟨⟨Z1098,Z6781,Z1098,Z1098⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z7695,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,Z3378,(R (R Z5297 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5406 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1178,Z6842,Z1178,Z1178⟩,⟨(R u106 Z2284 106),Z7748,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3470⟩,⟨⟨Z332,(R (R (R Z5850 u48 48) u112 112) u126 126),Z332,Z332⟩,⟨(R u32 Z1405 32),(R Z7056 u74 74),(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2690,Z3776⟩,⟨⟨(R u78 Z686 78),(R Z6290 u64 64),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1612 32),(R Z7361 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u57 Z2917 57),(R Z4265 u102 102)⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z6557,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1984,Z7529,Z1984,Z1984⟩,(R (R Z3179 u46 46) u64 64),(R (R (R Z5029 u48 48) u109 109) u112 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5656 u48 48) u102 102) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z6917,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2420,(R Z7826 u64 64),Z2420,Z2420⟩,Z3563⟩,⟨⟨(R u68 Z367 68),Z5989,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1471,(R Z7089 u74 74),Z1471,Z1471⟩,(R u53 Z2736 53),Z3837⟩,⟨⟨Z715,Z6354,Z715,Z715⟩,⟨Z1706,Z7412,Z1706,Z1706⟩,(R u121 Z2944 121),(R (R Z4506 u102 102) u126 126)⟩,⟨⟨(R u4 Z989 4),Z6630,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2027,(R Z7622 u64 64),Z2027,Z2027⟩,Z3256,(R (R Z5076 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5733 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),(R Z6945 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 (R u117 Z2550 117) 121),Z3619⟩,⟨⟨(R Z464 u42 42),Z6061,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1505,(R (R Z7127 u64 64) u74 74),Z1505,Z1505⟩,(R u53 Z2756 53),Z3879⟩,⟨⟨Z746,(R Z6446 u64 64),Z746,Z746⟩,⟨Z1803,Z7442,Z1803,Z1803⟩,(R u121 Z3028 121),(R (R Z4656 u48 48) u112 112)⟩,⟨⟨(R u53 Z1038 53),(R Z6730 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,Z7658,Z2083,Z2083⟩,Z3337,(R Z5196 u102 102)⟩⟩,⟨⟨⟨(R (R Z277 u86 86) u102 102),(R (R (R (R Z5819 u48 48) u109 109) u112 112) u120 120),(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨(R (R Z1337 u74 74) u122 122),Z6992,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,Z2635,Z3690⟩,⟨⟨(R u68 Z589 68),(R Z6142 u74 74),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1567,Z7304,Z1567,Z1567⟩,(R u53 Z2819 53),(R Z4134 u86 86)⟩,⟨⟨(R u65 Z851 65),(R Z6492 u64 64),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z7473 u64 64),Z1871,Z1871⟩,Z3088,(R Z4718 u120 120)⟩,⟨⟨Z1132,Z6788,Z1132,Z1132⟩,⟨(R u11 Z2204 11),Z7706,(R u11 Z2204 11),(R u11 Z2204 11)⟩,Z3385,Z5334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5371 u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1151,(R Z6805 u64 64),Z1151,Z1151⟩,⟨Z2221,Z7721,Z2221,Z2221⟩,Z3417⟩,⟨⟨(R Z304 u3 3),(R (R Z5838 u48 48) u112 112),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R u91 Z1372 91),Z7007,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2661,Z3726⟩,⟨⟨Z618,(R (R Z6166 u64 64) u74 74),Z618,Z618⟩,⟨(R u91 Z1592 91),Z7333,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u117 Z2844 117),(R Z4170 u86 86)⟩,⟨⟨Z885,Z6510,Z885,Z885⟩,⟨(R u53 Z1891 53),Z7486,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R Z3099 u122 122),(R Z4907 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5535 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1186,(R Z6862 u64 64),Z1186,Z1186⟩,⟨(R Z2319 u46 46),(R Z7762 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3491⟩,⟨⟨(R u4 Z340 4),(R Z5859 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1424 91),(R Z7069 u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2716 u100 100),Z3799⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z6306,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u32 Z1623 32),Z7385,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u57 Z2926 57),Z4294⟩,⟨⟨(R u91 Z961 91),(R Z6568 u64 64),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2001,(R Z7545 u64 64),Z2001,Z2001⟩,Z3211,(R (R (R Z5040 u48 48) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5687 u48 48) u102 102) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1235,Z6930,Z1235,Z1235⟩,⟨Z2447,(R Z7842 u64 64),Z2447,Z2447⟩,Z3586⟩,⟨⟨(R u68 Z378 68),Z6006,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1479,(R Z7108 u74 74),Z1479,Z1479⟩,(R u117 Z2742 117),Z3861⟩,⟨⟨(R u11 Z722 11),Z6377,(R u11 Z722 11),(R u11 Z722 11)⟩,⟨(R Z1736 u42 42),Z7424,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 Z2951 57),(R Z4592 u109 109)⟩,⟨⟨(R u68 Z1006 68),(R Z6672 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2040,Z7637,Z2040,Z2040⟩,Z3263,(R (R (R Z5158 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5743 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1302,Z6965,Z1302,Z1302⟩,Z2581,Z3642⟩,⟨⟨(R (R u11 (R Z517 u3 3) 11) u27 27),Z6082,(R (R u11 (R Z517 u3 3) 11) u27 27),(R (R u11 (R Z517 u3 3) 11) u27 27)⟩,⟨(R u32 Z1515 32),(R (R Z7151 u64 64) u74 74),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u53 Z2761 53),Z3884⟩,⟨⟨(R Z754 u75 75),Z6457,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R Z1816 u100 100),Z7451,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z3039 121),(R (R (R Z4666 u48 48) u112 112) u126 126)⟩,⟨⟨(R u117 Z1067 117),(R Z6740 u74 74),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7672 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3353,(R (R Z5261 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5395 u109 109) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1161,Z6823,Z1161,Z1161⟩,⟨(R Z2241 u75 75),(R Z7732 u64 64),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3424⟩,⟨⟨Z321,(R (R (R Z5843 u48 48) u112 112) u120 120),Z321,Z321⟩,⟨(R u91 (R Z1388 u75 75) 91),(R Z7021 u64 64),(R u91 (R Z1388 u75 75) 91),(R u91 (R Z1388 u75 75) 91)⟩,Z2668,Z3733⟩,⟨⟨(R u78 Z633 78),Z6246,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u91 Z1596 91),Z7340,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u117 Z2848 117),(R Z4186 u86 86)⟩,⟨⟨Z899,Z6533,Z899,Z899⟩,⟨Z1937,Z7502,Z1937,Z1937⟩,(R Z3104 u122 122),(R (R Z4945 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5566 u48 48) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1193 32),(R Z6882 u64 64),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2412,Z7785,Z2412,Z2412⟩,Z3500⟩,⟨⟨(R u4 Z347 4),Z5954,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1436,(R Z7074 u74 74),Z1436,Z1436⟩,(R u53 Z2722 53),Z3808⟩,⟨⟨(R u11 Z706 11),Z6322,(R u11 Z706 11),(R u11 Z706 11)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z7397 u64 64),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u121 Z2936 121),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R u4 Z976 4),Z6602,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2012,Z7567,Z2012,Z2012⟩,(R Z3233 u64 64),Z5048⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R (R Z5691 u48 48) u102 102) u112 112) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6936,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R (R Z2451 u109 109) u112 112),Z3594⟩,⟨⟨(R u1 Z392 1),(R Z6026 u64 64),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,(R Z7113 u74 74),Z1497,Z1497⟩,(R u117 Z2748 117),Z3868⟩,⟨⟨Z733,(R Z6400 u64 64),Z733,Z733⟩,⟨Z1765,Z7429,Z1765,Z1765⟩,(R u57 Z3001 57),(R Z4606 u120 120)⟩,⟨⟨(R u68 Z1013 68),Z6715,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2055 u48 48),Z7643,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z5174 u48 48) u86 86) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1311,Z6976,Z1311,Z1311⟩,Z2602,Z3671⟩,⟨⟨(R u11 (R u4 Z555 4) 11),(R Z6114 u74 74),(R u11 (R u4 Z555 4) 11),(R u11 (R u4 Z555 4) 11)⟩,⟨Z1553,(R (R Z7166 u64 64) u74 74),Z1553,Z1553⟩,Z2806,(R Z4092 u109 109)⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z6470,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u4 Z1828 4),Z7461,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z3073 u64 64),(R (R Z4672 u48 48) u112 112)⟩,⟨⟨Z1088,(R (R Z6747 u64 64) u74 74),Z1088,Z1088⟩,⟨(R u106 Z2164 106),(R Z7686 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3373,(R (R (R Z5294 u48 48) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5400 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1172,Z6833,Z1172,Z1172⟩,⟨(R (R Z2268 u42 42) u48 48),Z7742,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3441⟩,⟨⟨Z328,(R (R (R Z5847 u48 48) u112 112) u120 120),Z328,Z328⟩,⟨(R u91 (R Z1392 u75 75) 91),(R Z7035 u64 64),(R u91 (R Z1392 u75 75) 91),(R u91 (R Z1392 u75 75) 91)⟩,Z2678,Z3741⟩,⟨⟨(R u78 Z680 78),Z6270,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1603 u96 96),Z7353,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R Z2883 u64 64),(R Z4246 u126 126)⟩,⟨⟨(R Z915 u86 86),Z6545,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1977,Z7516,Z1977,Z1977⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4995 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5570 u48 48) u112 112) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1200 32),(R Z6890 u74 74),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2416,(R Z7816 u64 64),Z2416,Z2416⟩,Z3531⟩,⟨⟨(R u68 Z361 68),Z5974,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1453,(R (R Z7081 u64 64) u74 74),Z1453,Z1453⟩,(R u53 Z2729 53),Z3829⟩,⟨⟨(R u11 Z712 11),(R Z6346 u64 64),(R u11 Z712 11),(R u11 Z712 11)⟩,⟨(R u65 Z1689 65),Z7405,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2941 121),(R Z4414 u126 126)⟩,⟨⟨(R u4 Z984 4),Z6622,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2024,(R Z7596 u64 64),Z2024,Z2024⟩,Z3243,(R (R (R Z5066 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5725 u48 48) u109 109) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6941,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u57 (R u53 Z2525 53) 57),Z3614⟩,⟨⟨(R (R Z436 u74 74) u75 75),Z6046,(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨(R u32 Z1501 32),(R Z7120 u74 74),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2753,Z3876⟩,⟨⟨Z740,Z6425,Z740,Z740⟩,⟨(R Z1789 u3 3),Z7434,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u57 Z3013 57),(R (R Z4650 u48 48) u112 112)⟩,⟨⟨Z1023,Z6722,Z1023,Z1023⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z7650,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,Z3319,(R (R (R Z5188 u86 86) u120 120) u126 126)⟩⟩,⟨⟨⟨(R Z249 u14 14),Z5802,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1319,Z6986,Z1319,Z1319⟩,Z2613,Z3684⟩,⟨⟨(R u4 Z563 4),(R Z6129 u74 74),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1561 32),Z7297,(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R u53 Z2810 53),(R Z4106 u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z6489 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),(R Z7467 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3084,(R Z4686 u126 126)⟩,⟨⟨Z1100,Z6782,Z1100,Z1100⟩,⟨Z2189,(R Z7696 u64 64),Z2189,Z2189⟩,Z3380,(R (R Z5308 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5410 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1179,Z6846,Z1179,Z1179⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z7753 u64 64),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3471⟩,⟨⟨Z333,(R (R Z5851 u48 48) u112 112),Z333,Z333⟩,⟨(R u32 Z1406 32),(R Z7059 u74 74),(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2694,Z3778⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z6292 u64 64),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u32 Z1614 32),Z7364,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z2918 57),Z4278⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z6558,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1986,(R Z7530 u64 64),Z1986,Z1986⟩,(R Z3180 u64 64),(R (R Z5036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5673 u48 48) u102 102) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1231 u86 86) u120 120),Z6920,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2421,(R Z7831 u64 64),Z2421,Z2421⟩,Z3566⟩,⟨⟨(R u68 Z371 68),Z5990,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1472,(R Z7093 u74 74),Z1472,Z1472⟩,(R u117 Z2737 117),Z3854⟩,⟨⟨(R u11 Z716 11),Z6358,(R u11 Z716 11),(R u11 Z716 11)⟩,⟨Z1712,Z7417,Z1712,Z1712⟩,(R (R u121 Z2945 121) u122 122),Z4520⟩,⟨⟨(R u4 Z990 4),Z6646,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2028,(R Z7632 u64 64),Z2028,Z2028⟩,Z3257,(R (R (R Z5081 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1280 121),Z6948,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 (R u117 Z2551 117) 121),Z3620⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z6070,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1507,(R Z7129 u74 74),Z1507,Z1507⟩,(R u53 Z2757 53),Z3880⟩,⟨⟨Z747,(R Z6448 u64 64),Z747,Z747⟩,⟨Z1808,(R Z7443 u64 64),Z1808,Z1808⟩,(R u121 (R u91 Z3029 91) 121),(R (R (R Z4658 u48 48) u112 112) u120 120)⟩,⟨⟨(R u53 Z1041 53),(R Z6732 u74 74),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2095 57),(R Z7659 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3339,(R (R Z5201 u48 48) u112 112)⟩⟩,⟨⟨⟨Z281,(R (R (R Z5820 u48 48) u109 109) u112 112),Z281,Z281⟩,⟨(R (R Z1338 u74 74) u122 122),Z6995,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,Z2639,Z3691⟩,⟨⟨(R u68 Z590 68),(R Z6145 u74 74),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1568,Z7305,Z1568,Z1568⟩,(R u53 Z2820 53),(R Z4154 u86 86)⟩,⟨⟨Z859,Z6493,Z859,Z859⟩,⟨(R u53 Z1874 53),Z7476,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3095,(R Z4720 u120 120)⟩,⟨⟨Z1135,Z6791,Z1135,Z1135⟩,⟨(R u11 Z2207 11),Z7710,(R u11 Z2207 11),(R u11 Z2207 11)⟩,Z3386,(R (R (R Z5356 u48 48) u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5383 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1153,Z6812,Z1153,Z1153⟩,⟨Z2223,(R Z7722 u64 64),Z2223,Z2223⟩,Z3418⟩,⟨⟨(R Z306 u3 3),(R (R (R Z5839 u48 48) u112 112) u120 120),(R Z306 u3 3),(R Z306 u3 3)⟩,⟨(R u91 Z1374 91),(R Z7008 u64 64),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2665,Z3727⟩,⟨⟨(R Z621 u14 14),(R (R Z6168 u64 64) u74 74),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1593,Z7334,Z1593,Z1593⟩,(R u117 Z2845 117),(R (R Z4174 u86 86) u120 120)⟩,⟨⟨Z887,Z6512,Z887,Z887⟩,⟨(R u117 Z1909 117),(R Z7487 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z3100 u122 122),(R (R (R Z4914 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5552 u48 48) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u32 Z1187 32),Z6872,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2320 u46 46),(R Z7767 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3493⟩,⟨⟨(R u4 Z341 4),Z5861,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1429 91),(R Z7070 u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2717 u100 100) u120 120),Z3801⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z6309,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u32 Z1627 32),(R Z7387 u64 64),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u57 Z2927 57),(R Z4298 u120 120)⟩,⟨⟨Z966,Z6570,Z966,Z966⟩,⟨Z2003,Z7555,Z2003,Z2003⟩,Z3228,(R (R Z5041 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5688 u48 48) u102 102) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1242 57),(R Z6931 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7847 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3589⟩,⟨⟨(R u68 Z379 68),Z6010,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1485,(R Z7109 u74 74),Z1485,Z1485⟩,(R u117 Z2744 117),Z3862⟩,⟨⟨(R u11 Z723 11),Z6378,(R u11 Z723 11),(R u11 Z723 11)⟩,⟨(R Z1738 u42 42),Z7425,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u57 Z2953 57),(R (R Z4594 u48 48) u112 112)⟩,⟨⟨(R u68 Z1008 68),(R Z6708 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2042,Z7640,Z2042,Z2042⟩,(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R Z5161 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5789 u48 48) u109 109) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1305,(R Z6970 u64 64),Z1305,Z1305⟩,Z2582,Z3644⟩,⟨⟨(R u11 (R u4 Z548 4) 11),Z6094,(R u11 (R u4 Z548 4) 11),(R u11 (R u4 Z548 4) 11)⟩,⟨Z1518,(R (R Z7157 u64 64) u74 74),Z1518,Z1518⟩,(R u53 Z2762 53),Z3885⟩,⟨⟨(R Z756 u75 75),Z6462,(R Z756 u75 75),(R Z756 u75 75)⟩,⟨(R u4 Z1822 4),(R Z7452 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 (R u91 Z3040 91) 121),(R (R (R Z4668 u48 48) u112 112) u126 126)⟩,⟨⟨(R u117 Z1069 117),(R Z6741 u74 74),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z7676,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3355,(R (R Z5278 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5397 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1163,Z6827,Z1163,Z1163⟩,⟨Z2242,Z7735,Z2242,Z2242⟩,Z3425⟩,⟨⟨Z322,(R (R Z5844 u48 48) u112 112),Z322,Z322⟩,⟨(R u91 Z1389 91),Z7025,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2671,Z3735⟩,⟨⟨Z637,Z6253,Z637,Z637⟩,⟨(R u91 Z1597 91),(R Z7342 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2878,Z4198⟩,⟨⟨(R Z911 u86 86),Z6537,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1945 u46 46),Z7506,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5567 u48 48) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1195,(R Z6883 u64 64),Z1195,Z1195⟩,⟨Z2413,(R Z7786 u64 64),Z2413,Z2413⟩,Z3505⟩,⟨⟨(R u4 Z351 4),(R Z5958 u74 74),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1446 u96 96),(R Z7076 u74 74),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u53 Z2724 53),Z3823⟩,⟨⟨Z707,Z6326,Z707,Z707⟩,⟨(R (R u32 Z1632 32) u64 64),Z7400,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R u121 Z2937 121),Z4398⟩,⟨⟨(R u4 Z978 4),Z6606,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2014,Z7576,Z2014,Z2014⟩,(R Z3234 u64 64),(R Z5053 u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5692 u48 48) u102 102) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1268 121),Z6937,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 (R u53 Z2512 53) 57),Z3595⟩,⟨⟨(R u11 (R u1 Z398 1) 11),(R Z6028 u64 64),(R u11 (R u1 Z398 1) 11),(R u11 (R u1 Z398 1) 11)⟩,⟨Z1498,(R Z7116 u74 74),Z1498,Z1498⟩,(R u117 Z2749 117),Z3873⟩,⟨⟨Z734,Z6402,Z734,Z734⟩,⟨Z1773,Z7431,Z1773,Z1773⟩,(R u57 Z3002 57),(R Z4614 u126 126)⟩,⟨⟨(R u68 Z1015 68),Z6716,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2056 u48 48),Z7644,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z5175 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5799 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1313,Z6979,Z1313,Z1313⟩,(R Z2607 u122 122),Z3675⟩,⟨⟨(R u4 Z557 4),(R Z6118 u74 74),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1555 32),(R (R Z7171 u64 64) u74 74),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2807 53),(R (R Z4093 u48 48) u112 112)⟩,⟨⟨(R u78 Z785 78),Z6471,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1831 4),Z7462,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z3074 u64 64),Z4674⟩,⟨⟨Z1090,(R Z6778 u64 64),Z1090,Z1090⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z7687 u64 64),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3375,(R (R Z5295 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5401 u48 48) u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1174,Z6837,Z1174,Z1174⟩,⟨(R u106 Z2271 106),Z7746,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3462⟩,⟨⟨Z329,(R (R (R (R Z5848 u48 48) u112 112) u120 120) u126 126),Z329,Z329⟩,⟨(R u91 (R Z1393 u75 75) 91),(R Z7036 u64 64),(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩,Z2683,Z3756⟩,⟨⟨(R u78 Z681 78),Z6282,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1608 32),Z7356,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u57 Z2914 57),Z4250⟩,⟨⟨Z917,Z6546,Z917,Z917⟩,⟨Z1981,Z7520,Z1981,Z1981⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z5005 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5571 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1202 32),(R Z6899 u74 74),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2417,Z7820,Z2417,Z2417⟩,Z3538⟩,⟨⟨(R u68 Z365 68),Z5978,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1469,(R Z7084 u74 74),Z1469,Z1469⟩,(R u53 Z2732 53),Z3830⟩,⟨⟨Z713,(R Z6348 u64 64),Z713,Z713⟩,⟨(R u65 Z1698 65),Z7409,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2942 121),(R (R (R Z4486 u48 48) u102 102) u112 112)⟩,⟨⟨(R u4 Z986 4),(R Z6626 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2025,Z7599,Z2025,Z2025⟩,Z3245,(R (R Z5071 u86 86) u126 126)⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R (R Z5730 u109 109) u126 126),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6943,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u121 (R u117 Z2538 117) 121),Z3615⟩,⟨⟨(R Z461 u14 14),Z6050,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1502 32),(R Z7122 u74 74),(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u53 Z2754 53),Z3877⟩,⟨⟨Z741,Z6426,Z741,Z741⟩,⟨(R Z1791 u3 3),Z7436,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u121 Z3026 121),(R (R Z4652 u48 48) u112 112)⟩,⟨⟨(R u53 Z1027 53),Z6725,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7651 u64 64),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3323,(R (R Z5189 u86 86) u120 120)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R (R Z5817 u48 48) u109 109) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1325,Z6990,Z1325,Z1325⟩,Z2623,Z3686⟩,⟨⟨(R u4 Z564 4),(R Z6130 u74 74),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1562 32),Z7298,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u53 Z2817 53),(R Z4114 u126 126)⟩,⟨⟨(R u65 Z840 65),(R Z6490 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z7469,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3085,Z4690⟩,⟨⟨Z1129,Z6785,Z1129,Z1129⟩,⟨(R u11 Z2196 11),Z7703,(R u11 Z2196 11),(R u11 Z2196 11)⟩,Z3382,(R Z5309 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5414 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,(R Z6847 u64 64),Z1181,Z1181⟩,⟨Z2310,Z7756,Z2310,Z2310⟩,Z3472⟩,⟨⟨Z334,(R (R (R Z5852 u48 48) u112 112) u126 126),Z334,Z334⟩,⟨(R u32 Z1407 32),(R Z7060 u74 74),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2707,Z3780⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z6294,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u32 Z1617 32),Z7368,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u57 Z2920 57),(R (R Z4286 u48 48) u112 112)⟩,⟨⟨(R u91 Z948 91),Z6561,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1995,Z7533,Z1995,Z1995⟩,(R (R Z3181 u46 46) u64 64),(R (R Z5037 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R (R Z5680 u48 48) u102 102) u109 109) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z6923,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2444,(R Z7832 u64 64),Z2444,Z2444⟩,Z3568⟩,⟨⟨(R u68 Z372 68),Z5994,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1473,(R (R Z7094 u64 64) u74 74),Z1473,Z1473⟩,(R u117 Z2738 117),Z3858⟩,⟨⟨(R u11 Z717 11),Z6361,(R u11 Z717 11),(R u11 Z717 11)⟩,⟨Z1718,Z7421,Z1718,Z1718⟩,(R u57 Z2947 57),(R Z4524 u109 109)⟩,⟨⟨(R u68 Z999 68),Z6662,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2029,Z7633,Z2029,Z2029⟩,Z3258,(R (R (R Z5108 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z5735 u48 48) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1288,Z6953,Z1288,Z1288⟩,Z2560,Z3633⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z6074,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1509,(R Z7131 u74 74),Z1509,Z1509⟩,(R u53 Z2758 53),Z3881⟩,⟨⟨Z751,Z6450,Z751,Z751⟩,⟨(R Z1813 u100 100),Z7444,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z3036 121),(R (R (R Z4660 u48 48) u112 112) u120 120)⟩,⟨⟨(R u53 Z1043 53),(R Z6733 u74 74),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2102 57),Z7661,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3341,(R (R Z5228 u48 48) u112 112)⟩⟩,⟨⟨⟨Z301,(R (R (R (R Z5821 u48 48) u109 109) u112 112) u126 126),Z301,Z301⟩,⟨(R (R Z1339 u74 74) u122 122),Z6999,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,Z2647,Z3692⟩,⟨⟨(R u68 Z592 68),(R Z6146 u74 74),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1569,(R Z7306 u64 64),Z1569,Z1569⟩,(R u53 Z2821 53),(R (R (R Z4162 u48 48) u86 86) u112 112)⟩,⟨⟨Z864,Z6494,Z864,Z864⟩,⟨(R u53 Z1877 53),Z7477,(R u53 Z1877 53),(R u53 Z1877 53)⟩,Z3096,(R Z4722 u126 126)⟩,⟨⟨Z1137,(R Z6792 u64 64),Z1137,Z1137⟩,⟨Z2210,(R Z7711 u64 64),Z2210,Z2210⟩,Z3412,(R Z5357 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19372 ok19372)
