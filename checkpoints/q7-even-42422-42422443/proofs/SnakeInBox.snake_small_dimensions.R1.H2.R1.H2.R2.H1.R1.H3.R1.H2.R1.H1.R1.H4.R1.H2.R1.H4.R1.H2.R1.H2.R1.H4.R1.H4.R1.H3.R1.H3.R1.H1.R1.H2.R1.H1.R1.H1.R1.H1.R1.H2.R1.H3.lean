import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s27909 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 122059078811710) (lf 155653)) (node (lf 1368103) (lf 1144046255204073500) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 9371981933915436531796) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315497005) (lf 14899331086) (lf 7315497005) (lf 7315497005))) (node (node (lf 5033271307) (lf 360453) (lf 5033271307) (lf 5033271307)) (node (lf 8781442908838841073806) (lf 139646432886828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307530389) (lf 1022401787740766228) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056371) (lf 7674584207470803320854) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 954876379626373198) (lf 10134659219) (lf 10134659219)) (node (lf 68723570745373) (lf 125356003328046) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232471756) (lf 15235530972) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3211529) (lf 122056125956122) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 95661135872028) (lf 33537319477269) (lf 33537319477269)) (node (lf 7047028807) (lf 7822347331036307374138) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 972854491232059404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 7674737338654227218470) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 86870478536732) (lf 14899789894) (lf 1204363)) (node (lf 7046766631) (lf 963857187447685150) (lf 7046766631) (lf 7046766631)) (node (lf 53331750412365) (lf 126458870415456) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 6936696429023057936404) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000833945388945089052676) (lf 963865986829303854) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 1135023662652096556) (lf 16174686353) (lf 16174686353)) (node (lf 122610110882003) (lf 15234973722) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023655) (lf 990895282181341206) (lf 2023655) (lf 2023655))) (node (node (lf 14295441557) (lf 1008923973335646294) (lf 14295441557) (lf 14295441557)) (node (lf 12685025441) (lf 12482723894) (lf 12685025441) (lf 12685025441)) (node (lf 1144036915261587614) (lf 6051198665889813790732) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3227925) (lf 120957016932384) (lf 3227925) (lf 3227925))) (node (node (lf 10551816850933027127310) (lf 139646432886812) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 15638143177) (lf 131953878499386) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404901) (lf 5682272792713718054926) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342673) (lf 11811668016) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 229383) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 116558836432926) (lf 3959808043) (lf 3959808043)) (node (lf 132505178595533) (lf 9371981940512506298464) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 122055723253780) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113810124955787) (lf 1089590) (lf 113810124955787) (lf 113810124955787)) (node (lf 103366039732372) (lf 918829986595913774) (lf 103366039732372) (lf 103366039732372)) (node (lf 53332287348809) (lf 1130506871703568422) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089211) (lf 999913476552523798) (lf 2089211) (lf 2089211))) (node (node (lf 3825410071) (lf 1035951068658057312) (lf 3825410071) (lf 3825410071)) (node (lf 97926090784102505085681668) (lf 1144027563506122806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890896033) (lf 693631312589963276) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244321) (lf 14765260832) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 13825064988) (lf 1318945) (lf 1318945)) (node (lf 121510062301387) (lf 117661435084876) (lf 121510062301387) (lf 121510062301387)) (node (lf 893027) (lf 720654009865863182) (lf 893027) (lf 893027)) (node (lf 3514795) (lf 14764458040) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 954849991347306526) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 9298239963929923944478) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 1022408384273760268) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974965) (lf 999917874464882708) (lf 974965) (lf 974965))) (node (node (lf 5436088337) (lf 12483354682) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665770) (lf 112161863598126) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272277) (lf 1130522266342981692) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884832075838) (lf 990883187821690906) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 32437673631771) (lf 927828389891653660) (lf 32437673631771) (lf 32437673631771)) (node (lf 98530627489893313900199942) (lf 1026943867054456886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 64328477483077) (lf 6494001588452941152268) (lf 64328477483077) (lf 64328477483077)) (node (lf 3473719) (lf 999895885439959078) (lf 3473719) (lf 3473719))) (node (node (lf 15100813465) (lf 15033171996) (lf 15100813465) (lf 15100813465)) (node (lf 8117504253868195217548) (lf 139651802185806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859787) (lf 990895281644470286) (lf 1859787) (lf 1859787)) (node (lf 3457387) (lf 1044938474622795836) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 122060286918718) (lf 548875)) (node (lf 96218610196643) (lf 10603560990) (lf 96218610196643) (lf 96218610196643)) (node (lf 122609439695047) (lf 123159664394326) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980484325) (lf 7674521155976508391444) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476770955) (lf 126452763508780) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 12482723884) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 124809469132820) (lf 119311307415701) (lf 119311307415701)) (node (lf 1126035161941164210) (lf 990883187553255446) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403111059) (lf 1008919575289135182) (lf 10403111059) (lf 10403111059)) (node (lf 2072765) (lf 8486511175887282241582) (lf 2072765) (lf 2072765)) (node (lf 140202833862863) (lf 1859806) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326217) (lf 114359544709146) (lf 3326217) (lf 3326217))) (node (node (lf 10478020867438799962124) (lf 1144009971319816220) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5973352521) (lf 9371873833230728282170) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 999906878811570188) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 999913477626265638) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 8925921308) (lf 14765654096) (lf 1597587)) (node (lf 3825606697) (lf 1144001175226859550) (lf 3825606697) (lf 3825606697)) (node (lf 53331750412305) (lf 131956697071716) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114734831) (lf 990879888884105236) (lf 17114734831) (lf 17114734831))) (node (node (lf 918813498284261508) (lf 1026916381478387758) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1532083) (lf 15033172012) (lf 1532083) (lf 1532083)) (node (lf 122610110881943) (lf 1130500274231050272) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 972859988790198294) (lf 16577781975) (lf 16577781975))) (node (node (lf 84022336846697872777953286) (lf 15033475168) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441952) (lf 1135009369000722486) (lf 1441952) (lf 1441952)) (node (lf 1585320401054597152) (lf 7674512144379207122956) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 999902482107170848) (lf 3162391) (lf 3162391))) (node (node (lf 88521357582479) (lf 12482723868) (lf 88521357582479) (lf 88521357582479)) (node (lf 13758980291) (lf 8855446063959214129210) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404841) (lf 7674521152677973508110) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473751) (lf 108863462883376) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1237127) (lf 126452897726492) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 8855401012569777553438) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353743) (lf 9298194966416557129828) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 103364025614356) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7600842263877932630150) (lf 131950321729590) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 1008901980485500974) (lf 31339772698647) (lf 31339772698647)) (node (lf 103971162662587912732344344) (lf 16845684774) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675347516) (lf 14765178902) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893717) (lf 1080989263820882020) (lf 5972893717) (lf 5972893717)) (node (lf 117111747322053) (lf 1144030862041055286) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714764448) (lf 84671790792716) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227943) (lf 990888686051000356) (lf 3227943) (lf 3227943))) (node (node (lf 53328528793625) (lf 1135020364117164060) (lf 53328528793625) (lf 53328528793625)) (node (lf 121509793849485) (lf 139651667968076) (lf 121509793849485) (lf 121509793849485)) (node (lf 811051) (lf 999887087736193038) (lf 811051) (lf 811051)) (node (lf 3457381) (lf 936857579513495608) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646725) (lf 1035914784640122910) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 837765192095219756) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430150867) (lf 1022431474018287628) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 127553281785876) (lf 974947) (lf 974947))) (node (node (lf 11879456911) (lf 1080966174076698682) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124557991190806554) (lf 113261375242286) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272265) (lf 16846127166) (lf 15101272265) (lf 15101272265)) (node (lf 140204511772894) (lf 84666556547098) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 837756402512576650) (lf 1134993975837704220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 127007486189767) (lf 1144037459110920246) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076771388835266596) (lf 999895883695128588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227961) (lf 936839987327336486) (lf 3227961) (lf 3227961))) (node (node (lf 2617548835) (lf 16912449564) (lf 2617548835) (lf 2617548835)) (node (lf 8707854109071898083468) (lf 9372081009808703979598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1663147) (lf 120955809021966) (lf 1663147) (lf 1663147)) (node (lf 3441009) (lf 108864268189756) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1802302) (lf 1138821)) (node (lf 8486285992611741450374) (lf 6862972508620426952734) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131406606491791) (lf 139652339056726) (lf 131406606491791) (lf 131406606491791)) (node (lf 1957999) (lf 5903651739295679725588) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 139646903238700) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 1144016568389681196) (lf 62125695672337) (lf 62125695672337)) (node (lf 972894631594852500) (lf 1130491477466808342) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023543) (lf 999895884366217238) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 14228168788) (lf 14161240211) (lf 14161240211)) (node (lf 34638576082975) (lf 9298185929530488422446) (lf 34638576082975) (lf 34638576082975)) (node (lf 122609976598687) (lf 6493893502061884063756) (lf 122609976598687) (lf 122609976598687)) (node (lf 3326221) (lf 14899429402) (lf 3326221) (lf 3326221))) (node (node (lf 34636831121435) (lf 116553870131228) (lf 34636831121435) (lf 34636831121435)) (node (lf 14027399367) (lf 9298113878533520130106) (lf 14027399367) (lf 14027399367)) (node (lf 9076843046387410583718) (lf 999917873928011788) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 936845484885475376) (lf 3342663) (lf 3342663)))) (node (node (node (lf 172037) (lf 113258757996572) (lf 14899937368) (lf 172037)) (node (lf 11879653543) (lf 9297996769550045495326) (lf 11879653543) (lf 11879653543)) (node (lf 53331750395921) (lf 138553901154406) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 7674593213570546450452) (lf 16040911055) (lf 16040911055))) (node (node (lf 43433863667727) (lf 1144009971790233646) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550824083) (lf 1080987063388209196) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 124809335013408) (lf 122609976533143) (lf 122609976533143)) (node (lf 2015448) (lf 7305793441184017317910) (lf 2015448) (lf 2015448))) (node (node (lf 711652314142883974) (lf 15435874309) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13356277955) (lf 1008918473160097846) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 81373255860236) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 122056528609312) (lf 3293463) (lf 3293463))) (node (node (lf 122606218076303) (lf 1144016568389681180) (lf 122606218076303) (lf 122606218076303)) (node (lf 1679437) (lf 9371972912422530613306) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 82472901722126) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227993) (lf 118759067680816) (lf 3227993) (lf 3227993)))) (node (node (node (lf 335889) (lf 138547525812252) (lf 335889) (lf 335889)) (node (lf 24741897609229) (lf 131951999451166) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579145) (lf 9372081023002843512934) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 122055723302932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140973581) (lf 139646432886789) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730988573316399126) (lf 7600896323561772761134) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509781) (lf 16845766704) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711436585663037500) (lf 7674566195271317061658) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10268893333) (lf 1080990363466727526) (lf 10268893333) (lf 10268893333)) (node (lf 7822338331541218279556) (lf 1035945568885194806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 7674566187574735667212) (lf 1859683) (lf 1859683)) (node (lf 3408175) (lf 122056796995620) (lf 3408175) (lf 3408175))) (node (node (lf 87046200935750735069642768) (lf 1035944469373550620) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 130306960662733) (lf 116562057658446) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 999890386271125518) (lf 1941731) (lf 1941731)) (node (lf 3424615) (lf 122059749982264) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1384601) (lf 1144001175697211422) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 1080959575597105196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 138003608600588) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 999883789738131478) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1144016568860000314) (lf 14026940557) (lf 14026940557)) (node (lf 1126003273486450858) (lf 116559910174766) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218709) (lf 15235317828) (lf 139103322218709) (lf 139103322218709)) (node (lf 3260675) (lf 990895282449776666) (lf 3260675) (lf 3260675))) (node (node (lf 102264984453258) (lf 112155286667292) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486430125394151096454) (lf 1144046255204073526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497435301) (lf 122055186382860) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 846767993571999782) (lf 3359035) (lf 3359035))) (node (node (lf 11476983971) (lf 1080987063388209180) (lf 11476983971) (lf 11476983971)) (node (lf 12322920481182758551622) (lf 131955623329876) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389533805) (lf 107761669537806) (lf 8389533805) (lf 8389533805)) (node (lf 3359091) (lf 122060556173372) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 14765555780) (lf 1138823)) (node (lf 1384489) (lf 8855220868584682405918) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297806) (lf 9371954913417183887446) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584210991) (lf 7969687075554907602964) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 837765192095219717) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 1144026463994478636) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587159) (lf 1022405086678351898) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798679) (lf 120956345843734) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980732527781374738436) (lf 1080980467862077524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 69823216672815) (lf 9372080992216517935150) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926440472734) (lf 999877191997177868) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260687) (lf 91270202834976) (lf 3260687) (lf 3260687))) (node (node (lf 17044242358287) (lf 125351036895260) (lf 17044242358287) (lf 17044242358287)) (node (lf 14564270277) (lf 9371909862027747311674) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498665) (lf 127552744914956) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408207) (lf 103365904662576) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1220741) (lf 117653515763719) (lf 15571075176) (lf 1220741)) (node (lf 15637815465) (lf 8265060166213724373022) (lf 15637815465) (lf 15637815465)) (node (lf 101553310987325458780586000) (lf 139654889193596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040714415) (lf 7674638249566820237332) (lf 16040714415) (lf 16040714415))) (node (node (lf 96217938927759) (lf 112159246352438) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684927125) (lf 1135039055815114796) (lf 12684927125) (lf 12684927125)) (node (lf 9076798002144061472918) (lf 16845635616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 990900779739562006) (lf 1024123) (lf 1024123))) (node (node (lf 963857191810515078) (lf 16912523388) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161600707) (lf 963883575726948406) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 999881590043754508) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522845) (lf 114359947362336) (lf 3522845) (lf 3522845))) (node (node (lf 999887088878043286) (lf 1026932871938015260) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 100344827885064449117683724) (lf 7896134317226884448332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145161) (lf 990876589946519566) (lf 16175145161) (lf 16175145161)) (node (lf 3375457) (lf 103358254252088) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1106053) (lf 86870478733342) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 8486529181489698734110) (lf 33538393350157) (lf 33538393350157)) (node (lf 132506252353737) (lf 1022399588180606988) (lf 132506252353737) (lf 132506252353737)) (node (lf 8892402629997261095088) (lf 108861583835156) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731789) (lf 918836587491065914) (lf 2214731789) (lf 2214731789)) (node (lf 1405154423445192728) (lf 8855274920576303972398) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101272279) (lf 16846143544) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 87971265249306) (lf 2089087) (lf 2089087))) (node (node (lf 14563877013) (lf 86864371630108) (lf 14563877013) (lf 14563877013)) (node (lf 1630279) (lf 15301640246) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 87970325725196) (lf 1892579) (lf 1892579)) (node (lf 3260721) (lf 14899511332) (lf 3260721) (lf 3260721))) (node (node (lf 123705863954585) (lf 1008923970718318620) (lf 123705863954585) (lf 123705863954585)) (node (lf 121509793800333) (lf 117661569302606) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 96766553096206) (lf 1958115) (lf 1958115)) (node (lf 3211625) (lf 1802296) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1138699) (lf 9060139052) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 116553870131244) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308436063486623812) (lf 1022425976594284558) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023651) (lf 7969714098252183502870) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1026932874152804428) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 117659421818926) (lf 1548349) (lf 1548349)) (node (lf 123160135106764) (lf 124809335406672) (lf 123160135106764) (lf 123160135106764)) (node (lf 3514795) (lf 891797393312825370) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 126450682658844) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 112162668904506) (lf 1646665) (lf 1646665)) (node (lf 1062975421309026468) (lf 999902480764993548) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522875) (lf 120957419634726) (lf 3522875) (lf 3522875))) (node (node (lf 11342749859) (lf 1144039658134208540) (lf 11342749859) (lf 11342749859)) (node (lf 122609573945547) (lf 9298185950421209350228) (lf 122609573945547) (lf 122609573945547)) (node (lf 7315693645) (lf 114358739402766) (lf 7315693645) (lf 7315693645)) (node (lf 3506547) (lf 127555966140476) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 548871) (lf 3375485) (lf 120960238354494) (lf 548871)) (node (lf 56628540203047) (lf 1144052852273938460) (lf 56628540203047) (lf 56628540203047)) (node (lf 131406606508239) (lf 9298239993616737894484) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175177957) (lf 5903633724897170210836) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812062219) (lf 1089580) (lf 1812062219) (lf 1812062219)) (node (lf 1071953480082866318) (lf 918836583665713196) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 121510330785941) (lf 1022405086275698708) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859795) (lf 6936723451720333836310) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 963883579015348302) (lf 10403094675) (lf 10403094675)) (node (lf 1548475) (lf 131953073193006) (lf 1548475) (lf 1548475)) (node (lf 123710025162959) (lf 1802339) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227913) (lf 10335272986) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477261) (lf 954858784151683100) (lf 33537319477261) (lf 33537319477261)) (node (lf 5436416069) (lf 113262180548666) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 120955674804236) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227973) (lf 999907980068044838) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 2953019397) (lf 127556637229126) (lf 1335435)) (node (lf 3288670245) (lf 10603642910) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434573) (lf 131956428636256) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735087) (lf 720657308400746516) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 11678031918) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961229026295952) (lf 1144030862041055276) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441748119) (lf 16845586458) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 999902481436082198) (lf 2023639) (lf 2023639))) (node (node (lf 954846693886673028) (lf 1035945571099918422) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1540272) (lf 1008908577555300406) (lf 1540272) (lf 1540272)) (node (lf 1843297) (lf 6936642381429482881036) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 122056528560160) (lf 3277077) (lf 3277077))) (node (node (lf 88521357615255) (lf 918836583665713180) (lf 88521357615255) (lf 88521357615255)) (node (lf 8560262142083443769540) (lf 138550948364346) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257893) (lf 5903633721598635327502) (lf 15638257893) (lf 15638257893)) (node (lf 3424597) (lf 7969876242132420296752) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 1105948) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 8855392005370522796062) (lf 11745452195) (lf 11745452195)) (node (lf 114912858316945) (lf 9298240000213807661152) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992464) (lf 9932570644) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113811198828687) (lf 1105974) (lf 113811198828687) (lf 113811198828687)) (node (lf 12617810068) (lf 927837185984872494) (lf 12617810068) (lf 12617810068)) (node (lf 53332287348761) (lf 1022425978204897318) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056379) (lf 114359276273686) (lf 2056379) (lf 2056379))) (node (node (lf 5972893719) (lf 1135030260460388448) (lf 5972893719) (lf 5972893719)) (node (lf 97926681079912863791333380) (lf 14227767350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 7674539165976971395084) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277089) (lf 14899478560) (lf 3277089) (lf 3277089))) (node (node (lf 18144022470681) (lf 1008919572671741980) (lf 18144022470681) (lf 18144022470681)) (node (lf 114912724082829) (lf 9371909871923351961676) (lf 114912724082829) (lf 114912724082829)) (node (lf 892971) (lf 7674566188674247294990) (lf 892971) (lf 892971)) (node (lf 3375461) (lf 14898675768) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1187973) (lf 963857190736281630) (lf 1187973) (lf 1187973)) (node (lf 26941189349391) (lf 9372026940224896368670) (lf 26941189349391) (lf 26941189349391)) (node (lf 8855446076609906933904) (lf 1022420478901846028) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958563) (lf 122060555845652) (lf 958563) (lf 958563))) (node (node (lf 5436219409) (lf 1008908580172857402) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665754) (lf 8265060175009817395246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622493337) (lf 124809335242812) (lf 123709622493337) (lf 123709622493337)) (node (lf 14093884496544902529086) (lf 792718200973688858) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85231410240267290920763402) (lf 10603446300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217785703672605851654) (lf 1035951066443415606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 747674508118507532) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 8560081975002093977638) (lf 3522871) (lf 3522871))) (node (node (lf 15100813457) (lf 15301640220) (lf 15100813457) (lf 15100813457)) (node (lf 8707800064226900869260) (lf 9371954909019137376334) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 999902480899211278) (lf 1859755) (lf 1859755)) (node (lf 3285391) (lf 12616974396) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 14496235582) (lf 286739)) (node (lf 127005338443943) (lf 1134993975837818910) (lf 127005338443943) (lf 127005338443943)) (node (lf 122609439694991) (lf 125358687682646) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906676941) (lf 7969669061156398088212) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 131950455947308) (lf 13624254603) (lf 13624254603)) (node (lf 26941189365801) (lf 1008908577555300396) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330671253) (lf 138003608666132) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566565) (lf 999890386807996438) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 1035941172919189582) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 8855446057362144362542) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025097375) (lf 2056414) (lf 123710025097375) (lf 123710025097375)) (node (lf 3195149) (lf 118757591285786) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 102258474139676) (lf 1302559) (lf 1302559)) (node (lf 7047094345) (lf 116560715481146) (lf 7047094345) (lf 7047094345)) (node (lf 135805189808295) (lf 108861046964236) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 122060555993126) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 9060139036) (lf 14899871824) (lf 1597603)) (node (lf 7046832169) (lf 102265185058846) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434513) (lf 138553766936676) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 999887088138846228) (lf 16175194319) (lf 16175194319))) (node (node (lf 112159649513604) (lf 1035923580867362862) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466531) (lf 15301640236) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 137999447162912) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577798361) (lf 120956345892886) (lf 16577798361) (lf 16577798361))) (node (node (lf 84023517438318590189256710) (lf 15033491552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12617908384) (lf 1144016568389681206) (lf 12617908384) (lf 12617908384)) (node (lf 193520556769312) (lf 7969660049559096819724) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211543) (lf 103364830920736) (lf 3211543) (lf 3211543))) (node (node (lf 122606352326807) (lf 1008908577555300380) (lf 122606352326807) (lf 122606352326807)) (node (lf 13758980235) (lf 9298167921729048674362) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 7969669057857863204878) (lf 15638257865) (lf 15638257865)) (node (lf 3490135) (lf 990906279042613296) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1368199) (lf 131950321729564) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 123155906297886) (lf 12550758539) (lf 12550758539)) (node (lf 123709085573265) (lf 9371981942711529554020) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074417) (lf 936830091722735636) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7600842271574581174406) (lf 131950455947318) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34638307680279) (lf 1080959575597170734) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691760790363645214744) (lf 124806381371440) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711436586065756220) (lf 14899396630) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3825475609) (lf 1135032459349426276) (lf 3825475609) (lf 3825475609)) (node (lf 125907840344261) (lf 14362001462) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714698912) (lf 6493974566855176880140) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260711) (lf 96768029491236) (lf 3260711) (lf 3260711))) (node (node (lf 53328528793617) (lf 1144027563506122780) (lf 53328528793617) (lf 53328528793617)) (node (lf 121510062301381) (lf 8855446073854818779212) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 87970459942926) (lf 614443) (lf 614443)) (node (lf 3506533) (lf 122059078811704) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1253521) (lf 1035914784774340638) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 954858784151683116) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916739) (lf 1022435872064864268) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 693636810148102166) (lf 974931) (lf 974931))) (node (node (lf 14026940559) (lf 1135009369605242938) (lf 14026940559) (lf 14026940559)) (node (lf 103916399648939) (lf 8265069182209072152622) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272217) (lf 811070) (lf 15101272217) (lf 15101272217)) (node (lf 140204511707358) (lf 936833390257569818) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 86871821664394) (lf 1144001175226662940) (lf 86871821664394) (lf 86871821664394)) (node (lf 127007486173379) (lf 1135032458745249846) (lf 127007486173379) (lf 127007486173379)) (node (lf 130307766132933) (lf 96766418878476) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277113) (lf 120957419585574) (lf 3277113) (lf 3277113))) (node (node (lf 11208532131) (lf 17046683676) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 9371909876321398472788) (lf 1695823) (lf 1695823)) (node (lf 9224444023323630321834) (lf 122055320649742) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457393) (lf 990906279847919676) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1818686) (lf 1204357)) (node (lf 1035920284480454790) (lf 7822203200455068467230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092566125297862) (lf 8486511197877514797142) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211047) (lf 6936669407425293664276) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 139647037456428) (lf 11476885643) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 963882476215304236) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990909030104334484) (lf 124809334931478) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523800679) (lf 96767089967126) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705583) (lf 9371972905825460846638) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699579551) (lf 639588117061419020) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162383) (lf 127553684439066) (lf 3162383) (lf 3162383))) (node (node (lf 18144022421519) (lf 117653515976732) (lf 18144022421519) (lf 18144022421519)) (node (lf 14564270279) (lf 9371900854828492554298) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 122060555780108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391821) (lf 120958090674224) (lf 3391821) (lf 3391821)))) (node (node (node (lf 303109) (lf 116557158711324) (lf 127558248792168) (lf 303109)) (node (lf 15637749927) (lf 9371783745845017919518) (lf 15637749927) (lf 15637749927)) (node (lf 62127843418129) (lf 139653412798566) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 990883187419037716) (lf 16040911023) (lf 16040911023))) (node (node (lf 81604190059559036492267526) (lf 1144009971924451374) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12685041829) (lf 1135030259721961516) (lf 12685041829) (lf 12685041829)) (node (lf 135804653068439) (lf 124809469231136) (lf 135804653068439) (lf 135804653068439)) (node (lf 16510681304) (lf 7674728322658879438870) (lf 16510681304) (lf 16510681304))) (node (node (lf 7895918115861830975622) (lf 16107217008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13624713411) (lf 1035940071326974006) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 6051207673089068548108) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 10737926176) (lf 3326231) (lf 3326231))) (node (node (lf 122606218043535) (lf 927853678659469340) (lf 122606218043535) (lf 122606218043535)) (node (lf 44535388921869) (lf 9298239979323086733370) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789388457) (lf 6125012664882062114830) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277145) (lf 14765391920) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598033) (lf 139647037456412) (lf 598033) (lf 598033)) (node (lf 33538124898317) (lf 138549069316126) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353741) (lf 9372081028500401651824) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506789224625) (lf 9932619796) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731791) (lf 139646903238710) (lf 2214731791) (lf 2214731791)) (node (lf 1405154423445192728) (lf 7822257252446690033710) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 119311441764553) (lf 138001326243896) (lf 119311441764553) (lf 119311441764553)) (node (lf 139105000063196) (lf 7969714100451206758426) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10805780631) (lf 1135033558995271782) (lf 10805780631) (lf 10805780631)) (node (lf 8412634141899923931268) (lf 1135024762163740726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827491) (lf 7969714092754625363980) (lf 827491) (lf 827491)) (node (lf 3440943) (lf 103365099356196) (lf 3440943) (lf 3440943))) (node (node (lf 10625756950164884619280) (lf 1080980466318344220) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 121510062301325) (lf 8412670173988967317582) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 91268994875406) (lf 2056429) (lf 2056429)) (node (lf 3457383) (lf 13959299128) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646745) (lf 1144001175831429150) (lf 1646745) (lf 1646745)) (node (lf 97318524510375) (lf 1135002771930857516) (lf 97318524510375) (lf 97318524510375)) (node (lf 963886882651390098) (lf 1044959917515800588) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 679987) (lf 84672461881366) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 1144016568994218042) (lf 11879587985) (lf 11879587985)) (node (lf 1126003273486450842) (lf 8855392014166615818286) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218701) (lf 16845930564) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293443) (lf 999902481704517658) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 116553870049308) (lf 18143888236565) (lf 18143888236565)) (node (lf 8486466154191170060422) (lf 1144052852273938486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062977070778040516) (lf 9395699724) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3391803) (lf 990895283255083046) (lf 3391803) (lf 3391803))) (node (node (lf 12013854883) (lf 1135030259721961500) (lf 12013854883) (lf 12013854883)) (node (lf 12322920481182758551566) (lf 138552693194836) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194637) (lf 990900779202691086) (lf 7584194637) (lf 7584194637)) (node (lf 3391859) (lf 1044956072446328892) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 114362497499206) (lf 1204359)) (node (lf 2751782949) (lf 9297942726354516951070) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125265038) (lf 9371972927815693402198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735143) (lf 990876590349172756) (lf 8523735143) (lf 8523735143))) (node (node (lf 24740957921293) (lf 837765197128482862) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 1080977167783411756) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 1022420479841370138) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 122055857471510) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981044251920580612) (lf 1135023663256404052) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216672799) (lf 927843783054671926) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144037465621446814) (lf 78074720927756) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326223) (lf 999895885037305888) (lf 3326223) (lf 3326223))) (node (node (lf 34636696870935) (lf 126450682740764) (lf 34636696870935) (lf 34636696870935)) (node (lf 15638012101) (lf 123157785346106) (lf 15638012101) (lf 15638012101)) (node (lf 13282128667113555558440) (lf 990873291411587086) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440975) (lf 936845484885524528) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1351813) (lf 117656804573212) (lf 1351813) (lf 1351813)) (node (lf 1044931881915957412) (lf 9371864810638310735902) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 101553901350691461298454544) (lf 8855464099248444571744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372026984762097385646) (lf 999895884231999508) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113810124972175) (lf 113258757996598) (lf 113810124972175) (lf 113810124972175)) (node (lf 12617924772) (lf 1144046255204073516) (lf 12617924772) (lf 12617924772)) (node (lf 9076798001593970114710) (lf 1022413883442593828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 999907978994302998) (lf 1040507) (lf 1040507))) (node (node (lf 1253401) (lf 16912539772) (lf 1253401) (lf 1253401)) (node (lf 8338874188302428700867) (lf 13825065014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 82472767504396) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408159) (lf 999917875270189088) (lf 3408159) (lf 3408159))) (node (node (lf 999887088878043278) (lf 1080976068271767580) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12249124497688531386380) (lf 113263388508236) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175145129) (lf 999883789201260558) (lf 16175145129) (lf 16175145129)) (node (lf 3408225) (lf 120958896013368) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1187975) (lf 837756401169678366) (lf 1187975) (lf 1187975)) (node (lf 33538124849165) (lf 8855464062964560855070) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353681) (lf 1022401787203895308) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919390896) (lf 990906277163565076) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473613) (lf 927843786880041018) (lf 3288473613) (lf 3288473613)) (node (lf 171527639466008) (lf 9297996778346138517550) (lf 171527639466008) (lf 171527639466008)) (node (lf 14564384969) (lf 1859640) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884832141422) (lf 738675005445144602) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14563942553) (lf 783713199668314140) (lf 14563942553) (lf 14563942553)) (node (lf 47834058006599) (lf 16107044918) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859779) (lf 7231862344203410636812) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 792724797640802342) (lf 3309873) (lf 3309873))) (node (node (lf 10805829777) (lf 1080981565829988380) (lf 10805829777) (lf 10805829777)) (node (lf 130305886822541) (lf 9371909873022863589454) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056431) (lf 936826793187803150) (lf 2056431) (lf 2056431)) (node (lf 3309929) (lf 1818680) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1006739467) (lf 102263507337260) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 117653515976748) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308434414017740820) (lf 138003608616974) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023635) (lf 990879889018322966) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1080976069681348684) (lf 1543675923) (lf 1543675923)) (node (lf 33539064438813) (lf 8265105211006091182126) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553499295956) (lf 13959454800) (lf 138553499295956) (lf 138553499295956)) (node (lf 3547567) (lf 936833390257618970) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 131948911886364) (lf 33537051025429) (lf 33537051025429)) (node (lf 4899528773) (lf 8265060181606887161914) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 103363488743436) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 122056931262502) (lf 3309887) (lf 3309887))) (node (node (lf 15369281699) (lf 1135033558256893980) (lf 15369281699) (lf 15369281699)) (node (lf 114912858300559) (lf 9371972926716181774420) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693613) (lf 118756785979406) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 120959432949822) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 122059749982270) (lf 155659)) (node (lf 88858040197222780681601030) (lf 86865042833438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 122609573945487) (lf 9372026969911710318676) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980517101) (lf 675621311724306452) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 1105964) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082833550) (lf 954865381221548076) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510599237829) (lf 1022420479438716948) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859763) (lf 7305658333195195957270) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 13825515598) (lf 12013707411) (lf 12013707411)) (node (lf 16980091067) (lf 138550143057966) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862871) (lf 1859804) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 999907979262738458) (lf 3260681) (lf 3260681))) (node (node (lf 33537050976269) (lf 11677319196) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973286981) (lf 8265069188806141919290) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 122055186432012) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260741) (lf 108862791794726) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597579) (lf 2953019399) (lf 118761215164496) (lf 1597579)) (node (lf 3825541157) (lf 1026907583170396190) (lf 3825541157) (lf 3825541157)) (node (lf 53331750412361) (lf 138553498501216) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 7674566191972782178324) (lf 7449731119) (lf 7449731119))) (node (node (lf 112709673787531) (lf 11678048302) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 1008923970718318636) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 1130494776672829472) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 103364159832086) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 1080981567373705302) (lf 1237015) (lf 1237015)) (node (lf 1540256) (lf 1026922976333217846) (lf 1540256) (lf 1540256)) (node (lf 53332287299617) (lf 666609714825691148) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293461) (lf 10737877024) (lf 3293461) (lf 3293461))) (node (node (lf 88521357615247) (lf 927843783054671900) (lf 88521357615247) (lf 88521357615247)) (node (lf 5302231115) (lf 139650460008506) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 675618013592076302) (lf 16175145191) (lf 16175145191)) (node (lf 3490133) (lf 107763951239216) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 123154362794012) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 117658348077086) (lf 12550791339) (lf 12550791339)) (node (lf 123709085573321) (lf 9372026976508780085344) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992432) (lf 846758097967349780) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6420178585566483398790) (lf 123154362794038) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638441930791) (lf 954858784151748654) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287332425) (lf 138003608813606) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 118757322850326) (lf 2072701) (lf 2072701))) (node (node (lf 2214797333) (lf 1144037459715145824) (lf 2214797333) (lf 2214797333)) (node (lf 97926681115941660810297348) (lf 1080980466318344246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764496) (lf 7969687071156861091852) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326241) (lf 127554087092256) (lf 3326241) (lf 3326241))) (node (node (lf 18144022470673) (lf 1026933971449659420) (lf 18144022470673) (lf 18144022470673)) (node (lf 121509793849541) (lf 131955086458956) (lf 121509793849541) (lf 121509793849541)) (node (lf 909387) (lf 7969714093854136991758) (lf 909387) (lf 909387)) (node (lf 3391845) (lf 507960) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253509) (lf 10604290078) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 9372080983420424912926) (lf 34637904994343) (lf 34637904994343)) (node (lf 8855446076609772716176) (lf 124803965501452) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 14765162516) (lf 958547) (lf 958547))) (node (node (lf 9731956877) (lf 1026922978548154426) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 9371864819434403758126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 12617474108) (lf 14564368585) (lf 14564368585)) (node (lf 1148555360443678942) (lf 999895884634652698) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 102815008776339) (lf 1008893184392282140) (lf 102815008776339) (lf 102815008776339)) (node (lf 98531217821732469624815622) (lf 1080987063388209206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 990883186882166796) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178809) (lf 96768163708966) (lf 3178809) (lf 3178809))) (node (node (lf 1008894837821472912) (lf 15435874332) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8707854109071898132620) (lf 9371972923417646891086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056395) (lf 103363622961166) (lf 2056395) (lf 2056395)) (node (lf 3375473) (lf 107764756545596) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 14899970110) (lf 548883)) (node (lf 127005338427555) (lf 1144001175226777630) (lf 127005338427555) (lf 127005338427555)) (node (lf 131406606491847) (lf 131955757547606) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484301) (lf 990874391325884436) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403045515) (lf 138547391594540) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 1080966172666970156) (lf 62125695688749) (lf 62125695688749)) (node (lf 990910679573217476) (lf 15234924564) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8389566549) (lf 91269531746326) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 1080977169327194190) (lf 14161207443) (lf 14161207443)) (node (lf 34638576148511) (lf 9298167915131978907694) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202833862815) (lf 5903597691702104670220) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244301) (lf 122060555894810) (lf 3244301) (lf 3244301))) (node (node (lf 18144022454295) (lf 112155286749212) (lf 18144022454295) (lf 18144022454295)) (node (lf 7047159881) (lf 8412670162993851039802) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394310) (lf 990906276626694156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211591) (lf 14765309990) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 102263507337244) (lf 127557308317776) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 8412553054010376405022) (lf 7046897705) (lf 7046897705)) (node (lf 53331750395977) (lf 139653278580836) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 87970862596116) (lf 16175194287) (lf 16175194287))) (node (node (lf 112159850864772) (lf 1080959577006932014) (lf 112159850864772) (lf 112159850864772)) (node (lf 1466515) (lf 16107044908) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 1022420480244023328) (lf 119311441649815) (lf 119311441649815)) (node (lf 16510681304) (lf 122055857520662) (lf 16510681304) (lf 16510681304))) (node (node (lf 84023517546404981246148614) (lf 15301910628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1597507) (lf 963882476215304246) (lf 1597507) (lf 1597507)) (node (lf 193520556703776) (lf 990873291277369356) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227927) (lf 972865486348337184) (lf 3227927) (lf 3227927))) (node (node (lf 122606352326799) (lf 1080966172666970140) (lf 122606352326799) (lf 122606352326799)) (node (lf 13893198019) (lf 9371954898024021098554) (lf 13893198019) (lf 13893198019)) (node (lf 15638257833) (lf 990874390923231246) (lf 15638257833) (lf 15638257833)) (node (lf 3178841) (lf 999913478297354288) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 138546786828293) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 125354929586206) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132505178595473) (lf 9372026978707803340900) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 972858889278570516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7600842271574514024582) (lf 138547391594550) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 30239992635415) (lf 1135002771930923054) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210438467608) (lf 138003608895536) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711436586065690684) (lf 6936696432321592819738) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5972959257) (lf 1144039658604183652) (lf 5972959257) (lf 5972959257)) (node (lf 125908377215173) (lf 1008923970718318646) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976446263456) (lf 6936696424625011425292) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309863) (lf 936838887815708708) (lf 3309863) (lf 3309863))) (node (node (lf 53328528777241) (lf 14227767324) (lf 53328528777241) (lf 53328528777241)) (node (lf 130306155323589) (lf 9372081008709192351820) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133264657432618) (lf 7674593210272011567118) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359079) (lf 13288128568) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1384593) (lf 1080950781048127518) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 11677319212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 124809334849548) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 7969687076654419230742) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 1135009369739460666) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648923) (lf 9298086850338686091310) (lf 103916399648923) (lf 103916399648923)) (node (lf 8265118743802991411352) (lf 1859646) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1148555360443678942) (lf 10335223834) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 102265185853586) (lf 3624239132) (lf 102265185853586) (lf 102265185853586)) (node (lf 127008023109831) (lf 1144039658134208566) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 76969975152652) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309881) (lf 1044926379994841126) (lf 3309881) (lf 3309881))) (node (node (lf 11476967587) (lf 1026943867054456860) (lf 11476967587) (lf 11476967587)) (node (lf 44535523106831) (lf 123159530176596) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 9529966606) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 114361826410556) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 999907982081310788) (lf 1335429)) (node (lf 1035923583082487942) (lf 95668115193886) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8191291231262545068174) (lf 8855446079352376918102) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523751535) (lf 693635710636474388) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624369291) (lf 95666437537838) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 1080976068271767596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 990910679573102740) (lf 138003608682518) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8523800663) (lf 846759197344727062) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 1026937272199315540) (lf 1220629) (lf 1220629)) (node (lf 69823216705567) (lf 8855473078959908634670) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699514015) (lf 7674485122781442850828) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211535) (lf 747685502832132128) (lf 3211535) (lf 3211535))) (node (node (lf 34636831121431) (lf 442396) (lf 34636831121431) (lf 34636831121431)) (node (lf 15638012103) (lf 117660227125306) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 14765096972) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 1044931877552980016) (lf 3457357) (lf 3457357)))) (node (node (node (lf 565253) (lf 116557292929052) (lf 1818844) (lf 565253)) (node (lf 11879653541) (lf 7600977379558972555294) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192777) (lf 138554572243056) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 91269397528596) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370651179753903570950) (lf 102263507337270) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12685041813) (lf 1080989262411497516) (lf 12685041813) (lf 12685041813)) (node (lf 8191327264458147414166) (lf 138003608764448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1900760) (lf 107762206408726) (lf 1900760) (lf 1900760))) (node (node (lf 963853893275631750) (lf 16107233392) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161584323) (lf 1144026463994478646) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 675616914080448524) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162395) (lf 999906880153747488) (lf 3162395) (lf 3162395))) (node (node (lf 720663361889681550) (lf 13690830876) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 44535388872717) (lf 9372026955618059157562) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 693632412101591054) (lf 15638241481) (lf 15638241481)) (node (lf 3342681) (lf 14899609648) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598057) (lf 86870478651422) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 139648580960286) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085556881) (lf 1022395190134030348) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919587536) (lf 999906879348441108) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288473615) (lf 139646432886791) (lf 3288473615) (lf 3288473615)) (node (lf 171527639580696) (lf 102266258800686) (lf 171527639580696) (lf 171527639580696)) (node (lf 14564384981) (lf 15235514424) (lf 14564384981) (lf 14564384981)) (node (lf 139105000063164) (lf 990879889286758426) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 14563877015) (lf 1135039056419192944) (lf 14563877015) (lf 14563877015)) (node (lf 8412670170696942895236) (lf 1144031961552699446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843875) (lf 990879888347234316) (lf 843875) (lf 843875)) (node (lf 3457327) (lf 120957285416996) (lf 3457327) (lf 3457327))) (node (node (lf 10625756950164750401552) (lf 1144030862041055260) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130306155323533) (lf 8855392031758801862734) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 990888684574605326) (lf 1941707) (lf 1941707)) (node (lf 3506535) (lf 14496235576) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1646761) (lf 95666437472300) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 1144009971319816236) (lf 97318524510351) (lf 97318524510351)) (node (lf 1744981) (lf 16845471756) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 720658407509721110) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027071633) (lf 927853682484691020) (lf 14027071633) (lf 14027071633)) (node (lf 1126003273486385306) (lf 9298113871936450363438) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103053717709) (lf 1022431477910601798) (lf 139103053717709) (lf 139103053717709)) (node (lf 3416479) (lf 103364428267546) (lf 3416479) (lf 3416479))) (node (node (lf 18143888236557) (lf 360476) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466157489772093574) (lf 7600977394952135344186) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1062977070778040484) (lf 846753699920838668) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3440955) (lf 103365233573926) (lf 3440955) (lf 3440955))) (node (node (lf 8338730055520019054755) (lf 1144037459110920220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12322920480632667160590) (lf 139652204838996) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194605) (lf 108861181181966) (lf 7584194605) (lf 7584194605)) (node (lf 3424627) (lf 14765490236) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 122060556255302) (lf 1335431)) (node (lf 3288670247) (lf 9371729702649489375262) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092016033906830) (lf 9371981935014948159574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927759) (lf 84672327663636) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 918829990421299246) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849681) (lf 14227767340) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419557713788998) (lf 137999044558874) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986667575) (lf 10066788374) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046451145187332) (lf 1144030862645379156) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 69823216607263) (lf 954865381221548086) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144037465621381278) (lf 5682263784414951669772) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178773) (lf 96767761055776) (lf 3178773) (lf 3178773))) (node (node (lf 34636696870927) (lf 131948911968284) (lf 34636696870927) (lf 34636696870927)) (node (lf 14564335817) (lf 125356808634426) (lf 14564335817) (lf 14564335817)) (node (lf 13282160193960348811304) (lf 999880490666328078) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3457359) (lf 120958090723376) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1613957) (lf 229381) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 113260301500446) (lf 3154485291) (lf 3154485291)) (node (lf 101553901350691461164236816) (lf 9298185957018279116896) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 96766955749396) (lf 1974385) (lf 1974385))) (node (node (lf 113811198713999) (lf 116557158711350) (lf 113811198713999) (lf 113811198713999)) (node (lf 12617924756) (lf 1144052852273938476) (lf 12617924756) (lf 12617924756)) (node (lf 1777753) (lf 124805576065060) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 108861718052886) (lf 1007675) (lf 1007675))) (node (node (lf 1677910037) (lf 17046741118) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 1008919572671742006) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 5903651734897633214476) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178785) (lf 118757993938976) (lf 3178785) (lf 3178785))) (node (node (lf 999887088878010510) (lf 1135019264605519900) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12249124496039062568972) (lf 7896161338824648720460) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8855486620552901755048) (lf 84671925010446) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473761) (lf 12616958008) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1253511) (lf 927828389891653637) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 9371972897029367824414) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8855446076609906966728) (lf 1022405085738827788) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367650955440) (lf 999913476418306068) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5435957261) (lf 954865384510095418) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 9371783754641110941742) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 2056248) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 747682204297248794) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 972865490711134356) (lf 86865042718748) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 47834057990211) (lf 16912449590) (lf 47834057990211) (lf 47834057990211)) (node (lf 1859747) (lf 7305649320498383061004) (lf 1859747) (lf 1859747)) (node (lf 3408183) (lf 7674638259462424887334) (lf 3408183) (lf 3408183))) (node (node (lf 123705863954577) (lf 1135024762163740700) (lf 123705863954577) (lf 123705863954577)) (node (lf 130306960629901) (lf 125358150811726) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958091) (lf 122055320600590) (lf 1958091) (lf 1958091)) (node (lf 3359083) (lf 120958896029756) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1812045835) (lf 102263641554988) (lf 1812045835) (lf 1812045835)) (node (lf 792729753094504590) (lf 442412) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 121510599237843) (lf 15234875406) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023603) (lf 999887088273063958) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1135019265209892940) (lf 1812111379) (lf 1812111379)) (node (lf 68723570860077) (lf 9371909855430677545006) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553499295948) (lf 15235416144) (lf 138553499295948) (lf 138553499295948)) (node (lf 3383707) (lf 972862187813453850) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025421) (lf 138546786959388) (lf 33537051025421) (lf 33537051025421)) (node (lf 5436416071) (lf 9298077849736501100602) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 882782497342472204) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 11140579366) (lf 3350935) (lf 3350935))) (node (node (lf 15369314469) (lf 1144040757645852700) (lf 15369314469) (lf 15369314469)) (node (lf 122609573945543) (lf 8855473099850629562452) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389501005) (lf 122060555796494) (lf 8389501005) (lf 8389501005)) (node (lf 3449251) (lf 122058944577598) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286731) (lf 3416479) (lf 13959299134) (lf 286731)) (node (lf 88859811120685952419553286) (lf 837756396002181150) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 131405666967695) (lf 9372081013107238862932) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177933) (lf 675621312126959636) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403029131) (lf 125353251864620) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 963872580610506796) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510599237781) (lf 124809334915092) (lf 121510599237781) (lf 121510599237781)) (node (lf 1728691) (lf 7674593214670058078230) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 13825531982) (lf 14161191059) (lf 14161191059)) (node (lf 16980091067) (lf 139649654702126) (lf 16980091067) (lf 16980091067)) (node (lf 123710025162911) (lf 2056412) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293449) (lf 990906277566218266) (lf 3293449) (lf 3293449))) (node (node (lf 10478020867438799962132) (lf 1008901980485435420) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 7047028805) (lf 8855364999165921312826) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288167) (lf 9395748876) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293509) (lf 990906278371524646) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335443) (lf 95666571690012) (lf 122060556337232) (lf 1335443)) (node (lf 7046766629) (lf 1134993975837900830) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192783) (lf 139653010145376) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 7969714097152671875092) (lf 16175194343) (lf 16175194343))) (node (node (lf 79174300680324) (lf 1008901983103090734) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959873587) (lf 1144031961552699436) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 1022413883174158368) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783959) (lf 936831191234363414) (lf 17114783959) (lf 17114783959))) (node (node (lf 47832447049751) (lf 1135024762768031830) (lf 47832447049751) (lf 47832447049751)) (node (lf 12617908384) (lf 1080966172666970166) (lf 12617908384) (lf 12617908384)) (node (lf 193520556769360) (lf 7231790286609372577804) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326229) (lf 990895282852429856) (lf 3326229) (lf 3326229))) (node (node (lf 122606352326811) (lf 954865381221548060) (lf 122606352326811) (lf 122606352326811)) (node (lf 13893214411) (lf 8412724206189379584058) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 7305586271203111387150) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424599) (lf 999907980739133488) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1171591) (lf 125353386082332) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 8486466131094915432478) (lf 11745452171) (lf 11745452171)) (node (lf 132505178595529) (lf 9372081019704308629600) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510795824) (lf 999902481301864468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600770206283894702214) (lf 125353251864630) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638441930775) (lf 11677384750) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287332377) (lf 15235072038) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436586065756268) (lf 122060555862038) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410069) (lf 1035953267547095140) (lf 3825410069) (lf 3825410069)) (node (lf 117111747289283) (lf 1135023662652096566) (lf 117111747289283) (lf 117111747289283)) (node (lf 8302034753247350751392) (lf 990876589812301836) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162407) (lf 7674593222366639472676) (lf 3162407) (lf 3162407))) (node (node (lf 53328528793629) (lf 1080977167783411740) (lf 53328528793629) (lf 53328528793629)) (node (lf 112713566560397) (lf 138552156323916) (lf 112713566560397) (lf 112713566560397)) (node (lf 909355) (lf 990879888481452046) (lf 909355) (lf 909355)) (node (lf 3424613) (lf 936856480001851448) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384581) (lf 10604306462) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 95661135872044) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 1022425976460066828) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 14899380244) (lf 958515) (lf 958515))) (node (node (lf 10805715087) (lf 1035930177802911802) (lf 10805715087) (lf 10805715087)) (node (lf 94905178115550791936065562) (lf 7822347324439237607470) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564368537) (lf 16845865020) (lf 14564368537) (lf 14564368537)) (node (lf 140204511772910) (lf 96767358402586) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 102815008776331) (lf 1080950779503951900) (lf 102815008776331) (lf 102815008776331)) (node (lf 98531217821735768226848774) (lf 1135030259721961526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 792710504392294412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211577) (lf 846767993437749286) (lf 3211577) (lf 3211577))) (node (node (lf 1335331) (lf 16107044892) (lf 1335331) (lf 1335331)) (node (lf 8707854107422429315212) (lf 9371981930616901648462) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056363) (lf 972855590743687182) (lf 2056363) (lf 2056363)) (node (lf 3408241) (lf 999907981544439868) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 127558113624126) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 783713200205316126) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122609439662223) (lf 138552827412566) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135039063399366860) (lf 82473304375316) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11476787339) (lf 138547525812268) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672361) (lf 1135009369000722476) (lf 62125695672361) (lf 62125695672361)) (node (lf 990910679573217428) (lf 16845537300) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7852564565) (lf 7674638250666331865110) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013756563) (lf 1144027564110495822) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705591) (lf 9371954891426951331886) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579599) (lf 6124958620587021942796) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260685) (lf 14765211674) (lf 3260685) (lf 3260685))) (node (node (lf 18144022454287) (lf 113254932594716) (lf 18144022454287) (lf 18144022454287)) (node (lf 13490512069) (lf 8855392020763685584954) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 114358605185036) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 14899527718) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106501) (lf 112159246352412) (lf 14765719640) (lf 106501)) (node (lf 11342766245) (lf 8855274911780210950174) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192781) (lf 131956831289446) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 747678905762365460) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 1135002772669693998) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 16912449580) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 1022431475360464928) (lf 135804250415255) (lf 135804250415255)) (node (lf 2015464) (lf 10066837526) (lf 2015464) (lf 2015464))) (node (node (lf 84023517546408279848181766) (lf 15301927012) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4765294659) (lf 13690830902) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 999880490532110348) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277079) (lf 120957016981536) (lf 3277079) (lf 3277079))) (node (node (lf 122606218076311) (lf 1135009369000722460) (lf 122606218076311) (lf 122606218076311)) (node (lf 13893197963) (lf 9298185936127558189114) (lf 13893197963) (lf 13893197963)) (node (lf 16175145189) (lf 999881590177972238) (lf 16175145189) (lf 16175145189)) (node (lf 3211609) (lf 114361021104176) (lf 3211609) (lf 3211609)))) (node (node (node (lf 139269) (lf 138546786828295) (lf 139269) (lf 139269)) (node (lf 26941055131661) (lf 126454441230366) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556937) (lf 9372081021903331885156) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856689) (lf 120956211675156) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187857) (lf 138547525812278) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 1144009971319881774) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210304249880) (lf 15235153968) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14020088513050675347516) (lf 720660606935629850) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5973155865) (lf 1144039658738401380) (lf 5973155865) (lf 5973155865)) (node (lf 125908377247941) (lf 1026938369496236086) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013430876934635680) (lf 720652910354235404) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3457325) (lf 120957285367844) (lf 3457325) (lf 3457325))) (node (node (lf 10625473221738958618640) (lf 1026937269984591900) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 114912724033677) (lf 7896161339924160348238) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 990883187016384526) (lf 1958125) (lf 1958125)) (node (lf 3408231) (lf 120960238354488) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646737) (lf 1134993976576671774) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 1008901980485435436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134467) (lf 124809469067276) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 990876590483390486) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1144016568389681157) (lf 11879456909) (lf 11879456909)) (node (lf 103916399583387) (lf 9371873826633658515502) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890928845) (lf 2056254) (lf 123709890928845) (lf 123709890928845)) (node (lf 3195139) (lf 846761396502233114) (lf 3195139) (lf 3195139))) (node (node (lf 102265185853578) (lf 102258474057756) (lf 102265185853578) (lf 102265185853578)) (node (lf 7896134315035445444742) (lf 1135039055815114806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474179749) (lf 120955674755084) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326265) (lf 11140530214) (lf 3326265) (lf 3326265))) (node (node (lf 12013838499) (lf 1035951066443415580) (lf 12013838499) (lf 12013838499)) (node (lf 43435743043599) (lf 125358553464916) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194661) (lf 999906878945787918) (lf 7584194661) (lf 7584194661)) (node (lf 3506545) (lf 118759872987196) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 999913479639531588) (lf 1597573)) (node (lf 1035923583015338118) (lf 8486285987109820284958) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781587041621250719886) (lf 9298167937122211463254) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 7674539170375017906196) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 95666571755566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 1135019264605519916) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 16845553686) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 936831191234314262) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182728842672787832836) (lf 1080980467727859796) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638307647519) (lf 9298194936729743179822) (lf 34638307647519) (lf 34638307647519)) (node (lf 1144037465621446862) (lf 990869992742436876) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3244303) (lf 990883188224344096) (lf 3244303) (lf 3244303))) (node (node (lf 34636831121423) (lf 123151745204252) (lf 34636831121423) (lf 34636831121423)) (node (lf 14027399365) (lf 8265105217603160948794) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243941) (lf 14899314700) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359055) (lf 11811618864) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155205) (lf 117653515763717) (lf 15571058792) (lf 1155205)) (node (lf 15637749925) (lf 112160789856286) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192721) (lf 139654083887216) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718383) (lf 792714902438805524) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723245044522893318) (lf 102263641554998) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12013838485) (lf 1135033558256893996) (lf 12013838485) (lf 12013838485)) (node (lf 9076770979996205891734) (lf 15235022880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056315) (lf 7674737329858134196246) (lf 2056315) (lf 2056315))) (node (node (lf 963857191877664902) (lf 16912449541) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 13624729795) (lf 954876376337989686) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 990874390789013516) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473693) (lf 108862389141536) (lf 3473693) (lf 3473693))) (node (node (lf 8191075032088930599054) (lf 1008918473160097820) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12249124497688531386436) (lf 9372080998813587701818) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15638241449) (lf 7969687072256372719630) (lf 15638241449) (lf 15638241449)) (node (lf 3318163) (lf 127555160834096) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014184452) (lf 783713205641134110) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 9371954882630858309662) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 1022398488668962828) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919587504) (lf 999907978860085268) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435957263) (lf 139647037456438) (lf 5435957263) (lf 5435957263)) (node (lf 1405154423445192728) (lf 8264979110216524578862) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 119311441764505) (lf 15235530808) (lf 119311441764505) (lf 119311441764505)) (node (lf 139104999932092) (lf 999887088541499418) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10805780629) (lf 1144052852877934716) (lf 10805780629) (lf 10805780629)) (node (lf 8412670172896167501956) (lf 15033172022) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876195) (lf 999887087601975308) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 14765293604) (lf 3522863) (lf 3522863))) (node (node (lf 10805829785) (lf 14362001436) (lf 10805829785) (lf 10805829785)) (node (lf 130306960629957) (lf 9298113889528636407886) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941675) (lf 999895883829346318) (lf 1941675) (lf 1941675)) (node (lf 3539303) (lf 14899970104) (lf 3539303) (lf 3539303)))) (node (node (node (lf 7379454317793767374980) (lf 8925921324) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 102258474139692) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972254741) (lf 1130491476929937422) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056439) (lf 720658407912374294) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 13691297868) (lf 14027202705) (lf 14027202705)) (node (lf 1126002723126591642) (lf 9371900848231422787630) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232471756) (lf 124809335324742) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3482023) (lf 882790193923866650) (lf 3482023) (lf 3482023))) (node (node (lf 33537319477275) (lf 123151745122332) (lf 33537319477275) (lf 33537319477275)) (node (lf 8486466157489704943750) (lf 7896125300132025040954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1044961022799544484) (lf 990895281510252556) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473723) (lf 936839987327385638) (lf 3473723) (lf 3473723))) (node (node (lf 1351717) (lf 1035953265466703900) (lf 1351717) (lf 1351717)) (node (lf 114912858300615) (lf 8855446078252865290324) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501029) (lf 990906276760911886) (lf 8389501029) (lf 8389501029)) (node (lf 3473779) (lf 14899707964) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1597575) (lf 9060139013) (lf 14765572166) (lf 1597575)) (node (lf 3825541159) (lf 837756396002263070) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 125359358771296) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 720657307998093332) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 954858787440328750) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686377) (lf 1080980466318344236) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419007622332438) (lf 124809334964250) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089207) (lf 846759197478977558) (lf 2089207) (lf 2089207))) (node (node (lf 14295408787) (lf 14362386518) (lf 14295408787) (lf 14295408787)) (node (lf 11732412989545260630046) (lf 963872580610506806) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9371954918370892693662) (lf 5903624713299868942348) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195157) (lf 87965091430432) (lf 3195157) (lf 3195157))) (node (node (lf 34636696838159) (lf 138546787041308) (lf 34636696838159) (lf 34636696838159)) (node (lf 15638077641) (lf 126456320278586) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960214593576) (lf 81373390077966) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3244369) (lf 122057602351152) (lf 3244369) (lf 3244369)))) (node (node (node (lf 122887) (lf 1089564) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 8265069173412979130398) (lf 3959791659) (lf 3959791659)) (node (lf 123709085573325) (lf 9298194964217533874272) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722499121) (lf 81368021663764) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96217938911371) (lf 117656804573238) (lf 96217938911371) (lf 96217938911371)) (node (lf 11946721428) (lf 837765192095285294) (lf 11946721428) (lf 11946721428)) (node (lf 53332287348821) (lf 15235055652) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 990906277297782806) (lf 2072827) (lf 2072827))) (node (node (lf 2214797335) (lf 17046757502) (lf 2214797335) (lf 2214797335)) (node (lf 55531042086981) (lf 1135020364117164086) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961569) (lf 6936669403027247153164) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211553) (lf 122060555943968) (lf 3211553) (lf 3211553))) (node (node (lf 999886538786652302) (lf 1144026463994478620) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12249124497688531337228) (lf 9371900864724097204300) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909421) (lf 6493974567954688507918) (lf 909421) (lf 909421)) (node (lf 3490145) (lf 114354578505784) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384583) (lf 927828393717252126) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 9371981904228622581790) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8265082710607389065360) (lf 1022407284762116108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085497268139327664) (lf 114359142055956) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3288604689) (lf 12483338298) (lf 3288604689) (lf 3288604689)) (node (lf 34638710399003) (lf 7600977388355065577518) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622493385) (lf 1130511271226540092) (lf 123709622493385) (lf 123709622493385)) (node (lf 1720444884832141374) (lf 747682204699901978) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1269787) (lf 918821190502694940) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 17046683702) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 90169349013516) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 990888686185218086) (lf 3424567) (lf 3424567))) (node (node (lf 15100813471) (lf 1144031961552699420) (lf 15100813471) (lf 15100813471)) (node (lf 8707854109071898132676) (lf 131955220676686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 9529917454) (lf 1958059) (lf 1958059)) (node (lf 3391851) (lf 122058407657532) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2885787659) (lf 116557158711340) (lf 2885787659) (lf 2885787659)) (node (lf 1071953480082866342) (lf 138546787041324) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311307530437) (lf 16845488142) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056403) (lf 87970996813846) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 1144026464598868044) (lf 1812127763) (lf 1812127763)) (node (lf 68723570860061) (lf 123156980039726) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297895628) (lf 16846028880) (lf 138553297895628) (lf 138553297895628)) (node (lf 3178761) (lf 120956614328346) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 139646432804892) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973286983) (lf 9371864826031473524794) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 936825693676224524) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 7674728331454972461094) (lf 3547567) (lf 3547567))) (node (node (lf 1026913085091496068) (lf 1135039055815114780) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405666967751) (lf 9298194957620464107604) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389500973) (lf 14765113358) (lf 8389500973) (lf 8389500973)) (node (lf 3187075) (lf 120959567183934) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p27909 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc33a4cc58092230c64b8cc505923372662c04b1991116e67f8c750cee116c3584c9583a231ee8a1872c925b1ebc38fc8010e3d1d063a081d488b731ec22d844d08ae24b426a8cf2925b1b044964c7b8ca616ec89b85372292012464a804718f6331402585db0bce011c1408cd922a23332662c04b198944de89b84e722a601da89bccf3088244dc8a9c5db008e179c0258281009233746688c9718fe33248a8c2c904ce225a8a7c0fb025544de360807709ba24b2476ccff0b7631d42ed913711da196a8a6c155026142660e7870ba1321c2a8a5c37308394526275845b00ed23b633b86b119de23b48a4807702b60ca28a4c0f50651451e18c8adaa2632ca48988b7291db1b04361895711da0c3c46751458d261a6c5b9475f8ffa1d7a3fac7fd0fea19d2389c7ff0e25450e3fd8740a2831a4c30d84b706b21b8c865857ea27f44743bb51378d8244dc61c513d86162dca857c699093a42bc2bf513b90021c2a89bc6c3174644dc677513982b603cc03b5137861e0c4c14d8acca26b0c3c898c313159933fe33b86ae98eb19dc2ed85b90caa0e74356492f81ea01da47cc6770d5e16e435891310bb631d467f865b11f244d489b913909b224ba89cc4ed1a0e14c468551378cee1ac42708c1ea26b19dc35785b90b761ac436085e50bb6148c6838d0b09f6135428b82a100ee42040238416a2671c2c400872a99ff341c29e84fb1a0e14f426a8d070d82342c28b844109f931d633b8c750d6133ce27b8d0698eb13ac273892f89f6341a496c5171a151ec6497892d00ed1d76824875c8e0b133c02b87050f651e7e3cf8702887b10f43d8879f8ff61e7a47cccff0bca00f401b83e319e631d41da88f8929f25344a78076a26319dc897c5af0d5d44b6075807682df135427d416d82de00840b6512b85420a7c03b5129847e0bf417251278c5a0a0a839c6c120e5449636086a50c5e1b9a891c6bd061e1efa886c69d221943ee87d86e68f4f1ff43d3512181ee01da88fc77f0ef144763f687d2a237143482050ad8d7a0c3c85651198d7a0a9c18682e08dbb20443b886bb0dba19b41705117a0ce200a88ac645051209fa889c8070f751e5e4098796a163155485851118d26186c36d510f81d2031a886c12705a1442e1af857ea21306c4046816a8dab181436a51078882105a882c39b00ed1cd63ff8734a2071d0c880c70500ad43fe3a087698ff61da23efc7df100e1e623b6c7b70ed91bae36186eaa1fb181c32a50fb8cfa0bc287cc6150db543de316865a8fc31f842e646e58c521b9287ac6a70dc943ce1af90208deb1bd440250f18846191a877c2450bd543b60618418a1d70d3c1ef46e18d761b82874c06f00e60792873c6210dc1439631486ea88c311843cb47bf8d2e1b7a37cc6f90f7d427e02b909f05b5438e0848138a187185486146fd89fa40d225cc5ff0df911ae235846d00590bde36182f6896b12e433d84b4a1c3188c35d869706321b7286fc2031ef143761d783ad0059436e35d86c721b31bdc86bc6bb0d26186c36e45838aaa160a86ac5590c620db435485928da31a3436850d3846608bc2ba50d18ab2157410847dd8a0e1532367c6cf0b9a200c40987dca19f0eac1d4802ca19b00a40b550cba16a205a864c55b0aba00b2863c6950db5431640587958fda1e52861c6970db5430634586c8a17f191485ec805100e1f9a85dd03f0fc942e630a90b78d761b7237ec6cd10061bf440886da8ee7394c0bf8d868eaf030c3a8c24505051bde852881087df15543b987770dea1bdc3a887cf0fc209c42c183ef0b991bee37d8756a16b1ff43e850b3848209b2821d0430b9942c61af8582a15f1f4c3f687a8a15b0a9c17050ab8b86172c323826307e542a613885cb07e5429e12082a705d11b6e35d86daa14b204c40147558fda1d52851c20f0c66084a850c2d900ae427e3b587058fc61c1284ec33106e1426e38f909990021cfa84bc0d9039d041608381050d11425615482f0a10b16241ca9084a12707ac0ff5091809a0cdc1d3836ea11f1024846837506e60ff419883dea11b0e3c1c883de8813102481e508b8c6242261d385eaa10b012c842508784520b4a842c21300560dca841c39107fa118a840c04d072a01da7a2cf450c823ce2053c037014d41f6025907ca0ff08bc02581eb042541f6109801500ed41ee025823104291e2e3ff878aa0f31b0434f9072a0ef113c03b473b8ee6201c39d50758dfa200c36750738c6e1b9a0d0c31101620682838c6bf0c121b52837c6bb0d2e0c6c371506d873e01da832c68d0d761a5423385c18b821b3c40186fd0ee21fc417085c90ce917062e085c30cea0b843fa87fd0ee9415635d831520ca4152835c06b09d941a631c841ca0cf204c3b85065a0961b72831d0530a4d118640987b888bb11740378460a0c310841d283baa0bf1084296505d8d860c1436a85d705e1416e15482c0a0b3155c2b950578e5a1fec38b50558d760c540b082fb047e0b92829d03f0f711b5e35f86d6a0a3155c1a78578a09f1aec82750478d76411a827c6df0dc219842df86c8a09b1aec0b09047a08e1bf440186cb0cc2199c36f82e320972054824c8070ee5411e35d877110220b8c33686dea08b1afc36a5043900e1f7a820c6c10dd50b9e15382e6a07f204c4084189813a062281ec33706ed40ee1d2835f07e1) (ReplayFast.packedGroup 6 0xd41a04345806a0d12051c02f0145027e017809e814300bc050412d808204b2095c041025504be020812e82530104094411b8062046a059c03f016502d601f80b4816f00fc05b42058086081208ec0310239081e0218206823300c408c42e78d7a0b9a1b1c04506c50d96022836486c301141b04367808a0d9a36fc6bb0dbd1e4e40387928f83201c3e2470790261c1a3c7c8130f99003e3f1800e8f0b1f8c3c2474b8fc61d2a387c7e30e1d1d663f187588e331f8c38c47838fc61e3a3bfc7fb0f051d263fd87488e5b1fec39647218ff61c823b1c77f0ec51ce63bf87388f571f043d547a58f821e923edc7ed0fc11e8e3f687ea8f131ff43d1477d8efa1e223dac77d0f691e863be87a08f231df43c847b78f6e1f6a3bdc7b70ef51d6e3db875a8e9b1edc3a646ef90021bba3c0c8010f011d1e3ff87468ceb1fe433a47098fee19d2383c7f10ce9015e38480568e031c1c02b46ff8e02015a378c6ff00ad003e378800e8de71bcc00746ef8dde003a3bcc7790efe207485b50e78d76439a170c6bd05c10ba635e82e885c71af417146c78d721b1a366c6b90d99159e2a985668ad3154c2b44337809a0cda8c0c047230145ae2ad916aa29b01248a6515b8d82456a47cc6c111f1443e023910ea1b3110486c48898c0e222222dc6bf08b5439636090e48dab1afc36a46e58d821b92375c6370dd543d636090f4a147012c851518f81de029a869c55721a54276026909c8eaf18e43ab50e38092438a8c6c621218d42563619094881301342045093845e424a842c233210945f604380a6841f012c107421180960842109c04b0425085e025821686e701341b94377809a0dda1b8c04d06e10dbe026836e86eb01341ba503d809a40f2374c6c10dd11b9e36086e68ddb1b043764215809608520ffc03b03fd02ae01b80aa83eb15740fa433b8ab60cea091c0390245032602380c8819b011c06645938ab2164a099c049026504d602481348273012409c4137809204da065c0470195031602380c4818f011c06340a9806e02a2056c037015904c602481308aeb155c2ba45778aae15da2c8c5590b21163e2ac858e8b1b15642c64353807a0d4a1a8c03d06a10d5601e835486af00f41ab42f18d860bc2179c6c305e50bd636182f48af3155c2bc46d38d7e1b4a1fbc04707ed434635c917c8ae7180c2b947df809643422e6c7df0b99357e12c82551abd462e17c832a8877038c1be843aa31303140478091812217aa8c3c4851f6511c61b9855b06721a22237c5e304960924344846f08e200b28c2cf2b1fda14947f7518387f214cc22f43f781d60fec8c0433787ee0cdc1b851818122031a8bfc04700960a028bec6bb187145ee02684b48dc7187c34986e2a2f30e9421083f2a2ef139c35851759bda099c7be51739dce05d46b551719c8605cc776516f8d461ac28a5c6a309aa1ac258bc6230c362c5a1d7c025075e452a8b6cd831c9e05fc797516b87260e6419d4cc989d233228b3c17302fe351a8b2c1550d61457626e84b6a2a313ac2a650d98c560e9c20c4e579cc605fc6c94d9d9cba36741f68e56a18337ac80283ed200133fe76a8e7b0332371a4a6c019003605aa444c62b0882196a3b8c62b089a196a02cc03b007201642c0c2f905850166034806700c6019402c87c90b4a160483c8939007a15cc3b8888911ca231c4a3894d047e0c3c85687790efe33fa444c5ff20f2222411f893d218242b446050c18d16224635c9150911301a4033806300ca160483c86b911ce23c4349861b09711dc601e8573111221ec443889110ee1a2c18790d9007a15cc8ae88868b030a6c316824520fa09fa02cc939007a15cc01c8059002a00ec033845b22c2450c16182a50cfa083c17c86af11da16543b8915b0fa616044698895061e22c2469c3130616234a3e9c87710ea0c2c43d47718d7233742ff8581047e0b843b8877710261fb440187d322ca43044545165a2ca231c4a390758aaa41d28b2c6b9218141d630f869b22cd16062ff86b911ca226c45a88e70aa61a2c101861f0d36160483a87cc99bb222443b887510f6155430f869b0406090466e511386264592402d113100945a60ef8328a2cf080c2c051658c463b3635c8ecca2c7051c8505159807200f48ac48119026204486b51618552450a8afc68b22bb17dc364c6b90d9123b62ac88eca2b71a7c47c474f8fda1d3a8acc4e10929455e0bc8c98a0b718ac32b4f15807200ec82d4edd8c56112420d46cb8d721b2a476c5a50d4223b2717cedd1c5e05cc78a51559c5a35640bc8ed8a2a71694852c6270cad3b3636486dda14a1b723cec7ed0f39353669f8d4d02f23b3269fc17302fe34fa8a8d0750ee1450e01c803b057d44de35e824106160b8267fc81d21ad33762c0913f05c133162ef865a98eb1d543bb48f98c521b9a476c6270b1d1f4601c803d092212f429347c98c5a0a6c32b45738aae15ca3cdc7d10ffa1e6a2b9c5af0ae51e7e3f687c888b7116c01c803b0d020afa3a2c4e1092115fe30d857e8e071fec38180568d6f1e840e8877d0e8910ee21d879f00ad116e63a8cff0b76176c22d865b11f223b466285950d6e1a0466e82a100ee0564679c68b0bee154c15f82bd03ee0be42b386c90f8f1f1c3fe880899bb19dc3584cd9894a12b40de4ccd8f5a1ca63ff8728999313ac03b47f3900e)) (q (ReplayFast.packedGroup 6 0x4a36117820ea51712240915289895a04d2943c49709d94a160818122a50703f40bc8118a5030ff4258836ea4ff021c054527d812605aa93dc07b016a028493cd13b0e2949de35386e6a4eb121c0915273810a03940635271a16e49be82582e0a4db064c09f926501fe1c5c396812aa20b00f4882526b8ade0d5a934c62315fd499e23584908cdb19b41705265810602d27d1c38907063e8a931c21d040d498638087b70b3d15fe34990d7219615fa137c24104dd41361c7904ca4bf41648df904ca4bb0c4412081a10e760b9292dc6e124b3414c2965257860249562ff86cca483056c276806f03c91f5637b86cc8f1303b4056456982a604da2a8c0e7019513ce08b847b8e3e1caa1dec08702d50c1607280ac84a3154492a87d5186e09442788bf1181a119c34a830520e230a435d83bd2482495a1dec4f3178a13c45f8833f0bf21a3c2a98819102e1e7c3c487f50ad211ec15281f7022a0b02128c55124aa13cc5e284f117e21f5461b86bb0a062f7c31083a504a220648378b5a84a32f14182907118520cfc2fc868f0aa61e7c3ca87db0ad20ef41288aaca4ab15443ea818b0a360c1492a5257a43e2c0a92ad0450c1a452c27c4551986a062c2a847fb8c4642da3eac7fb0fa937060cc8dc0a4a7089c88047d583161f52928c301249f1a348d6524d85e60bd433e85df0dcd492e25f852aa4931c3c3915247848a0bda922d1012489333666684ca88e70444239802502d549163d984caa48717f436646a9821204ca1b6c6310d520db42c647bf86361efa920c31d0dbd48fe18e86230dc148f634686ca8ff70c143fd9044a4770c248224a958bfa2a5255ac5f70bfe2ad291cc4e10d5911be154846f212948de37a86c8a46b0bb4344523384064432375c6c70dee1b7a2a8c55114a2279c5ad86eb186e0c6c80946eb94a2485491983170dd62c0a919c3031fbd48c626c916ea45f1a7c37445518aa230d2916c6a10b2515463ea85510a622d6c5288c3713ce0c6c9158c2f0d6a186c2ca906f1032205488e904920ea2c0c90f8ba1054e0bfc9034b158c462c52915c6a10d6148561808aac8fab154429a85050a1230d45ad8c0d0faa4852914c69f0d6148565d08a51061a279c887c16d24291f5634e8a51024e2f7c8928c2f0c3a0d7c88785830f9e1f5437a87ab093e19942338bf109de0c945e282f90bfa1b22887d125185e08041018b030c6e41cc122867d050e09fc88782f6a423177c8f445518aa2294269fc1510261154661a92110a3630dc3518b5b063613ec4f3846909aa1fdc5d086c306060aa435982bd0d121654090811f0ab215440988d3f185d2a562ff8a948dc71b8c913d0cb20e9489615482f2a4470c345da522184960bd290fc24523d1487611f82fd22311c1e3838802a207440c0e7521b8e061c5a90cc2031ef9485e058862522f1484690884faa42b0584781521382aa04da56cc317061a2b62908c69f0dce18d48a58518a41f03b41f1520d874e1462905c06d00e207923fdc5cf0bae1fea904c637048a1fea903c16105c5481615482bca3f3054c09850e78c42439c21091f922f1480e38f86fea403182c1aa51ff88ce11e28fed0530a5547ee18084b88fef0c543fb51f9832e14b28fbc2a90d1147d6402852aa3e7205437a86c6a3e317dc34586c6a3df0bb40b651ed8492092c23551eb8112029a2c8c6a10b2147a61819094a3cf168c8cd51e58b461ab28f1c689066a0d428f0c6a50c5e1bb28efc5950d59475e2ca83590b1916462d18590a1a702c46f645918b1a16442e7863321a6475c10751dd8dee1b228edc6330b1947663d2880ca3af07ac2ba51d586620dba8e9d19d084246268c4880ca3a305848cc51cf89e61b4a8e6c393074216328e5c4e90b561ab28e4c4690919471e0c68eae9e6f3ce479b83ed1b954716119820ea3871a348ce51c186821df402b51bf8c160d2c82c51bd811a03128ddc6af07421ac28dcc4e50d611b3e1d286cea36f0a0c142824304251d6e3ad8700a36b091417851b3811a03328d8c7010eb60a52857c5f9215d46be277854ea35b17fc36451ab8dde1c528d4c12d0e521bc28d3c6a309ba1ac2875c43f074e182c27790eaa34b182c87546d38c1a1b4a887c08d221d468e04680c6a34310fc1d38412893b1a6440c849d102d0a6614c829700ed127688e87a70afe12748cfc595097a1ad2820c637208106260e38188a33b17f4363519b8c160d3c82c47f188421fc28ccc24105fe1b2488b82e4a32f03ac06551958c1a411287ac63521e9464e30684f50da5464607a81e4a3131be429346cf8d72090417f86cea3073c440c68ecaa2bb02c46ff514f9b9606546d851498a5645060e08328a25308a4850510b847216f287dc5fd21b542be19f856485d3090417450ab83263d0a853c69f0c6a1bb2847c0e9019510562ee8414a09b0cc41b9503b8296428266ec7d319b934fe35d914087df18941f7443b808a10ea679c6b919e5204e31290aa8b831ae42e04807808e46221d7c019075d20062aa90ae89731ae425c47ff88b245223fec69922151fee36090fa8ff3013484747f785fe41323f8c61d20751fb61e091828dc71aec37147eb830234fa3f1c041229d15fe2aa857e8fc31a8c8ae47cd8d7a44a23e2c30b214d1efe35d87be85cb1af417245658aa6159208bc031022d0d0e01a83428683) (ReplayFast.packedGroup 6 0x19ec35853f987220dc29e8d38901fe4f42142c005025109f614285df04f94fde154830305794fd617e89aaa40348041f250538ab6155c1aa452fa0a614ba9f9c0e72345449e14d9126a7e303b48be53ef814e0f729b1c0fb26c54a3e09e928ea7db12c40995291a2021ecc266411182224a429f5c07b27d541463059050a7d7034405053e98c1615d29f3c32f27654f960f48204a7c700d41c19100a7c3006c0098159073a01da9a7d34f01414f7e1c98076a7bb020c9c6539f82ea00bc070813f273d4f6e0ce938ca7b306ac0f253d7872210041b753d5881e06b4939492d823224b426553d38f22015a94fc3cf01511d0e880874303a10d469af870d08ea02841d88350a4cb4a7c38b9264a4cf008400d8013004e499a9e8d05702514f3e0ad8406a79b15ec10953cb8042029a9e4c58904254f1e0bc93b4a78b0e6c1aa53c3872a0dca9a6d34d039d4f0607680a8a77f426c0e753bd81da029a9ddc331071e0d429dcc39909d94ede06e83b501414ed603e80a0a7670df41b04c95827e063464a812aa763050411693af82524eb616c93758eda1cc29b1c13d26ea4d8a354c1a30d514eae03d80d101694ea62d786030cad4e9e1c9836ea74b042409a4873846e4202438c87310e201da9d1c10324e94a7e022929ea743004c00d8076a1eb004400c8076835f06bc87a47258e4a04729cfc041031a440a9cec39d01ea117a199c33306a51fce3f987cf0b054e6e00280a0a7331a8c3508372a72f011419791c0a72b112c66452bb828a4aea9c9c089011617aa87ac4a921e94e462b78352a5270e6c949538f84d602ca9c6c3ed01694e2e0cc826701654e260cc9264a6bf00c49af528b82064a2a9c3c07b076a028a9c2c4f10dad43d60aa86a8880f00dc076807687f70fec20385ea8a1f143c87a427584ea09ec2f55383893604aa9c0c0fd022d4d8610f9360a6ff14d40f2537d8eda0b4a9bdc033028601041c692528817102c8c0527582b249d2835c06f20d54de620791a2a6ef11a426a8490a6eb11ec08c537388c6117c9b8c60707cd4dbe047827501914db61c7840f23a941b607b906ca6d709dc108802301914da601a83852201347604180b28fd71fac68e81771a45318e631818302ee316a16ac14b05a94ace04690c893db4acc4f6526d81a649b22bfc9f513da27bc959857ea6cf121c9ae5365827a4d8e07d8128a6c30b14169535fa2021c8c08c4c9b81ca02140624c63993605d4631535d82a20404091535b835a0a1a9acc0eb010a0f4c0544c85990a06040bb8c80990b32140b98c9a98d303640708c68a6a74d4c631817f19094d4e0c09352a6af006402d80a8a6ab021406453538306315a9a1c39326854d460689100a69f1c2c0e8534d8e7a1ca4094534b804202a29a4c13f02554d1e05d8418a68b155c2ad848506a94d0e2ac855b094a0dca9a0c39701e20f3c232533f902a4124171533d98da05fc64352b393de165c4f8475b81e24aca149c75b05254cee2dc865488770fb421d53398aae156403980710b794cde1cf8653266b03dc231458b8082162c6d853338b9e175c141528982aa4a22998c71f02354cbe1988354a6571e143d9458b8086374c0228df518fe31f49958155095a0e4c09a8029021a162c1b9532d84661ad2995d32b008a37d42588e00a657010c6e980451bea421435a532982024c9e0a88134a64b0abc12482f0a38b164c8e2858ca64715e411b905895bf10bc2138adea6431a7c373520f81ea483a98fc60708ae03b41f2531d81ce46f298dc6510c9a17aa98cc049008e06fa98bc78f0d914c5634b90b6a627189c2d28654a62312441ec848ea61f11a4344530da3ba1b6a985d30b0d6a13a4275865fa256197632f85cf0cb94c2e29b86b4a613181c22986548ffb15543fe53078d4e1ba2982c1271cf91e3e3c78802a607117481547418e061d02980d1f323194bfe04382f4a117156484552fda16e171c17052fb8b42189c32a52f98a12429a97bc35f231a20643ce83f090030d7c40052f58c2a17cc21786428c1b183491d52f3869e15ca978c59523354bbe285854aa5db0d1c19d52eb8cfa0aea974c5f10d994b9e17c86cc94db17c453686cca5cb0bfc3664a6d860229b2363c5f10d8d4b8e85d86daa5c315f481b52df869e124a96ec30f158911be361846ea5b742ec32152d98d1a1b1a3b1d07504061f5c3b182d0a5af16ec02c8076a5ab118c2d28374a5a71aac3444105820a4b1a968c135021b04340858688a59f021407280a68e371e4438d52cd81ce009c01181a502d2487c06252cb890e4b1a964c477245b03ec08d43e98b9e17741f143e1a45a16f21eec3e90baa0f821e4c3dd079217aa35bc0e10d6e10e2392c76d0e494b1e0ab8122a1130d541a8860b21114b1601780dd0de14b0e2b583cd06a54b062eb85e907c94afe013802302e14af60bf8118a57703f40b98118a5731e44399441b88ee0cbc1a04415882a106a95bc52520611c461a0877d0e214ad607b8464a5670f4c23252b181e2118a957c12900160812956c69f0d5d4aae1ca8374a553173c2ee83e4a54f1df439350398c8240e2952c07500da118a951c48725430414091529f87021c0a94ec3c307aa17aa94dc225006601040a09100a5331a84344529788fe1a2294ad11d0e111c863908716a52715bc1aa5291821e1a22947c0fb0231))) (q (q (ReplayFast.packedGroup 6 0x37c88154f3a4e22bca977c44925dd53c60908076a9df0cf424954eda09642b2a2bc1df28ad53ae14d9168a407480c08d54e9a86e447c40e9122a1fb18ac87e54e7884e149aa72c6050f91538611f94e0a9c74124a1b89748ef309043bc54d98c4242da99fc615267d4776153830f0b7e1b24a6c91dca9c31854a1c54df82fa3562a6ec4530cb9536e17d8aaea3bb16fc8ee54d99006171c83390ac8c030e9c300489191220b8288cc2fd2231535e1208a6ea9ab01ac15154d38aa61c1c8f854d18092011c0da53d38c1248ea9d9d3d32765533e17d9436a99b08fca1c54cb804e05a2a64c605247551560b08efe8173181414d862d0cae196c05c94bf073e030c22f51d7874a190c8eb83f0817301b405c91b68ceb187433a50fd888243f23d4d4550f511e3e3c79074a98f1f14a62d13f20e9530e17f947aa9831f24a5fc27d046646daa5ec61523e552ee1538b56a8a7185486354498882514a300c62b0882522499783de877f027419f85fb0f3e1e543a790af077e18042ca841f289143de14d90f6a4e30c4c311824124e14cfe0b08315267e42daa5cc0c30c7243b4a5bc5e9050552d639e81d28f9b0bf43e6924ea9671b9c37486350a3152c614d827ca95f030c0de54ad8c064162a55c803207e419c97e45838c36160a889c2fd047e17fc88947fb86261fea365c2ff0d954dae118936aa953039c06354a784620a8a384c7a30e115296a1994630cb5446611f91188f9b445c3e654a385661a22160c03b00720b02080c1510201528631191dca93f030c13e548988825224a494f3d9e7a3b140c68f0aa93b06f40dc808d0191526e7f78fe508ee3922051c07b01a2028a877c6c10c6e43baa4ccf411cca05fc6ca54978a261ba2a4ac16124b916862d08658a927181c2209466a9231104a36c3a707c50d5e1cb8356974f47c45d344f381f604f42794095812a51b269ec1851a79523e1cc83568ddb1a9c31b86eca91b1e8c3de46ed8a261bb2a45c03d007615e2a44d2cf082d521e9c980aaa8f70a9c346947aa8cb142ca3254698d1a1ae42339468a90b172433882e0a8f7119ca3d548382c227aaa40c60b07c50d0e2b18342a8ff15b43075465887e51922c6c6a10b1951f61d287da8d9f17f431286cea8f71a742e05479809601342c945c5840a1d2c39744338866036432385c507754d3e03e80d902ea4d3a279c4f3025151de30b8644a8d31554a34547580d64d2a379c74d0de551ce21193fca8e342d483a546f8aaa18743ed546b8c2e51aaa36c11102e151ae2118642a8d31a643fa43b38766191aa33c3a707c9180604e860104b943c671b8ee302f2359a1edc61721e10f1e1e383db0bd551961d390eca8c703bc05654618b9e17741ef545f8c3219122c7c6a10b1d433601290cc8f434e4c8c7443980ae1e8421c545d81e245f2a2dc11102d55166024804703791fce15792ff05ed1eae2fa825c8ceb1a742aa835f0fe619d416787ab093d515e28580c30375515688e8582a8a7181c31583a721b2104c967932f07c543b631c90eca8a30aa482e544f810e02aaa26c7550ec1159e3cf87a30ace0954322544b848a4252099c0bb08290406080813283ef07dca23544985121972a23c5f70d16159a83bc125036d115622a9076a2331b2488b9118a88b0bfc17e8972a5ff008c013816a811302ac04492fea3bb477485b47f38aaa1fca96bc5b925ad4a662ac9298a3e717c48f952d58a6e4b52496c14912594e5e1bd939688e3013423854398d2e50e2995c37f265550960a782d8a7b70e34a1251ff8d1a47fa9e8c19927a1325607f8c94a717035c9ed52f781064e2a69fc1011a7d1d8e31092f68d371a6c3b1525f8c16497aa1bc2a7286d4c5630a9314a85708e4a15475d80921d72a21c14727014f7606b93dca71b035c9c6538382864e0a9c3c0d7270d51060d3937ea6d703a49b552bd828a4af293dc0d124f5106e1bf841aa593050c96451cb8d42472a961c39f25850ffe1ca83fe879b0e5c1e65267823e499a945c15925154e461cd9390a79308cc9e4539d8a864e729bcc1b126f11ff630e87fca5f7180c97d528187224a02a1fc23503fd2a562f88a94956b17c455a47e3827a1f8a3e2c6bd0f8950f60ab9284a6df03a49b7458b807e162a997c38f265d4d560729354a68b0e649a251d5871e475219bc391066d116e2e9845aa13b0e3c84e50938076424aa1dc63901860a1aa1cc30f0ef31de48565437847e0c3c17051f3a3e64c52a06c2ad281950d62d891be8b7f16fc2e19270a657050c197849b068a4cac265543381e202b23ecc7810fb150c61c883fd06e950be02081430e0550b607480c926de0242a15c64f054550a60758405234706c48d154278c72105a935c39b24d55096116814f0e05508e9e58122a843000c1a0541f81de45f2a0ec0e92379506e2ef85e9083950663859096a82f44ec9f5541581e20f4c93f52d587fa129496a5413803e0d529f0c15927c2048a836c23920d9025604a80930bd5504607b82390ca60a8aa07c0f508c90ffe2c283ff06e14a7e078929ea81b0aac01643cd879a15c41a9540b894a1462a04c02b03fd4a360f5928ca80f1014a02c0eb08bd500e31583a7125f181c2f5475d82a624ba168c2a705a21d7417054018d4e23e28fbc6c323ed4ffe13a880781d2201a9fec3a5076d42f685e8646a7f7) (ReplayFast.packedGroup 6 0x31ba63ec0d32be231f29fcc4010ab2156c9fc55f1abe2589ab08c39f2c2158a619783608b8b1714094562781be333a95ed13b0e3e4af4050524981b24aec92493b4ac4b0df4880562387024402b10d05726c9587e37f913b2769587607491a2a76b05d49da561b82e603f49af5619993e05cc6435617993e05dc6715615831e4f72661c0450086330ab09c685057957fe29d95feaa5704f4a9556118aae1564329910aac1f141428981e4a68b122ca1e4cf199e234149a295caac1b14d49ec560b8dce145ab04c2c727611aa60a986a8ac0f14dc0d3960581ea580e0ad81e4ac0303b40f255ff82ae069c8c8527980e6048a04fd279013d57f616788968e97050416495ef05b21d2c3b555fb81e257e61e980acabcf011caf355f787a613e2afac0e703c91f7e11882770fbd57ce2ab855d2b1557c6042918eabdf087c1648204abd70a1caf58282ab7b19e4ade86aeabdb011c0258286ab7f19e42ab85592b7e1abaaf5c5590aba08c410955e9890e13b2af3c0390aba156c0468103005957962f885f71899520ea418a54abc7165435755e1854e577e11f8890abbb155c2ae943f0575576e8af8c50abaf57544bf4cc7998e575c67655d989364a42864c16502ce43223e3c68f0f8d575e1328cceabab57545db83011361575617e82fb1405574e07795d1a1ea029a8abd157190305fc0ba8c80ab9f11d49b147c78bee1f1aae6c2330421455e8ab8c82997708941148cbaab9719e435855c987420f825f3c6130c2e2f9aae3c5570ab25716037806d0b79570e1cc9052ab83155c2ae943ea57b001495e55bf8d620e8488552b382124acaadec6790aae156411986b12b770e842de55b9873a118a237c5d70bbe195a160c2c108dd56de06c814502fe073a896c39d2259160e88890cb0b0556d60d39034ab67457c5f755b19e8240bc2929028ab5b56b46ca479b8fe21e6c3fe55af8b7216ec03b55ad9e8205fc0ba8e65250a3c3a6fed0271bfa0fb480e55ab887e1052ad4d02b20420fb470051078c56013402383a7220d1d8e1d28762aa1f17dc88885972a1e2062352c62f0d4a51e2a88c393073a104a858d0ed21625442ad3c509208156962d2858caacb17fcab24873807621caad1c02906dd568683a8b9eab3f126c76553df809a4f7aaacc2a92ab15136886944d04e15676184938484db187c136559b85fa08fc18995998c463b32acbc30f28f556560c78deaab2715a419450b3861642cc89b828905f20c8aac8c7770cce5412858c39106e519c6144827c8cdf1a64858466990061b322e0c66f0cc619a433885c0a1ff447c40786cc85cb090417241d5a1fe0752abad575100549be407881d209d3b3676695910cce49baac8d0b70cc23b32ac7c2fd286d56361879314a5fb1a5c97e4c758cce1b22136c30b226e080c63a826cab1708dc0ff5589855e092417b4f1f9ada05d478f55879d4a064c6f250b18c3a42c2ac2c6932619560e0dc808d03795606221934686db0db4510551b874e546aabfc2ff112145e688b915e8b9b154c2fc85cd22f155f627d9034aaf70c0c19251d186224742abcc5e907bd55de9c980a6a7e706949f951ff8626286a8ecc33f238647648ff5575a07e4382a23c225288d55ce18e831912b955c617d8a7eaadf0c0417e89a6aadb487c4c255618c465582370c6f70dc155ae2fb92d8aad308fc17342e586220b928eec2fd23b9559e27f8544aacb08f4821466d8dc21b7c2e3866caac7206491f47a98f52127a862c5ef067e43148e154bd863252f2ab0c3130dc1492e402924aaabf165c3fe50c5a18a51ca3e3d0af0f8e1b228e2c4bf1f610dae1b591c4aabb1a5c8ee555b8be24b6236ec62304820c4c17f86dd0d95486618c9218aab30c0c179555782824282aaac50d0dd1554e27086b0aaa316bc32e554f8d3e44baaa6c4132a970e4c1b955498d461aca96dc61525b643e2aa3c33d091955162709228a23718d488d50a78a2a429aaa1c629223555060ad807707260e7420a553f8dea1b32a9ec38701b654ee0a6822b220554e6954848507d154de20984170186146a957c23103e209cc10743f58f3a0fd23a4c72d0e924abaa9ac07b016504c609b81310d460432a99cfb11c7a11dc7d2553185620bdaa97c723023554b6122908a823b426c08e551f8c0e547aa95c0fb26bd1b2e34686ca86870e1c1a147f384921fcaa12c22d28494e2e041938aa5ef035497b45a18c061682a6cc69529b1160e3498582a923181ca4850af8d1e42baa94d08100ee011c20a55278c0e195aa4ed49d01d206f272bce571e7d549609a80210191548e1868a1caa430e7422f5309a09244da39dc45307ca0f7495483a9278a4c220d0c1c702c21f1439d81a0aa3f114c32d551d861651eaa8dc4410825546611b82c2a23317fc88c5517846a0caa219c0df0865522e1858a188c131824a455515a22e0b9aa89c06b08bd54460619068aa1f1e8ca83550d838e3ccaa85d117226d542635385050dd1481e153830d240d541e30b84270c8517361d285cc8df71bec13854978d4e525a89bc2a7226d541612082e087b717cc1ed435386620d4aa81c62b082d54062138646a9ff10bc2f98646a9fb185432154fb8be62a5a2d0c6270b4126e62fe85f7137153c618794bc86931234247834929e151f62fe947ca9f31af431182410fb553de9388b02a9eb)) (q (ReplayFast.packedGroup 6 0x1d3c40586cc8027004c02c48658bd20f8a430c013127120fe213835f2035096e7cc8d6b04b63d2a136c24104d920760088241047e21d23bac2030cdd01966308dee802f004c00b8065103a0044031803b00ce0a8c7a54017802e20744aa883f0ee9019600b881d12aa1dd4032883f851a2232414c1791dcd019600b8775006e20a46b5888d047a096c03287749053018c40e801100ce0a8a40ec4f129921dd4441823d00cb188c00b9161119a50e44754017a2c2019440e883f002e0044414889b29e22252414d161105120fe346868b051e245240ed16100ca005c0088829113a227c44d91c3100640fc40e482980ca005c41488dd116a20ce34694bc9053005c2f883130d5a0bfc0328833002e185434691f310511ab618986ac903b563444a47d38d8e198487c47b1885e40a2032c065002e17c441f888306021b323bac01111450196401903f002e185401c803d26ee431c48f4017926600449a49161002e1dd443a4017802e4d248b085fd0c46019444388e5047a0bf43d84065a6924584032868b22261f4c180882c8fa71a2c889915f100640fc87088b48fa31a549864017802e220a302c6272b49019600891610c0a0be403290db10ea1f4c356c2412b31005e00b801100761ab448b88ad11f641444a4868b2226458447447b186263b32356d3490022458435687759152226c44a868b05211ab62ff86d90c4608f446f88d30b030bf47664017802e2302278c03900761602032c30310f5005e8a182a911061a342ff806511bd0046460801700221a3449e869709e224cc87c86098dee1b1a278c017007a15cc86d80110d1a24f4460888300ca4dca00bd21f11be230430284f1127a0c3c17c8883286e447c40e86ad002e18244a488bd21ae251a356c2f9127a50dc3bb879f0eea0a9c34b80110d76154c34787f508ce004c4aa89270d46016430388fd2bc642ba278c4f10c0b00e401d82c289e30be444194e112790a4634b91dc851f00ec01e860b0af1095630a864480cb0c3c17e95e0802700e401d92b280230194031806700d2004446080130c121ec200bc03d129615cc4aa401380ca00f401c886126ee004449e80630076019c0348013124e252c2bb85730af216542d189550b9e175c2f6907d0c2a09fc14486450fca40fc86340139106004449e85ff0026005cac782fd21fd005e01e88e70ae64d32009c5ff00ca004c01e803910c24ddc09a8011127a005c01d80690c2a13c418082fd269a15dc2d1859506e6095432287e5207e21a212ac039006e00ec01e828f0522095412c8d5b1a6634846ae837b008254aa278c93d0c2a17fc0328063007600f40338069299a4d342bb85a30af2165483e85cf0bae4454183d53f0fcd0046183801109e224422fcc6a10b4a1ab2278d15909e247c449c4011860e21844608929007a00e4480881910361e5437c91f11272464c0088495097a23dc293841f121502e60ba81731a6100468c98065002600f401c9377026a24f436c806311ee20fc48f85f90022146c43281e5038e4c12008c83f232623dc0328013007a00e49bb8135127a1b6405c8011120a145c82f9061084205fc72e40b9a326018c034841f08ca1f4433d847d0d5a169405c4011818618e441f919311ee00e40098011007a242c25e84910d0e181429681c120ba05c40da4605806e10bc29289330c0a220c32d9045013a0c846ac490b8a4e10bc499860521ed24064348633127a1a5c01e803926ee005c034912321f2239cad285a505361f241b7865d08024cca45ec5a529c921fe345919c90c324f445e8861102a412445e893d26fe21fca67883290c31a5c89187bf0db643e446e88610c42245c9a88900860f0c1c49e88c10d2e200c81f8869123643e449e8803207e448c473d21f11d121a6032806300ce01a483e893d0d2e1b6c88888690c42242a434c93d22461efc888886911ce3c56122943a923723040348017007a00e49bb862d2b4a0dbc49e8803207e448c46f829b0f7e1d5c4324307917a21fc49e880320ce0c1c48d958f26fd0c1e81f893d060e5634a648916860f23741838f14a76317c49864307860e23729bfd21f11b946a602091a8a6e7487c46f535185361d5a9a6d21f11c94d2601d803d0c0615e2709ce1307cd4ace18482c29aa7389c6a981791da54a1e0cc8e7ca3631a1c2494e218cf6124a6e0cecf1b8239da49ed0791279384e1d384629a47348c71081751c25436e2fb85ff110d405e2ff95de813f01ec068809f2a6940562f890da8f23012c02385e90bba0a1a02bc32f00ae4e5c3c88475250e0d8263ec0e9294d0d4e1c7835298e700bc01f935098d719041c591b098d3035c9f14c67831a04fc9a64c6589021a22630d01707da405262fc2c9276131660d681e498ab055c0f24a5982ae4dfa029c053019e33c406c80d32c4e31f46348c552c221f7c6398c6127f2319c197857d14b2316462f8c5b01fe06346328c6b06ca4ae49a44c6ba7f2319c678833d0bc2125c24d8c6f18d6101429b839d02b257a49b94c65ac4e1a14ae082be98bf50a46374a5981b231f4b138c692c2231cc0698c550fbe31849fc8c670afa317c02392b314b1317e67885570ab200ec4a3856318bd296606c8c7d18b6589cae08c7d01b2589c0698c550fbe318462f8cf118d25844639856327f2319c2be85570ab231940c88a590366) (ReplayFast.packedGroup 6 0x3b0c1da8d3aa33b08dc15f429d889a0a7405e88d30cb545e60af95688c131824a294b158c36185458a433587360cd41aa516181b205d4632515985760aac10750dd81ce4de263dc14306fe126c2664c6b858e074c63d8c7c876717cc3d183b30fb51d2606e93c68e23185c21390dc8b8b4edc1da871085830c0c16040b3845a511a003c22b18d5001610e87490e2e02cc00280070b8945460ac84892771453e0d58100a2870654163812ea27f0c8c11a82baa2731a84896c5a30d5d44ae1c884012809445683886bf0d621abc23e8487222a1a22890c6af0d6223f4192511585860aacac5511383b60ca287fc14f214143ee05d81db0379415e22693468de7415c9d5421b80861bcc10d45878b0e41fa86ec527291a190a49bc1db03ae01da498c28d28bd23be07b9337237e118a44cc3a906752206908932080b30c0c498830905f224dc02c8880847b17c43ea945280b301642e3823f047a226483c88ef21b71a4c25c40598bfe00bc01980588773021c0b441dd805e00d41d285f308460ee20ecc1d903ba01da865c7fd21964632400c61b1001433e07782a28f4f0a248b4449f8b5e5374a1a905309d61ad2166c7a708ce51a4166849e9ac30c646b0425f8512462a02cc05904bd421e0cd8141058e31f49ba908682c703fc0cd816289e70b2427950c9842a085c03a802b06e10046008912ca157004486450a5802256ba84bc01127bd197e008865ea1230044aa0434980220d22844c0112a51115600884548ebb00443ae50818022503283ec011272941b6008906ca0c30044985505f802247b214cc011053133260088cc8a0bb004489c47ff80221ffa829c01122553de600890dc9d770044867446b802211aa72ec011210100b6008802c80ef004403b4def8d8605b26eac68b21f535861018d609b9f0dec02b42579af6095c7a94dad8d0653bc6784d618cde432ca6c4d5da65a0852699c1d922a13486008839d224133768a7819f032e39fa63ec141025110ce2f9843291f7011447d4c69862e48ca313c14b0c4d319e06c92bc98cb03fc6334c6182b24a823a5c21f0e950b0615482c0970b1ae4ab2491b8d16246a4aac68d23a1245e315891690ef19fc43b4869884621a24a5c03f18d125260a993d8928f054cb06493d874e560208bc13d022d220e075888292730decb14403b872600ea499c27718f9086e10d93e4925f1a7caaa492981a254d2464c4691191249e0208eca923f069498e43bf8d1e0efa2b3c5ef0acd1cee303873a92371ae4a694917874e5222300c6070c012456829908892231ae4a3e490b873e4b52482c035272d24062f9947291fb00441d082392271045e07d811691f70384b1248f79e86404c0cb8e0091e355d48ce48eb85fe481a172c16105c9239e433892b11ce210a474cec91bfe064c7a048e780ba016c0238049038e07944a68cfe91cb3b240cc8dfe91bf063c6d648dd831a3b2246cc05b0032029a469c5cf0baa105a466c62d21ee0a6c2eb917e9193013402484d5118f1a8c25b48c19d760fb476048bd9c0242ac76548b5a09a5242458d55b115b1bdca2945a1a31e1682451c159090e228c454c6a309d9228e0ac92a2900f12a49094411a11e104440340178c0e1814476855908b6454c9898017255e424498d43f78b524292065c0852781031e1fb80cb018e118c22f808f0c5a24ba44fc15918ca4a8244ec02f2c3d0d860c6812a80131c643c180b500120d8244dc5ef0be22daa169c14705a52256197837b0689223601780dd0e01221e1c1803501c2052c37f48838802031a263c045098e12fc9d9487b81b24ed243bc15909024a8243ac6170f461e7421191d690d30e9430b83f090c309a41338f78909737546e782651bd120b6724817f1af52076012802902e1189e0ba818f212d180e1c283408b4f035406d8d168aef02340b8455f8066494a228c14302550a3e2178423170901a67d994631b29019e008807704721aba031c01120da1aba01ec6030b5e15d201dc4ad251200a41b94039858e4d9201bd0031b060ed47fd40178c0e189c22885a70ca9005601a83b507064702009d179226d004601e886100261a2c2fb8017002200e401d914305860a9417c881d002a018c4584015a28619f400a863d0026157c0338069006e1aba00ac01700220054458915b1159005601e824100ce004400a820f10c2004c34585f722860a9433e86af051e23b4464884b061655fa147c0130abe019c034828f0b7913c683a913f226d0a3e01d803905860be48a182a5007a090443080130d1617dc8ad806391a6224201ec06700220054107886100261a2c2fb9161002e00e401d88f1113622d434f86af0586165417c803d11d223b45cf931720e900f68b0801711e2004c2af806700d218f401bd1250b79004e8b0801100c600dc00a803b007a019c009889b11ca15e414785770c06083c45a88d910f60a8c474828d0b4620b45cf809d04063582009c87510c200ec01e886909e215e444382fd118e44dc3bb87a30026252430c828d111913c6441888710ee0a9c01d803d0aee16548b088610d72004427885a319b9220e434887510c20bf44418619051a0c1c446d1430cfa578c322488390c20bf443a888321fe44da441c8c70c06232243ac011007600f445485790b9e004400b9321116121a6430803b007a17b42bc90da80b3)))) (q (q (q (ReplayFast.packedGroup 6 0x34466888dbf01a2352a686cd151a1a370a51ac42f084e28d2686c0dd01ae34326e1cd5101a2370a68ac0d901c2034c68a41f983f20afaa46c46b0926044c1a354899db2372c0cc8e7ea8fb39cc7618db12c2a3af2702c14b027e3812a39c04701ca01daa2fc0d31bf104760a2811d039d513611a82be9a2303640698d10a88f2d4485b4e139c261192392c2290e492bae319947895c73c2479c818d1d8505260a281488e4b051c39282da8123091c048828095bf18f456f8aeb15c550e6026838f00ed50860a281ce9b4f00fc6d3540d81aa036c686540981f604b273cd1d506de0ce619c84928293052409e8e789c1704fc0a68e0aa80b069ca0d53f9808a588a9dfc03505b61d9c3b58781284244029dcc38d213d4a3e07884649f2b1c7c4434f9381fe421a005c00b2bdd1f263e4829b2665000e0a292bb2c361c8c001878506813db60a28173257606349df447b8fc611ec9474f6382b64ee22e2c383065e171215ac2b5113d1c6e1f693dd0e3624e2386c0dd0de21c0c389870d275610840504f4f856e1a227a4cf491f26088c7a74f49844a08a47a44f5b9ec63d6c115821d1ed93d6e7b18f5b04423e527b1c21f045a08a47b152219ede08747cb4dc1827a0b1c9d680389a9b488401647eb9a46060c3f54d1f82f605f468f4d239a9a348a6d2ce6b1d9e064c6da4da39b4a06740c8819b1b4536966e0818f031a3692002c26700094a1e9fc9287031a36ba9fcced7250e37229f2c69f214e1b9c289862f06e94f7e8148d95076a406272ccdd907da3ea26c5cd1b07da362a6afcd9f07da396212dc22504523d2a12bc25b1abe095a414c8291ad54f666d881ab1c010d1e1a3802ca7831d845cf43f584060d7c1fa4b6396c64ed615489a8a767481c1944b638cfa2d8c8398995061626129d0c69513254776274932c96c70aa45b1495b92b60c44186898092b7256c185895c8fbb13643ee4c7585fa08fc2ff8c7505c11ffe8ee87ff053e0ca22c0c23f0b014bf6833903f054e0c3c97e53978c2a4432913c5ff2b35443611f82fd28711d8691390e08b97040c1de43f581621894886944d0ec2172c1fa4011808e00429cac68709194e460a4814d029e387a9c5c5db0bca105a9bfc5e10bb2105a1b1c3ed27161c6c1b14093811a024c14153798ade50249c85375879e50ca9b9c56f21254d460ad84eca69b4a341199158a50f063c943534980e253529a3c28906514cb6275829922d14c9e34a90549af318e46bc531d9c2a3b3c0bf8d4094d33cbc72781731dfd299e5338a6883e707cc109531b8616268298bc69f296536e60928cff031a064c6dc530b82e6399a96ececb058e3f6a966d3fb09212d4634b86930d2a2d4295bc1b50372030c28b5279861e0c4c5634a6994d22a42711c17902ea388a267c389099d475e0748076a36f146c9598518a2432e6c0b089e0a22b364c78681791cc5442e18481ee9fcf039c07483289f130e9c31884169e530c4c96e4f13a63206fc0dc80e700ed29e653c8f05848250e2760cbf1153a53845a14e47a0f22bfa715c04b046601da6bcc0c3236d31060e3949486af3f941ab8fec983b477ca7e4c1ba32a13e260cc25114a12f8e0c281831c552f6e225844500ed2f0e95b902a95d72c2c2118aea938f442c19141ef97861b5c82285d1222a19f415e84870d6a1a8483894c925d608dc2de839f2b16452c01593c30d3e56740f7832521d2404c28b81ad11a5270e2178421138d26de4f889b70846270a0eac22d0296075416d4bc3a08a174483886d729921afc5bd8bdb057a2f0c91586b52b1608dc2de802724f12f6e33e82ab2b161aba5e1cb7b24ea31840ac80270d4607fc8eb80750a7e13b25bdd2eb0586318435841efa08a174436b86bf03de4bac16186b1222a31825bbc31913092dd66bc8e4702fe3ca25b1c9eb13520c3c4ca4b4f8a6a3fda178c67d05e129ee07d96088f3701bc03a82a2851f0a3c5bd842716e91d2e7738f090c823c4a30ec0c3266517360b8931883df41c484990450b9e4c842eb85d50dae4654a6491e906460c9411a80f303fe0a8c00e802703ce07bc130828722420af405786a30d4249d4963932702ae4b3435a959d00ee16541cf839503ca54dc9ad879b16ee2cf42e6861d06be30bc2138fd11d821d2c7c4461d97c20c3c59d45cd8b9a2ce41878bda8b9b1734310861d1839173635e8a7b061e306c5e185cd154d29ee35e8b2d169e29ec2e6c23f0b992cf65b18b3d06be2d341878c18967b2cf41878be296c72d8c1878c4096ef3f9c16f8f048f372e7c5cd879b16fe2ddc8658b748f372e543cd8b82a467175c2e795ec94d329a418c8a7694cf299c9194d5b806a00cc0178d5aa60b4c145d68b6906162c3a982d30515ae0c64591530586260c3c5644abfa57a2cac18e8a1e94232b74508831b157d4b561879522a57b0c4c185831114514ace31a9320a55f08948b152a3890a523a944d4d124c343d49d08170a4b3101c00c93bca15f01d403884ec902342bc40887c28ac7158c1c39260a4a707a43a5523395020c2c53a4a6786260c3c53351af88a646ba908c42f24b1481e0eb81db214947ce15581fea3db078c0f091ed214a13a42a1865ea3db078c0f090a50d69477635a86530651201629688050d99475ea8b81fea3a30ac40b282f2a24344841914a2594b61854a668a24a383) (ReplayFast.packedGroup 6 0x38c47b194609287250c7db4e3989f640da718c69f036a05548dd4e0989f651826edc21b0d3e07bc88586e709f64aa26e6d411065536a606f940c92b3095c4ac4d8d82f205ec6bd421b84364c5a4e1c17f1a91250e7b2857d1f51086e4a1821b0d3e36324a1c4e70d3e1b044e181ef0436250c0da49c3a91a1b9a4a1c06d09ce1a7c00880e52a721b9a10dc69f20e6139428a81ef0c7a4f9437381ab035a086c44d86af064608e4151489b8bba173c07a80ed1285086e34f86e70c5e18442ee85cf1a4641cc27384e50316464c25e863d05f2545c35785951386118c71583211d7e0f8c02c95d1043216dc11b889b1d0e36a46e68e091c623efc6ed8fc71dd63f247a68269010603fc19781e9043538c60a082d90eca1ca49b2812901fe385a704ce391f2237047cd4dcd9b9a3e047ae8f471efe3da473a8e309b53348c7478eb31d6e382474b8da91d0239d61bd80d5255d226e0e0818b1daa39d47af889b1ece1b34405880d0f461be4322852b159209948ba4e759a464f6473a8e9d1c1e3d5c06b91629dab38d47be8f6f1b823a3275fc63d090a0d3c2de82371da937de7d58ebf01aa37da002c0d500093d7e16782c91f893d5e7578e8d058a3a7276ac84b1eae3f647c692531d91270eae2834f241d250e7af920e90c349ec6ca428fa2ae40a20f7c1ef10c20c920f7c1ef10c218f429c906b2482442ca6a90a709ee0a3a0f7c9430a6221840f784fc85bf37e478481991d850a3e92690111fea3c3c81482df051d250e27084e509ce250c430832510c218f419192b501e6523c99089490c6a270a56fc7b111cb2394787494389ce139434f88611286351ca7d832a9287139c27284e110c21b5c430894303ca03b47fa8f0f02fa36524a1d0790d3e18f485381db08ba44949268323051253ec0338ed511c253bc47a894315be0bfc13688c4aa7f3d047fa81771e1d3afe75f8faa92bf03bc03347b192be1ec44b25537804a552a6ccd1c71db239fc0cd8f328c8335ac6cc86411b1d471e8e38f03032a39ca8e3c191238d39a67348e3caa6b368462d89629cd339a43208e5e89e739fc7168f2509e63c62a95c18f1bd92186430869f2a5605642438531237746ec276552b90c21a7c3609528a06f40a47d98641206d54a668282b4aa2f1a7c36086e70bb20ad2a7dc0ef26ae019a430d4fb0a6214dc29c850910c2545c90988dcaa474674ae45517a0523c1c8ab54fb90c24c5aa6ac39d08c92186a6a88610a1a429c27c863d08ba3c1ca78c9b320515356286886126a20e849564db981d2019a46ec8dd1e812186430869f09c252ca67fd13920fd237646e8f0e99033ce472f81731e11237e6408db911be33fa62dcc5b1e813c1e7328f4102e63c3a70dc5ad00ed218678384e709ca4ab471580ad0d3e41cc85384e1221613f46c681ad10c1363627384e529a2019c19448618c7a11740d583211386363456f884b90c2212c70d8f9c9e0f3f9c0ed94d49cb738f40b98ee69b1b396c6c681791e0d3d167a28f1ca9ab1a7c27386c10dce06d4a46c5d925a14dfe8f583c8a4031a3488c4f77a5fe25340b58f791eed3f3e175824b049252327c3c3dd25820e9c1cc89150662104a75fcebf1f9e3e1c6fb91f382823842432c5d710c9459eae190809c1b0f7401283ab240135de1d580969a8f38346a38d7702ea3bc26a3c1771a8d07ce83f81f3057d3ae60208eb8a2af2584211895e9a8705cc0bf8d429b3753546cd50818ba217841ef4feb8ba217841f342c385860af27afc48525510d1e75d834704c5353699291d11a993c9e125802c858747cc1614ed59e0e3fac0be8d8c9cdf178caf54e1b84d63d7a51fd081057928e6030805d09d928d651a8a39084628fa708c2c90009369e0bf89b29a7b05649424d238082369a68fc2ab057d32066dc8e6e98b7459c70d81751a591fae3f58d231a3e34f47084c57a2ae31746408c5702e6316a6a3c1831a8d38367938d5502fa3b5269bcd3702fe3832430c86110954d0e9a1937ea13f052c84f54ef91ea250270fc5570912227c2bc49c393663a1c4ca489f856e227a4dbce051c3d26ce31e89b71386109c4d954e587260dd26a8c1791aa153560bf8d16a9a74e940de4be78c2a2f9a560cac1085e2b227b3cb67084e2cfa74ace951f720b3c7b354cf918a109c45d52bb828a440a131c02d08d60cea04fc24f04c6027a84dd42121364aeaa65c155274952f62f885f529f53ac601194ca9a4f00c401a802f1a4d369e0228da69ceb0df41c18eb09c3f39d470181411c3d28e651a8a389eb7086410a8f5a9eef023420c4ea7874e105a2c9c4a50b25217621a842710ba440a743ce871f7e3a9c1648f769d0f52f474b82c51d0d52f616382cf1ed13dae16382cf1ed5522664d851526a936866d09488a94f175cabc43ad883210541d68372a92b00d407094949d0b01047424e05828a3812441c08d1105317e07f8c5ea92b0e0c3a04e85808a010c742548f809608c403b48f5885e109c47a4cdd99ba37b479981931d5d517e8408112a77308b49dc51d7833600e2575caeb053140b683986e90dce173c208502381c2517a73ac147028a04f473a4ccf99a2333c3444dc38e461c3c9e34da5808e475a6d1c04b00ed36866d18da5032e06546d04dbfa5aa2b3a16bc2c905ad352e6a5902d0702406a6a5c38b06fa408a68ac2350585)) (q (ReplayFast.packedGroup 6 0x38728a1d30b1e21440e07594d4a1770cbc1bd83649a630df488141cf9a62073a74bc17f1ae534ee74b8e3c9a631cf439f8729227634c49f591431b6134c669887e31a7539fe7168d591db242ec73f4def9bde516a916c1790e954706967917d037d455e39f95b6a2871cf439f872922764e6c0954085810a1354899d10b09f542ee3f19133278d0d8607f8360a117336420a4c97944e299451894e114150b8e1468a90854b0a949da8b6305c50216682808498ff12a424b80f125624a3c1ea80a307d6100ca2e9577194632e464b926d18fd384668382b4814710148ab4085814613740428d0702612b7e8088ec9033e37fa051c0850d46384419484dd03ca03b407384971a0e0ad4051863f094240d2051c0a3056e2b7a051c3b111ca415c6ca8fb3014637fa82bce650fc63b22815c64f28fd406618592d4a00f18ac82b429d8c5a0a7209fc13f228524c62fa893086c304fc1b04fc78be2541a169c22505a5319e0bf8c669f5704f49164eb381da3aca78cd343217539be2ec8e6e9d7304f4a044e0b82ae58020a2c1451c153a3611b93789c7318aca8d48778cf621da00ac0dd0029227606c889c800f038c0034e17895240d2708c4dd010a37ce8c883289b9f2e7c2cb8bae99eb3c6474681931ba526ce18e831514211da60ba8c6c8c7f40ac0b644bb9d6a53c2256c1bd28b20424016408599ea218431f84d309ae12ec8e08769136603b47328fd9206e051c71584ad010a029a256d0111f1a0b147d982652052038c0c592871bfe09f47088ec9035612b4ad48ac293671da431f84752382062c7a08eb91f8d1da631f8469097618f49a084928c7f26cc25d92cf1f5612ec88591c101da137426d818b0c7e38e4715884b205239947ec8fb31e1e37fc8088f8d1b52051c1148d1d058a1c5c3b482d88c7f3eac25d91c109ba136c31e9341251e385c1d883d507d6144498c81bf080e12b410c941b0c7e422c02c8df31cca3f647d98dff203e373c80c4fab89764b3c8e090069be7011401f8df29b9f051c06a8dce9d73037c0708faa897726cc25d4cf5894e40d24d9c6a310c3341ca94470b808a3ae231fc5db0bca1072313c5d30bca0f9a25dc4d5237a1c2c8e089b309ba136c313870b23820f7419481ad035212ec78946278e1647044d9870b206e4aa48e083b10c4e136c96084dd031612f40ed82831c56212c81b859520523ecc15b88610c7e1c444c349b3a0520adc4d941f5846e07d2385d1c1237a1c2a25dc6a30d5e16dc19a84ba8e1718f4926915708ba0ec4313ccf51e1e3d047328dff1fb236549e3870b0c4d4a1e2888415095a06fa929c0ff2c1149361ce923581ea118a175c2eb0bd5401e0da84a903753f4e72f8fd3200e370476151c1a06a069c19451bd8a2240d225dd32f09751bce6ca8e651bfe3b2437987e2a3073e8474982c71f2d43262c490c8a2c70a34533515781d656e285dc5e10bb2106284dc39306e1421e2888414a073129c25781bca0571b0c91a4fcf8d860bb4855868881471cac397913b0e32028c14689289d130b1c1628e88958b2b1457b94cd15a53e1ea3392a90ba63e1a6b1c2671ac53f266e5927b1ab13f1e7328f411e0e426c78740fd9cca3f647d98ec920223c3c07e90869b8703746e14fbf9fb63ed478890131f263b2a7cdd02b20723ed27c7c6810d0a0ad2002cecb1cce3f6c70090131f6a3e3c09e82c700093e467e782f690c321846ff4f858c7252dca134f81a7320cc47104f7f814e01b40ff4f69a17242ec12a4f678ab615642f085d92a9909fe2e785d704fd3d760a5813f1d313d367868e6302e63cfa6c9cd931e1a05d479f4f47a3d60bda775c3a711a60f7a768c03122c53afe97186469d7b460c7a14eb781d646f275acf411b2a05d47874eb3a6964b1a74ed32903713a0608181709c4b28d48144e17873a150c9584da981ae038c6ec4d5189de152a6a1c0db01ba3eba416c82d1e55270e8e08eb48173455405c89c31c3934a62f885f3137934467598f8499eb36a468849c7830606046984579a50e3c4215bcf0f1cca05e46ca428f851e385c6a18ed0851f0a3c6a181751a510a3e6a88e24819b48bc14780cd02b20adc9424481ab0e3caa15bd2ad09ca0a3c24084890d3e1b0431e91250dce173c2ec8689056a271c15b857886670d4c19984168a1314340b641ef89fa07ba147c0cd1d02143429b8531051e1424043869f09c2459c360945a8a130a3ca2780cc851f03340d78e810a7214dc2868509264218dc8d98531255213ac27095ad19ba0a3a3a0ccf10e8252541bd8cf49d033a0434f80cd255a3a74a594eb385923af274ec515034e4cdc1944e819d3a3a04956869f019a1b0431e8087077a029cae381109d3b3a0406681a71c193a0698b869f0dce442c6ed84fd1d013a5e0bf8d6a9d1f0abc0164e818d3e03340d385150dce4aa40f74e0da83e0ca21fac31707e9376e8858da7a5520fa424284fa8437363c0bf8e5e83df3d046ca90291b4e3992066c21b019a1b0434f84e12642176463040cd84361434909821b0a7214c40668f070a1a14249398dda819b086c2869213043607bc29b853107ba0e64284850d0a7213847069079019a54d26edcda112c5086e31e821b20d6376c95995b89bb7376c98b4e7582e6060477a4e31874e509a6edc21b0d3e07bc8398ddb2912442c34f86e709f6) (ReplayFast.packedGroup 6 0x454c44486bb2216135417c8aa117222f5c5ff8bf9077e08fc34985fb08ae43dc57a8b471e5209fa1f7c6f30c0e137435184db0d5e16ec1f78011a1ee115c0088e2b04f90fbe1f784790de61a8c35785af0b2a1a34303915305f212ec98284d72976405ca6b8565a02e23cc44844d7973e2a2c5918ad70f1e494225dc4bd247a203437c9148849b16ec303845b08ae192485295d121ea007412685eb0782025415b44798de61a8c35785af07de1a3430391531112024422d84dd09aa0be423c90a508ae196c2ee861109762d8c19492d3066a483a25dc6e1247911e64188847109218842fb958487df1bcc30391530122442c26e86a305f21abc1f78a8f156e223c34990a508ae43dc5398a7f048253b43fd43ef8de61a8c88586af0b5e1654303915301220be41df845721ee0fbc5d78c4916d62c44a62943687df181c22b865b0c22177487b86a30d5e165488584bd0bf61a3c1f78329241e0cf42b287c30f9640fc3d284790cd642dc7258abf15990fbe02d93b2877f137425d427f84060fbca1b4091860602420f9c45b09ad0626b0183288123442c26a86a30de6116c63084dd09b60be40c486af077e21742808bf50d461abc2d785a50b76165422d82f90dfa016c47b93b30f9a1cdc0f9827f0c5a521c87b8091232237bc62d48f796fe1f1c5d8485d85f2135426e86f30d46062435785af0b4a1654303885d123a30045fd90a522be115c40590f7223a2bdc83a8b4890bb1bcc26e88ff1be60be426a84dd0de6062435186af077e217447f868d0c0e16bc87b87cd14ea287488c8ace8f9b1a3495e87cd02c2283447b8a2890bb1a8c42e86ae91ff1a8c3579113127e429247bc2a7202d1f3634687cd233223ce2fb8aaa90bb181c2d2859511e62a445cf8b2b214a494422b880b21ee447483a8adc877f16942ca89d510a625fc4fe83bf214a493c4df84571016181c87b911d131241d44d0473795ca1f1c58946fd8b5e16ec2ca90a5129e1f1c47f43bf8b2a16bc3e389f883131bcc88584dd09aa1a8c17c8c07188e280c5db89570d5e2af42d790a5047e313c37e8a65038e058442e8bcd077e1cdc0c4485d8c0e222422b8be921ee497458c46fda2161a8c357895727651bce18186f309aa021417c84bd0dfa0ca40e0891510ba274c54f85ff25ca200c97e8b4490bb1a3447b885c922b2e3c5d488f7a3ea48f242ecab105222d923f1c68d0f6355745ad46fda216021461a46f3810a30da35bc2e716e1135e01e85730566478a269c5af2826429225dc93b2149028e5d0830f16b5021604280a30c7a56fa255ce971c8512868c08274885710ac7a140a38612028a1d5c0471b7109ee27e8eb483df0eac064416f84f6423a07bc2c71c85028e26a808501ee0c84051816f28c614048de8f412022341c37984a9094e3b24630819529321ec20b7c08501ee0c84051863d02de07bc27d8f411fb2404468392cf1f0e369c96083dd1b2a12a41cc891512663b248668e8922c23c3a0f7c16f01ee0fac04283210146125c27d8dff1e8240440cb81ef094212a42538ec924da18fc78741ef9a0e10547c389630956507c6308f0682df03dc0428321014614440b780c1231e13ec7c3416f8a22422a07bc0850642028c07b946303de3f9c25d957d2c3a05ba25dc04709a6135c14c80c9011a13f425d421ba6ba4a140dc41ef810a03dca31832101461adc10d84a70a3a1b0415a81ee8437343437e88f7146a3ce48148475090e397c10d811c8dfb140447b8e248d6f021407b94630642028c24b818b19b240e437e84a909fa384435b46fd81ee1bf2379c50120691ade6ff901f20520fb4379416f894e12a435b40f7810a028c190816f1fce03dc25484a72346135435bc4fb1d923d047ec902920223c3c68380e1058e31847838c6489e7450c8aa442b9cce05fc6cb41cf8322404a0b7c0a302de0e6426987e30d4e3824373416f8762021419080a301ee128425484a7094a1f8c360949720e618fc15a8497039e05bc78341cf9b4218f49a48d23136e073c07782a3291e086411c84f31fa6352c070842b10ba1ada0e7cd0d039e39fa3f1c0f712d21472215cf37084e10ac3f194b492d3129c25480850642062c0da941f12d24a2c08192750c4f189c15a4969810a0c84051941f1a1a129425483b1092e26dc4b48a5702de526252bc1cf1f9125a66868f37039e086c6af817f1b1520862f890bf25d11b4e2f890bd25d1028e8858085014618f41ce933502de40d425084a70a2218fa07bc16f2069028e31e8085073a4ad473986d3203239cc31e8085073a4cd4190828905f2028c0ac896881474064739863d010a0e7499a832101ee295c25380a30a22368463f8eb51042019a52bc085073a406407b948f060602141908f4305f2325a4b4c50f083e18f425e8f0714ae028c2888da112d1295e0dc8ebd12d3295c4b450199c2e39ce184816e94af17c4366880b101a1e8c37c86470a4e185452b4c97837218f41ce93350a1e107c14490d5238e325c2f886cd10161e8c3238e538c2a184c52f4e4ba0320c645084e05a2ea09941348dd29b833e5c7498e3d1b823e821b1c37d06c5361e7298d8702f23c0a414c8291c7937b677d8d7f02f2392a2f2c5e51bda066c0ce8db09bdb36f40cf8e728bcb37b475781991e05174e2e985e507c51f8e70287130e5251f409587e301fe))) (q (q (ReplayFast.packedGroup 6 0xc3c01b49219e32145a119cbc30a2e03f4119915117860c840d68f1912821aac32e892092830ad4361930519d124861ee86ab206e31145858bcb16ca0c6401b46f3a0223b247ec8fb31f263c3a19cd54b209a0ce2119cbc30466145a21dc941124223144a289091ac2229a119c1a701fa2f0c19081ad0356076c21d82330d56197481b8c4513e22c2c5b283190de508ce0ad8233130e2f1c8e69350978f46e471586ae88770c842ef840d0c6208cc33e82f7087508ce4c3821504661aba4c3c84b056e261a07ecbc3035a03b428b80fd22a22f545e386a10f123baca9b93ee97ab51843c44bcd8c7247ac141443b86421aac9828f5b206e01647558de91c9e3ffc8018f9d027a10ea5e3c0ed02b61e241d38417212e1abc2d6954b209a00949f740fd834e06ac19080fc978703348ad8c22972303449e8418f831e49ea5c7c1450292389a5bfc21f04523d9204bc24b012d2dae039806b08c52b965728b6b1d5206646f34b6b833606746d54b1399e20cf47f54ad795ae2b4c0cd8dae96232f0c7a145b18b6616c403b4b0d83da50fa558cab1161a3cb20e7c1cf1e852c365588ed3033a371257ac07d0106346a572cdb71dfa067c7364ad7833a2b4a32cc5d50bba1962123c2471aed2b4e6f58f0103323ab2567cf0d1d8e066c8064abf862e2afa566cacd03225652566cf01032e36ea562ced91b9606747994ab7858e31f2558cab11dfa063c6f34ab18322065c6db4aa1a02606547654a9f9bd63ab40c98f30953726ac7f84a8b984a0c0455449ab9536265e4cb830105fe2a2a4cbcab305f62eaa4bbc9f313ea25dc4d589f1272e265a54dc9f327ea25da4f6c2ff0d591d864fa899713da261c3b089ee8c93311c6218c3f0c92165c61e4a95846a50fc84982a303da50ea53cc0f114f12a1611c8e5d1c620a8a53cd43323d64a72535d02f1d92126c80f4a6581b2034c68b4a578cf61232174c31305d128d64d689ff05fa25ea508c31b062a262a4e8cf41030239924a7c9852ae6253a4e7c96f061e25b24dfc6950d2e264a1f0c08107c126e62f885f512f923be477845c934f2d4436d43e196b6488c531408196b60c3c4d3407f810201fc3ed41f583ea0f824d3c31b145d260e50e92bd146525ae6df8a1092d3053c9dc495781e249fa4a7c96b062e2682300c245224d1686303862b0c02245c9c985a10ff124ce358867d05792476ab7897291e717fc479420d841a0a0248cc31506362ca248ac91514620c7456d4915862a47fa47fc6950d2e2d3247cd0490dea31d247bc0732a25158e113856289a716e426948938baa177432d485d8bc61a1485582f690232c6489e8bb68fef3c0472881791b09115e315844108ae22223f1d2cf015650cc04584188f9b395c8be8f4c8f97174c1f480948557517c1a341f9855607e23e1c4fb09fa1214a4847a59c7605fc6b4478f9a6e39ea3accf111b2e05e473347379b36371a37ecd651c6605fc78b46f39c9e3bfc0bc8d8284cf099c379826504d2343a379cd631a25099e379817904ce09941348db284cf36d41338ede8de7367c1338e348c932d9c61f8761161917ee08995891e4e0bda063c0eb018d135e31694c08977037c06c8d6889470e841ce865c83e7181c0f94011a216004426a84fb1a0911e6476826d1281115e9ff841687df24ac82943bf808e013420a4011860600420d0d01f25c23e32008c0110d4623e40d08011a2160042152c62b1d4d0046152801109ba136c1df83ef0642414c14d8049008e238466e886f10aa489c42b43ef877e0a9400884dd09aa136c1509053053e21c44708957123a224c90088d6877f0a9400884dd09b60c841509053053e4a22152d10b0022137426a84db010a0a946028c03171e246414c8af3244e2a7a152c08505f230dc61a87e317410a565d08b03226e2d6a126d0070baa1dc20f9c3e90cb50046351801103e623e4a4b850f20f2442c26a808505f214040d093210c5e1fcc5ad8217186a09345798a4317fa09fe18b90de849b2a543468c230d922944405879d178a2c0c90b8bde8343525c28790792216135404282f9186a06845fb8af317aa290c4e98c41171d07ce00886a311f20044287910b09ba1354990930709f60ca4b07924d01da4aa20d0c085184641e4a4b850f16b629440f9897b151a2a6c0d08a7083e71a3488c8ba080230c0c00840919096229a008c09109aa1a8c379845b18c2442c26d82f90022140435781f30b4a093413f84d50d461abc2ca8497052a0a943fb8fb31cca3f64114814705b61d943948e1720ad0a964e889b912e6273c30d858116c633ca14acb9f150a186c86d427fa2162fca126c01109aa136c35186f303e61abc2d2910b0a02024422d808505f2093434686a30d5e135463084dd09b648f47d98e651fb2200c114814705b640fc83387650ece1dac3a3871f0eb209fc8888b9f2aba1b7493182951f1a033c715427f89aa1a8c6308e65022e4e0476482a509464b4a126c6a30d5e16942ca910b174609fc1268bc684ff442c18a830f0652233c9038a26849b30ac4088c3080231bcc26e86a309b6181c35785bb002209fc35186f301220fbc35785950c0e454c26a845b18c2137426d82f9077e093432d861108ae11e45628a6a88f3489c53c4457973e2b4c3b08b1c877f269c4c1922712e509fe37986a301220fbc35785af0c0e) (ReplayFast.packedGroup 6 0x18ac32b861d260a4032100d5270c5a08020b3c2c91ef5019e031839d26a200dc07a815b281e091c190843b04ce47449928167068e013484b8067046a4baa1a3c92b068d10ee21d80190036173221dd22f0bcd091e123841d86060c8a179c689252e11f41f342678d860e7407a846302b64c6442e8267037e4b4409a867d0d4200a417b954b2835099eac4839d01ea118ca0793510352030420092cf068e11ac158811305ee121c8a885d71c25091e031839d01ea118ca0783a7006e48bc0ad818b048e0694354881d04ce0bcc84b954b27320fe62d686ae85e74c1495f83a7083a18c410b82f19bd63f0c7cf8ead1ef60bae06a91f284cf527c83490b10416425a123c063073a03d4231940f074e00dc917815b263201dc13381bf048e0baa176c26904d63d82175c39d26524c144f0900d0eb61fda133c063073a056c07a8037263201dc10c9351281e0ec42318475245e06a40618401260a3f0c7cf8ead200205049678d8501b624147fe84852019091ea4f9069041600ea048cee51ad205e471d4063806e056c0ed806321ca02440fa83a10b7642220fac62b077e0594a88865e8123018c0ed803702b602440fa81a50c02091c2d2843b2149091e0ad81db00c6024401b81f50cba0a7c84b81a50c021aa413386050876139432f41f5a632481c0ad865d02ca197c1908d4d05d60bca0b2c5d50bba1952048c063006e02440d28165240e013446289451212091c4714165a21619743e483210afd0246031910b03b600dc0ad9319214a197c32e84e5064213ec54d406383b600dc0ad809100c61aac1d081650d8607d47b383bf21124b4447e85ad06463efc0d282ed08e210520fac1650122018c1d0935102b6076c71586ab006e0bc40d2816707f223f403b832304fa16dc2d682ef05da3f3c31d94e503ea11aa178d55902cb0244031803702ca0efc47e94b90401059604880630742056c0ed8e2b006e05940d283f911fa09f4100d3052025059604880630742056c0ed8037263201dc2d694e51736404c59e9020812303346114063812200dc100862700c606941df8165264a3de417884188c4f556410042f18bbe0bc43574201806e0804031c32100c5080601b8091077e056c19182010bcf442c27282990aff26ac9828fde8403442c0ed90af09f6424480680c326090246048820103b60c8c357867d236a0f4689f82a284cf442c0c5928509f640348198fd71d8e29ec731409184ce0694100803702b60f4404883f9809a56a448443d184ce08040ad928506770af417ac67d0d5d0bae343916a84cf080401b815b0646099c8e882f5026a4dbc0df4267806e4c64100815b221655f4048d10b0646139414c89ab0121091e18790c084030c8401b8062812f19ec35740639f36308a01bc15b006e025c1ce806307de0c8a031c097006e056c10086ab064624ac0314201806e025c1ce935101ea503c1ce846323360802104ceef1c8a05e46ba420186461abc54a92ea81fb3de41314097812e145401b81db034e06b40d5818b2ab20c8c07e892b11f903f6885820109fa26ac07e420182b60c8c100910b04124d447b184fb07263baa104d10b0646056c272948f260a26ac7778fb91d3e3f8462f8f708403442c14b89ab212e38c427e80fd9fe63f747788fbb24a63a8204bcbc30a2d02469828fe2806f069c0d681ab02b6062c190803701ea0e749a880fd1786082428b83f907fa099c1008bc70d5e024449582eb048e56247c882b1012e0d1a175cb1322a2189a048c46501224292100c3fd07d60e7488582f90cfa1a4435086ab05d611048cd892b00ee0cec8a88e130bae17b417b9305057208ec1008c27162a42dc1e88819102a2c2c5b28ba90eaa412485943d18c2a3094986868b183d0cee220867d1f22179a175cf5b1a461194237805905ee4c146c1900f1dfe3e747558de91f823ffc06d838100fa02d40a0921a84cf00dc0d38bc30412145c201815b06420e749a880fd01ea099c35782eb079e0f5419d8f8f1e8e4c14676930519de55da19dcdad2aee19fc24942eb81ea4d5c903846484cf19dc33c8a78841300dc07a839d0fda08249a8847d090e12140ad832101fa06ac88581a70a2e100c1fe84fd06760f4449582470d8617ec42e82ea848f4c146c389e0841303d4afc40fd81ea069c0d6827d009638ac5e380770f9219f49528209045e420ca078bcd048e0d1c08f82be806f03f401b81db064206b413e815b221613ec2438bc70cfa1a8483f82be81fb06b45e180370642069c0ed82670a2e3c6417c910b09f613f423e88890afe556427e888918464c1427e888909f60be467786490d12184431882b320a2309c9828b51184a17c407e457fa2161a446118c2707d3309487c82838be21f52133c1db1786145c14180370642069c0d681ab02b6062c88584fb09fa1f0c24284e5074e0fa443283e3082e182c1ac90970432099c5e386af0b5a15fc3b08ed51052099457f457f9b0e15fa133c67d0d421aac9cc82f700564c144bb821704cd19269bf80ac84cf43c4324826716151926734922d0c81179e9828d8712ed0a0e01b8233890e44ca07ed0b7102a1bd43668648806f2f0c07e8233006e145c19081ad04fa056c7c2839326a23e040ed8bc6806f06b45e1832122a20f7499989210a2e1d5c31c82830cb6179c15a86ab206e31145e58ba916ca)) (q (ReplayFast.packedGroup 6 0xa0c61a85a105062e8c5f394db16ba533455742838b420a0c5cf8ba10c361a548638819102e1e7488e8b8306be432c434955f0cde2c842ca8b79173a0b348cd8b8a85070a0c5ef8b5b0146536440a90492b1e2ab21e3c30f15950a0e17f83c7050646321e3c2ff078e2cea2d0c5a11822303c365cb951696199634b86648b43168401b468f85fe200c833866ba26e2c1a334c2ff0be242e435688150dea29b2332c2a705fe0c3c2dfd2fd0b7e19a22f7cbf52a3a2c1a2d0c6a10bde199433584670d1e1684aa98bf28b43119c33286a103be0c94915955323960be489c832909d616845758803207e419c3658b93231a2e02365d55d226e2bda347c70b168e2cdc5a48b1d168a188417f93b08bdf1cdc36591390e161a7435081df064a48ac8e586af05f20ca4275859505122bac3478bb7175e2ecc56d85ef06323da2347c6bd054e1cf43a58c4f18a6301c2a985ef0c2e191434787088e970a9c310830f24e253342df8f6914e11cf65f4927115d91b2e39b870b03be1a84192922b23960be489c83290d5e13ac55a8aeb05121654365873d0e96168440588030f4640fca3b918d17691d2e346868b17191cf65c08b87171220cc56846cb8d3a0a9c3a587570e7a185c32287e720921bd489b86cb15ed1d5e153830f0d5a0f1c8328af28e971d2c346868b17a51cf6602873d18991d2e153955d12362f9239bc1df0e6e2d7435083252456472c35782f922720ca42758ab515d61654144874b28ee2dc459386ad15951d2e3f387e50dea40fc8af918d16d91cf62a983c88e6f1c2c59f8b41163622ec59b86dd158648ac8e5932c8e171a84aa94707a922413471c46d18bfa22420e9d1e920be47da01bc1d3006e48a2354c11f02251906318858e83a7074c4f043e98cfa1ac20e9cc2707d253240e9921f15162aa460492690d2a1b6c40a8c250dea49521f4c1d328a2074c1f48c15182e2a9418092e9100640fc320921f15f519068708b4c87d3308c54583e88c4f1a8431985f310e9074e88581d28c3b030c30e84d683a7074c5cd45d58b5e1ad20e9c1d31849158e316829b2751074e61385d50ac6074c01b829b0c5a1ad419485b90b7652fc0eb81a9035a069478945d5806e48aa2d0d15f0d9217fc555456383a600dc47f82ff2456158c5648b090c365334537456385fe1ab493886dd0bfa17dc5f682a716624bcc5b044718d1648da0e9cc271736308c0e98c2508e2185436d88150dea110617f92e883a700dc0e98ba9172e2eaca2988150dea0bbc5d341d3806e074c6218b6505fe557434582ef1875074e01b82ef184a23fc30a86db05fe074a20ec46725290f2635c868d08ce1c1c36543c7a5fa200c97442ef8d4247920d7c0ad014e29e41e483c70c0e022c1ef40638b821b3a01bcbc3006e278201cc69d054e1fd201bcc27083a442c0318517035e1754177845b006e524c22091670b4100de01b8039215e41ac51c863d015a316c6a3935d22a205649f082b9256e429484b8d5b0e164c14797900f20063fec7aa80e11eba158a177c997035e00dc17745e7ac3232c22eeccb10ed2327a2eac4fb09fa139c2728889220e414a2dbcc85195915fe7248f2b02e63bd2238c6950d26304a0d7c1af083b00e4aac41afa21606ba1fdd1731e390fbe33e92d083a7205437a83fa835f30945cd82ff083900e64f08063036200dc0c583ef0a2e0fac69e81af22160ca427d941f136e45b439b878f08e24eac06887170e261cb439e81d31c5200e4790447985fe17c436844719a5a35546b780fb14ca31aa20ec41d184510ee17c832487df10ec01b84e509ce0fbc19442ef86520a6c177443ba216308c6138a8b083b0fa460443fba2be307a1f4c69507d1018e9178062875732cc644817f18dd0d1e98e8e231a9e05cc69242f78f4a3c6a133c26716e90bc64e88ff485df0a8414484e709ca414ca4788c5114e11e4471426797c6355c0c08d2e848f121c7fa41679eea04469468f5280e71d2c7a281750c81018e01b945900c601cc35583a102220a6c329845b0c9e192c8298155037252747b3957b01290446885811109ce05540ac803703723834abd897709f6395a088c073006e018c1d086ab07560326a6981ba80e7018c01b945922160324123829b08b643f40b3815509ce06e40de832500e61944088930510ba0bbc1fd41118a024032039c03728b2018c064824702ce0554ac181b900e618ac22d8f6702ca104cabd8171103a4e640884247806e55ec0648063006e091c0aa94af2691091e0648063006e516412381b9037604d499480e90186042c3cd944d00ed091e0648063006e5164a659583295e43ec12390af0545091e27280770d5e19f4740944c82cf0a7c69081f48193018c01b94592216059c0dc81bb02aa04d499480e926de008408582f701920a6c10092cf12ee13ec62d416780c600dc88594cb2b0606f4a4e80e9053645f4abd81668403139c272829882cf05c44bb92bf021e040c72b82bf09f613f48cd943e80cf3f0c0b38eac80c70ca401bc15b00c60e74033803707de107201bc067221600dc917820106420a6c2bf420182b6018c07a839d00ce080435481a5221600dc917818b048e4e74133930509fa4032133c7c91c56527a123c607002e4afc26b8217260a0bc2100c06700c60e748858037245e03d40ad931920a64294100939d09fa) (ReplayFast.packedGroup 6 0xb3c7b747538ea6537c76c475382ee060c6a4474b81c24f8a255c74b283e12ac792474ba2e23c9239bd4150e6d16b62d68e951d3e0b247b8473d9cea05ec76c4737905a271c6ac81851c591c267f68d8f02fa3c2237ec1771c391b7627d86ce8da30d3c24846cf9cca3c3c0bd8ff4891f050424745f98bf23eba23cc4791aa50b8e1718adc8d97323c651817319711a3e7028fa11eca09ac6ec44b78d464fec25b466f82fe3642335c01122dd196696787588bf33ea46ec8fa50e363b9a2f7c5d7198917569aa875885d73dd41758f988b933b247c68fd91f660bac6ff44ad895a32a22e0c4b706a612322d6ce95058e0b1474145ab8b1257322d4c4690925168e03593ca8b1f3dac7448e9889c716c48cd441388263902256cc9118ee32ac1758ca488e308a4238449f9b1205fc72a41498c0e19641f14145828a052224ed32f05de4272247c2c7235105260a48b8f0286380a23cc4791a5605d470c447982fe05cc6a24471843a38ba1e3cb27078e2dc20f7d46d03de0f8a225c5a320b111262d58e1a888b318c65644419ee63f741358de088273c8c0bf8d7087f30e2426643e5a64a4afa1e2c39108c50efe077937e875f123c1e2849086eb390c77681791ae50dce37a92e486d34844a2942e98b2e30b2168c623097109c625e86b284df414c19142438b6a46fa106cba50cd62d7a105c02b06e507d6229860707c904ce01b801703be55ea049c6971695018e319858c807716544984017a216018c5d18017006e446c0318017006e024c01d40bb84860832049c1df28ca024c27f80c30a16152427580c8815f36547fa81851cc900ee01b801700c6024c285820b0076112c21f84ff00e62d745828c310482451410180af1aba3e32057c54309d602bc05d8123004e008410b8ee11e2e05d40548d64817754fc62d82f9060a41dc16840afa57e255c94282170df901ce89a8810807700dc00b806303be082c5ae8b050126142c2a584ff03ea15341df80af0176332401d80730472165419582f9226e1ddc88e9075186101ce35792cf0cfa01cc74e944c80e701cc61a403b8076105205dc0bb026600ee01d81b6815f0c2c285854d02be20743e2954b0eee4684ad587550c2202bc9a3826e849b18c41b485ab0b19082e31886a128f2024c28581df041610fc27f854907f241f2105c50b03be18c435094790a96153427f893d07f233220a8c67b0921049610585ad0b1d024e092863928ca030c28581df28ae52bc3f19459257e207408484ad1ef2024c876829717b60544215412589c21c2c5ae8b050616090461c8c31024a2c5c10180af0d6a09c42ca94710ea5049618582a703be142c61c8c310d6a165483a869b0f9e049482481b702be0ba2031c037002e446c03141f58c56142c49e860708920efc69992d721f9018e00b8063006e112428581df25de07d427f8e392892436497d92cf116907d601b81df25de1124285854d0c560efc1ba84df09c6121c3f1905303ea09344499089082616a41b9881d0171018e03183af186d0f268ec919f0f8d0ebe0318037002e2e9417f83af07922d545f584791006419c89b8afd28ae45e455343c9875e1104a32945702be1114238869d054e0bfc921880320ce0b9c2e4823f07922a8a238c2ff177e2a6423c823f2a29111617f8b49166a2a0423c9169047e027440582890e9e1eaa220c3af05fe17bc5af43af83be142c1d780c328ae06f4a2c8109257e20747bc870b21610ebe5af81df0a160ebc1ba8bc8875f0bfc347924280c7005c01b8063174230340ef850b075e1104061946528ae06f499493a500d613fc3e64441878e1a5417f8441054e530ca79444195961b745a243c786260f1a1d7c1df0a161384220870b0a9a030c31c9457088a06f408483af02e1110634a82ff0882199ca7b444185fe1ec2031c037002e1274031803703be17c428582ff0d5a110424f9457295e532c238449d893a018e5ca80630479110617f844110064bf45a5449d85fe1384238c5f10a16077c2a6841f25d2202c3d194fd0b2a1ad21bac43f1aa10a0e8ce95ba802f00dc1419543050600dca7580171746005c61c8c0f160a536c34a87fb102a412412090ad16b9018e1808a88802f00dc1418017174a005c5ca801717062c8456a8d6106322e7ca6c85a50d42205491c86f5151249445c54017802e30445f082ff16be2c1c2f7913709c21ddc2fc911d0eea30ca00bc1df06ea11c45ec8af900c6005c5a8849c88e31a54238849d093f49e456394c315e1127631082ff04820c4c3fd8819102a412437a9137290a230c4888b2f22be127c5ac44718cde0c4c59d94c317a10dd627091af08e22f642ea8af906262f041ba8c0a88e313842fc82ff0b8212742ea927915c22c04a6c85fd08e220522e0cbbb0bfa175457482ff04820c4c59d8bdd054e1a2c448406384820bfc18986cb0d9e17f41d280630b8253e4ac846cf977a2cb4346829115251b2e17f8b39179e2ee4153868d0da119be17f8aef15ce565c56145a180ee414c1fb449d85fe0c4ca6c8815209244dca8294850ce6199c3678b3306be12721bac68b00c70bfc0314283806e24bc14142cda11a0dd2141c28318220a0c60786cb05070a0c61c82830b4200dc61b8ba517ce2f8461986990aaa0b345fa83c9054e2d7a166c5f109c21ad42ca87fd216a1fa43d386448507))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc24583f48cd7148c283813287eb1ad4358867d1d1a0afa19ec61f06be0fd409382030ce60cf232dc30105fe281a32bc2ff1511022604484fe8bff0c0450640898bfe02220aec12102b917fe35a92cd0b7204842bcd0530651142e30a86e125d10ef67258a1f13da283a128c1010af1022627f808913ce0ef412887450cf6554a128c9e722de1534aa28c370202142c12886568a1729845ad8c19010248ac04fcc2f14a22e8486b904b11d5022627f9545011217fc91895451a52062c868854d0a1627ac30a89d7136a2704a2983a50846206440a8cfb0f2a1e743d1904307760fcc04f83da8bff13fcaa28089077b148c9188132811313fc2ff808922960ef232bc16d1b310ef64b181011b32040408183bd13ae26d432b8994811313fc8a58088812700548fb40898bfe0404044816d1b322954529816d01261d4c17f83051b4228aa044c54d0bfe040404481032212337452a8a530876024a044c1011b322954529809305f202243a94657824e270a2ffc4ff27f61d122f3c5230265128600a80e90941024e9748803207e43e4a2980928bc71b644d945e1a5d2200c81f90b9262a4e822eec55909e517667388d3902ea39f22e8ca4916b6298452194c3145d10f654f92cf087916062c08acd1dae06746e44581959a3cc22bcc0b90ab70c142ad455da5d226ea21ec43d1b09156618285590af1156e6d08559826e51d409c4557a46219aa166d03d0599131e0af8ad6888b47b43ff418f82ea063a1f1c18b157d0a0e0a08282817718cc05d41258c66049202bc03500ad0eae01f870c867f0df4263433d8d321ea216bc5ff0b010a0e10f82d683032e7c4bc82fd13f5014e0d48d3e802b00541d58180802b014c678833d21020a0c02395cb1e32005419f8845106220bc2108cf880a70eac02995cb0506006c96596128757014c141804b002a17642f1832122fe331c4134283ab96014c33c828311fa1aba141c3230cf21abcae58053074223f41418d04867f014c29c8d0085070044029815b0a7e13b423a84870bb9014e02982830d0a5772141c32b00a73414ae580110cf2014c0ac8487088a46ea008c4d90021014e33c80530bce0ca2029c6790d5e572c1d083ab0506014c678833d0bc21744a0f83e3067e442c678833d0bc21744a0f83e309f90cfeadf95cb002a33c42ab84e109d60cfc8294053ab96014c1d5c5d90aae17442ac95c1046e196cadd4283802a572c1d585590ab61114008954b05061572136c8af12a609b4467455d99e232dc67e8cbf191a328466d82251f2a510a1d5d5cb00a70e842ec85d10cb60eac02993390aba004427684750bbb005433c86830d0a333c646872519b51576ade95cb002a15642ad852309b214c4aa58cc319e200d46598cd71912051c3a04445ab9614c4684428385061f7c661405380a632bc0718ca6867f211c41a833f105d0eae4a08cbb044632f2141c045007e31e20c0c6790d5e58441914015802a19e434285570aba1abcac582ba802b572c0c0893d00220a0c00a839d0ec24d4200accf10756174414185590ab6572c49e80112a960604190815b0cf217642ab865b2b7a1abc66183a12b764d4410c8475090e047c09a8c9319ee31b467c8cd502820cbc00a42838302572c19086790d0a155c2ac86af0cae0a0a1d5c1812b9624f4190801102b619e434280ed0d5e0e8471595f326a20afc96793f1090e4ca43c74181ab9606041d584450bba0eacafd87e3283e0eac19545b78dfe1e0444a43ab8302572c0ac85dd073a24f400887f4830317741d587e90b6e50546718cb10302321a2f3d6110d5d0eae2f389210756442c4908c570bba1564ae5893d002219e42ec86e70aba50a473782170a2e156caa587c30d5e176434285572a452486afd85dc888b11149d18ce31962060c63645dd8bba19e435747f589da1d862438d048bbb3424ae583a1127a19e42ec87f502b21d842768957090e1774af38f192c151d86ae5893d0ba21d848a58011124213ec3f14957927a572c3fa8159074233c419e867909da121c8409357128b257c19447f5ab96176434285570ba215648ce82bf2b76570432d471b89361c6a039d13100e6451a3f1d6171961179e3f187f50bcd250665d8cca927b24f468445b78b6e321464c817b190524f668285312b951116631844518ba05f464c49218cf234f4358491b95822b2a488c01b00ba048a484c0ef077e02b247fc16d24fa4252471c2fb060228c232bc5d90d0a174415f95f30cad230e9468d1f041d135e99984d6916b096c85048a786421bca448cf0b1d8a402c7ea8f931f6121d601381228e431c847d5485d9a7e02e220dd2c9254e106a419c58f20211d5e7ab82c70ead1fee1638ec88cab1fec56c8b5a8baf0a842ef85d720a616c432a839729591fee5ad948b145d1fd6678833d289e5174840419796fe48820c8cac5032e06446de47ed9e3e3ba23f4d35318ba32b40c28c828fc74cf465847d581e60a8a3e3c0f521051d6e247875b23511cf690684168dfb3df47af8eae8aff15fc39e86fd1c591f161cb845e8f630f4c22e43b982060ee2042c08501991e9e0798c548f4b52441d3904d08ad1da627d876909f91e3e47285c88eeb49dc28c46d188d61b423b4d4910916524a21ece5102fe3cc21fcc389087a0fe2110c22127f11d86351904500221ac23adcfc50eaf) (ReplayFast.packedGroup 6 0x116c27783bf0a9a099e00f80c903c203b42dc85bb2ba107d6303845306ca07cc2a287f9122e114c0f9854522b614820f9c01f019216ec2dc84eb03e64f3c4a241f3a2b6007c06485bb0b7213aca3984d908a6441c2908907009a56a20a2c0491b41007e8ad8453003e13bc270854525824aa43039467235e0d940a2804b119214842f3935b105621244188853130a358441d4145803e13848f691ae803f473c0fa915b028a47b406485af239e114c0fa915b028a007c48893c503e60c84499414588a602242a689111086114c0238d0d0092051488383b10c7a148c3358521129a125c14741f5819216bc39d845306ca116c25e84d90d5614fc3d485310dca1c1c0fa85e704ce11cc27941f5a39e434406485af0b2a114c1b2855903ea20ec424883110a619cc400428f88f20fe414741f590a220ec4248847106a20c4345841c811302242a740c986aa47b4a6e845302ca03240fa805d00be0184ae94355a9ba114c0b280c903ea153c27584e906aa017cae94355a9ba114c064854f09d205940fa860707be13840778cc9046a15d41aa8025231d032635a84ef08a6537426c84eb09d214c429f82a10cbe0a7c023891127ee4984064858110cd1d960089548822f1cfc38f81168b1b41fc0f590a30b191d4e07f82cf02511d0e03d803f01b200bc1d587428c6718e4319909c8e6f067c1679621271d1b1e1d0951900ed1a666e982c91b611a0e27e90288cf304348a6462f89b203322c9d1e10c5e164a31fc09f0a91142e118850a8bdf01248bd45e18c7e177634f86a30a3517661f9879d2ac51746066922883fb07f401e45138a0e144c613457f8be651aa2bcc10311fd151e04f85468abb146c81a431986321a5ca5044dba22230ba188c311063a26c220ec5550d3210743fe426f89b6004426e826e80170b1c0a0936104d61d943948747001631f2241c68709060af2136c325034e48940d5866b0646075c14f826d0d5e1ad419d86a325d645442b981ff003a009c82984e5258d09b6191829b0512076c0eb915b0daa16e490385a51c5623842ae85ad04da225c43c922711ad157617f82fb111d142e9469158887b1a8c35886af09ba4292004c0d707da002221dd48317490f862f78280877b0e840b2951084a314c404f41cf839e3c4210dd57b0ab2027c27084d90a62086c8f083bd0bce0f8426c85e709c209448ee843b13124c6c4d8443b96ee262c189898084a31b1412895d7137e42e440a86f50d8e1a3448e43e392d64af41f18a328437156404f84eb09d2138426c853106520ef449785e707c210ec0648da516c6086ca26443b8d8a09440c0891d0d1a4054aeb43e18d8a26745008a350ab90ef604f8531245e156404f84eb09d20ca414c84e109b20ef44a783e1087609421f0c6c516b628d44d689db28f6274a1dec559013e13ac27483290532136490984e10a621b141f0843d077a05b475e8982877b17c42f183bc887b1b142ac809f0a62136427083e1242605b475e865b0a1629521f0d21307c2174475e93a3087909462f082508abb26b44ed959713a5089e1138f5288e711cc31f4559813e13ac27485788a6728f452287fd149d027e885809e88af1cdc2bf409f811214cc917809f13d2115c291916f0265115e04f89e922de022404f8457181e294c2998b5d024e0c6c2ae855909de0f4c279935d0bb1157609390e31d59115e04f8c3884a3277c4ea89a128f626c204fc089088a027a0b5c76313c9027e8b780890a66148c04f84ef087e05ac4f389d7139a27ac4e085f10d1a4c020b5c13307a605ac35a859508ae29445f88c0d04a22d6a22bc41f0be2185432187e70dea1b341808753108a2822128c67908ae2e820b5c4570d05027e27f825102d602244eb89e7115a157417c832b1266027c35a425193d605ae0b580890bba148c09986b50b2a107c51b8a510bfa53f43f386f525ce0c920b5c0890a4604cc2998251282a438c45e808d02d6040c215425184a23af2422c16d21c6487c75b88bc893f127c79a45dd8a4604cc0448533182229545af81271d96438c2acc5590bba04042ec482f86060c9a00ac01512110fbe00a83ee8c93005432441af802a06ba179c01505e5074e00a81d2904f00547a747cb802a1f2a15ac015056918fe00a863e8fff00548164095802a02523fac015113d1fa600a94a28fc700545bd4411802a1042063c015018d1f7e00a88768f87005445147a9802a31823d0c0150f4104c600a81308f4b00548774761802a50b213ac01504e91d1600a92a08e830054987410d802a0432082c01502091c9600a92d28e1b005494e45eb802a17aa344c0150d111b9e2f894fc88af1ad4181921f1b99027e090906c8113022404f89e9245255ec27789cd135227ac3468995052225d21dfc0150c0e148437383a7280618ac444845725f60efc99788648dcf005430385210f4a18ac1df8888813f48a404f46e18c2a208236cc16d1db11a161018cf486cb181c989425f865e0d9204fd231002a148c09980890a9a148404f860708b622243159313077e1e9204fc5230266027cabd86b10d2230e461a8a531746185482a8aae813f0224291813309de55ec91586b10d221ad42ca868304be028c04f8b5a84bf17c430a90f9103220543d186f50c8a097c974468397ea304452a8b5f174a19e618694c28abb490c2ae40898112)) (q (ReplayFast.packedGroup 6 0x3e5c10c818b1d2605047d09183027d000e0c780cb00060f4c7d94003840a3764069858b1f2e052c0c780cb02be015c10c806d077e3ebc0018037092e096c0538fb31cb600841ec81b124ea0cca001cfaf076208641df85251f6a3ecc7d883d9094a3e94857838308ea121c0018e3c86671ecc7d88fa30999096e24b80d3192a0cd2102d2cf031d06c61e983d91f5e1d2c7d2418f81960ec40af8f97031635ac0c78f1d07f6052ca0c887a831f08146b580cb00ae3e5c10c818b1bb2063c78e81471d26050407f81b118e61cbc21c41b1828e3a4c0a080d100e201b403a81b11f5e0e2c1c183891f6e3e947d88e2b1eca0b249e883eb23aa12947da41b183623e941e58fb28363096c1b2418f9bb2162c6b580cb0762015c7cb821900da062c1df814b031e4d3c44e83eb084a3ebc1e2860707ee42747d28387070a3edc7d8890b1f69032e02b8f9700da01d40c583bf0196376419981b108be0ff47da41b19e3a052c0af821900da3ebc0d880ad1e3a35ac1fd8742866b3a4c2588fb48667032c6ec858b028e3a4c07f83330f1235aa199cf97028e3a4c0a0806d077e015c10c8075031600bc06883351f5e117c19983eb27764eac7d2871704b60d94381433581a200bc7cb81471d26050402b8219031606c43788729087106c61c183891f4a3ec48c393ba81973e5c10c818b01963c740a38e931f42460c0a080ff027f4eb455b40cb80ae0efc8958faf060a35ac10c8fb503663a4c19a939e80af062c7d48057027e3b9c0d88f1d1f2e051c74980ff07f21cbc38c842d1ad63ecc06595fb1bb24f747d7442d9f6604fc773802f1f2e3ea40d88f1d028e3a4c07f83f90e5e050402b806d00ea0efc2168d4301a2117c6ec8465880a3ed2216c045043201b403a83bf27f244047db837f06f60df47d88fa51f5e4a8c2d9846487f3051c749818b087106c609f8fa9008a3e5c10c818b029606c46b59173005e03641fc8d311f5d0fe60c5807500be01b403882191f2e3ea402b813f1dce06c46b5917307f237641df94071f690fe606c802f02960efc2168faf08be0fe41f592651f6d10b61be874287f30efc85284648363015c03680ac827f3ecc0d880571f5201b493f813f03d23c7209fce9303160efc8c1813f092e126c7d893a3215e38f469d95ce827f3e5c749814104323e848c193ad027d06c60a383f880af3ecc7d480451f2e08640c580571ad600bc0d88f1d028e3a4c0a0842d1f5e350c1be910103d21cbc77380ff08732adc7d0442d9f2e06c478e81471d26050402b8d6b005e0ec47d4818b07963e940f48ee701fe10b406882051bb110b61bd804504320efc482910108ea1cbc9c1812b1f62125c85741e9834e3ed20d8c0571ad600bc1d88fa9008a3e5c10c80710316052c06c81b11f5e0f2c7d2837b120a227423a8ee7250a38f469d92ba83633ea4022818b06fa22749628ee70e2607a49d581b11bb107a60d88e5880af0ec47d480451f2e08641e983d91f5e3e941c18035085a3c740a580e103d2015c3788f4b07d639643a38237045e4d547da8f65128609840d99183040d10b67d48f97028e3a4c0a0834300ae08146d443439cb208160d68fb483d33ea41978035070601147cb821900e201b403a814b01c2221c37887810e8e0d0c7db8e2b1eca07a402b83eb1cb24d54130820480af01141c1803504321bc43c5890500e201d41df93e70872015c8e242059f2e086410282c51f4106c60d88fb4866710b41998d6a885b01c41df842d2321114e20280c6885b114c0a38e93028201c403a80f5031611cc7db82371c563d2c7b282c9085a3b9c07f81290e621db41698e3d09163eca216c18b028e10b47494473831600bc10c814708e63b9c0d28dd901a237040a38e9300824a2c4b48fb088a73e9412d8fb708a60e1c01781471d26050410c804108e63b9c0d28dd92306034485044738316051c74980ff1d2658247d0445380e20efc8c8425b80e20efc8c8807100ea03d47158f65028e3a4c0c5825b01fe3b9c216c1a51bb2002c7d0425b8316051c749807100ea03d47158f650592050410c93ae828f0efc0a38faf01ea096a199d5fb1f65051e1df814704b725247da414788a638f47cb81471f420424773841f0062054c1df806f01ce03b40ed84731bb22bd46b58829033a49ec4b2896107620ed4217842d1f4a259c1d587710c56096c2b8833288e70fac72c8fb527da12c4ad144539a7e06ac7da441d873e38aa084c109034647e20e8c11703a10efe1df83f9a2823c721dfcfb50a6a3eca1b2c3871f6d0d561d883b524d63e9219ac38906fa0e0c7d88fa91f4a103c25291d4851f03ec94d952e84cf37747e883ed1f9507d64608dae83b3087c92241af83c6078403b40c98ca6153a044c0c909b2442c8f68089088a032626c8049009a12da00fc453019216ec2dc81af003e13643ee85070bde076200fc1af22b6007c06485b90b7616542298365239e116c2f3826709d61aac0f981f512be45a2133c45303e607d40ec808883eb21244188853219620ea0d7d15b003e0324229845b035e1a8c35581f304ce14842a641f38c0e18ac3d08888835f554c00f81f308a6473c0d788d9011106be0fa801f0192114c1b2845b01da0a3c29a8503066a5184a5381ae866b16bc84e84d3066a054c3f0428f83ea07cc2f791ec83eb07cc22981f522b6) (ReplayFast.packedGroup 6 0x24ea1c9d10b111d0e3e30a8ebe8717514c26d4387809a01241bdd0312b3e40821bbd0630db50d96464851686c73dd41648fbc86ab01340248a6a859f01340238791284d0a161678285271d0d0e3c892330f490cd602380490bc90cce45f88a10406248a18fc04d008e1cf428c42d39256109c49a42a58096011ca58428386be2542109c2131f4d097e0c5894c828b011c0a2425ba3121b3210ac6172a01043e0878e8f02d1084e6eb83ed1f59082e17f950b25c9081e31080b10bb108163bb88190cd907a624583d91d6506c62f183e282ef3c247f6870902ee1e2479c418f9e6654ac781414b81ce31520a3c4690b8104fe33c84af242504be26a80cc822f0c0c15482ba81774fdc3d38322813700dc4b2400d855a0af2000cddf0002367c0248db1022e012c34c8eb90282374c10f93ac8003026c08b804b00921a646e9821f1b6205040268df500b600642c58911015211d409f83b1028e1cc43c3812d025e0004006818b0e020d0405d8df11b964a7c81141478096012434c8dd3043e36c40a0937c8137012c02486991ba6087c6d8804d1bea162c68d802f122204fcaab882b013621e209fc37b06fe37c42448dfa822f01246d8804b1ba6045c09f876b050504fe0268df51bf20df402580490d32207c6d88e01093637ec6e9821f0282162c47d91011b9614e44628429086e10c445d88cb054a22e208bc04b009236c40268df51c02126c6fd84971ba60174030853709da11d414187670e3e3eac6cf84871bfd032e1c4814f0e0102ee0ab80ed03ca13bc6ff407b802241aa001d1411e3a051c749807b00063b9c0cd8fa08007450478e800302da02ec90f891e8177450478e81471d2601ec6ec819f1f4101ee8a08f1d028e3a4c05d8fb10286010400183bf019638f40ab8e0b18aa46446b580cf1f5e00bc1c4807b1f323e5c8c182b9116901ee1df800322823c740658e3d1c1635ac17c807b02fa15e4773407b877e000c8a08f1d019638f47058d6b18aa039c6ec807b01763ec40ab91911f5e0e2401781471d26050c4b2895907563ecc7cb8197045a07ac7db81170e2a44ec9db93eb1f4a122c1aa40cba2823c740a38e9301f60454018800301763e5c7d091832c122adc42c8fb70e621cac397876d0e3e0b4c7a580cb00d604fc7d580a708ea54cc0129292827f000c8a08f1d077e051c8c18e9301f63e5c7d08ab70e621db41698f4b21d233446b5813f1f5e052c6ec8465018d052e8a08f1d028e3a4c07d8f971f422adc397871900f6034439b89291eca0984946413f8006450478e814723063e5c74980fb1f422adc398876d05a63d2c39787190e561c7c89d877b01763ec4b048fb70062050c020838901ba44040cb81eb022e376409f8ee7123e098418f82dd02d904fe3a4928308ea0d5208bc07b271a24a47d482610b55032e38c800322823c741df90e92416051c74980bb1f62050c020919103ca101c7d780cf01ce35ac1c48dd9220201ec9c68929032e3ea413081eb0b5502ee8a08f1d028e3a4c00183bf19a2056c7d98f97232207948748faf01ce03b46ec8d6b0f8638f407d8fa1156e1cbc38c93ab1f6a000c1df83eb2816396205bc1172841015e9fd85e080a3161420692aa8007000c194400f8e3e1cfca1040038316051c7498fb5034e3b9c7d080ff00061c5c396814a8007062c0a38e931f6a06b40d38ee71f42003c02b8f6500a23ec40ad8dd904d609f40418003077e347449480b7019e36a46b583eb212e3ebc7d4839d08c60d7c9e788ed115501461678dd904d6125c0a1849b0ea63ea4398872f0e9a1c6468e80511b52081c7d7857b2861015e0078497028e3a4c7da81a71dce03fc0d68dd90082000c0c5804b00ae04fc01581e7017607ac6bc8f4b06ee00cc7d4849b1f62032c49b413f8096000c49b805704c2003c0a38e931f6a069c77381ad1bb201040c5813f1f62126c7d48391072a0e3c7d78fb71f4a36a401a8d1d0e2e4f6c7cb413f9f6a06b400181a71dce37647d0839d07320e4c7d78fa51f520cbc9e683628197020c1ce83991f5e3e949ee832f2355015e02b8fb102b6012c7da8fa1035a37640d38ee7000608542bd81db126e425c1ce83991f523ebc7d2832f06c5015e7da81a71dce051c74980ff1f42062c0c7800f092e051c749849b1f52015c7db8fb5035a000c09f83911f5e36a4065413f809624da02bc3950b561624105400f9f6a069c77381ad1bb2020c0a38e9301fe3e840c580571f6211443978719001e3ebc6d493dd271e347405a8fa91eca09841f590c91f6a069c773818b028e3a4c07f80571f6211443978719035a37640078faf1b523e84041938f1eca34741308fb701974dec9468f4a801f062c0a38e931f6a069c77380ff00ae3ec4228872f0f0606b46ec80830082000c0658379073e0e5c1c88fa51f5200d4197825f001e15ec4a181e70425032e7da80f51f4206b46ec800303ae24dc6d18f6504fa09ac4524057828e3a4c7da81a71f4206b46ec80030316056c09f80cb01ea015a065c18b1f6a069c0d6813f0006032c026893681973ed40d68faf028e3a4c0d38ee701fe3e846ec818b1f520d0c065818f8e5e052e55b8f96827f0e741cc83930bf1032e38c878327564f7449c8d6b1f5e4dd47d240579b4601dc7b2827d04d657f2001c329000607a4773400380063c740a38e9301fe))) (q (q (ReplayFast.packedGroup 6 0x213c23a83a50c2e17cc214820725ea191c4c285950456267c34b90c306360ddc40c925b071a1e740e581c907e249141ac876300c627ea22ac4fd092911262249545221610f41d8863d08ba1a0a224d10b076213fc22489c1087a40a483c892f130a465c8ae896288930ec431e845d087a40a2222c813130910f621189c08873442c4f94403802a100c3d8440d8a1a077c20685488863430c4c9414d885e17cc30a87b90fca200c293852d0c8e190c8e1838d029a037c216c22b248910a63f287ef207e1e5c37c90e6884b150404f42e385c62ed2210c46d05621a22203c46901250f86213869325b50a7629a8250817b01dc22680bd053a42141f0436b88421fc423085268613492caad42918a0e0eaa10dc63106d50226184840717160a445fa808922b62fc2044c309043602242038b8b05222fd40429228811310945fa808917e218bc914442581122fc430a830917e6101c5c58a9d221a2d0a044c42501122fd2212d5431482101c5c58a9d06122fcc5a1921d223e203c10d82f92a9e56ca044c01f0112148c18484071716273427f8133148205b418a945486130c2410dc40722162fcc5c594451fea442c27d910b084a2fd45f984071716086c12f81df168627345f88a410d2e0a9c17f933e884b2fcc10d869f0a7e1ac2206c1df292e033404f4407a43e2bc4440910b16862fd434b8623153a2fcc8fd89cc87f70b740c58315221d0a465f98b4307f62a7417e82911d821a2c2b18bee87f72d0c153869715e2511493843f989763c6c06d8d56876f0a8403b42e1854e0b82143c3b1085e0edc27e9546821f128414340018002043a1fbc0010d8d094600082508757000431f41af800206ba160c00105810e4e000854684df00041374365800210f204fc001013d086e000821a869300042eb434380021b4219ac00108910c9e00084e2863f000449b4201800208020e9c00103a50b4e00085a081fb000407e42cf800216c2155c00105550a6600085fa8507000451f42638002098a135c0010889097e00091ec82ef00049034171800234820a2c001279d02a600088fc80ef0004852406180020d2202fc00108a90176000906c80b70004830404d80024412025c001053101260008cc8808f000482e402d8002414a00ec0011d75006e000846a80330004016400b80ee0006023804d064e000420a8364800305c403081a71086016c02e801b04be0f141938145009a006400e804700be0004306830927a648ec054817703fe234c91988f50546095c44540018002006c2e881710a2a1a9400d8145009a012c02488cb050634447e64001828a24d4421805d00c2070400d825f078a24ec2f8800100160bfc97288051006109ca67903f2b1a243a005c31f0036097c02e83c5064e012c02488b705a6236a000c001063e0174193804d008e0b3c27e83a71f12105c30888e100c2210c00d804b008e0bfc972826b10060c8481f8003134e38144594001808e000412f804b009240447c68ec900163f62030c31f00c205c218fc14500b6017c19a82a3105e0c7c0b8433582e2017400d804b06863c5428b431f834e5562169c4271d0d05c6885825f003601741e282d30d4a21ac18f885f0c6a05c218fc25f0036218c0a2886d064e013441f42d38036017428d417182e2017400d8327063e13f20b8c8e700bb210c335833480370cd400d81df0036141ca2c401b919224449fb88c9003644cc473401b91920174193804d008e421c483801b0032210c0b88911064e05141698c80870f0fb47f4405d828a016c00c801d00be01743628309208a46549e9923301520e4c0ff82a304ad017602e884300b607941c381a722de232400889110db90e1e1938047009a017402d81e5210e0d96ad48906864f442c193406180ba016c023804900be018493081b4866b097c433432784be219c19388430cd6077ca2c4327828a24d449d8843064e0d9419a830110f90d9642182ff066b0c9c19a85f1003600640b8805b00c20514231841f04be4c64a688511038220141e24335828a016c0308463064e0cd420f825f10860174025804700be21bc438885b0be2185417f86ad0da619c442b433584be429c43343278606051402d806108c60cd4421832706650cd602e805b009a011c0f291e9280a5562193c14500b60134023805f23d2487caac82a3283657fc193433388ae0bc212fc25f06690a0e0a2892505062432152c19f1ce105161528145066614ec2a0903486670a940a2833306ab14e429f90348667051415288cd009a011c199853506c90cce1528089009a18140258f8d06aa0cca1b2cedd009a012425a80472b520e1c48142a580ba016c0a281e5003600641b282a506061732152c3ab10860a941358301110909ae024804b008e16b444b80011fc609ac7ba43659086017402d814503ca09b41fb915b07561b1427e84fb220e0d921fbc05d00b6051419081e5034e012c02380490f1d05160a2805b00ba017c030957b24c109ee79d866f1cc105168ad893f04f6051442c83ab1086011c42a830124ae200c81f92fd21c2216c300885684f7210c1d586c50092011c0db866b0032016c1fb80a904f50fde88383f708ea210c0248047036e19ac8ad83ab0d8a145c27d86a32a7e004435843f78092011c0db9107108619ac8ad836512250f1601b8a4a877f18a42f543aba992) (ReplayFast.packedGroup 6 0x114c6f2411d871204749408fec864f41c4280431d9fca4cac0208ff91fca126c0a18381063a1e2c3d684ca863b0c747cc8381005e42ec49c857b0afa16641f58f75248a4dac0688de4863b0e0401780db08590b7e0a08fbc85b703840698ff51fda4d646f242c1803a520213fcfbd043e08b47ba93731ff1093e022858b26da3fa2104cce701ba03447f68de5035a114a0f8d3ab1bc9077615682ba83a715b4ac5411d86fe0e147f483311fc903be6e1928281cb466c0e9834f03ba19fc24883a10d82176c361860b264643ac82883a708ea4ddc27381ed001651b406780ed01de039420b84192786146c014881d031641fc09a84ad0d96047464741dd83ba0d3c0e984e7259907761a7860b23364c8c0ee81ed873e110c00541dd8c160d3c991919b28da07742da925883bb466c2da834f0c1651b482881fb03a64c8c8cd800b2ba602941a1801b0d561fa419541d38c160d3c99181d3286a524409083272ba61dc20e9c60b069e4c8c8cd81d3073e110c090800a83a70d3c828860b28da04848cd82b903a603bc07682b90655074e9678a85064507160f6958a838712bc3a041938c7a4a920c2c39d0a864d420c1c3cf0f1105ee24283d902f505a69c192b902d105ee29f84f882d3126c85d413b86620ffc96193c90b1207c419b85ea819708e402640718a7e580a023c231008d015e0388f33007e34fc0388057149604ec0c9816901961a8c16040cb949646dc065416982060ee40b4808d1a2504ee2e58d3481972a7c9678d8480af01c469f803f14962784065805702764e8c799802f038a070c54f90091f86060c0bd8229043e3e7c7bd82772839060e1c4837f200a220c800417b80820eec81d413ba01a015e01f8d3f00e2292c02b8103221223a202bc10311fe4e8c02b40cb93c239dc0c18e9f1d564e8c02b8eac80e334fc01f943d1c1631543d380cf01ea04ec01780711d5a3f0c0a08f9f0452401402082db0ed61db49f180cb20124a2c7fe413b88ea34d46b38d6d1afe01040a0822905b61dac3b793e30f6a35f426784891b0101c601f85dd287a074c0b6403f9496093c09d803f00e239ac020817b1c1631543d38d41019e03d40738ee3005e0b7c0c28ae502860e240ee8497252208a477441dd949605ec8db831c830b315407390e90f8623920bdc071149605ec9678ad303ba46da0bdc13b00e239ac70a813d0062010401f89e11a8206147778eff06423ba4771822901b605ec07396031dfa1ad41048ef904fe3b7c16490a107120e1477d8ef7079644aa13fc5572109082609e803100820dfcaec417b84fe01c601f8a4b049e05ea01fc13b1496093c4f08ecf038a070c1048d3f1c2a0d1c5348031259e36d42c0803f03ba201c2ad813702722ac41ec807100d6009c0108ef70c92463c23b838521463b8c2388704841327845258ecf038a093c75e8da11cd64b3c6a08347005e060c7778eff0fda0d7c104837908a61f0c57183891e790d7e11282b91db50826020909e8277292c09d89e106be0d1c69f8f33031a05d469a413b86be292c127813b02f7054c098413ba1d2292c12789e104fe039c62a81e52c0604ec3fb84531bda0dac02083f11a4a35b46c0803102f60e2410483211ace08a407183bb1da10fc6020802f02fa05e406e82091c9a38fc19083891c6e44a411483bb824e4a421b5ce0702f234d21afc35f14964b3c90590e924b2054c2f2435f94964b3c2c08da103ba04dc2d18138849f1b0c127431d9a7e3af462a80e715a5077652581dd1b4212a425986b0850f0a1c18d8317161d0a1e564831d16d10776874920b03ba09fc25881530eba04c49c5851c84ff1794525424fa2423272103c8651aed0776a00910b184a308c2f88e4704c2525c52589e122962fb427d8955173644943f98b571842085c13f41c98d46101a0b5c6a10b4a1aba0a6c51b1b25026ea4b80cd0819018e22489eb221627a403186bb13820e9430b843d0be643148e189e310161e543d183bb0c8e25d4127946f22722792031c9cd089227ac04d923100c5026e03184e12216270421e85f3013627748c68763103227ec3d186a11839026e4e08063087a026c350816b13ad026e4eb84e1231a20643d191df0dcd018e22489c1074a185c21e8063029a12f426a81c903ba276404d918d0ec6081c40c89ef0c4e26120eec3770cc2474a0e4c6b9074a185c2f989f513be0dac0ee91d30a4e1c444fe83590cc61ef42ca86a123b61f6c3ce87a3088905360318449138210f40a681dd039245bc4ef41dd874a185c2f983f10f321e5c3c986f50fca0eec366864704b225fa0e4c35906be27f40e4880b10fe16444fc41c98d42185c2f987a323be190a0a6c06308ea27041d28617087a053424b918d0ec620643ce87a307e21b9c1ac85950392026c4f782070d42476c4c241c98be61a541c7918d10321e8c373822b074a185c3ce83f301aa0fc41ad80450f2a077440a86f506ee21fc48084c30b6d053603181c9107220dc4ec8431207e05320e4c06308d2270488583a50be6210441e89e1050e05343ca903f10161f4a031d10b0892270421e8a030872213442783a50c2e17cc03181c90f321e743cb87930f7a1f9448083bb0a5a539c97a953d0c8d0726426884f074a185c1f883f3133e17cc34b90c3071e0ddc40c881b01aa0dfc3d186f925ea54ec2964063909a)) (q (ReplayFast.packedGroup 6 0x3e475280471c9203ec09e818d02a611d408c92490e3a0ec438980b50daa13f20a9c04f016e036477a80f91d4a06347fa95fb1af601f40238e49027a0d0c24b906b213202841d885010daa5352094c39d01ea056c005821901f23a940238e49027a3ef48eb82c7275902de77a80471c92054c36740b5873a4a3c22e91031af60fac0f8404fa216013a037c0f91d4a011c05b8e48809f3fdca1480f92c0e3cac240804f1fe9003e0078118809f011c724941509f613f46bd84750762319c8ab4047864a00bc1348ef4805f03e475283b901f23a9407f804f005e0b7c0948047064500be192802f1fda03d4104815701f23a947f793831fee3fa429d839128620ff43e3845f0c0e0b4a023c02f1fda0c9407c8ea5073a011c1b1404f8e621db40278fef064a00bc7f680f502ae0e74005821901f23a9416f8fbd05b20b1c7f1404f864a00bc7f680f5009e37940f48ff4809f03e475280ff064a00bc7f6808300de013c06880d51af63e6405a81831fc902d60178fed064a055c02e8ff90e621db439580f91d4a02d47ba8fbd0592509205ac325005e3fb407a815701f23a940208ce7291e08c41c88fe9065e05a4377857b03ce084413c82730e1a50ca037c08301f23a940a1872f0e321cac07f8325005e3fb407a815700823474130806f1f3201747fc937b1ea608d4005839707223f947f48035065e05a411086ef0af63dd40f3821080df03e475281430e320c940178fed01ea055c02092f71eea10747fc838d04564da46398fe526ea35ea017c209064a03e475282751dea02d406780f301ce03b40018de51af6066401782cb1fde050c1c482eb07d60fb47f491d51fca01bc395872f22761c64639938705163472037c20904ea3bd405a80cf064a03cc00180e71bca03b46bd802f05963fbc1c482eb07d601bc1f68fe906de00ac07c8ea5033201b407f84510656347497b8261066f083c7ba432b864a02d40768d7b041209d477a80cf01e6000c0738de5005e0b2c7f7838905d60fac1f68fe923aa3f941da806f06de0cb47fb80f91d4a066438b877f0c060d8425f83c485d703e4752819901fe4e2438b872d285e4e0c115821d1fd23fe48428f7485970c9405a806f19ce3fd4127c487049d02d605a83251fea14fc11940b5864a3fd405a838683d30e047fb40b59fde0e2407c8ea500820cdc0a181e91af64b143948713111a1edc06e82751dea01f47fa80ff04120c946728199016a4f74228812907d63fa47fb849923aa0bac19582cb1fc907a619b83251fea3fbc1c480f91d4a050c13a8ef501fe08240208ce503d23f9401a92cf1bca066404180d7068e252c37887011fd21cbc38987b708a204a405a8ff709320bac19582cb9ff2109c7f1859f0b3a0b2c2b0867485d70c940ab80f91d4a0e5472e8e2b04720bac7de43379fea3fbc13a8ef5064a055c07c8ea504320cdc6bd81e91fca0d7c7fc8e5d1fd20d1c1c3cff71bca0e060d68a5886bf08b47de434783321c6a113c2271ff10cde7fa8209064a0cdc10c832501f23a947f7814304ea3bd407f81570a460eec0f28ff7035a3f8c6f28fbd2c120b1c7fc8b911cba0e1a19bcff706570a7401b8a5884eb0c94134c2690af108261048579064a0824134c1a71fed08267fb832506c23bd4104824788ea0cda104c2091fca03e475280ff048e3fbc1c28143092e0eec6668450848f091c13a4209864a339c104848907323fd4127c1570a7e093a104cff7064a0d84104835f1af63fbc24b832506560d1c1c082692bfe3bd2134c32501f23a940ab80ff00fa1144397871904d246421c0cfef1fda3fd41c4848b078509a61928157035a37947f180d112524e3c1348f751f3203cc1188da328720e5c7f4938d1fd90d1e1a38bec86570c941dd8ef5268a3fd2104c35f1af600bc07c8ea51fde050c24b832502ae01046738475287a3bd407f83810a4613141e180f5072e002c10482190de21ca4228818b03320caa1e1c52301f23a94192943d1dea03fc0178fef0286125c0208fed01ba0eec228872f044a44021ddc32501f23a940c5819918aa039c6f24381864a11d4a1e8ef501f23a941c083b983363f8a1c0c0f91d4a0c9423a943d1dea03fc7f7849708a21ccc3da8361149631ec288849d1fd10d8629a8ff486bf0c940f48ff4868f122c7fa434386c21cac89d887b076213e219bcff505b7306c27d42759fee339c25387a8849f22a43d440d381c2034c7f640d981b20b6c6bd40df8afa3dd2069c0d901a6037c6bd8de5087e0c1206fcce701be03640698f991af63794182935507860f5413a40f981f23fda0b7cd8d1de9054eafd8d8c823b14fc7fa40f9864a06ac4038325035603e408e8d7b01a2037406d8de51fda3e64202816f0a761dd428e40f981f235ec08ec325066e3fd207ccfbd1fde053c1a383431dea0c940a981ab06be3fa4258811d27da453c01480f91c924a047f6838101de0ed47f2824f044a4d7a1c0c02f1f7a3fbc0a784752936093c9b682252776379437f83b1282d0d7e1a38ef5005e3ef47f7814f06860c940d5804506fe0d7c88087231a7e4e04724435f868e3bd403e83431f7a0c940a981ab045208b469f82251f323fe413f805d1fd90d1e084832486870c940d58d3f1c923bd43678d8d066f03b44a3427f9fca526c2e242259f7a089413f8f5286633fd404f89e08657) (ReplayFast.packedGroup 6 0x100a003d2cf000235ec06e8fed19ce3fdc0d684050a7643a406340019f7a011c00480012936013c7f784bf000e3fb41c480f91d4a392407d8031044a123c7f1400181f23a940238e4901f604f408d80091fde03e4752800109363fa424b80071fda3fdc1c480471c9204f4018804119ce1c8c8808fbd051e087c114822d1ea63dd47cc8ff903d616242d5805103a6102413985ea800300247f780011bca03e475280471c9203ec012800f0e39009607c8ea5008e3eac724400f8e52020c22840079fee0004027852301f23a940238e4901f604f401280071e561204199800e800f013c2918007004a01bc7f4839100123fbc07c8ea5008e392407d813d01ea117c1d88055092e13048ea836f1fca0cb41a0877d0e4e046a02ac04f0a4601bc7f487c7004a03e475280471c9203ec09e804100aa04a47de8229045a3e643298ff880df001c000804f0a4600247f780f91d4a011c72480fb027a01041bf849b1fee0094094806f044a3f9403c807d0762106a03ec0f508be117413690e880f300247f780f91d4a126c1bf80471c9203ec496406f808e392407c8ea509020ccc23d4025883e00247f780471c9211d4a4d84771fea0f2c1938356800f013c291824701f200247f78ea5000e3fa424d83eb008e392401280fb027a010409482251fca24e4998878c804b00247f7837f1fd2001e1fe8ff680033fdc02780091fde000426080548003013c004806f1fd2021c7f69185035a001c046891f02da433400091b4800f039c0048fef01f23a9424d80471c9204f401880411dea00941f592cf1af602d403c80750736001c7fc80c500460894378878b041e037c1b34079816a013c0048fef008e392407c8ea5044a03ec09e8031008205e403e935f011e0cb419f402580123fbc07c8ea50936011c72494a90aa249cc01280791af6363413f8007044a023e07d813d00620104a178350800f098407c8ea5008e392407d813d006201041cd8ff9000e3e6413b82250eb63f8a043c0091fde03e4752849b0a46011c673942901d6101477a8087035a49cc2298d7b072e0e7ca4d831c810f148c00480471c9203e47528f2b066606347fa847b29360f2c3e2406f809e148c00480471c9203e4752840f00de021c0478f2b230a50a4075839108be3fd477a83cb031a526c23d408f809e01bc207852319ce039c9ea81ad21ba52a42058d7b0aa23bd404780b70722114a05bc0f91d4a011c72480fb027a01046738fed1fea02d431985eb07ae4eec1a984750ad615c4113935e816b002407c8ea5008e392409e8fe529360ed4077408780de103c29180091fde03e475280471c9203ec09e8497097e4db47f281190e461c3c3c280871fda46149ea81ad295235ec03c93b6810f03ac1c893d708be0cb41d8860280df002405a80b72309013e0048fef008e03e4752804f00de3fdc24d8fe9010e04ac05bc0471c924f5486e816e816b50a405b408781f237947528083008e01bc02784971fee021c1e2829d0d9e4fc40574087808e03e424082f104a20f12041c19f1fc501be02a80091fde03e475280471c9204f40188041252200247f780f91d4a011c724813d044a3f94a4d84c90f5e1c7c964405580123fbc07c8ea5008e392407d813d00aa0e241c2838d06fe3fb47f28ff91fd23ef403793ad025901be07c8ea519ce0b2409d8f74809f3fd40278b4f13c1013e198800981f23a940238e49027a0024291804f1e56034c03781d10012013c02382f1053a3fda037c04f1e5603e40b48ea4809f0474004cff7048e013c7f680f91d4a011c72480fb027a0104004808300de056c48f81a71bca035c7fa944102da4bfc90580f328a2000c27d84851fca0e0c1078f75043a04a2037c0830012091c0278fed01f23a940238e4901f604f40188f2b00de062c240941d2366054c001840f02323fa439188fb043a088c0b3406f809e3fb479580e101060024123804700de20b417882db259e12146f28fe501f23a940238e49027a01047f183e51f561c7439187130e524f8c1428219066d020e123804f1fda03e475280471c923bd40418f2b01c23db2041cef50012091c0278fed01f23a940238e49027a01040ad808702c61b3c6c680ed02f6079405a8fe5035a0e0c6f28fe307ee020c39b8fab1ff23dd4391855f0221058e77a80f91d4a011c72480fb027a04649b1871d0e261cd44b181ad1bca3f8c04181830616058a043c0f907723a92004c0f91d4a021c0ad80090316065477a81992bea37920cac009010e056c7fa80f91d4a51047f180e7033e3792004c087001206540d38962832b03e475280471c9203ec09e82470012046438e8713010e056c130804f1fda3bd40c18de501ce31620c1c0d71a3900260438261048e013c7f680471c9203e475280091dea1b3c6c680ed00e202d40d68de50e423472004c08702b6013c7f681a703ca039c0ca80091bc9021e123804f1fda03e475280471c9203ec09e8f2b01c23db477a81830902003c416808728962074141419582da482428d418381f23a940238e491e56038407d813d02a6003c0b4c1951fc5054e023812ba59e20b2094c031240502d606e80d71af64b3c6f2400981f23a940238e4901f604f424b84a502563fa4397837d001101be0278fed1e560384037404f809e3bd405a8f2b02523f8a05ac04f1dea3fd4afd8d7b016e)))) (q (q (q (ReplayFast.packedGroup 6 0x26646ea899a81a3442c06880d314061b8c4fd40d381a627f44fb868b11e1034e30f90750f9e42d43e0881720de27e40fb811681a34f044d840b1933e020c4fd408f816242a2041c2a70482187c1019075298e1a6c3eb81990df501ce1d292170c4a2e143cc40498b2a1694ad0400da2b6003200ac07310210036012800705420a7c024910b001a00540418500802b0034012800705420a7c024910b0a020184047400d804a0a6c22d860701ae0034326941107960f0435785730bd619f458682be801b0a7c06b93f708b6034400680070542012428d80252216034c325801501aa01840b68b1109e62782069c0d30d69035e06a8083853e0a84090806101050356012800705420a7c024913281a3009400382a1053e012488580d101a7018427d40d1800e0a8414f8049001a00dc012910b0d6a48ac35893fb0ca60edc58880d109f604840a8815d075e145c82681b32a05034688585010242023e1fa845480ab015404740398d7a00e2028c0511469032e70f87a88193062c0d8402b8056086a063c22f0b1902de353859281271f7c04940b581ce0e02054c3a925d90276361842080f31a041f7405d8a7a1092029c0530645006e00d82aa804b0094029c00706490096029800d053e009402e8155005a04d41cc8027021615cc0ff82be80bb017401282f9000e003414d910b00f223b4a4c8985106626844cf896d16a20b4203cc025053e0a6c461405d804a014c00382a1053e01240068e0d28c64b3c02e8155036a36848db87cd12c50176303829f005a01741cc94612675018627284e700150096029800705420a7c024800d05364ca40ac9151005a0edc02e90970ae613940b2860528464dc483d88331a7a4ca488588dd05f201840da802513ae26444cf899907922632030c14d12b9014e00386b50ca656c4327864b05420a7c024800d08b60a6c3d089e1006e0f14143805722d90126024809f01921ad2006c2a106c9001e04e8321000e014c030805500f203cc0068c5506424812030c32100f203cc0068c5500c101e60eb80a9221601e2054c321264a487c8f482a9227e0aec3ea8349287d01e603c809d80a62652047c98b133e0bf44b640619a2a018203cc321000e014c02ac05505fe55c202aca7706022ca2029c0550642014c15d808d00c601e49ae408d99fe424a043d219173d020e1db86b480fb4b748094079a2964ca2037d0110ff63f6202ec05d02e21ad2031c7570df9018683882c280bf06ac809405586420cec054893280a70fa433e80a90d5d011e94685ac808303dc707400d80aa07840ef832100c201540238321001a1afca6487d51a2a44fc33e8104801b003402a81e1064203cc020802d053e116402982cf286a52b41cc95668083017caac800d0642077c02a804703c203cc14480410246077411a80490d6a1654809894f07c6018c32a86e11229017e917800d8642077c023829d0a72017c0379559001a48a428586d7006211040319010801b01bc190829d0dae14e40ef800d008e142c02a81e101e601e40918021018a48a412f922b11ca284c50e8a0f142e286c50c868d0b1e405203cc06f00be0c8414e86ce80df017c190829d00aa0784942941f015d017e19081df001a01540f0806100bd003669f800d23f10186942920502d9017e0ef89630a72011c07986b10d6a19dca1584110bc9015602381df06424e1402a805f023e34fc030896300de0a7429c853b23924e542468a5711fe0aec89f867f035e01e43ff85e480f3258c29085e51936104420783dd20560e8a037c1df00c20c8402a805f023e011c47f81df2ab2404c034c98512c6256c18b898a80c30c8402a805f023e4e1402381df01e6018414e88ff2ab2001c80980630dd2439433e83d080c70f8c0d889151c960bfc50f406189c201549fd848c80bf0af434391b10a7e124202ac0f303c2032c02a84890d6901561908d1505860d340d7404783c20c84025829700c601a4023848b069a0b0a023c1df0642512c031806909060a74030804703c2012c26f805f092205b44b18d3f00aa575c508901280c30784025806309be017c14d829703be0c8407986c125f218dc8399041224a19ec975829d00c2123483f834d0c1e2c34087404783c2012c031805f0642512c14d80f3051201a4277800109be014403c94bd0d6a165430a82550fca40fc9188047134d01a60f0804b00c6137c07995530d6a032c52b4063864200040f0804b052e0c84029806f0106017ca25829b03be0a2403e8963146a021c03489af00c626f2034c6b905fa24744d190792bae18548e180691a06202c12983b2810f25bc4b8806380c6569caeb8315202101f6a2581df00fa54242b4816d0062239432d88e3141501f6041807d05f60c045be809d00d1020e227860b06960f7c1ee808b277901f603c865714160fec5474079abaa2a4417f8abc80df0a5c19081e100a6012c12184ff00bf0a5c0f0832120e24e1402940559d463bcc0cd8fde80a70b0c0918027287e0772028c05105fe0bec55c4051951a0c045d9404f89de0d3c8d2860b2646017a023c125066a012435a404192660ceca8c804880634b3c012c0251e1d00be9ae81c32651009615b8eb51b2a05f40178053114d003e1d08e2a8003000400380d91e55001e0008ce7000e379406b80d101aa3fb46bd8f991fee14ec7fa80150c9a) (ReplayFast.packedGroup 6 0x7a66fb88331096246a038c07103be08cc03895b503d103de6fe80f683d301c402f80d5800e1bca038c07101aa580a033d325041e07a47ef8f9f00ce361412c8a7c83d307a40f58ea31d223a2c74d8259058a29f20f5c19f1bae37746f18259058e29f20f4cd39033e34620f3d133262205120f0d10b2af9015688580548303442c0c041dda216246200ad10b00290146885805083ab442c4dc41d3a216373a0e8d10b165107168858b5c8387442c5a941b3a216289a0d8d10b12f906be885899e8353442c4ff4199a2162d9a0cad10b188d06468858a02831f442c5b9418da2162c620c4d10b176d060e8858b6e82fb442c629417ba2162af20bcd10b176505c68858c3882df442c61a4169a21613da0b3d10b152d05968858a7282c7442c557415da2162aca0a9d10b151d05368858ab8828b442c27e413b82b6003a098c22904463d42097c505148904b68858a5282570c0c0294129a32e15442a74127a7e600c2092c03111bd047601888e48237001c3474025804a25c208cc1c5057d00ae350802a8193032404f411180c62d6a087caa11e8504160ff8875058503e61cf80f5001503de4258833158503ae2638ad3054a36ea01dd10b00750096012897280f31a4487c403b89fa00ec27d405f80a6155c0d4800700f209f402f81a30356075c0ed80eb130a04d40109329014e1d6203cc1d701de4ca403c808d057d03be2ab8052811f023c0f691a481d70bb46e882651bad03962f4824b0492098a071c0770cb903860c8818e81bf34fc78340dd800e000a06dc20f21461d4206ccec71f160b247eb40d78d820efa069d4c90ed102be057849308da16a471091b1092a034c07a86af233a0182069c00702b6034c1ee93f1026a1bca069c7892b6a0ada057c49501ae482c8748145015e0c0c06940d7892a035629c903481a705b415b40c9a216138400f84fe8177027c2a740b181c6036c6c7408fa3360d3c30591a507ce0e7c9584073a21627a2012c02513ce25d405889eb00e60124047899513ce430c4f540b1804a279c097922880e7270430b919313d202c44f0870b13ca265488689a90392275c86585950b2e01ca058d19313d217d405889e32a1e02ec4f282fd0d4226a4358809327ed02ee88589e90d16185c9868697132902c68f3919b13ca16541f0408f93c625d488589e90d16185440c88150dea457c17c856705fa4ed415d85950b2e424c32089e4804b00ec0129493010f116c0f94025a2b62704303803b004a007c8a9914b13ca0b344eb851721e501ce8cd89e2807700ec4f5869f22b6279c09786b08077265434b808700e626a44ba808f0db6206440a87a30dea487c8f8898513c6004c8cd803b13cd023e36186150c46186c31089e7130a27944e086072a59021e27a89e880e713d44f4899500b60bf44ba405b861e0a9c34b85be8093479c072402f89b21522009c053001a155c009865d0d6a0124017852304be179c00f805b00ba50cc1fc8f3f206607547eb402f801a0ca41308303001a004c32e86b50092155c01b86af0d421a4425184bd083e0bd417c845b22b6442c0e0831f03fa01cc043823b057e085c017824f257e1bca043c62304c2197420f82f9251a023c7828086811f188c0478b29163e2c94479868b0fa1023e18986230a5e42da039c26100e602c44019067041901ce0e0803701921eec2944049801a0ca4135960480270c0c17c800d22b6442c13085950b5e169406a832904be01cc02483e3011e004c05d911f101e02c404195db189502c65b9915f16d9004e2d280131451023e8ad808f1465012617c83030b5e0354006832904be442c024808f1462287c51688f30d160c62024c62305f20c0c2ca85af0b4a03542ab807322160c4c06c804901a62d4c9938a7e80e7456c885896300e60c4406b80b101b323cc35640d79362268427889fc81ab00340bb8328809316945a8862301aa1de402440d58c4642d440b944681a7188c181910b143e289c502831305ad004e2d7859501921f3c83a80491896004c62840c9a0921bd489b8bb722be2ec205dc2e5011f023c8ad8ba4811f456c130818b019201cc04780d30c4609848ad80c9001a071c91f925b1032205420f911d0dea554432e91f100922c92047c623011e442c594906f1032447402486b4811f116c8ad807304c2032400684a304de023c25e818b0176034e0b6803e8177071c8fe923e811f062c9098bad16562e640e381271d5639dc0b6824f241605141b58e6a80e7456c04780730316003406880d3060602ea069c2610316253c4d18889134a154486940d1801a0ca2047c07304be007c06a89a280e70034068865d04d60034068865d083e09840c5915b129e442c4f08073011e034c4fd86a10d5d034e311800d0bfa48fc92d881503821bd48c586cc811f456c4f54073a2b6278400680d10cba09840c5894f0762116c885857b0aaa023c2b9803d27520e5c83f862b08be23dc8cb80f50262034c0398a0281a7187c34990b710321e7490b8685131d023e30f857b22b60034068865d083e09840c5894f2216034c10180d720de20643aa879d011e036422681890d6903664e48dd51389035e2aa915b13c203440c5910b1362280c06b8073939601cc4bf40d7801a197422686b52c060356006882e81a316942d7859504c2062c8ad894f22160344069c9a1133e)) (q (ReplayFast.packedGroup 6 0x76c02f800f293e429c9fb84bd038244cc030847d090a07e407a80fd238200641ac840103de00ac2f6801501221fdc03b8265173e160c171407781221fdc1859163078d005656a852b0fee1eec1b9801480eb076c02f800f000e527c08d806d80c62b1a033c07100ca4fdc0ed805f0316001c0ad8067001e01b403a807720b6038c04b8083030a124c1e6881d0062172203ac06d00ca01c40ed8067000e017c007949f06aa062ca6a8075006207a203ac1db06aa5354038800700be003ca4f818b034a07a2036c3550289019e036835500ca076ca90805f031601c4003815b01c6003c033806102d202bc0f4406780ca01c41aa90af00ea01b403381db2a42017c00381451cf2049c28b80f680db01940ed807106aa001c007827d035a0c140d2806c815f05a4093400f82b6003c04180c7045e425a041c2f5057d019e83c815b000e0d5403281db2a42038c032835503b6548402f81db03160d54003922f0d3e06b43578145027607a2032c06506aa46da032c3552482056c0f280ed01ce4644038808300ca019c3508631013a10647bb83a700db051488a406782b646440f280e7082a49048748071075a0ce444d814480cb019c51e8355010648bc920806d242601c40ad81e501ce43a48c880af08fa12140a2806529ca05ac5284065876228f423a815b06aa079407680e7019e482c8c88007113202f413381f51b3a05040328229020a03ec97f8905275e036c1648f82815f39e46fe406786aa4904038806708fa11fc057406780e2056c1aa919103ca039c07692410106484c09e93a7017a249c067920b000e050497f80db00ce3f5c11480d9204e398c80e837d1da1019e003808306aa4904909815b03ca039c9058071232203b409e93a702824bfc06d8485028a376c4328281029247bc0334149800e1b0c392929902923e6c0fb8b5a82830d5488a8485028a081c14c82af03f904f61aa815b03ca03b403890cd0eb1020e0b68082820b050409e8e40817b001c7488dd7042628f40cf8f9e816f404c700819f1d95020e1aa815b03ca03b4038875880e71344148406d825a01cc385806c80e7291452a8073147a463440c911d0106466c2ca85328107295451e918d10324474526955f149d01ce52a8a4508ea28f451b918d102a1bd440c87a30f3a1e542f884230ec621a41ed857f06b60d7411593fd23e20d143ec859a80db147c522812d00da292c51e84270c7a1a2c9818073231a2952039c8190f463f1c9788a4c80db04b43048a5480d319944b1405588ea44ca009c01313ad00e600989d700d227ac00989d70d4600e49188963135201b402a8a7d047e258c18a81af16b617c430a8ecc80ab258c00989d724621a8c01c805500db27844d4801313ae1a8c34b87bf0106206440a80510f461bd403682fd00e501b60ea81b125b201b401240838f7e538c40a406993521a8ca4b922920f2258c00880010d5e2614034934d0b2a02dc02a8083030100e60f880388177006408f828280db185497a842f0b2a09c41bb4013802601cc4ba89e700da26a434a861505fa12e2009c0bb00e626a405e801305fa01b4a74823d133901b603689ea817b004c4f0806d036225ec412882312fe22c430a85f128a61a540128819102e205421787950f461d7c37a83690c1208f41bb838f0c86080c2198667097a130c260822b05de0a4ca7a8a7d18d20602009c0bd020a06c4009868b130a158c5554105817a041403689a903d6078c345819129d206ba0f5c0130ac626120f1c9f929d22d6205ec1eb00da02f40d88a7d12fe273c34b856311e61baa05ec0bd020b0be402940bd935208fc03681050322268401c8563054e1a8405e8564820b53a40d781e30dee46b205ec62d001a0c3406884d712c6075c0ed80c302ee038c35a95272a4102ee135800d0cba00e412f86ab017501b603689e7092e1742036c69f007301cc0f5803913ae116c2b186b10aae0d948a584dd00da04143f14039a2b607cc89789f91352004c4c286af23e2456c2d289fd0b2a18b424b800d1016202488e80390ffa45dc05e89ca83e726a40f981e3102a1bd48f8912f16b1078e34a918d2ac21b7c4c78985062a078c4b141f3a246205482486f50d5e563c2d781f308ea080e555887f004907ce555956b12e504be35083350d5d04a63369117209d026e83c809a8097012c194409b925e456c04d91252a124be45ad81f714a1026e04d9509019a04a41d59509019a04bc05d81298252001c101412f82525424066853b03e6542489294310a760a744b180df14d604ba0f9d509019a04a40f983ab0a1a027c2a7896304135174a4c41f3aa1203341d5850d0252449408081f30fe6085c0318a2283e754240668509075504a6a8480cd04124be40c5812903e6438c56f4209853a48ba094c1290aa2027a101c09b142a000c1468a0883fb1a1c1588899003107de6068b0317be0cf461741f381c215a42f241f1802655b201cc9a1054e275423381910d1a07c401c94690aa627f489689f883e3064435089fd13420a9ca3441e3801a030c30e85a50f91059e00693a881eb0ab435440f3a59e2172049c4c109864282038c1e3090e01c407680f509120f7407981f101264f7c68382b50fea000412b897115060bfc0b341f180e2078c270848703b61a7c2ae41e380e2078c83541ed81ca42520f5c0131309) (ReplayFast.packedGroup 6 0x7427786c100ea342a004c03500860024025905103f6466c11b834f009e124405487e900c2029405d404f803a010c23e86b0809741440fd834f0c161f2c16085d3055a11b4086811280130074277803b008600d4005919b20a2182c1e0839f07a6012491a8009009e025402584f30566145c1799228809f1b0403a8c8b18e205fc65a4009a3360e7c00e84ef0092118c067923511de002c1e9803500a200ec02190510bb6013c23e87e90011013e1a783b108ea013c9148516809f127c13d83852722104c9df822905ed007682881fb233608dc1a7860b009e4b7c24a846d003a46941f380f100c1013e82881fb233608dc08f8121003a013c0474043806a0d3c8cd80510086414403cc2b90001010e3558150806b41440fd800b23360d3c30586c323ce012495580350d3e1aac933801d01ca17ac90f863a806b0c0c8f3800b23360124955809d069e07b2005c1c908d20d3c828800b0d46209c9bb400b869e182c028844b20a241fc24b9051233608dc1a7847509aa4ddc12181210572002c6698cdf19c233040678035029e0e1402181d880ef04ac009406789b2027a00ad229013603bc00a806580a6015e012832880971fac0094045808a4082020c05f01ce47e401fc021018900e628b8fda805b0ca401583e8804b0c0c016818b007200b40038065004a00fc0b080d103160be436c81c7032a31142f886cd1006419c4758b68807f062c4d8816d1b3203cc0704025804a0c0c00380d1135200b417c8557008200fc18d81dd047a2c7a01fc18b1e66071c01f404183162ea4040950c807f3ccc01f8057283e1dca012c02d062a001c79980250082012c0e381b080970104012815c8083001c06882f9005a0c541028ceb1e663f140128289047e53a40cc81c703961e8c3a786bb05f20b543b3913b035218542fa94ff0f5601fc0504025808200b418a82f9208e0584937911f0cda205437a923d24860092020c02d062a0be447c8815025100b6006804b005a010403385f105120be436686e11006165481f80790d5d019e14482f90606155c0e290c3102a412403385c30bea42b40a940678c2a00dc86188190f4653fc12a85950d5e1a842ca816329c22de45cf81d327d2466c92f907f22660682020c02d0606010417c8b5b00b7016c5d0404185f2060c181814d29d205e2016c04b005a010428980368083012c0328085010601dc350913905f20c0c2ab922b13d612f404880670d9a1eec12d880b100614ac21b84350f3e419c5d281cd0d5e165414488210c32171c1d0800700820804583404189da45940ac84ab00822d6446a88d101664282020c2e705c205cc0204091a4561a8435783a103120244276818f22ca44cc037409182f61a843578595245608040c689310fce4c240c7408580ca05f403b9139189a579414482f922be202c401880d0e9e419c37c8303245628045da8abb097a08fc295825d02ea1ada03bc065186e019403b80838be217d40bd407780ca01dc04180850512019432282e91865020e0328083010b184c61940838aae01dc03282890c8e1914a7f841f0b2a1ad4041919b1791020e01680650a2e42bc83582a301862f2492f8e3080ef01943f3806702e101d6024851680cf1bd4033404b85f204b40258a510be201d4183806514be394c09685f114960a2432294ff0b2a165c51d86b514ba00449f4921320fe018c5144075825a012c52885f1051201d440588030f4640fc12a838b222216543b28a4680eb04b4033c5f125cd012e0969139009617c42fb8a5a8097012c0968a4b05120be403380750d9a202c40187a3207e085412a90c328a628f42ca836c80eb0c0c5174067809644e409682f900ce1a2c5128aaa80cf0be4025812d05ba1b24401903f20ce19b402586a1025a0a2417c86af0b2a1b84040404ba27204b40328a4b05120be45318a5d2bca457c40587a3042a28f41268a29000e0a2402583031465012e50682f9025a44e452e915f1006419c405874f05ba44dc11f82e7143a09740af80392456012c04c81590171019683c800d00ca44940169229010a201c83d811080cb456ca4b90790f364ab411c91250b7a48a486790a7266a4c842e7869f0d82001c0658ddb028a2204a4c8012805b48bc006802d0aae0194080800721c604e40109035231e13cc01d4065805a155c00382f9021e01f45ad81b3145208f4510402d800e00b40dc941f037a40d401d83030856040c2bb402d8aae001c01690350076507c994842a805b019400381bb005a055458880670536193432880751a161d8203ac065000e2c44329903521fa0512033c06716d500b600381bb0aae00b409a93290042042c00381bb0aae01dc3cd9247231e01d203bd44d1b4901d605c8012805b03a40328557000e0a6c01695250c56111c1de8b1080cb155c01b806480cf030c9a44065800e292c0e790e3021d00ae00880148037066c765401996d22d245aa8309031d0056007801300e24fda007c07100ca076c1aa8007001e005400c81ad04fa145c066915b0d1e2c0a00cc019002a019402f807103b6019c1aa815b037e175405f812f29ca470488a913308fa018405481f900350066038806503b6017c007818b00310056038806503b6017c007818b002a00660d381a5000e001200ac06500e201d4018806500e20d5401b8067000e222403a80c1035a))) (q (q (ReplayFast.packedGroup 6 0x2e003823300ca000c00240078016004400b800701de40d400c80150a2d0066076800300b602b200bc01103be000c04d80110016004c918878900861482008c011002e19ac1d580170cd6148c09984d126ba006200bc00b0006005400b9329003600840db8517010e005c00a801b265200840db800b0a2e00dca3180030096010404094330156234ca9b95b08043005400b80bc80374b3c005401780061a8c028914b234e1d12008c0011a7e0492005ceb50022077c0059035000601fc00a80ef0a2d005600180608023000c005807f002634fc008802f02ae001c62a9191012a01e2008c09b0151002e0058d3f023a0002005ceb501de002c0189329037d002e0ab80030356027415c803d002a048c00586a30022051a00ac1ab000600a4083800b0a221a8c0088765118e013c05d400b800601c4002c08f0d69000e0028003001619ac095816c8017000c002866b00020a7401f92310ad20472002c003025600ec0ef8003025600ec291801700ce0014001854b06aa1512002c003000a002c29d812b0075002e00280010006017400583ab011200fa005c005000614dc01d86c3015d001600185230266000c335800507560174039801500163c1c430953e802b000c3358005075601cc02e84af002a000c3358019806206da00ac0030cd600141d5805d001734f4104400583be000e02980030cf6019401586b0800703bc00280212652019406a801900a60054032802100e21ac435086b502ae001c99482b9006e001400592ab0006008c00d8437086a145c89980391eb20dec8188045026211d40a780332489006e0c5901b1d863c2481280ff00aa006a011c19301f1002e00c8053002a019401080710d621a8400386b52652008c00580dc8047030c034400b8d621a840058d5d051a01b2010c0210046001405c402380a600ac00c8021000e076c00c80250d6a467418f837903ae03e402f82bf0d62161c0028873009a3a1469380dd1122018c0cb8375016243fa010c0250032014c010802b01da0afc05380230d6a46740594021804a00d415f80150032001402992cf037606d40aa8135004e00847bf80a7015601d403d4035808e01ac2488035000a3c1a023c019006e079cad8402580a600940164019802a014c2ab80050179002e53e830305f2299c042817b14ea2a44041820a800b0064029818b004a002c0168329057e068c0d381a5011a001200cc00102563ac400a8053004a002c016855706520afcac981c10056482c04681ff0d621ad49fd80630ade1a4453e84910032185482a8b23008e0742005c0530aae014c0128329001606940a5400b80a60be408a815f004a4ca402b83290382061c39c880f25d24fc4915805900060ae42c5800b1e9201bc8178fd90b4e070c04981988017014c17c811502be07040c38739101e4ba402b93fb2652002c00081a700fa0712005c18b001602da02bc053002201c402b40bd8a36004a05dd09b06e20e5435940b383fe16d418f40af80020eac09f810e80ef03bc03b40898cd650a429d829d28ba52640008d3f19b9011e58f830916390106027808907fa011a01fc18b01be049201dc16d002500be09280008037050c9c1837f09363332009c01b1a7e004c32c8f11015e0002009d0130076026c009801b1e220004017803f015d00be000802f1351006e78880010036404a01fc041048a02ea017c3150875004e68580010b02004c69f80be802700fc009803b00ba00ba01fc013007613641c94013816602f49678c5b0026487c01f40bd80023af401d813f013d00ee01d81e1229602f201dc001159e02cc00080eb02964b3c3ac803a817f3af400040bd8ad2019205dc1092a6247e2059cebd03720002057d013033a3802054c51d24621482042ca7d0d2e4c5440a9049010a19a489b8164810b2a1c11e81528003000404d808480d318e4a5f400180d202a40578a33060601a409680010bfe258a057c2dd00d202a4514812d12c60bfc506823f24ae200c833843b05cd02a603080a90ba20212054c6a3149604b42f880852452143c35784bd147a1654388408594aa01a6034812d1456288c90f8a1521c2205437a8a0924ae258a034c12d00d2288a021c00d00960212004c0430011029606b8008814703440044087810e002200fc01f001102861b28008813b09b4004400d801a002204cc0d30011025e0b38008812b224c004409184be0022047c1770011007600e8008807b00f400440898c0a0022042d51f00110206a52800880ff524c0044079a63e0022035c63d268101868ad800880b72224004405188b60022027c5a50011012e31580088093181c00440478cba002201fc137027201ac01f404384be032201ac05d2bed0076006846e80170a742f04009806a00245d0801d16b6487c18193f7022e4ca4023400980160054004400b85ba2d6c051830b0015002661b8b5b054e0074606869d2956002200ec043003a0724044404397420124021816e80930024401906713ce2e840b782ff00922d6c14a88eb0dda2942024cba116b605bc61b866513cd002600e808902de457c9218c2900122f1200ec015006a0072021c2ff13cd00d60b7921513cd007661b816f247a200c81f801d16b64384581401d986e487c5ad805b02dd002e5819079186d0026828803500a201e4024800b2336479c95580090016) (ReplayFast.packedGroup 2 0x22c05280a10a35002e02980030146000c0158004800f00042ef800300a6003400e8097005a0462000c00700020a74009800b03be027a005c00700020a74009853f26ce06e2000c0070016004c008851d000e000c00092cf0131004634f82330d61000600580011a7e36840058001000e004c05a8d3f0bc9)) (q (ReplayFast.packedGroup 1 0x12003c0030145000600580070002000c00680910012316a006c00300c2014c2ab80bc800f000c00680070016004c19480030f1203b49de8049003e) (ReplayFast.packedGroup 0 0x1dc0958007000205b400180ef001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27909 : (runProg 6 (evenMask 217) (s27909,get4 s27909 0) p27909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h86 h90 h91 h95 h96 h109 h124 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27909 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R (R Z7779 u47 47) u95 95),(R u1 Z5 1)⟩,⟨Z917,(R Z4900 u78 78),Z917,Z917⟩,⟨Z2010,Z5782,Z2010,Z2010⟩,⟨(R u53 Z2763 53),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R (R Z4157 u45 45) u86 86) u109 109),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1178,(R (R Z5101 u86 86) u91 91),Z1178,Z1178⟩,⟨Z2166,Z6106,Z2166,Z2166⟩,⟨(R u121 Z2941 121),Z7209,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4514,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1520,(R (R Z5286 u45 45) u109 109),Z1520,Z1520⟩,⟨(R Z2400 u78 78),(R (R Z6690 u46 46) u47 47),(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3352,(R (R Z7367 u47 47) u95 95),Z3352,Z3352⟩⟩,⟨⟨Z664,(R (R Z4769 u78 78) u91 91),Z664,Z664⟩,⟨(R u4 Z1828 4),Z5532,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,(R Z6851 u95 95),Z2635,Z2635⟩,⟨Z3633,Z7612,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3976 u78 78),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),(R Z4957 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2032,(R (R Z5818 u45 45) u109 109),Z2032,Z2032⟩,⟨(R u53 Z2820 53),Z7072,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z250,Z4220,Z250,Z250⟩,⟨(R u96 Z1228 96),(R Z5155 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2216,(R (R Z6290 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7253 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u90 Z482 90),Z4596,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u96 Z1646 96),(R (R (R Z5423 u45 45) u91 91) u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2453 u109 109),Z6734,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3415,(R (R Z7440 u46 46) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4812 u78 78) u91 91),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u68 Z1864 68),(R (R Z5562 u45 45) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2693,Z6901,Z2693,Z2693⟩,⟨Z3696,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4019 u45 45) u78 78) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5013 u45 45) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2059,Z5846,Z2059,Z2059⟩,⟨Z2878,(R (R Z7125 u47 47) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z322,(R (R (R Z4338 u45 45) u91 91) u109 109),Z322,Z322⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z5210 u91 91),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2247,Z6412,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7280 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4656,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1734,(R Z5463 u91 91),Z1734,Z1734⟩,⟨Z2495,(R Z6770 u95 95),Z2495,Z2495⟩,⟨Z3471,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z758,(R (R (R Z4851 u45 45) u78 78) u109 109),Z758,Z758⟩,⟨Z1952,(R (R Z5672 u45 45) u109 109),Z1952,Z1952⟩,⟨(R u53 Z2722 53),(R Z6937 u95 95),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3763,(R (R (R Z7701 u46 46) u92 92) u95 95),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4082,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,Z5052,Z1129,Z1129⟩,⟨Z2080,Z5978,Z2080,Z2080⟩,⟨(R u57 Z2914 57),(R Z7164 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4392 u45 45) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1469,(R (R Z5250 u45 45) u109 109),Z1469,Z1469⟩,⟨(R u124 Z2280 124),Z6552,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7328 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z602,(R Z4740 u78 78),Z602,Z602⟩,⟨Z1787,(R Z5488 u91 91),Z1787,Z1787⟩,⟨Z2574,Z6806,Z2574,Z2574⟩,⟨Z3577,(R Z7575 u47 47),Z3577,Z3577⟩⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4876 u45 45) u78 78) u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1972,(R (R Z5731 u45 45) u109 109),Z1972,Z1972⟩,⟨(R u117 Z2747 117),(R Z6997 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3806,(R Z7739 u95 95),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R (R Z7788 u47 47) u95 95),(R u1 Z14 1)⟩,⟨Z944,(R (R (R Z4913 u45 45) u86 86) u109 109),Z944,Z944⟩,⟨Z2014,(R (R Z5789 u45 45) u109 109),Z2014,Z2014⟩,⟨(R u117 Z2784 117),Z7047,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4170 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R (R (R Z5107 u45 45) u86 86) u109 109),Z1182,Z1182⟩,⟨Z2177,(R Z6158 u47 47),Z2177,Z2177⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7223 u46 46),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4528,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5293,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2435,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2435,Z2435⟩,⟨Z3359,(R (R Z7387 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z676 u46 46),(R Z4783 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u4 Z1836 4),Z5541,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,(R Z6860 u47 47),Z2649,Z2649⟩,⟨Z3641,(R Z7620 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3990 u78 78) u91 91),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R Z4965 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2039,(R (R Z5824 u45 45) u109 109),Z2039,Z2039⟩,⟨(R u117 Z2834 117),(R Z7078 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z277 u86 86),Z4230,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5165 u45 45) u86 86) u109 109),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2222,Z6304,Z2222,Z2222⟩,⟨(R u121 Z3039 121),(R Z7260 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z514,(R (R Z4622 u45 45) u109 109),Z514,Z514⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R Z5429 u91 91),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6742,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3422,(R Z7450 u47 47),Z3422,Z3422⟩⟩,⟨⟨Z736,(R (R (R Z4818 u45 45) u78 78) u109 109),Z736,Z736⟩,⟨(R u117 Z1903 117),Z5568,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2699,Z6911,Z2699,Z2699⟩,⟨Z3721,(R (R Z7672 u64 64) u128 128),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z5025,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2064,Z5855,Z2064,Z2064⟩,⟨Z2891,(R (R Z7136 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z330,(R Z4354 u91 91),Z330,Z330⟩,⟨Z1349,(R Z5215 u91 91),Z1349,Z1349⟩,⟨Z2264,(R (R Z6448 u64 64) u128 128),Z2264,Z2264⟩,⟨(R Z3180 u64 64),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4678,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1749,(R Z5472 u91 91),Z1749,Z1749⟩,⟨(R Z2503 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3501,(R Z7508 u46 46),Z3501,Z3501⟩⟩,⟨⟨Z765,(R Z4857 u78 78),Z765,Z765⟩,⟨Z1959,(R (R Z5686 u45 45) u109 109),Z1959,Z1959⟩,⟨(R u53 Z2732 53),(R Z6943 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3780,(R Z7712 u92 92),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4102,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,(R Z5059 u86 86),Z1137,Z1137⟩,⟨(R u121 Z2112 121),Z6006,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2920 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4406,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1473,(R (R Z5260 u45 45) u109 109),Z1473,Z1473⟩,⟨(R u124 Z2285 124),(R (R Z6588 u46 46) u95 95),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7344 u92 92) u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4749 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1797,(R Z5493 u91 91),Z1797,Z1797⟩,⟨Z2585,(R Z6826 u47 47),Z2585,Z2585⟩,⟨Z3583,(R Z7582 u92 92),Z3583,Z3583⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1976,Z5752,Z1976,Z1976⟩,⟨(R u117 Z2751 117),(R (R Z7005 u46 46) u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3828,(R (R Z7753 u64 64) u128 128),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u65 Z20 65)⟩,⟨Z966,Z4923,Z966,Z966⟩,⟨Z2023,(R (R Z5795 u45 45) u109 109),Z2023,Z2023⟩,⟨Z2806,Z7053,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),(R Z4186 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1198,(R Z5114 u86 86),Z1198,Z1198⟩,⟨(R Z2186 u122 122),Z6176,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2999,(R Z7235 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4558 u45 45) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1567,Z5301,Z1567,Z1567⟩,⟨Z2445,Z6719,Z2445,Z2445⟩,⟨Z3380,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z708,(R (R Z4803 u78 78) u91 91),Z708,Z708⟩,⟨(R u68 Z1851 68),Z5549,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2663,(R Z6875 u47 47),Z2663,Z2663⟩,⟨Z3651,(R Z7637 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4008 u78 78),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),Z4977,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2045,(R (R Z5830 u45 45) u109 109),Z2045,Z2045⟩,⟨(R u117 Z2844 117),Z7101,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z301,Z4250,Z301,Z301⟩,⟨(R u121 Z1280 121),(R Z5174 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z6334 u46 46),Z2233,Z2233⟩,⟨(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z7265,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4629 u45 45) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1689 65),(R Z5447 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,(R (R Z6747 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3428,(R (R Z7458 u47 47) u95 95),Z3428,Z3428⟩⟩,⟨⟨Z746,(R Z4825 u78 78),Z746,Z746⟩,⟨Z1924,Z5576,Z1924,Z1924⟩,⟨Z2704,(R (R Z6916 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3727,(R (R Z7681 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4044 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1082,(R (R Z5032 u45 45) u109 109),Z1082,Z1082⟩,⟨Z2068,Z5868,Z2068,Z2068⟩,⟨Z2901,(R (R Z7142 u47 47) u95 95),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z335 4),(R Z4365 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1367,Z5224,Z1367,Z1367⟩,⟨Z2269,(R (R Z6492 u64 64) u128 128),Z2269,Z2269⟩,⟨(R (R Z3184 u46 46) u64 64),Z7301,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4696,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1760,(R Z5476 u91 91),Z1760,Z1760⟩,⟨Z2507,Z6787,Z2507,Z2507⟩,⟨Z3538,(R (R Z7519 u47 47) u92 92),Z3538,Z3538⟩⟩,⟨⟨Z780,(R Z4863 u78 78),Z780,Z780⟩,⟨Z1964,(R (R Z5709 u45 45) u109 109),Z1964,Z1964⟩,⟨(R u117 Z2738 117),(R Z6968 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3787,(R (R Z7720 u47 47) u92 92),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4118,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,(R Z5069 u86 86),Z1155,Z1155⟩,⟨(R u121 Z2125 121),(R Z6020 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),(R Z7185 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4418,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1495 u95 95),(R (R Z5269 u45 45) u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2386,(R (R Z6626 u64 64) u128 128),Z2386,Z2386⟩,⟨Z3323,(R Z7358 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4756 u78 78) u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1814,(R Z5505 u91 91),Z1814,Z1814⟩,⟨Z2605,(R (R Z6836 u47 47) u92 92),Z2605,Z2605⟩,⟨Z3589,(R Z7588 u95 95),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z849 65),(R Z4885 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1998 u47 47),(R (R Z5764 u45 45) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2755 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3833,(R (R Z7763 u46 46) u47 47),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z970,Z4933,Z970,Z970⟩,⟨Z2027,Z5801,Z2027,Z2027⟩,⟨(R u53 Z2810 53),Z7063,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,Z4197,Z228,Z228⟩,⟨(R u96 Z1216 96),(R Z5137 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2193,Z6234,Z2193,Z2193⟩,⟨(R u57 Z3013 57),(R (R Z7244 u46 46) u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z462,Z4576,Z462,Z462⟩,⟨Z1571,Z5312,Z1571,Z1571⟩,⟨(R Z2449 u109 109),(R Z6728 u47 47),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3386,(R (R Z7422 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z716,(R (R Z4807 u78 78) u91 91),Z716,Z716⟩,⟨(R u68 Z1859 68),Z5558,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2670,(R (R Z6883 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3682,(R (R Z7651 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4015 u78 78),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),Z4995,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2052,(R (R Z5837 u45 45) u109 109),Z2052,Z2052⟩,⟨(R u117 Z2848 117),Z7112,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z315,(R Z4324 u91 91),Z315,Z315⟩,⟨(R u90 Z1331 90),(R Z5188 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2240,(R (R Z6348 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7274 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4642 u45 45) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u65 Z1700 65),(R Z5455 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,(R Z6761 u47 47),Z2487,Z2487⟩,⟨Z3458,(R (R Z7478 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R Z754 u95 95),(R Z4843 u78 78),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1947,Z5654,Z1947,Z1947⟩,⟨(R u124 Z2709 124),(R Z6928 u46 46),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3758,(R (R Z7688 u92 92) u95 95),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4064 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1090,Z5042,Z1090,Z1090⟩,⟨Z2073,Z5962,Z2073,Z2073⟩,⟨Z2908,(R (R Z7157 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z345 4),Z4374,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5231,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u124 Z2274 124),(R (R Z6524 u47 47) u92 92),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3211,(R (R Z7306 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4733 u78 78) u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1765,(R (R (R Z5482 u45 45) u91 91) u109 109),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6792 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3548,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨Z791,(R Z4869 u78 78),Z791,Z791⟩,⟨Z1968,(R (R Z5717 u45 45) u109 109),Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3794,(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4132 u86 86) u91 91),Z175,Z175⟩,⟨Z1162,(R (R Z5092 u86 86) u91 91),Z1162,Z1162⟩,⟨(R Z2157 u46 46),Z6074,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2936 121),Z7197,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,Z4490,Z387,Z387⟩,⟨Z1500,(R (R Z5277 u45 45) u109 109),Z1500,Z1500⟩,⟨(R (R Z2396 u78 78) u109 109),(R Z6658 u46 46),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3337,(R Z7363 u95 95),Z3337,Z3337⟩⟩,⟨⟨Z657,(R (R Z4763 u78 78) u86 86),Z657,Z657⟩,⟨Z1818,(R (R Z5524 u45 45) u109 109),Z1818,Z1818⟩,⟨(R Z2611 u122 122),(R Z6845 u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3596,(R (R Z7601 u46 46) u95 95),Z3596,Z3596⟩⟩,⟨⟨(R u90 Z892 90),(R Z4893 u78 78),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z2005,Z5777,Z2005,Z2005⟩,⟨(R u53 Z2759 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3840,(R (R Z7768 u64 64) u128 128),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R (R Z7783 u46 46) u95 95),(R u1 Z11 1)⟩,⟨Z935,(R Z4903 u78 78),Z935,Z935⟩,⟨Z2011,Z5784,Z2011,Z2011⟩,⟨(R u117 Z2780 117),Z7038,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4158 u45 45) u86 86) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1179 u95 95),(R Z5103 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2169,Z6110,Z2169,Z2169⟩,⟨(R u121 Z2942 121),Z7217,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4520,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z5288 u45 45) u109 109),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2432,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2432,Z2432⟩,⟨Z3353,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z666,(R Z4774 u78 78),Z666,Z666⟩,⟨(R u4 Z1831 4),(R (R Z5534 u45 45) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,(R (R Z6852 u46 46) u95 95),Z2639,Z2639⟩,⟨Z3635,(R Z7615 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3977 u78 78) u86 86),(R (R Z7832 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4958 u45 45) u91 91) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2033,(R (R Z5819 u45 45) u109 109),Z2033,Z2033⟩,⟨(R u53 Z2821 53),(R Z7073 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z251,(R (R Z4222 u45 45) u109 109),Z251,Z251⟩,⟨(R Z1231 u86 86),(R Z5156 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2219,(R (R Z6292 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7254 u47 47),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z488 u78 78),Z4604,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R Z5424 u91 91),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,⟨Z2454,Z6738,Z2454,Z2454⟩,⟨Z3417,(R (R Z7441 u47 47) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z732,(R Z4814 u78 78),Z732,Z732⟩,⟨Z1865,(R (R Z5564 u45 45) u109 109),Z1865,Z1865⟩,⟨(R u124 Z2694 124),Z6902,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3710,Z7662,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4020 u45 45) u78 78) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),Z5017,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2060,Z5848,Z2060,Z2060⟩,⟨(R Z2880 u64 64),(R (R (R Z7127 u64 64) u92 92) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z327,(R (R (R Z4340 u45 45) u91 91) u109 109),Z327,Z327⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R Z5211 u91 91),(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨Z2249,Z6422,Z2249,Z2249⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7282 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4668,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1735,(R (R (R Z5465 u45 45) u91 91) u109 109),Z1735,Z1735⟩,⟨Z2498,Z6773,Z2498,Z2498⟩,⟨Z3472,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨Z759,(R Z4852 u78 78),Z759,Z759⟩,⟨Z1954,Z5679,Z1954,Z1954⟩,⟨(R u53 Z2725 53),Z6940,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3775,(R (R (R Z7702 u47 47) u92 92) u95 95),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4088,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1132,Z5053,Z1132,Z1132⟩,⟨Z2081,Z5990,Z2081,Z2081⟩,⟨(R u57 Z2916 57),(R (R Z7167 u46 46) u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4396,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1470,Z5251,Z1470,Z1470⟩,⟨Z2281,(R Z6554 u46 46),Z2281,Z2281⟩,⟨(R Z3237 u47 47),(R Z7334 u95 95),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z620,(R (R (R Z4743 u45 45) u78 78) u109 109),Z620,Z620⟩,⟨Z1788,(R Z5489 u91 91),Z1788,Z1788⟩,⟨Z2576,(R Z6809 u95 95),Z2576,Z2576⟩,⟨Z3579,Z7576,Z3579,Z3579⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4877 u45 45) u78 78) u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1973,Z5737,Z1973,Z1973⟩,⟨(R u117 Z2748 117),(R Z6998 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3823,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u1 Z15 1)⟩,⟨Z950,(R Z4919 u86 86),Z950,Z950⟩,⟨Z2018,(R (R Z5790 u45 45) u109 109),Z2018,Z2018⟩,⟨(R u117 Z2785 117),Z7048,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4176 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1183,(R Z5108 u86 86),Z1183,Z1183⟩,⟨Z2180,(R Z6160 u47 47),Z2180,Z2180⟩,⟨(R u57 Z2951 57),(R Z7224 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4534,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,Z5294,Z1564,Z1564⟩,⟨Z2436,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2436,Z2436⟩,⟨Z3373,(R (R Z7391 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z705,(R (R Z4799 u78 78) u91 91),Z705,Z705⟩,⟨(R u4 Z1837 4),(R (R Z5543 u45 45) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2659,(R (R Z6868 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3642,(R (R Z7627 u46 46) u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3992 u78 78) u91 91),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R (R Z4971 u45 45) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2040,(R (R Z5826 u45 45) u109 109),Z2040,Z2040⟩,⟨(R u117 Z2835 117),(R Z7079 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4236,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5166 u45 45) u86 86) u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2223,(R Z6308 u92 92),Z2223,Z2223⟩,⟨(R u124 Z3086 124),(R (R Z7261 u46 46) u95 95),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z515,(R (R Z4624 u45 45) u109 109),Z515,Z515⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R Z5430 u91 91),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6743,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3424,(R (R Z7452 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z738,(R Z4819 u78 78),Z738,Z738⟩,⟨(R u117 Z1907 117),Z5570,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 Z2700 124),Z6912,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3722,(R Z7674 u46 46),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4034 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5029 u45 45) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2065,Z5856,Z2065,Z2065⟩,⟨Z2892,(R Z7139 u95 95),Z2892,Z2892⟩⟩,⟨⟨Z332,(R Z4356 u91 91),Z332,Z332⟩,⟨Z1353,(R Z5218 u91 91),Z1353,Z1353⟩,⟨(R Z2266 u60 60),(R Z6450 u92 92),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4686,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1750,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1750,Z1750⟩,⟨(R Z2504 u128 128),Z6781,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3503,(R (R Z7511 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨Z767,(R Z4858 u78 78),Z767,Z767⟩,⟨Z1961,Z5689,Z1961,Z1961⟩,⟨(R u53 Z2735 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3782,(R (R Z7715 u47 47) u92 92),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4104,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,(R Z5063 u86 86),Z1146,Z1146⟩,⟨(R u121 Z2117 121),Z6010,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2921 57),(R Z7179 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4414,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1478,Z5261,Z1478,Z1478⟩,⟨(R u124 Z2287 124),(R (R (R Z6597 u64 64) u95 95) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7347 u92 92),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4750 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1803,(R Z5497 u91 91),Z1803,Z1803⟩,⟨Z2598,(R (R Z6828 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3585,(R (R Z7584 u46 46) u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4882 u45 45) u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z5760,Z1977,Z1977⟩,⟨(R u117 Z2752 117),(R (R Z7006 u47 47) u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3829,(R Z7755 u46 46),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),Z4927,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2024,Z5797,Z2024,Z2024⟩,⟨(R u53 Z2807 53),Z7058,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4188 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1203 u32 32),(R Z5129 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2187 u122 122),(R Z6218 u46 46),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3010 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z436,(R (R Z4560 u45 45) u109 109),Z436,Z436⟩,⟨Z1568,Z5302,Z1568,Z1568⟩,⟨Z2446,(R Z6722 u95 95),Z2446,Z2446⟩,⟨Z3382,(R (R Z7397 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z710,(R (R Z4804 u78 78) u91 91),Z710,Z710⟩,⟨(R u68 Z1853 68),Z5550,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,(R (R Z6878 u46 46) u47 47),Z2665,Z2665⟩,⟨Z3672,(R (R Z7639 u46 46) u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4010 u78 78),(R (R Z7849 u46 46) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z4978,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2046,(R (R Z5831 u45 45) u109 109),Z2046,Z2046⟩,⟨(R u117 Z2845 117),(R Z7103 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z302,Z4252,Z302,Z302⟩,⟨(R u90 Z1319 90),(R Z5176 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2234,(R Z6338 u47 47),Z2234,Z2234⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),Z7266,(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨Z541,(R (R Z4634 u45 45) u109 109),Z541,Z541⟩,⟨(R u65 Z1692 65),(R Z5449 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z6750,Z2482,Z2482⟩,⟨Z3430,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z749,(R Z4838 u78 78),Z749,Z749⟩,⟨Z1928,Z5582,Z1928,Z1928⟩,⟨Z2705,Z6919,Z2705,Z2705⟩,⟨Z3729,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4048 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1084,(R (R Z5034 u45 45) u109 109),Z1084,Z1084⟩,⟨Z2070,Z5871,Z2070,Z2070⟩,⟨Z2904,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z339 4),(R Z4366 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5225,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2270,(R Z6496 u92 92),Z2270,Z2270⟩,⟨(R (R Z3205 u122 122) u128 128),Z7302,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4704,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1761,(R Z5479 u91 91),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6788,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3539,(R (R Z7530 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R Z783 u32 32),(R Z4864 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1965,Z5711,Z1965,Z1965⟩,⟨(R u117 Z2739 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3789,(R (R (R Z7722 u64 64) u92 92) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4120,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1156,(R Z5071 u86 86),Z1156,Z1156⟩,⟨(R Z2131 u109 109),Z6022,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2928 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4420,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1496 u95 95),Z5273,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2388,(R (R Z6628 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3325,(R Z7359 u47 47),Z3325,Z3325⟩⟩,⟨⟨Z653,(R (R Z4758 u78 78) u86 86),Z653,Z653⟩,⟨Z1815,(R Z5508 u91 91),Z1815,Z1815⟩,⟨(R Z2607 u122 122),(R (R (R Z6838 u64 64) u92 92) u128 128),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3591,(R Z7593 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z851 65),(R Z4887 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2001 u47 47),(R (R Z5766 u45 45) u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2756 53),(R Z7018 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3835,(R Z7764 u46 46),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R (R Z7822 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z4935,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2028,Z5806,Z2028,Z2028⟩,⟨(R u53 Z2817 53),(R Z7064 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z242,Z4198,Z242,Z242⟩,⟨(R u96 Z1217 96),(R Z5144 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2198,Z6254,Z2198,Z2198⟩,⟨(R u57 Z3014 57),(R (R Z7245 u47 47) u92 92),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4582,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1572,(R Z5420 u91 91),Z1572,Z1572⟩,⟨(R Z2450 u109 109),(R (R Z6730 u64 64) u128 128),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3390,(R Z7431 u47 47),Z3390,Z3390⟩⟩,⟨⟨Z717,(R (R Z4808 u78 78) u91 91),Z717,Z717⟩,⟨(R u68 Z1860 68),(R (R Z5559 u45 45) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2690 u60 60),(R Z6897 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3683,(R Z7654 u95 95),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1018 u92 92),Z5001,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2055,Z5839,Z2055,Z2055⟩,⟨Z2857,(R Z7115 u47 47),Z2857,Z2857⟩⟩,⟨⟨Z316,(R Z4328 u91 91),Z316,Z316⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R Z5189 u86 86),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨Z2241,Z6354,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7275 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z546,(R (R Z4644 u45 45) u109 109),Z546,Z546⟩,⟨Z1706,(R (R (R Z5456 u45 45) u91 91) u109 109),Z1706,Z1706⟩,⟨Z2489,(R (R Z6763 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3462,(R Z7480 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R Z755 u95 95),(R Z4845 u78 78),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R Z1948 u46 46),(R (R Z5655 u45 45) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u124 Z2710 124),(R Z6929 u47 47),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3759,(R (R Z7693 u46 46) u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4068,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1093,Z5043,Z1093,Z1093⟩,⟨Z2076,Z5966,Z2076,Z2076⟩,⟨(R Z2909 u128 128),(R Z7159 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4380,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),Z5233,(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨(R u124 Z2276 124),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7311 u95 95),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4734 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1770,(R (R (R Z5484 u45 45) u91 91) u109 109),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6798,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3550,(R Z7567 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u96 Z792 96),(R Z4872 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1969,Z5724,Z1969,Z1969⟩,⟨(R u117 Z2743 117),(R Z6986 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3799,(R (R (R (R Z7731 u47 47) u64 64) u92 92) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4134 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,(R (R Z5093 u86 86) u91 91),Z1165,Z1165⟩,⟨(R Z2161 u46 46),(R Z6092 u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2937 121),(R Z7198 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4498,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1508,Z5278,Z1508,Z1508⟩,⟨(R (R Z2397 u78 78) u109 109),(R (R Z6669 u64 64) u128 128),(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨Z3339,(R Z7364 u95 95),Z3339,Z3339⟩⟩,⟨⟨Z658,(R (R Z4764 u78 78) u86 86),Z658,Z658⟩,⟨(R u4 Z1822 4),Z5525,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,(R (R Z6847 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3611,(R (R Z7602 u47 47) u95 95),Z3611,Z3611⟩⟩,⟨⟨(R u90 Z899 90),(R Z4896 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2007,Z5778,Z2007,Z2007⟩,⟨(R u53 Z2760 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3854,(R (R Z7772 u46 46) u95 95),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R (R Z7784 u47 47) u95 95),(R u1 Z12 1)⟩,⟨Z938,(R (R Z4906 u86 86) u91 91),Z938,Z938⟩,⟨Z2012,Z5785,Z2012,Z2012⟩,⟨(R u117 Z2781 117),(R Z7042 u92 92),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4160 u45 45) u86 86) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1180 u95 95),(R Z5105 u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2173,Z6130,Z2173,Z2173⟩,⟨(R u121 Z2943 121),Z7220,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4522 u45 45) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1530 96),(R (R Z5290 u45 45) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2433,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2433,Z2433⟩,⟨Z3355,(R Z7380 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z669,(R (R (R Z4776 u45 45) u78 78) u109 109),Z669,Z669⟩,⟨(R u4 Z1833 4),Z5535,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,(R (R Z6853 u47 47) u95 95),Z2645,Z2645⟩,⟨Z3637,(R (R Z7617 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3979 u78 78) u86 86),(R (R Z7836 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R Z4960 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2035,(R (R Z5821 u45 45) u109 109),Z2035,Z2035⟩,⟨(R u53 Z2822 53),Z7076,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z258,(R (R Z4224 u45 45) u109 109),Z258,Z258⟩,⟨Z1235,(R Z5158 u86 86),Z1235,Z1235⟩,⟨Z2220,Z6300,Z2220,Z2220⟩,⟨(R u121 Z3036 121),(R (R Z7256 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z493,Z4608,Z493,Z493⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R Z5425 u91 91),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,⟨Z2472,(R Z6739 u95 95),Z2472,Z2472⟩,⟨Z3418,(R (R (R Z7443 u64 64) u92 92) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z733,(R Z4815 u78 78),Z733,Z733⟩,⟨(R u53 Z1874 53),(R (R Z5565 u45 45) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2697 124),(R Z6908 u95 95),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3713,(R (R Z7666 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4024 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5021 u45 45) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2061,Z5849,Z2061,Z2061⟩,⟨(R Z2881 u64 64),(R Z7128 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z328,(R Z4344 u91 91),Z328,Z328⟩,⟨Z1346,(R Z5212 u91 91),Z1346,Z1346⟩,⟨Z2253,(R Z6440 u47 47),Z2253,Z2253⟩,⟨Z3158,(R (R Z7286 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z557 4),Z4672,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1736,(R Z5469 u91 91),Z1736,Z1736⟩,⟨(R Z2501 u128 128),Z6774,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3475,(R (R Z7488 u64 64) u128 128),Z3475,Z3475⟩⟩,⟨⟨Z760,(R Z4853 u78 78),Z760,Z760⟩,⟨Z1955,(R (R Z5683 u45 45) u109 109),Z1955,Z1955⟩,⟨(R u53 Z2728 53),Z6941,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3776,(R (R (R (R Z7704 u64 64) u92 92) u95 95) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4090 u45 45) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,Z5056,Z1134,Z1134⟩,⟨Z2082,(R Z5994 u95 95),Z2082,Z2082⟩,⟨(R u57 Z2917 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4398,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1471,Z5257,Z1471,Z1471⟩,⟨(R u124 Z2282 124),(R (R Z6567 u64 64) u128 128),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3258 u128 128),(R Z7340 u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z637,(R Z4744 u78 78),Z637,Z637⟩,⟨Z1789,(R Z5490 u91 91),Z1789,Z1789⟩,⟨Z2581,(R Z6814 u46 46),Z2581,Z2581⟩,⟨Z3581,(R (R Z7577 u64 64) u128 128),Z3581,Z3581⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4878 u45 45) u78 78) u109 109),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1974,Z5742,Z1974,Z1974⟩,⟨(R u117 Z2749 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3826,(R (R Z7747 u64 64) u128 128),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R (R (R Z7791 u46 46) u47 47) u95 95),(R u1 Z16 1)⟩,⟨Z956,(R Z4920 u86 86),Z956,Z956⟩,⟨Z2020,(R (R Z5792 u45 45) u109 109),Z2020,Z2020⟩,⟨(R u117 Z2787 117),(R Z7049 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4182 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,(R Z5111 u86 86),Z1186,Z1186⟩,⟨(R Z2183 u122 122),(R (R Z6166 u64 64) u128 128),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2952 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4540,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1565,Z5296,Z1565,Z1565⟩,⟨Z2437,Z6716,Z2437,Z2437⟩,⟨Z3375,(R (R Z7392 u46 46) u47 47),Z3375,Z3375⟩⟩,⟨⟨Z706,(R (R Z4801 u78 78) u91 91),Z706,Z706⟩,⟨(R u4 Z1838 4),Z5545,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2660,(R Z6870 u46 46),Z2660,Z2660⟩,⟨Z3644,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3994 u78 78),(R (R Z7842 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),Z4973,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2041,(R (R Z5827 u45 45) u109 109),Z2041,Z2041⟩,⟨(R u117 Z2836 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4238,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5168 u45 45) u86 86) u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2224,Z6310,Z2224,Z2224⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R Z7262 u47 47) u95 95),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩,⟨⟨Z517,(R (R Z4626 u45 45) u109 109),Z517,Z517⟩,⟨Z1659,(R Z5445 u91 91),Z1659,Z1659⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6744 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3425,(R Z7456 u95 95),Z3425,Z3425⟩⟩,⟨⟨Z740,(R Z4822 u78 78),Z740,Z740⟩,⟨(R u117 Z1909 117),Z5571,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 Z2701 124),(R Z6913 u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3725,(R Z7675 u47 47),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4041 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1070 u86 86),(R (R Z5030 u45 45) u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2066,Z5859,Z2066,Z2066⟩,⟨Z2895,(R Z7140 u95 95),Z2895,Z2895⟩⟩,⟨⟨Z333,(R Z4362 u91 91),Z333,Z333⟩,⟨Z1355,(R Z5220 u91 91),Z1355,Z1355⟩,⟨(R Z2267 u60 60),(R Z6484 u47 47),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7297,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4690,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1752,(R Z5474 u91 91),Z1752,Z1752⟩,⟨(R Z2505 u128 128),Z6783,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3505,(R Z7516 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z771,(R (R (R Z4860 u45 45) u78 78) u109 109),Z771,Z771⟩,⟨Z1962,Z5707,Z1962,Z1962⟩,⟨(R u53 Z2736 53),Z6965,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3784,(R (R (R Z7717 u64 64) u92 92) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4108,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1151,Z1151⟩,⟨(R u121 Z2119 121),(R Z6014 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2922 57),Z7183,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4416,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1479,Z5266,Z1479,Z1479⟩,⟨Z2290,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2290,Z2290⟩,⟨(R Z3263 u95 95),(R (R (R Z7352 u64 64) u92 92) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1808,(R Z5498 u91 91),Z1808,Z1808⟩,⟨Z2599,(R (R Z6830 u92 92) u95 95),Z2599,Z2599⟩,⟨Z3586,(R Z7586 u92 92),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z843 65),(R Z4883 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1984,(R (R Z5761 u45 45) u109 109),Z1984,Z1984⟩,⟨Z2753,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2753,Z2753⟩,⟨Z3830,(R (R Z7758 u64 64) u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R Z7800 u47 47),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),(R (R Z4929 u45 45) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2025,Z5798,Z2025,Z2025⟩,⟨(R u53 Z2808 53),(R Z7059 u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4194 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),(R Z5134 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2188 u122 122),(R Z6224 u47 47),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3011 57),(R Z7238 u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z440,Z4566,Z440,Z440⟩,⟨Z1569,Z5303,Z1569,Z1569⟩,⟨Z2447,Z6725,Z2447,Z2447⟩,⟨Z3384,(R Z7412 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z711,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z711,Z711⟩,⟨(R u68 Z1854 68),(R (R Z5551 u45 45) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2666,Z2666⟩,⟨Z3675,(R Z7641 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4012 u78 78),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4991,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2047,(R (R Z5833 u45 45) u109 109),Z2047,Z2047⟩,⟨(R u117 Z2846 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z303,(R Z4314 u91 91),Z303,Z303⟩,⟨(R u90 Z1320 90),(R Z5179 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2237,(R Z6340 u47 47),Z2237,Z2237⟩,⟨(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),(R (R Z7271 u64 64) u128 128),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4636 u45 45) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1694 65),(R Z5453 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,(R Z6755 u95 95),Z2484,Z2484⟩,⟨Z3441,(R Z7465 u47 47),Z3441,Z3441⟩⟩,⟨⟨(R Z752 u95 95),(R (R (R Z4841 u45 45) u78 78) u109 109),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1937,Z5583,Z1937,Z1937⟩,⟨(R u124 Z2706 124),(R Z6923 u95 95),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3732,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4052 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,(R (R Z5035 u45 45) u109 109),Z1087,Z1087⟩,⟨Z2071,Z5954,Z2071,Z2071⟩,⟨(R Z2906 u128 128),(R Z7149 u47 47),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4367 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R Z5227 u45 45) u109 109),(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R (R Z1417 u26 26) u32 32) u60 60)⟩,⟨(R u124 Z2271 124),(R (R Z6518 u46 46) u92 92),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7303 u46 46),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4714,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1762,(R Z5480 u91 91),Z1762,Z1762⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6789 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3540,(R (R Z7535 u46 46) u95 95),Z3540,Z3540⟩⟩,⟨⟨(R Z784 u32 32),(R Z4867 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1966,Z5713,Z1966,Z1966⟩,⟨(R u117 Z2740 117),(R Z6978 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3791,(R (R (R Z7726 u64 64) u92 92) u128 128),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4122 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R Z5072 u86 86),Z1158,Z1158⟩,⟨Z2136,(R (R Z6028 u64 64) u128 128),Z2136,Z2136⟩,⟨(R u57 Z2929 57),(R Z7191 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4472,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1497 u95 95),Z5275,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2391,Z6630,Z2391,Z2391⟩,⟨Z3331,(R (R Z7361 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z654,(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),Z654,Z654⟩,⟨Z1816,Z5521,Z1816,Z1816⟩,⟨(R Z2608 u122 122),(R Z6839 u95 95),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3593,(R (R Z7596 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z859,(R Z4888 u78 78),Z859,Z859⟩,⟨(R Z2003 u47 47),(R (R Z5767 u45 45) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2757 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3837,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R (R Z7827 u46 46) u47 47),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),Z4936,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2029,Z5810,Z2029,Z2029⟩,⟨(R u53 Z2818 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z248,Z4206,Z248,Z248⟩,⟨Z1218,(R (R (R Z5149 u45 45) u86 86) u109 109),Z1218,Z1218⟩,⟨(R Z2210 u47 47),(R Z6260 u95 95),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3015 57),(R (R (R Z7247 u64 64) u92 92) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4588,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1573,(R Z5421 u91 91),Z1573,Z1573⟩,⟨(R Z2451 u109 109),Z6732,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3412,(R (R Z7433 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z719,(R (R Z4809 u78 78) u91 91),Z719,Z719⟩,⟨(R u68 Z1862 68),(R (R Z5560 u45 45) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2691 u60 60),(R Z6898 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3684,(R (R Z7656 u46 46) u95 95),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4017 u45 45) u78 78) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5004 u45 45) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2056,Z5841,Z2056,Z2056⟩,⟨Z2859,(R (R Z7117 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z317,(R Z4330 u91 91),Z317,Z317⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R Z5192 u86 86),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨Z2242,(R Z6358 u92 92),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7277 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4646 u45 45) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1712,(R Z5457 u91 91),Z1712,Z1712⟩,⟨Z2491,Z6764,Z2491,Z2491⟩,⟨Z3469,(R (R Z7482 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R Z756 u95 95),(R Z4847 u78 78),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R Z1949 u46 46),Z5663,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2715,(R (R Z6931 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3761,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4077,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,Z5046,Z1100,Z1100⟩,⟨Z2077,Z5970,Z2077,Z2077⟩,⟨(R Z2910 u128 128),(R Z7160 u47 47),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4382,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z5234,Z1447,Z1447⟩,⟨(R u124 Z2278 124),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3233 u64 64),(R Z7321 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4736 u78 78) u91 91),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1776,(R (R (R Z5486 u45 45) u91 91) u109 109),Z1776,Z1776⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6799,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3574,Z7572,Z3574,Z3574⟩⟩,⟨⟨Z793,(R Z4874 u78 78),Z793,Z793⟩,⟨Z1970,(R (R Z5726 u45 45) u109 109),Z1970,Z1970⟩,⟨(R u117 Z2744 117),(R (R Z6989 u47 47) u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3801,(R (R Z7737 u46 46) u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4136 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1176 u95 95),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2163,(R (R Z6098 u64 64) u128 128),Z2163,Z2163⟩,⟨(R u121 Z2938 121),(R Z7199 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1509,Z5284,Z1509,Z1509⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6670 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3341,(R Z7365 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z660,(R (R Z4766 u78 78) u86 86),Z660,Z660⟩,⟨(R u4 Z1825 4),Z5530,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,(R Z6848 u95 95),Z2623,Z2623⟩,⟨Z3613,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u90 Z905 90),(R Z4897 u78 78),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2008,Z5779,Z2008,Z2008⟩,⟨(R u53 Z2761 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3861,(R (R Z7773 u47 47) u95 95),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u1 Z13 1)⟩,⟨Z942,(R Z4907 u86 86),Z942,Z942⟩,⟨Z2013,Z5788,Z2013,Z2013⟩,⟨(R u117 Z2782 117),(R Z7044 u95 95),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4166 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1181 u95 95),(R Z5106 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2175,(R Z6154 u46 46),Z2175,Z2175⟩,⟨(R u121 Z2944 121),Z7221,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4524 u45 45) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1533 90),(R (R Z5291 u45 45) u109 109),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2434,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2434,Z2434⟩,⟨Z3357,(R Z7384 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R Z675 u46 46),(R Z4777 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u4 Z1834 4),Z5538,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2648,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2648,Z2648⟩,⟨Z3639,(R Z7619 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3984 u78 78),(R (R Z7837 u46 46) u47 47),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R Z4964 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2038,(R (R Z5822 u45 45) u109 109),Z2038,Z2038⟩,⟨(R u117 Z2833 117),Z7077,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4228,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R Z5164 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,Z6302,Z2221,Z2221⟩,⟨(R u121 Z3037 121),(R Z7259 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z512,Z4614,Z512,Z512⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5427 u91 91),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6740,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3420,(R Z7449 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z735,(R Z4816 u78 78),Z735,Z735⟩,⟨(R u117 Z1900 117),Z5566,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2698,Z6910,Z2698,Z2698⟩,⟨Z3719,(R Z7670 u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4028 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),Z5024,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2062,Z5852,Z2062,Z2062⟩,⟨(R Z2883 u64 64),(R Z7134 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z329,(R Z4346 u91 91),Z329,Z329⟩,⟨Z1347,(R (R (R Z5214 u45 45) u91 91) u109 109),Z1347,Z1347⟩,⟨Z2255,(R (R Z6446 u64 64) u128 128),Z2255,Z2255⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7287 u46 46) u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4674,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1743,(R Z5471 u91 91),Z1743,Z1743⟩,⟨Z2502,(R Z6775 u46 46),Z2502,Z2502⟩,⟨Z3498,Z7495,Z3498,Z3498⟩⟩,⟨⟨Z762,(R Z4855 u78 78),Z762,Z762⟩,⟨Z1957,(R (R Z5685 u45 45) u109 109),Z1957,Z1957⟩,⟨(R u53 Z2729 53),(R Z6942 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3778,(R Z7706 u92 92),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4092 u45 45) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R (R Z5058 u86 86) u91 91),Z1135,Z1135⟩,⟨(R u57 Z2086 57),Z6002,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4402,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1472,Z5258,Z1472,Z1472⟩,⟨(R u124 Z2284 124),(R (R Z6568 u64 64) u128 128),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7342 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z639,(R Z4747 u78 78),Z639,Z639⟩,⟨Z1790,(R Z5492 u91 91),Z1790,Z1790⟩,⟨Z2582,(R Z6820 u95 95),Z2582,Z2582⟩,⟨Z3582,(R Z7578 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z811,(R (R (R Z4879 u45 45) u78 78) u109 109),Z811,Z811⟩,⟨Z1975,Z5746,Z1975,Z1975⟩,⟨(R u117 Z2750 117),(R Z7004 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3827,(R Z7751 u47 47),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R (R Z7792 u46 46) u95 95),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),(R Z4922 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2021,(R (R Z5794 u45 45) u109 109),Z2021,Z2021⟩,⟨(R Z2805 u86 86),(R (R Z7052 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4184 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1195,(R Z5113 u86 86),Z1195,Z1195⟩,⟨(R Z2185 u122 122),(R (R Z6168 u64 64) u128 128),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2954 57),Z7232,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4552,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1566,Z5297,Z1566,Z1566⟩,⟨Z2444,Z6718,Z2444,Z2444⟩,⟨Z3376,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z707,(R (R Z4802 u78 78) u91 91),Z707,Z707⟩,⟨(R u68 Z1848 68),Z5547,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2661,(R (R Z6873 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3647,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4004 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),Z4975,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2044,(R (R Z5828 u45 45) u109 109),Z2044,Z2044⟩,⟨(R u117 Z2843 117),(R Z7096 u92 92),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,Z4248,Z281,Z281⟩,⟨(R u121 Z1279 121),(R (R (R Z5170 u45 45) u86 86) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,Z6326,Z2225,Z2225⟩,⟨(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),(R (R (R Z7264 u64 64) u95 95) u128 128),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z518,(R (R Z4628 u45 45) u109 109),Z518,Z518⟩,⟨(R u1 Z1663 1),(R (R (R Z5446 u45 45) u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6745 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3427,(R (R Z7457 u46 46) u95 95),Z3427,Z3427⟩⟩,⟨⟨Z744,(R Z4824 u78 78),Z744,Z744⟩,⟨(R u117 Z1913 117),Z5575,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 Z2703 124),(R Z6914 u47 47),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3726,(R (R Z7677 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4043 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1079,(R (R Z5031 u45 45) u109 109),Z1079,Z1079⟩,⟨Z2067,Z5862,Z2067,Z2067⟩,⟨Z2898,(R (R Z7141 u46 46) u95 95),Z2898,Z2898⟩⟩,⟨⟨Z334,(R Z4364 u91 91),Z334,Z334⟩,⟨Z1358,(R Z5221 u91 91),Z1358,Z1358⟩,⟨(R Z2268 u60 60),(R (R Z6490 u64 64) u128 128),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3183 u46 46),(R Z7298 u95 95),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z566 4),Z4692,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1755,(R Z5475 u91 91),Z1755,Z1755⟩,⟨(R Z2506 u128 128),(R Z6784 u95 95),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3531,(R (R Z7518 u46 46) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R Z779 u32 32),(R Z4862 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1963,Z5708,Z1963,Z1963⟩,⟨(R u117 Z2737 117),(R Z6967 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3786,(R (R Z7719 u46 46) u92 92),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4116,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,(R Z5066 u86 86),Z1153,Z1153⟩,⟨(R u121 Z2123 121),(R Z6018 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),(R Z7184 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4417,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1481,Z5267,Z1481,Z1481⟩,⟨Z2385,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2385,Z2385⟩,⟨Z3319,(R Z7353 u95 95),Z3319,Z3319⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4754 u78 78) u86 86),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1813,(R Z5504 u91 91),Z1813,Z1813⟩,⟨Z2602,(R (R Z6835 u46 46) u92 92),Z2602,Z2602⟩,⟨Z3587,(R (R (R Z7587 u64 64) u92 92) u128 128),Z3587,Z3587⟩⟩,⟨⟨(R u65 Z845 65),(R Z4884 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1990,(R (R Z5762 u45 45) u109 109),Z1990,Z1990⟩,⟨(R u53 Z2754 53),(R Z7013 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3831,(R (R Z7762 u64 64) u128 128),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R Z7805 u47 47),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),Z4932,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2026,Z5800,Z2026,Z2026⟩,⟨(R u53 Z2809 53),Z7062,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z225,(R Z4196 u91 91),Z225,Z225⟩,⟨(R u96 Z1213 96),(R Z5136 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2189,(R (R Z6232 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u57 Z3012 57),(R Z7242 u92 92),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4574,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1570,Z5305,Z1570,Z1570⟩,⟨(R Z2448 u109 109),(R Z6727 u46 46),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3385,(R Z7419 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z713,(R (R Z4806 u78 78) u91 91),Z713,Z713⟩,⟨(R u68 Z1857 68),Z5552,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2667,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2667,Z2667⟩,⟨Z3680,(R (R (R Z7642 u64 64) u92 92) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4013 u78 78),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4994 u45 45) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2050,(R (R Z5834 u45 45) u109 109),Z2050,Z2050⟩,⟨(R u117 Z2847 117),(R Z7109 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z307,(R Z4316 u91 91),Z307,Z307⟩,⟨(R u90 Z1322 90),(R Z5185 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2239,(R (R Z6346 u64 64) u128 128),Z2239,Z2239⟩,⟨Z3105,Z7272,Z3105,Z3105⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4641 u45 45) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u65 Z1698 65),(R Z5454 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,(R Z6760 u46 46),Z2485,Z2485⟩,⟨Z3455,(R (R Z7473 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z753,(R Z4842 u78 78),Z753,Z753⟩,⟨(R Z1945 u46 46),Z5586,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u124 Z2707 124),Z6927,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3756,(R (R Z7687 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4056,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,Z5041,Z1088,Z1088⟩,⟨Z2072,Z5958,Z2072,Z2072⟩,⟨(R Z2907 u128 128),(R Z7155 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4368 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5228,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2272,(R (R Z6522 u47 47) u92 92),Z2272,Z2272⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7304 u47 47),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4732,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1764,(R (R (R Z5481 u45 45) u91 91) u109 109),Z1764,Z1764⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6790 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1967,Z5715,Z1967,Z1967⟩,⟨(R u117 Z2741 117),(R Z6979 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3792,(R (R (R Z7727 u46 46) u47 47) u92 92),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4130 u86 86) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R (R Z5088 u86 86) u91 91),Z1161,Z1161⟩,⟨Z2151,Z6044,Z2151,Z2151⟩,⟨(R u121 Z2935 121),(R Z7193 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4482 u45 45) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1499 u95 95),Z5276,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2395 u109 109),(R Z6638 u46 46),(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨Z3335,(R Z7362 u95 95),Z3335,Z3335⟩⟩,⟨⟨Z655,(R (R Z4761 u78 78) u86 86),Z655,Z655⟩,⟨Z1817,Z5523,Z1817,Z1817⟩,⟨(R Z2610 u122 122),(R Z6844 u46 46),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3594,(R Z7599 u95 95),Z3594,Z3594⟩⟩,⟨⟨Z864,(R Z4889 u78 78),Z864,Z864⟩,⟨Z2004,Z5770,Z2004,Z2004⟩,⟨(R u53 Z2758 53),(R Z7023 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3839,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3914 u91 91),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R Z4952 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,(R (R Z5817 u45 45) u109 109),Z2030,Z2030⟩,⟨(R u53 Z2819 53),(R Z7071 u92 92),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z249,Z4214,Z249,Z249⟩,⟨(R u96 Z1226 96),(R Z5153 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2215 u47 47),(R Z6278 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7248 u95 95),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4590 u45 45) u109 109),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1574 u32 32),(R Z5422 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2452,Z6733,Z2452,Z2452⟩,⟨Z3413,(R (R Z7435 u92 92) u95 95),Z3413,Z3413⟩⟩,⟨⟨Z722,(R (R Z4811 u78 78) u91 91),Z722,Z722⟩,⟨(R u68 Z1863 68),(R (R Z5561 u45 45) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2692 u60 60),(R (R Z6900 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3691,(R (R Z7657 u47 47) u95 95),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4018 u45 45) u78 78) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z5005,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2058,Z5845,Z2058,Z2058⟩,⟨Z2875,(R (R Z7119 u92 92) u95 95),Z2875,Z2875⟩⟩,⟨⟨Z321,(R Z4336 u91 91),Z321,Z321⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z5208 u91 91),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨Z2243,(R (R Z6398 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7279 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4648 u45 45) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1729,(R Z5462 u91 91),Z1729,Z1729⟩,⟨Z2493,Z6769,Z2493,Z2493⟩,⟨Z3470,(R (R Z7483 u46 46) u47 47),Z3470,Z3470⟩⟩,⟨⟨(R Z757 u95 95),(R Z4848 u78 78),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R Z1950 u46 46),Z5671,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2721 53),Z6934,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3762,(R (R Z7699 u92 92) u95 95),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4080,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,Z5050,Z1101,Z1101⟩,⟨Z2078,Z5974,Z2078,Z2078⟩,⟨(R Z2911 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4390 u45 45) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1450,Z5247,Z1450,Z1450⟩,⟨Z2279,Z6540,Z2279,Z2279⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7323 u95 95),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z599,(R Z4739 u78 78),Z599,Z599⟩,⟨Z1782,(R (R (R Z5487 u45 45) u91 91) u109 109),Z1782,Z1782⟩,⟨Z2560,(R (R Z6805 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3575,(R Z7574 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u96 Z794 96),(R Z4875 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1971,(R (R Z5728 u45 45) u109 109),Z1971,Z1971⟩,⟨(R u117 Z2745 117),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3803,(R (R Z7738 u47 47) u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4150 u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1177 u95 95),(R (R Z5100 u86 86) u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2164,(R (R Z6100 u64 64) u128 128),Z2164,Z2164⟩,⟨(R u121 Z2940 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4512,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1510,(R (R Z5285 u45 45) u109 109),Z1510,Z1510⟩,⟨(R (R Z2399 u78 78) u109 109),(R (R Z6672 u64 64) u128 128),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3351,(R (R Z7366 u46 46) u95 95),Z3351,Z3351⟩⟩,⟨⟨Z663,(R (R Z4767 u78 78) u86 86),Z663,Z663⟩,⟨(R u4 Z1827 4),Z5531,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,(R Z6850 u95 95),Z2634,Z2634⟩,⟨Z3620,Z7606,Z3620,Z3620⟩⟩,⟨⟨(R Z913 u86 86),(R Z4899 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2009,Z5781,Z2009,Z2009⟩,⟨(R u53 Z2762 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3866,(R (R Z7778 u46 46) u95 95),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27909 ok27909)
