import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s33738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 792724797103849492) (lf 90117)) (node (lf 125905692565667) (lf 139646432886812) (lf 91265773994022) (lf 125905692565667)) (node (lf 5436416069) (lf 16643981414) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 15234482256) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646737) (lf 3539307) (lf 8117288050842128351254) (lf 1646737)) (node (lf 59927477723149) (lf 95664357097502) (lf 140750105477180) (lf 59927477723149)) (node (lf 130855776862350) (lf 9298276025712291807322) (lf 130855776862350) (lf 130855776862350)) (node (lf 132507057856689) (lf 7969687071156861091852) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 792721505079378060) (lf 918828890909671468) (lf 1153012774407028762) (lf 792721505079378060)) (node (lf 132503030849681) (lf 102266124582956) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711885015) (lf 17181728788) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315186360) (lf 675618010907705358) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537319477275) (lf 16912449543) (lf 7969840204539308245024) (lf 33537319477275)) (node (lf 1548349) (lf 117654589980726) (lf 1548349) (lf 1548349)) (node (lf 140752254075040) (lf 1022424878693253158) (lf 140752254075040) (lf 140752254075040)) (node (lf 3195149) (lf 7305739393590442262542) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138823) (lf 3440975) (lf 140749836845076) (lf 1138823)) (node (lf 95668720124038) (lf 981896874993221660) (lf 8560136023695180660784) (lf 95668720124038)) (node (lf 6107521091) (lf 9150566957436944203852) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 639588114242846732) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 3473785) (lf 8117360108436166410262) (lf 11476885643)) (node (lf 130304812916909) (lf 1135009369000722462) (lf 140750239809598) (lf 130304812916909)) (node (lf 6107586579) (lf 124803965157388) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 1153009474932572172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 47832447049751) (lf 1080959577006932014) (lf 1153024869035114522) (lf 47832447049751)) (node (lf 12550824099) (lf 8043708252224643252268) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961290) (lf 140754333909014) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020088513050675216444) (lf 6789077437138304417806) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 51131384569869) (lf 1026933971449659397) (lf 891800692518862880) (lf 51131384569869)) (node (lf 69823216705583) (lf 139650460008506) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 124806381682736) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 140747018469390) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3277145) (lf 140750642249748) (lf 1105927)) (node (lf 11879653541) (lf 1080981565829988380) (lf 1044931877553176624) (lf 11879653541)) (node (lf 51132458639373) (lf 8855401038958056620110) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 828739301008375820) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891447050372) (lf 3539327) (lf 8117423158830949711894) (lf 918828891447050372)) (node (lf 34637904994319) (lf 1135019264605519902) (lf 140750776680518) (lf 34637904994319)) (node (lf 14765670596) (lf 124804099375118) (lf 14765670596) (lf 14765670596)) (node (lf 8523817079) (lf 1153018271025725452) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 12482723845) (lf 1153042461221421082) (lf 3825410069)) (node (lf 34638307581975) (lf 119858445107246) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718605853) (lf 140754333941786) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304358887615) (lf 693632414249074702) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52228882915351) (lf 1117018060839911524) (lf 747687704405524516) (lf 52228882915351)) (node (lf 13624729795) (lf 119860458373196) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 972880880249536572) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 82469680496660) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3424613) (lf 5903651740395191353366) (lf 598033)) (node (lf 11611234467) (lf 1117024657037197340) (lf 1153025970560024632) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 9150566962934502342742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 7010438364923710062604) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 1105950) (lf 6493974574551758274586) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 1080983764853276702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804116066455) (lf 124804904730644) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 882782498147827724) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50029725442067) (lf 15301640197) (lf 6789194540624220913696) (lf 50029725442067)) (node (lf 94905178124558541550600218) (lf 12482723894) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364451359) (lf 1044959918857977888) (lf 69825364451359) (lf 69825364451359)) (node (lf 1157564759124410608) (lf 6125057700878335901710) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 1297054836638056464) (lf 6845349916) (lf 828753596270444582) (lf 1297054836638056464)) (node (lf 56630687948871) (lf 131955757547606) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621449416) (lf 1022435875822960708) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3211569) (lf 792721498568917012) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 140748628738068) (lf 155655)) (node (lf 15369347237) (lf 13690830876) (lf 7231952435987167510576) (lf 15369347237)) (node (lf 7047094345) (lf 138554572243056) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 124809066037336) (lf 1941707) (lf 1941707))) (node (node (lf 7379454317793767374980) (lf 3441009) (lf 738672808569372694) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 113254932594718) (lf 8560280145480326545468) (lf 90673421238057828838834188)) (node (lf 44535523155985) (lf 1144039658134224996) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818464107210014896) (lf 1153006176397639692) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1812127763) (lf 1026915281966759980) (lf 792718202181648410) (lf 1812127763)) (node (lf 1080961229026328744) (lf 117659287601196) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 2040025) (lf 1022405086409916438) (lf 2040025) (lf 2040025)) (node (lf 2056315) (lf 846754799297921038) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 17046757502) (lf 1153024869437767712) (lf 51129237069845)) (node (lf 68723570745373) (lf 1135043453861691446) (lf 68723570745373) (lf 68723570745373)) (node (lf 811043) (lf 1022438072832983078) (lf 811043) (lf 811043)) (node (lf 3326221) (lf 846754800640425998) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3211601) (lf 990895278289027092) (lf 1597579)) (node (lf 3825541159) (lf 1117004865827602460) (lf 855780692532379696) (lf 3825541159)) (node (lf 14698520779) (lf 1080976068271980620) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 6493893502061884063756) (lf 8389501029) (lf 8389501029))) (node (node (lf 42333143932939) (lf 3391869) (lf 6936804516513626652694) (lf 42333143932939)) (node (lf 130303739076749) (lf 14630469662) (lf 107758448410692) (lf 130303739076749)) (node (lf 1728659) (lf 846753702403866636) (lf 1728659) (lf 1728659)) (node (lf 2023603) (lf 6494001588452941152268) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279848181766) (lf 113258757996598) (lf 882790194729222170) (lf 84023517546408279848181766)) (node (lf 12685041829) (lf 9371927868729675431980) (lf 12685041829) (lf 12685041829)) (node (lf 104576584825607806998102042) (lf 846761398985261082) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609606910172) (lf 675618014800035854) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 18144022454295) (lf 1080981567239487574) (lf 990879885126402080) (lf 18144022454295)) (node (lf 69823216672799) (lf 9371864826031473524794) (lf 69823216672799) (lf 69823216672799)) (node (lf 1044961022799544484) (lf 846777891659677752) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195163) (lf 1044913185855619086) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3391835) (lf 120952453726228) (lf 581639)) (node (lf 15637815465) (lf 119853613269020) (lf 1153040263674527792) (lf 15637815465)) (node (lf 100344827939107644646129676) (lf 8855419053356566134862) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007367613317292) (lf 891789696731086860) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43433863667727) (lf 229381) (lf 882787996645490710) (lf 43433863667727)) (node (lf 105015240155307) (lf 113256543404062) (lf 120952588042320) (lf 105015240155307)) (node (lf 52232775721031) (lf 1022405085873045518) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 846753701128798220) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 1026922978548154426) (lf 6125057710773940551712) (lf 5973155865)) (node (lf 1515577) (lf 136351119769646) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 1022418281220735008) (lf 14832853197) (lf 14832853197)) (node (lf 1153061709118619838) (lf 6493974567954688507918) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 34636696838159) (lf 136347495743495) (lf 1153018272636338212) (lf 34636696838159)) (node (lf 55530505183301) (lf 138552156323916) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227497) (lf 124807186989116) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162407) (lf 747682203089190932) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3408231) (lf 693636811356061718) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1144052852273938460) (lf 101161378644024) (lf 12550791339)) (node (lf 52232238784583) (lf 1135024762163871830) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718383) (lf 7969669056758351577100) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 117656804573214) (lf 7231844337501482516506) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 1080989262411497502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076770979996205891734) (lf 124806381305876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643491687329514818043960) (lf 891789698342109196) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85232590957989897477251090) (lf 1089638) (lf 792721500716531744) (lf 85232590957989897477251090)) (node (lf 105016045559979) (lf 13825065014) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364353055) (lf 1022418281489170468) (lf 69825364353055) (lf 69825364353055)) (node (lf 3260675) (lf 8117315068041846112270) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 837764092583575580) (lf 1153022670817132582) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 125358956118106) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117024664621220008) (lf 140752723673156) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3473719) (lf 891800691847462932) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 96762392346644) (lf 286731)) (node (lf 56628540203047) (lf 15301640220) (lf 8560118009296671146032) (lf 56628540203047)) (node (lf 15638012103) (lf 139654889193596) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 140754334449752) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 3359091) (lf 8117315072439892623382) (lf 1812062219)) (node (lf 97318390292621) (lf 136347495350302) (lf 1153049060572987452) (lf 97318390292621)) (node (lf 62127843418129) (lf 1135039055815114854) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011597586608) (lf 6936696424625011425292) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12013756563) (lf 1135001673023848492) (lf 6936804518712649908250) (lf 12013756563)) (node (lf 1080961228892078224) (lf 136350985551916) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16711885001) (lf 1022424877619511318) (lf 16711885001) (lf 16711885001)) (node (lf 1007675) (lf 990869989521260558) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477269) (lf 1026932871938015237) (lf 855771896439357472) (lf 33537319477269)) (node (lf 139100906021037) (lf 113262180548666) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 1022418282294476848) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 855762000834707470) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 882809985133166612) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 981897974504865820) (lf 8117450194722365145136) (lf 7046766629)) (node (lf 13893197963) (lf 9298239989218691383372) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 639588119208902668) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 8117396137233185439766) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 16643981342) (lf 990899676470018116) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 1022425976460066828) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 1153012773467504652) (lf 1859795) (lf 1859795))) (node (node (lf 117657945956486) (lf 119855827861558) (lf 990876586591518746) (lf 117657945956486)) (node (lf 12349489316) (lf 918829986595913774) (lf 12349489316) (lf 12349489316)) (node (lf 1126020867820241098) (lf 124804905173018) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089087) (lf 8559964868217642598414) (lf 2089087) (lf 2089087))) (node (node (lf 18144022421519) (lf 1144031962157006934) (lf 972865486751203360) (lf 18144022421519)) (node (lf 139650796044462) (lf 9150566947541339553850) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798886) (lf 1022435875017654328) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490079) (lf 720658405899026452) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1630343) (lf 3539291) (lf 990910671452045332) (lf 1630343)) (node (lf 3154485291) (lf 1144034160575987740) (lf 140749300285488) (lf 3154485291)) (node (lf 130306960629957) (lf 1026933971584057422) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211023) (lf 76972122341388) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198713999) (lf 113258757996572) (lf 1044917583902015510) (lf 113811198713999)) (node (lf 105015240155279) (lf 1144027563506122782) (lf 17180639312) (lf 105015240155279)) (node (lf 52232641372183) (lf 1022425976594284558) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 8560136003903971360780) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458905) (lf 13691297868) (lf 738678306127511584) (lf 12416458905)) (node (lf 1405189058262794264) (lf 8043708253324154880046) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1810637) (lf 1130507970812559392) (lf 1810637) (lf 1810637)) (node (lf 17249067261) (lf 7231844330904412749838) (lf 17249067261) (lf 17249067261))) (node (node (lf 86441664369572614550798358) (lf 1144050653250650119) (lf 6789194543922755797030) (lf 86441664369572614550798358)) (node (lf 11953940561512800755716) (lf 13825261646) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108807456308923179341512744) (lf 140754334220348) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 855768595756695572) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3539303) (lf 1153006177068728342) (lf 1384583)) (node (lf 1417261) (lf 963864884028997662) (lf 855787288662622268) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 9298276023513268551766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 1153003977374351372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5436088337) (lf 136348502523934) (lf 720660609083113498) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 1135039055815114782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882121) (lf 124807320944660) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956299961) (lf 8117540246923703418892) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 102264984453258) (lf 16107217008) (lf 1153018272367902752) (lf 102264984453258)) (node (lf 105015911276715) (lf 16107044918) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832836769) (lf 124805576376356) (lf 14832836769) (lf 14832836769)) (node (lf 3547567) (lf 6789194530728616263694) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 1135001672419213340) (lf 7231979452087373643814) (lf 8338730055520019054755)) (node (lf 963880284776317062) (lf 138553095848026) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893003) (lf 1022438074980466758) (lf 893003) (lf 893003)) (node (lf 3359035) (lf 87967238717460) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 140749299908628) (lf 1138821)) (node (lf 783718705347707014) (lf 16912449564) (lf 846773492338098224) (lf 783718705347707014)) (node (lf 1663051) (lf 9371873843126332932172) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 127558583386206) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 3375481) (lf 6936768487716607623190) (lf 13624254603)) (node (lf 103915728511141) (lf 918836583665713182) (lf 972881979425620030) (lf 103915728511141)) (node (lf 12396716465226405969936) (lf 9372081028500401651824) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974931) (lf 7969714092754625363980) (lf 974931) (lf 974931))) (node (node (lf 10182728842672787832836) (lf 11678031918) (lf 846761397710192666) (lf 10182728842672787832836)) (node (lf 3959840787) (lf 9150503889449974857772) (lf 3959840787) (lf 3959840787)) (node (lf 52233044189211) (lf 1022438071759241238) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056379) (lf 5682272792713718054926) (lf 2056379) (lf 2056379))) (node (node (lf 51131384602653) (lf 1080976068271767559) (lf 8117450185926272122912) (lf 51131384602653)) (node (lf 34638576148527) (lf 12483084346) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598382910851810972958756) (lf 1022424879364341808) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227925) (lf 891790797853736974) (lf 3227925) (lf 3227925)))) (node (node (node (lf 565253) (lf 3490135) (lf 1044939574134423572) (lf 565253)) (node (lf 11342766245) (lf 1117005965339246620) (lf 8560181059691454447664) (lf 11342766245)) (node (lf 1679437) (lf 9372081008709192351820) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 720652908340871180) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552835723) (lf 3408255) (lf 7010609507207108591638) (lf 112711552835723)) (node (lf 1433647) (lf 963882476215304222) (lf 140750776565830) (lf 1433647)) (node (lf 14832836805) (lf 124803965763596) (lf 14832836805) (lf 14832836805)) (node (lf 8389599349) (lf 7231916387398939181068) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 131950321729590) (lf 972862188216320026) (lf 2214797335)) (node (lf 34638441930791) (lf 102266258800686) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020317460381850) (lf 124804905287706) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544365527102) (lf 6936669404126758780942) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 52229017165839) (lf 1135026961791287386) (lf 1044923081460269088) (lf 52229017165839)) (node (lf 4765294659) (lf 9298239979323086733370) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 882808887701962812) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244321) (lf 891795194289242132) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335879) (lf 3318163) (lf 140752253059092) (lf 335879)) (node (lf 3959808043) (lf 1135032458745249820) (lf 846777891324133432) (lf 3959808043)) (node (lf 1062970472097464516) (lf 9298239990318203011150) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449927727) (lf 5903633720499123699724) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 136347495137287) (lf 1044917583902130198) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 1117010363385823262) (lf 1153049062720471132) (lf 105015105904783)) (node (lf 135804250415303) (lf 1044959917650018318) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 8117423153333391573004) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 14362386518) (lf 6936723457217891975200) (lf 1269787)) (node (lf 1531963) (lf 9298140893534214635566) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 1022435873407041568) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224751857) (lf 8117288046444081840142) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1318945) (lf 113254932398108) (lf 8560081975002093977638) (lf 1318945)) (node (lf 15369609413) (lf 139651802185806) (lf 15369609413) (lf 15369609413)) (node (lf 132506789388457) (lf 1044959920871243838) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359023) (lf 84668703784980) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384581) (lf 3342697) (lf 7010483406417541988374) (lf 1384581)) (node (lf 26941055082509) (lf 11677319198) (lf 891816085681651772) (lf 26941055082509)) (node (lf 130855776895174) (lf 1080983764853375066) (lf 130855776895174) (lf 130855776895174)) (node (lf 141303419363561) (lf 6789095450437302304780) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11879456911) (lf 783720902088310828) (lf 8117306067439661121562) (lf 11879456911)) (node (lf 97318524526761) (lf 1144052852273938462) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691900403601495359512) (lf 124809065988116) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185273) (lf 8560280119092047478796) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 981886983751221386) (lf 16643981319) (lf 828750298675085344) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 981896874993221686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14765719712) (lf 1022413883576811558) (lf 14765719712) (lf 14765719712)) (node (lf 3227913) (lf 792711606051405838) (lf 3227913) (lf 3227913))) (node (node (lf 10773348921001831055364) (lf 442396) (lf 1153025969352065062) (lf 10773348921001831055364)) (node (lf 4899528773) (lf 136354743648356) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 140752723689542) (lf 909355) (lf 909355)) (node (lf 3506491) (lf 855774093314916372) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 846767993437601812) (lf 155653)) (node (lf 15369281699) (lf 12482723868) (lf 140748629196838) (lf 15369281699)) (node (lf 5973286981) (lf 16912449638) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 127558583386192) (lf 1958125) (lf 1958125))) (node (node (lf 1384601) (lf 3285391) (lf 720658410059857942) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 1080959575597105182) (lf 972880879913992252) (lf 90671650296583557193433100)) (node (lf 1071970524325265550) (lf 9372063002007264231514) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419347121) (lf 8117261023746805940236) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1204243) (lf 918828887084204039) (lf 6789194537325686030362) (lf 1204243)) (node (lf 132503030833321) (lf 8043618180232095678508) (lf 132503030833321) (lf 132503030833321)) (node (lf 136903762043081) (lf 17181925396) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315055288) (lf 693632409685622798) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51129505521691) (lf 17046683653) (lf 8117414157129253093408) (lf 51129505521691)) (node (lf 33539064438813) (lf 119853613269046) (lf 33539064438813) (lf 33539064438813)) (node (lf 827491) (lf 1022425978204897318) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 828740402130911246) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3457359) (lf 855787287454646292) (lf 1204359)) (node (lf 1384489) (lf 1026932871938015260) (lf 1153024870511509552) (lf 1384489)) (node (lf 6107521035) (lf 9298140910026889052236) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 5534662810227242549260) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 3187075) (lf 792716004097916950) (lf 13624369291)) (node (lf 130304007577741) (lf 13690830878) (lf 891820483728162884) (lf 130304007577741)) (node (lf 1761491) (lf 1022405085738827788) (lf 1761491) (lf 1761491)) (node (lf 2056439) (lf 7010501415318493364236) (lf 2056439) (lf 2056439))) (node (node (lf 84022336846697872777953286) (lf 102263507337270) (lf 8117423161029972967450) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 8855419034664868462636) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 1022405086678351898) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050138345532) (lf 6936651389728249266190) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 85837127663781805736280076) (lf 1144027564110495822) (lf 8117459193125526880288) (lf 85837127663781805736280076)) (node (lf 69823216705567) (lf 8412634134196832010298) (lf 69823216705567) (lf 69823216705567)) (node (lf 130307497435301) (lf 1044959919931719728) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211543) (lf 972855591146553358) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3293529) (lf 990900775847247892) (lf 122887)) (node (lf 12416524453) (lf 1117010363385823260) (lf 140749300170800) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 9150548944137946316878) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 846753699786293260) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891648401540) (lf 125353386082309) (lf 855766398881218582) (lf 918828891648401540)) (node (lf 34637770711055) (lf 1144026463994478622) (lf 1153049061244076102) (lf 34637770711055)) (node (lf 14765719748) (lf 1022399588314824718) (lf 14765719748) (lf 14765719748)) (node (lf 8121147495) (lf 8117396131735627300876) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 12483338298) (lf 1044919782925385754) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 125356003328046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718491165) (lf 1022407286104293408) (lf 68725718491165) (lf 68725718491165)) (node (lf 140204310388927) (lf 8559982882616152113166) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 34636696870927) (lf 1135032459349426276) (lf 6936768495413189017636) (lf 34636696870927)) (node (lf 14161600707) (lf 125358016593996) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 990895278759051324) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 1044917583901540372) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3457381) (lf 6493947550754970746902) (lf 335897)) (node (lf 12550774955) (lf 1135039055815114780) (lf 891813886658396216) (lf 12550774955)) (node (lf 1062970472097415308) (lf 9298140915524447191126) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194319) (lf 7231799293808627335180) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731791) (lf 113258757996574) (lf 6789122479731647971354) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 1117012562409111582) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1108004270019068102) (lf 124805307432980) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872496543863466164312) (lf 882782499087351820) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738724379) (lf 15301910628) (lf 6936768493214165762080) (lf 50031738724379)) (node (lf 94905178115550791936065562) (lf 1116994970222805046) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364418639) (lf 140752723378208) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162371) (lf 8560027918612425900046) (lf 3162371) (lf 3162371))) (node (node (lf 1297054836638023696) (lf 136347495153692) (lf 8117396146029278461990) (lf 1297054836638023696)) (node (lf 98530627489893313900199942) (lf 136353804124246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621449384) (lf 1022438074846249028) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3244337) (lf 828750296124751892) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3293509) (lf 828759092217905172) (lf 286727)) (node (lf 8412490009117514285188) (lf 13825064988) (lf 828759093828583472) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 139654083887216) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 138003205570648) (lf 1941675) (lf 1941675))) (node (node (lf 1138699) (lf 3457393) (lf 6936723451720333836310) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 117653515976734) (lf 1153042463503122492) (lf 90673421238059478307602444)) (node (lf 62127843434569) (lf 9372026978707803340900) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587504) (lf 6125039685380314759180) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403111059) (lf 94564845453319) (lf 8117360110635189665818) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 119858310889516) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1777817) (lf 1022418280549646358) (lf 1777817) (lf 1777817)) (node (lf 1024123) (lf 855761998686879758) (lf 1024123) (lf 1024123))) (node (node (lf 33537051025421) (lf 927853682350473292) (lf 7231979448788838760480) (lf 33537051025421)) (node (lf 1423171021246398492) (lf 1144050653250650166) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1876195) (lf 1044959919260631078) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 846754801579950094) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3244369) (lf 103360401735700) (lf 1335443)) (node (lf 7046766631) (lf 1135019264605519900) (lf 8560145030894435418160) (lf 7046766631)) (node (lf 13758980235) (lf 1117004865827815500) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 7010402336126691033100) (lf 7315693645) (lf 7315693645))) (node (node (lf 24740957921293) (lf 3416479) (lf 7305739397988488773654) (lf 24740957921293)) (node (lf 130304812884109) (lf 15301640222) (lf 1044942872669454404) (lf 130304812884109)) (node (lf 14698602707) (lf 1022420478901846028) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 6936723446222775697420) (lf 2056419) (lf 2056419))) (node (node (lf 83573018345606) (lf 117656670355510) (lf 8560172040397571784730) (lf 83573018345606)) (node (lf 12685090981) (lf 8855464070661142249516) (lf 12685090981) (lf 12685090981)) (node (lf 121510733439131) (lf 1130507970409906202) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606910140) (lf 7969669057857863204878) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 18144022454287) (lf 1117010364258517078) (lf 87967239110688) (lf 18144022454287)) (node (lf 69823216607263) (lf 8043708259921224646714) (lf 69823216607263) (lf 69823216607263)) (node (lf 1062975421309026468) (lf 1022424879901212728) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490077) (lf 140747018584078) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1171591) (lf 3440987) (lf 6308888596) (lf 1171591)) (node (lf 15637881001) (lf 1080983764853276700) (lf 990888681353740336) (lf 15637881001)) (node (lf 121509793849541) (lf 9150566958536455831630) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 76971182817292) (lf 1957999) (lf 1957999))) (node (node (lf 81604190059559036492267526) (lf 1089564) (lf 1153029266813255702) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 1080977167783411742) (lf 1044956066809086032) (lf 97318524510351)) (node (lf 52232775720983) (lf 846754801915494414) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 7969840193544191967244) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 1080966174076698682) (lf 6493992592248802672672) (lf 10805780631)) (node (lf 66524279136297) (lf 138550143057966) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 846764697520144416) (lf 16980353243) (lf 16980353243)) (node (lf 1153061709118554302) (lf 6789122473134578204686) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 52228882882575) (lf 138547391594598) (lf 846766896207855652) (lf 52228882882575)) (node (lf 11953832472922519257092) (lf 139651667968076) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500738601) (lf 1044938474623098940) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211559) (lf 792718200033984532) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1106053) (lf 3424615) (lf 8117261029244364079126) (lf 1106053)) (node (lf 11745452171) (lf 837764092583575582) (lf 972878680890736696) (lf 11745452171)) (node (lf 44535523106831) (lf 1144031961552830550) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 8117243009348296425484) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473613) (lf 119855693643806) (lf 720660608143589402) (lf 3288473613)) (node (lf 1450033) (lf 1117018059967332382) (lf 1450033) (lf 1450033)) (node (lf 1108004270018969750) (lf 124806918242324) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496543862660726840) (lf 990868890010124300) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85232590957989897477251082) (lf 835591) (lf 8117360113933724549152) (lf 85232590957989897477251082)) (node (lf 105016045559963) (lf 14362001462) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913288357382577569822) (lf 846766896543399972) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293443) (lf 747675609777618958) (lf 3293443) (lf 3293443))) (node (node (lf 11208532131) (lf 11543085084) (lf 7010609516003201613862) (lf 11208532131)) (node (lf 118211393151171) (lf 14630568026) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052578913616040) (lf 140754334285892) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522871) (lf 87966299193364) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 990888681219162132) (lf 548875)) (node (lf 88858040197222780681601030) (lf 835612) (lf 1153022671488221232) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 7896134317226884448332) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 124809334472796) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3391859) (lf 747680007824130070) (lf 9597722763)) (node (lf 103915460059301) (lf 138546787041310) (lf 891817186132803646) (lf 103915460059301)) (node (lf 12396576851988690042896) (lf 1144046255204073574) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974965) (lf 7010483400919983849484) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 1144008871808172039) (lf 8117396139432208695322) (lf 14161240211)) (node (lf 1466419) (lf 138550008840236) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 1022425977131155478) (lf 16711884953) (lf 16711884953)) (node (lf 2072827) (lf 78071633969166) (lf 2072827) (lf 2072827))) (node (node (lf 51129505521685) (lf 1026932874152804428) (lf 8560145022098342395936) (lf 51129505521685)) (node (lf 16980091053) (lf 117660227125306) (lf 16980091053) (lf 16980091053)) (node (lf 57731139018789) (lf 846773493613166640) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326223) (lf 1153025967741452302) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106501) (lf 3359063) (lf 104458973855764) (lf 106501)) (node (lf 3825606697) (lf 1026933971449659420) (lf 8560172052492199690288) (lf 3825606697)) (node (lf 14698504387) (lf 9372026965513663807564) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 1152999579327774732) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 828744801116946454) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 16912449566) (lf 990900775847329862) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 124803965648908) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 6789194529629104635916) (lf 1859763) (lf 1859763))) (node (node (lf 117657878806662) (lf 125353251864630) (lf 84668704227354) (lf 117657878806662)) (node (lf 12617924772) (lf 927837185984872494) (lf 12617924772) (lf 12617924772)) (node (lf 1126020867820241050) (lf 1022435873004388378) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 14093884496544902529118) (lf 1153003977508569102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 34636831121431) (lf 1026940570734198874) (lf 990879885260718112) (lf 34636831121431)) (node (lf 17047216314) (lf 9371927876426256826426) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563297027211302) (lf 1044959920468590648) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522847) (lf 828744798566531092) (lf 3522847) (lf 3522847)))) (node (node (node (lf 57349) (lf 3342685) (lf 118753564753940) (lf 57349)) (node (lf 3020251171) (lf 125351171489820) (lf 1153049059767681072) (lf 3020251171)) (node (lf 121509793800333) (lf 9371972923417646891086) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 1044912086343385100) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198697611) (lf 119855693643804) (lf 140747555340310) (lf 113811198697611)) (node (lf 131404458762415) (lf 981902372551442462) (lf 140753058463824) (lf 131404458762415)) (node (lf 103367511432038939215151174) (lf 124804099866638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1153024868095590412) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942553) (lf 13825064965) (lf 8560027928508030550048) (lf 14563942553)) (node (lf 16711622825) (lf 8855364992568851546158) (lf 16711622825) (lf 16711622825)) (node (lf 2072797) (lf 1022424878290599968) (lf 2072797) (lf 2072797)) (node (lf 141304358969585) (lf 7305631307199385174030) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 86441664369572614550798350) (lf 3624124444) (lf 6936768496512700645414) (lf 86441664369572614550798350)) (node (lf 13758931139) (lf 131955220676686) (lf 13758931139) (lf 13758931139)) (node (lf 108807751456828358694338600) (lf 1022424880303865918) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375405) (lf 84667764260884) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646727) (lf 3178857) (lf 6493974572352735019030) (lf 1646727)) (node (lf 26941055131685) (lf 981879282806915102) (lf 855787289602146364) (lf 26941055131685)) (node (lf 100949364644899552838074382) (lf 9372062999808240975958) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 5903651734897633214476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 138546786844677) (lf 8560009910810986151962) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 1144046255204073502) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882073) (lf 124807723646996) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456473) (lf 972854491634925580) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119857170497674) (lf 16107233392) (lf 828750297735561248) (lf 119857170497674)) (node (lf 105015911276699) (lf 16643981366) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248788641) (lf 1044959919126413348) (lf 17248788641) (lf 17248788641)) (node (lf 3383707) (lf 6936768483318561112078) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 11677319196) (lf 855775194034716710) (lf 1351717)) (node (lf 963883583378350214) (lf 139652607492186) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 892971) (lf 124807858077766) (lf 892971) (lf 892971)) (node (lf 3391803) (lf 1044923081459761172) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 972878680487821332) (lf 1204357)) (node (lf 783718705347707014) (lf 17046683676) (lf 7969840213335401267248) (lf 783718705347707014)) (node (lf 5302231115) (lf 8855401037858544992332) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 17181728862) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 3408249) (lf 7010555464011580047382) (lf 10403045515)) (node (lf 97318390243469) (lf 963872580610506782) (lf 990896377935134782) (lf 97318390243469)) (node (lf 1728595) (lf 9372081032898448162936) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 8117288045344570212364) (lf 974899) (lf 974899))) (node (node (lf 1243006692703223812) (lf 963865986695086126) (lf 7969840201240773361690) (lf 1243006692703223812)) (node (lf 1532083) (lf 9298077842039919706156) (lf 1532083) (lf 1532083)) (node (lf 51133398212635) (lf 124804636852246) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 5903633721598635327502) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1117004866700378188) (lf 882793494203629600) (lf 33537050976269)) (node (lf 34638576148511) (lf 131953878499386) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076771388835266596) (lf 1022425978875985968) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 1153030365788028942) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3178841) (lf 140750239547412) (lf 1155205)) (node (lf 11879653543) (lf 1135020364117164060) (lf 1153030368069730352) (lf 11879653543)) (node (lf 51132727140421) (lf 8043744299713359953998) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177901) (lf 738667307118788620) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552868493) (lf 3441023) (lf 846759199626461206) (lf 112711552868493)) (node (lf 34637904994347) (lf 981896874993221662) (lf 972886377472131142) (lf 34637904994347)) (node (lf 120960776290500) (lf 1044959917515800588) (lf 120960776290500) (lf 120960776290500)) (node (lf 8121131109) (lf 792710505600253964) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 136347495350279) (lf 1153040262198132762) (lf 3825410071)) (node (lf 34638441930775) (lf 112161863598126) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810525) (lf 137999044821018) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 7010456380421731205134) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52231030448159) (lf 125353386098788) (lf 140748226543648) (lf 52231030448159)) (node (lf 5570601027) (lf 9372026955618059157562) (lf 5570601027) (lf 5570601027)) (node (lf 57731273498665) (lf 1022424880169648188) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277089) (lf 82468740972564) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598023) (lf 3514795) (lf 127550328913940) (lf 598023)) (node (lf 3959775267) (lf 1144039658134208540) (lf 1153024871048380472) (lf 3959775267)) (node (lf 990904631520952460) (lf 9372062995410194464846) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735119) (lf 6124994649384040972300) (lf 8523735119) (lf 8523735119))) (node (node (lf 927837190414786694) (lf 245765) (lf 140747555454998) (lf 927837190414786694)) (node (lf 105015105872015) (lf 1135024762163740702) (lf 140753058463838) (lf 105015105872015)) (node (lf 119311441649815) (lf 140752723230734) (lf 119311441649815) (lf 119311441649815)) (node (lf 139654621749462) (lf 855760901323079692) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 17044376608787) (lf 14630469637) (lf 747685504442744864) (lf 17044376608787)) (node (lf 33539064422427) (lf 1144009971320274990) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909938719) (lf 1022438072430329888) (lf 52232909938719) (lf 52232909938719)) (node (lf 17249050873) (lf 720654012013346830) (lf 17249050873) (lf 17249050873))) (node (node (lf 10625473221738958618640) (lf 117653515780124) (lf 1153018272770555942) (lf 10625473221738958618640)) (node (lf 8412634141899923931268) (lf 119861129461846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 140754334236734) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457327) (lf 1044919782924828692) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646725) (lf 3359083) (lf 7305631311597431685142) (lf 1646725)) (node (lf 33538393350157) (lf 918829986595848222) (lf 1153030368875036732) (lf 33538393350157)) (node (lf 113813011087502) (lf 1117012562409209946) (lf 113813011087502) (lf 113813011087502)) (node (lf 132507192074417) (lf 6936669403027247153164) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715085) (lf 837764097616855084) (lf 8117315074638915878938) (lf 10805715085)) (node (lf 97318524526737) (lf 95669054717996) (lf 97318524526737) (lf 97318524526737)) (node (lf 1549304248486395928) (lf 124809334456340) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 141303956054201) (lf 1153042460281896972) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 981886983751221386) (lf 16644104312) (lf 8560118000500578123808) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 1135019264605519926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752254075040) (lf 1022418281623388198) (lf 140752254075040) (lf 140752254075040)) (node (lf 3260681) (lf 8560081961807954444302) (lf 3260681) (lf 3260681))) (node (node (lf 10773348923201055662084) (lf 117653515976732) (lf 882796792738512934) (lf 10773348923201055662084)) (node (lf 5436416071) (lf 138553766936676) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 140754334302278) (lf 811083) (lf 811083)) (node (lf 3522875) (lf 90165322481684) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 91265773649940) (lf 548869)) (node (lf 11611218085) (lf 1135009369000722460) (lf 6936804530807277813808) (lf 11611218085)) (node (lf 7047028805) (lf 17046683750) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 17181728848) (lf 1941731) (lf 1941731))) (node (node (lf 1646745) (lf 3375473) (lf 8560009908611962896406) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 442398) (lf 1153040264479834172) (lf 90673421238059478307651620)) (node (lf 44535523156041) (lf 9372081016405773746266) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419314353) (lf 693631314737446924) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1543675923) (lf 963864887183458348) (lf 6936768489915630878746) (lf 1543675923)) (node (lf 132503030833297) (lf 112161729380396) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762043033) (lf 1022401787874983958) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531562716496056) (lf 720654007852498958) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15944730714125) (lf 17046741118) (lf 846764697184600096) (lf 15944730714125)) (node (lf 68723570860077) (lf 1135026961187029046) (lf 68723570860077) (lf 68723570860077)) (node (lf 843875) (lf 124805710479398) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 828740403070435342) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3490127) (lf 103359462211604) (lf 1204363)) (node (lf 2751782949) (lf 112157031759900) (lf 855780691592855600) (lf 2751782949)) (node (lf 13893214411) (lf 9371927886321861476428) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 5903597691702104670220) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 8560081966206000955414) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 13825064990) (lf 8560181070686570725444) (lf 103915460010125)) (node (lf 1794259) (lf 1022408384273760268) (lf 1794259) (lf 1794259)) (node (lf 2023651) (lf 738667311011233804) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 1089590) (lf 855768597904474138) (lf 84023517438318590189256710)) (node (lf 12685090995) (lf 9150566939844758159404) (lf 12685090995) (lf 12685090995)) (node (lf 104576584825608357357895706) (lf 1130491477735243802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 7010438366023221690382) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663780156267462668) (lf 981902375437156438) (lf 891800693458386976) (lf 85837127663780156267462668)) (node (lf 34638307647519) (lf 8855355991966666555450) (lf 34638307647519) (lf 34638307647519)) (node (lf 1062977070778040516) (lf 140752723509296) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227927) (lf 1153040261392826382) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3342681) (lf 108857959956500) (lf 188423)) (node (lf 15637749925) (lf 1135024762163740700) (lf 8117540266714912718896) (lf 15637749925)) (node (lf 100344827885064449117683724) (lf 9298122896727891165262) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484269) (lf 855760899175251980) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 9060532229) (lf 8560145016600784257046) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 963883575726948382) (lf 118753564754000) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 1022401787338113038) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 828739303558807564) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475609) (lf 12482723847) (lf 140747823890458) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 11677777966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567303803656044572) (lf 1022408385615937568) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 1153061709118619886) (lf 1153006176531857422) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 52228882915343) (lf 131948912361479) (lf 7010555471708161441828) (lf 52228882915343)) (node (lf 14161633475) (lf 131955086458956) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 1022438074309378108) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 140747554865172) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3506533) (lf 7010456384819777716246) (lf 598041)) (node (lf 11611234443) (lf 1135043453861691420) (lf 7969885253729721565240) (lf 11611234443)) (node (lf 1695823) (lf 9371927891819419615318) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 7305586270103599759372) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473615) (lf 117653515780101) (lf 6936696432321592819738) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 1135026961187029022) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 972895731106496662) (lf 124805575901204) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496543863466164280) (lf 8560172032700990390284) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 50031738740763) (lf 15301927012) (lf 7010555469509138186272) (lf 50031738740763)) (node (lf 94905178124557991190806554) (lf 1135009369000722486) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232641437727) (lf 140754333990944) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195139) (lf 7010510423617259749390) (lf 3195139) (lf 3195139))) (node (node (lf 1297054836503805968) (lf 138546786844700) (lf 828753597209968678) (lf 1297054836503805968)) (node (lf 98531217785703672605851654) (lf 138552827412566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992018976014504) (lf 124807723860036) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3309873) (lf 846764694902669332) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 846773490995822612) (lf 548871)) (node (lf 1368103) (lf 14362001436) (lf 8117396151526836600880) (lf 1368103)) (node (lf 13490512069) (lf 138555109113976) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 1044959922616074328) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 3482023) (lf 7305658333195195957270) (lf 1006739467)) (node (lf 97318390292645) (lf 119852807667742) (lf 1044938474623057980) (lf 97318390292645)) (node (lf 62127843434513) (lf 9372063007504822370404) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837104) (lf 6493974566855176880140) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013723795) (lf 1080958476085460999) (lf 792718203121172506) (lf 12013723795)) (node (lf 1080961229026328720) (lf 125355869110316) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711885001) (lf 846759199962005526) (lf 16711885001) (lf 16711885001)) (node (lf 1040507) (lf 882783596853755918) (lf 1040507) (lf 1040507))) (node (node (lf 51129237069837) (lf 963882479369502796) (lf 855771895499833376) (lf 51129237069837)) (node (lf 12685107373) (lf 1144052852273938486) (lf 12685107373) (lf 12685107373)) (node (lf 1859779) (lf 140752723427366) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 1153024868229808142) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3260753) (lf 1044938474622779412) (lf 1597587)) (node (lf 3288670245) (lf 1144026463994478620) (lf 1153025970023153712) (lf 3288670245)) (node (lf 13893198019) (lf 1135019264605732940) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 639588118269378572) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 3441021) (lf 828744800177422358) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 835614) (lf 972885277960503364) (lf 6936768500368374268044)) (node (lf 14430134467) (lf 1022421578413490188) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 8117315066942334484492) (lf 2056403) (lf 2056403))) (node (node (lf 963853893275631750) (lf 117656804573238) (lf 8117459189826991996954) (lf 963853893275631750)) (node (lf 103366442500260) (lf 1080958476085936172) (lf 103366442500260) (lf 103366442500260)) (node (lf 121510733373595) (lf 1022424877887946778) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606779068) (lf 8117243010447808053262) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 34636831121435) (lf 1135024762768031830) (lf 1044923081460154400) (lf 34636831121435)) (node (lf 140200551866543) (lf 8855364999165921312826) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 1022425979412856888) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522845) (lf 1153049057485979662) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3473755) (lf 127550328799252) (lf 1237127)) (node (lf 8560118009301034123428) (lf 1117012562409111580) (lf 1153042462697816112) (lf 8560118009301034123428)) (node (lf 112713566560397) (lf 9298140911126400680014) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 972854491231715340) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370651179753903570950) (lf 229383) (lf 891795195900248086) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 1117005965339246622) (lf 140752253059152) (lf 105015240155303)) (node (lf 65426915254343) (lf 1130507969604599822) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523800631) (lf 8117414146134136815628) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393367) (lf 1116994970222804999) (lf 6789140497428692369440) (lf 12416393367)) (node (lf 66524279136281) (lf 139649654702126) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853197) (lf 1022420480244023328) (lf 14832853197) (lf 14832853197)) (node (lf 1148555360443678910) (lf 6936696425724523053070) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 52231030431767) (lf 139647037456486) (lf 1153024869706203172) (lf 52231030431767)) (node (lf 97926681079912863791333380) (lf 117661569302606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 1044959920737026108) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 828746997589819412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187975) (lf 3457383) (lf 693636812295585814) (lf 1187975)) (node (lf 12550758563) (lf 11543085086) (lf 990893079400251448) (lf 12550758563)) (node (lf 52232238784527) (lf 9298239994716249522262) (lf 52232238784527) (lf 52232238784527)) (node (lf 1974385) (lf 675616916227932172) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 125353386082334) (lf 7969714100451206758426) (lf 5435957261)) (node (lf 62125695688749) (lf 131948912361502) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108003719927611542) (lf 103360737280020) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956300009) (lf 76972122832908) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 120409073868947) (lf 1106022) (lf 792721501656055840) (lf 120409073868947)) (node (lf 103916399648923) (lf 14630469686) (lf 103916399648923) (lf 103916399648923)) (node (lf 12913288357382309134366) (lf 1022424878559035428) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3416479) (lf 8560036925811680657422) (lf 3416479) (lf 3416479))) (node (node (lf 11476983971) (lf 927836086473162780) (lf 846767994779959334) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 131956025983066) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 124807857963078) (lf 909421) (lf 909421)) (node (lf 3227961) (lf 972865486348091412) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 96763331870740) (lf 286739)) (node (lf 88859811084653856798556166) (lf 16107044892) (lf 7231970450385677025328) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 8043708269816829296716) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 138003474006108) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 3424627) (lf 1153012774138593302) (lf 10403029131)) (node (lf 95119232770189) (lf 139646432886814) (lf 990896377800818750) (lf 95119232770189)) (node (lf 101553901283135817486237712) (lf 1144050653250650214) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958547) (lf 7305631306099873546252) (lf 958547) (lf 958547))) (node (node (lf 945853788618670227) (lf 95666437537838) (lf 828747000140202010) (lf 945853788618670227)) (node (lf 3959873587) (lf 139649520484396) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 124804636737558) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 1044913185855012878) (lf 2089211) (lf 2089211))) (node (node (lf 33537319477261) (lf 1026932871938015239) (lf 1153025968949411872) (lf 33537319477261)) (node (lf 138551150198956) (lf 119859250413626) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280644) (lf 1022420481317765168) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178773) (lf 1153029266276384782) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3424599) (lf 990896377800671252) (lf 172037)) (node (lf 7046832169) (lf 113256543404060) (lf 1153029268558086192) (lf 7046832169)) (node (lf 14698504331) (lf 9298276018015710412876) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 675616911396077580) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017453136196747268) (lf 3359103) (lf 8560117995003019984918) (lf 81000834017453136196747268)) (node (lf 8707709974640019669132) (lf 17046683678) (lf 108857960038470) (lf 8707709974640019669132)) (node (lf 14564352197) (lf 1022435872064864268) (lf 14564352197) (lf 14564352197)) (node (lf 1728691) (lf 6936768482219049484300) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 8926314550) (lf 140747823775770) (lf 1253401)) (node (lf 12617973924) (lf 95664357163054) (lf 12617973924) (lf 12617973924)) (node (lf 1126020867820175514) (lf 1022438072027676698) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 14093884496544902529086) (lf 5903651735997144842254) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 52229017165847) (lf 1080983766262743130) (lf 8560280130087163756576) (lf 52229017165847)) (node (lf 139650796044462) (lf 8855464078357723643962) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 140754334187576) (lf 1908841) (lf 1908841)) (node (lf 3178785) (lf 846759197344448532) (lf 3178785) (lf 3178785)))) (node (node (node (lf 139271) (lf 3162463) (lf 120952588042260) (lf 139271)) (node (lf 3959791659) (lf 1080989262411497500) (lf 7010609525898806263864) (lf 3959791659)) (node (lf 130305886822541) (lf 1135020364117360718) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 140746883760140) (lf 8523735143) (lf 8523735143))) (node (node (lf 783705509597364358) (lf 131948911755271) (lf 972859989193064470) (lf 783705509597364358)) (node (lf 131403519221903) (lf 117654589980702) (lf 990910671586295896) (lf 131403519221903)) (node (lf 103367511432038939215151126) (lf 1022435872199081998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114800375) (lf 7231979437793722482700) (lf 17114800375) (lf 17114800375))) (node (node (lf 14564139161) (lf 13825515598) (lf 6494001599448057430048) (lf 14564139161)) (node (lf 16711622809) (lf 8043744282121173909550) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 1022425977802244128) (lf 16980353229) (lf 16980353229)) (node (lf 17249067257) (lf 720654011073822734) (lf 17249067257) (lf 17249067257))) (node (node (lf 86441664369572614550765582) (lf 245788) (lf 8117360117232259432486) (lf 86441664369572614550765582)) (node (lf 15369543875) (lf 136353267253326) (lf 15369543875) (lf 15369543875)) (node (lf 108807751488355205487591464) (lf 1130524465500487742) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457325) (lf 972862187813158932) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3260777) (lf 6789122477532624715798) (lf 1187973)) (node (lf 33538124898317) (lf 1080958476085461022) (lf 1153025970828460092) (lf 33538124898317)) (node (lf 113813078204559) (lf 9372081014206750490710) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 6125012663782550487052) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 139646903238686) (lf 1153009475872096282) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 1135043453861691422) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1549287205854838808) (lf 124807857881108) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 136905775456441) (lf 1153040261258608652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 119859250946194) (lf 16643981317) (lf 7969822190140798730272) (lf 119859250946194)) (node (lf 105015911211163) (lf 16912449590) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248755873) (lf 140752723410980) (lf 17248755873) (lf 17248755873)) (node (lf 3178761) (lf 792711605111881742) (lf 3178761) (lf 3178761))) (node (node (lf 55528357437477) (lf 927837185984806940) (lf 8117423167627042734118) (lf 55528357437477)) (node (lf 963883583311200390) (lf 15301656676) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 909411) (lf 138001997611078) (lf 909411) (lf 909411)) (node (lf 3440955) (lf 140748226035732) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 990893079265738772) (lf 1335429)) (node (lf 92370185240710) (lf 927853678659469340) (lf 8117414165925346115632) (lf 92370185240710)) (node (lf 6107537483) (lf 9298122895628379537484) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 17181925470) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 3424633) (lf 7231916392896497319958) (lf 11476787339)) (node (lf 130304007577765) (lf 1080966172666970142) (lf 8560280146579838173246) (lf 130304007577765)) (node (lf 6107619411) (lf 138001326563388) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 720652912501719052) (lf 811059) (lf 811059))) (node (node (lf 1243008891927830532) (lf 981880385204600878) (lf 8117414153830718210074) (lf 1243008891927830532)) (node (lf 1466531) (lf 9371864818334892130348) (lf 1466531) (lf 1466531)) (node (lf 52232909905947) (lf 137998776385558) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020088513050675347548) (lf 6124994650483552600078) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129237020685) (lf 1135019265209892940) (lf 8560172043696106668064) (lf 51129237020685)) (node (lf 69823216705591) (lf 136351925076026) (lf 69823216705591) (lf 69823216705591)) (node (lf 130307766132933) (lf 124806381568048) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293461) (lf 990869989521752078) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1351813) (lf 3211609) (lf 990899676335603732) (lf 1351813)) (node (lf 12416524455) (lf 1144027563506122780) (lf 990888681219424304) (lf 12416524455)) (node (lf 44535388872717) (lf 8412679181188222074958) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 747674506507747340) (lf 16980484325) (lf 16980484325))) (node (node (lf 774698310208405636) (lf 3473791) (lf 1153024868766679062) (lf 774698310208405636)) (node (lf 34637904994343) (lf 1080976068271767582) (lf 8560262136579375169606) (lf 34637904994343)) (node (lf 14765719762) (lf 140752723214348) (lf 14765719762) (lf 14765719762)) (node (lf 8389566565) (lf 8117360102938608271372) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893719) (lf 138547391594550) (lf 990876586725834778) (lf 5972893719)) (node (lf 31339772698647) (lf 113261375242286) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605901) (lf 1044959918455324698) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358953199) (lf 693632413309550606) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 17044242358287) (lf 1080989262411497479) (lf 1153049058693939232) (lf 17044242358287)) (node (lf 13356277955) (lf 9298276008120105762874) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 891816086956720188) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326241) (lf 972859988789870612) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204817) (lf 3375461) (lf 17180639252) (lf 204817)) (node (lf 3959775243) (lf 131948912361500) (lf 855785089639366712) (lf 3959775243)) (node (lf 1062962225558880396) (lf 9372081009808703979598) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 6493929530858903093260) (lf 8523735087) (lf 8523735087))) (node (node (lf 927837190347636870) (lf 1089566) (lf 1153049058022850582) (lf 927837190347636870)) (node (lf 131403384938639) (lf 1144031961552699422) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415255) (lf 140754333843470) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 8560145011103226118156) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 14630821978) (lf 747685505382268960) (lf 32437673631771)) (node (lf 94905178124558541550665770) (lf 9298239972726016966702) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451407) (lf 124805307940896) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249050865) (lf 8560009904213916385294) (lf 17249050865) (lf 17249050865))) (node (node (lf 10625473221738958618640) (lf 119852807471132) (lf 6936804525309719674918) (lf 10625473221738958618640)) (node (lf 1630279) (lf 125358687682646) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 1022425980218163268) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522863) (lf 140747823333396) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1253521) (lf 3391851) (lf 720658409120333846) (lf 1253521)) (node (lf 59926672416781) (lf 927837185984806942) (lf 103360401899580) (lf 59926672416781)) (node (lf 1071970524325265550) (lf 1144034160576086106) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419363505) (lf 7010456379322219577356) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879456909) (lf 11543085061) (lf 747682206847385626) (lf 11879456909)) (node (lf 132503030849709) (lf 7895990184446622285868) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777879) (lf 15234482196) (lf 1777879) (lf 1777879)) (node (lf 136904835801273) (lf 140746884366348) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888236565) (lf 16912449541) (lf 7010609512704666730528) (lf 18143888236565)) (node (lf 9224218816401005428890) (lf 963883575726948406) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17181671584) (lf 846767996055027750) (lf 17181671584) (lf 17181671584)) (node (lf 3293449) (lf 1153018271159943182) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552483) (lf 136347495350300) (lf 891803991993270310) (lf 95119098552483)) (node (lf 5973286983) (lf 139653278580836) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 124809065988176) (lf 811051) (lf 811051)) (node (lf 3277117) (lf 990882084149297172) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 1044926379994693652) (lf 90119)) (node (lf 125905692598437) (lf 1144016568389681180) (lf 7010591507102250238000) (lf 125905692598437)) (node (lf 5973352521) (lf 136355548954736) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 17181925456) (lf 2056429) (lf 2056429))) (node (node (lf 1646761) (lf 3408241) (lf 1153009475603660822) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 112155286749214) (lf 990895278423507004) (lf 90673421238059478307651596)) (node (lf 62127843434573) (lf 1117018059967348836) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153054011731837160) (lf 8559982881516640485388) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1812111379) (lf 981879285692973100) (lf 7231916395095520575514) (lf 1812111379)) (node (lf 797232803100295312) (lf 113261241024556) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777865) (lf 1130488178931875862) (lf 1777865) (lf 1777865)) (node (lf 1153058409375531192) (lf 792711602964168718) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 33537051025429) (lf 17046683655) (lf 8560136014899087638560) (lf 33537051025429)) (node (lf 68723570860061) (lf 136347495743542) (lf 68723570860061) (lf 68723570860061)) (node (lf 811075) (lf 1022435873809694758) (lf 811075) (lf 811075)) (node (lf 3293453) (lf 1153022669206519822) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3178833) (lf 972880879511109652) (lf 1335435)) (node (lf 3288670247) (lf 1080976068271767580) (lf 8117423173124600873008) (lf 3288670247)) (node (lf 13758980291) (lf 1026932872072429644) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 6124958620587021942796) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 3375485) (lf 1153018271696814102) (lf 1155085)) (node (lf 130304812884133) (lf 14362001438) (lf 972885277557784644) (lf 130304812884133)) (node (lf 1728707) (lf 1022418279878557708) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 1153011673955860492) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546404981246148614) (lf 112159112134710) (lf 1153025968546758682) (lf 84023517546404981246148614)) (node (lf 12416606373) (lf 9298140892434703007788) (lf 12416606373) (lf 12416606373)) (node (lf 104576584816600607743361050) (lf 1022418280818081818) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304224522429) (lf 7305586271203111387150) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736230924) (lf 981902372551442439) (lf 8560181050895361425440) (lf 85837127663781805736230924)) (node (lf 69823216672815) (lf 9150503897146556252218) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062977070778040484) (lf 140754334122032) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277079) (lf 990869989656068110) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3359067) (lf 1044943972181000212) (lf 319495)) (node (lf 12416589993) (lf 1144031961552699420) (lf 972874282844225584) (lf 12416589993)) (node (lf 100344827939109294114947084) (lf 9371909873022863589454) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 882782497342128140) (lf 15906480301) (lf 15906480301))) (node (node (lf 43432789811215) (lf 102263507337244) (lf 1153025968278323222) (lf 43432789811215)) (node (lf 91277957943849737030778894) (lf 981897974504865822) (lf 1044953867785797712) (lf 91277957943849737030778894)) (node (lf 48934106587207) (lf 1130488178395004942) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 7010609501709550452748) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 918836587491065914) (lf 1153049058291286042) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 131953073193006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810651) (lf 1022413883174158368) (lf 1810651) (lf 1810651)) (node (lf 9445881521099734106302) (lf 6125039686479826386958) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 52231030431771) (lf 136347495743493) (lf 792723700679311396) (lf 52231030431771)) (node (lf 1613893) (lf 136353133035596) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 103360737558588) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 720660604922314772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3359079) (lf 7305604289999667413014) (lf 598057)) (node (lf 11745452195) (lf 1144050653250650140) (lf 891813887597920312) (lf 11745452195)) (node (lf 44535523139655) (lf 9371972927815693402198) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718415) (lf 675616915288408076) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957263) (lf 117656670355486) (lf 7010483408616565243930) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 1144034160575987742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270019068054) (lf 124805710135316) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466033208) (lf 8117459182130410602508) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 85231410240267290920763402) (lf 835589) (lf 7231916398394055458848) (lf 85231410240267290920763402)) (node (lf 105016045559987) (lf 13690830902) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364418591) (lf 1022408385884373028) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227907) (lf 7305658328797149446158) (lf 3227907) (lf 3227907))) (node (node (lf 10805772432) (lf 139646432690204) (lf 8560118003799113007142) (lf 10805772432)) (node (lf 98531217821732469624815622) (lf 139652339056726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020815994978472) (lf 1044959921273897028) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3424567) (lf 855771894291628052) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 855780690384781332) (lf 155659)) (node (lf 56628540153895) (lf 14630469660) (lf 828759094768107568) (lf 56628540153895)) (node (lf 14564270279) (lf 139654620758136) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 140752723837016) (lf 2056431) (lf 2056431))) (node (node (lf 1812045835) (lf 3539313) (lf 747680006884605974) (lf 1812045835)) (node (lf 103915728511147) (lf 6845546526) (lf 140750105591868) (lf 103915728511147)) (node (lf 62127843418185) (lf 9372081021903331885156) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731804336) (lf 6789122472035066576908) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14161207443) (lf 1116987273641295879) (lf 1153018271965249562) (lf 14161207443)) (node (lf 1080961229026295952) (lf 131952938975276) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16711884953) (lf 1130507970141470742) (lf 16711884953) (lf 16711884953)) (node (lf 1007707) (lf 78070694445070) (lf 1007707) (lf 1007707))) (node (node (lf 18143888187405) (lf 981896877879017548) (lf 8117423164328507850784) (lf 18143888187405)) (node (lf 16980091067) (lf 112162668904506) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 140754334040102) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 8117423154432903200782) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3293521) (lf 140750105313300) (lf 1597603)) (node (lf 3825541157) (lf 963883575726948380) (lf 882802289357127728) (lf 3825541157)) (node (lf 14698537163) (lf 1144026463994691660) (lf 14698537163) (lf 14698537163)) (node (lf 8389501005) (lf 8117206980551277395980) (lf 8389501005) (lf 8389501005))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 7969822184643240591382) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 16107044894) (lf 8560262135479863541828) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 1022424876948422668) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 747674510265991180) (lf 2056371) (lf 2056371))) (node (node (lf 963853893275631750) (lf 119855693643830) (lf 891797394923503642) (lf 963853893275631750)) (node (lf 12617973938) (lf 11677384750) (lf 12617973938) (lf 12617973938)) (node (lf 120410684874907) (lf 1022425977399590938) (lf 120410684874907) (lf 120410684874907)) (node (lf 1139548160517701820) (lf 675618015739559950) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 52229017165851) (lf 1144031962022789206) (lf 140748226428960) (lf 52229017165851)) (node (lf 12819316910) (lf 8855401027962940342330) (lf 12819316910) (lf 12819316910)) (node (lf 108203214782563847118798918) (lf 124806918438968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473695) (lf 693636807732150292) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1368199) (lf 3490139) (lf 17180524564) (lf 1368199)) (node (lf 1400875) (lf 1135026961187029020) (lf 1044931877553291312) (lf 1400875)) (node (lf 121509793849485) (lf 9371927887421373104206) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523751535) (lf 990868890009632780) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723237347941498886) (lf 1105948) (lf 82469680971798) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 1135020364117164062) (lf 127550328914000) (lf 97318524477583)) (node (lf 48934106488855) (lf 1022424877082640398) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 846753702068322316) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 13690830853) (lf 7010501426313609642016) (lf 14563877015)) (node (lf 1405154423445192728) (lf 7896134300734210031662) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 16980353243) (lf 1022421579755667488) (lf 16980353243) (lf 16980353243)) (node (lf 141304359002353) (lf 7010483402019495477262) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 52231030431759) (lf 1135043454465704056) (lf 972867685774458916) (lf 52231030431759)) (node (lf 11953940559313576148996) (lf 119860592590926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642281) (lf 140750105632828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 846761396367736852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253511) (lf 3506535) (lf 8559982887014198624278) (lf 1253511)) (node (lf 12550758539) (lf 927836086473162782) (lf 140749837156408) (lf 12550758539)) (node (lf 52232104501263) (lf 9372026971011221946454) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856716849) (lf 8559964867118130970636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 9060532254) (lf 8117288053041151606810) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 138546787434526) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 124807186710548) (lf 1777753) (lf 1777753)) (node (lf 141303956299993) (lf 140746884251660) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 120409073868939) (lf 16107044869) (lf 8560081971703559094304) (lf 120409073868939)) (node (lf 103916399583387) (lf 15301640246) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248788697) (lf 1022438072698765348) (lf 17248788697) (lf 17248788697)) (node (lf 3514795) (lf 1153012773601722382) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 1080958476085461020) (lf 1153024869840420902) (lf 12013854883)) (node (lf 927851487757353094) (lf 136354072559706) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 893027) (lf 1022435875957178438) (lf 893027) (lf 893027)) (node (lf 3309881) (lf 990879885126008852) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 1044931877552914452) (lf 77978150488493595035746308)) (node (lf 96218610196643) (lf 16643981340) (lf 7305757426680649449520) (lf 96218610196643)) (node (lf 15638143177) (lf 9298086866831360507980) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 1044959922884509788) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 3252619) (lf 6789194535126662774806) (lf 11476770955)) (node (lf 103915460059277) (lf 12482723870) (lf 104459913527358) (lf 103915460059277)) (node (lf 12396716465226540187664) (lf 1144052852273938534) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958515) (lf 720652911562194956) (lf 958515) (lf 958515))) (node (node (lf 10182728842672787832836) (lf 837765197128482862) (lf 1153022670011826202) (lf 10182728842672787832836)) (node (lf 3959840803) (lf 8855355984270085161004) (lf 3959840803) (lf 3959840803)) (node (lf 52233044189267) (lf 1022435872735952918) (lf 52233044189267) (lf 52233044189267)) (node (lf 2056411) (lf 140747017977870) (lf 2056411) (lf 2056411))) (node (node (lf 51129505521677) (lf 1080976069681348684) (lf 882793493264105504) (lf 51129505521677)) (node (lf 1564735) (lf 125356808634426) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 1130506872374657072) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195157) (lf 8117459183229922230286) (lf 3195157) (lf 3195157)))) (node (node (node (lf 303109) (lf 3473751) (lf 104459913379860) (lf 303109)) (node (lf 7046897705) (lf 1080977167783411740) (lf 891809489551409200) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 9372062994310682837068) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980517101) (lf 693631310173995020) (lf 16980517101) (lf 16980517101))) (node (node (lf 81000834017453136398098436) (lf 3383707) (lf 1153022669743390742) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 927853678659469342) (lf 1044943972181082182) (lf 8707709976289488437388)) (node (lf 14832787653) (lf 1022438071088152588) (lf 14832787653) (lf 14832787653)) (node (lf 1126035161941164210) (lf 7010555458514021908492) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1677910037) (lf 9060532278) (lf 8117540254620284813338) (lf 1677910037)) (node (lf 31339772796967) (lf 1135002771930923054) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224362949183415074970) (lf 1130524463084568602) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902398014) (lf 6493947546356924235790) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 34636831121423) (lf 1117012563281772634) (lf 1153042461624074272) (lf 34636831121423)) (node (lf 17047216302) (lf 9298185936127558189114) (lf 17047216302) (lf 17047216302)) (node (lf 62129454243941) (lf 855787289937690684) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211553) (lf 855766396733407252) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204807) (lf 3277151) (lf 1044956066809085972) (lf 204807)) (node (lf 3020251147) (lf 1117018059967332380) (lf 846777890384609336) (lf 3020251147)) (node (lf 130306960629901) (lf 1144027563506319438) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927759) (lf 5682272791614206427148) (lf 7449927759) (lf 7449927759))) (node (node (lf 927820697673220230) (lf 136348368306204) (lf 990874387702579222) (lf 927820697673220230)) (node (lf 96218744414351) (lf 1080981565829988382) (lf 140751984640088) (lf 96218744414351)) (node (lf 103367511432038389123694614) (lf 78071970119694) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130775) (lf 855760900383555596) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878685320454294) (lf 14362001413) (lf 6789149504627947126816) (lf 972878685320454294)) (node (lf 136351858360472) (lf 8855419035764380090414) (lf 136351858360472) (lf 136351858360472)) (node (lf 52232909938767) (lf 124805307826208) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249067249) (lf 7969714093854136991758) (lf 17249067249) (lf 17249067249))) (node (node (lf 86441664369572064459407374) (lf 112155286552604) (lf 792724800190939174) (lf 86441664369572064459407374)) (node (lf 15369576645) (lf 138552290541646) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803301) (lf 138001460740158) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522861) (lf 990876586591076372) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253509) (lf 3309929) (lf 6936696430122569564182) (lf 1253509)) (node (lf 33538393350181) (lf 1144008871808172062) (lf 1153029269363392572) (lf 33538393350181)) (node (lf 131405532684431) (lf 9298185953719744233562) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992432) (lf 6493947545257412608012) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715087) (lf 139647037456414) (lf 6789140494130157486106) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 1144050653250650142) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12691900403601495359512) (lf 15234367508) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185305) (lf 990868890144440332) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 119859250946186) (lf 16644087928) (lf 8117396142730743578656) (lf 119859250946186)) (node (lf 9224227824150620029098) (lf 17046683702) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17181671640) (lf 140754334023716) (lf 17181671640) (lf 17181671640)) (node (lf 3211529) (lf 8117360104038119899150) (lf 3211529) (lf 3211529))) (node (node (lf 10773096719422698307588) (lf 1080959575597105180) (lf 855775194974240806) (lf 10773096719422698307588)) (node (lf 1646665) (lf 131956697071716) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 1044959921408114758) (lf 909387) (lf 909387)) (node (lf 3473723) (lf 828752495148040212) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 101161378447380) (lf 1597573)) (node (lf 95668787273862) (lf 963882476215304220) (lf 846773493277622320) (lf 95668787273862)) (node (lf 6107553867) (lf 8855419052257054507084) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 140753059471464) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3449251) (lf 792716003158392854) (lf 13624270987)) (node (lf 103915728511117) (lf 1116994970222805022) (lf 1044939574134685758) (lf 103915728511117)) (node (lf 6107586627) (lf 17181925475) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 8560009903114404757516) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 1026916381478387758) (lf 846761398649716762) (lf 1237015)) (node (lf 1466515) (lf 7896134299634698403884) (lf 1466515) (lf 1466515)) (node (lf 50033349713947) (lf 1044959918186889238) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675347516) (lf 6493929531958414721038) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 51131384569877) (lf 963883579015348302) (lf 1153029267484344352) (lf 51131384569877)) (node (lf 34638576082975) (lf 138550948364346) (lf 34638576082975) (lf 34638576082975)) (node (lf 130307766132901) (lf 1022438073504071728) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326229) (lf 78071634460686) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1613957) (lf 3227993) (lf 1044942872669356052) (lf 1613957)) (node (lf 15637749927) (lf 981902372551442460) (lf 96763332132912) (lf 15637749927)) (node (lf 51132727140365) (lf 963883576800755790) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 792710503452540940) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 3506559) (lf 855766397941694486) (lf 918813498284261508)) (node (lf 26941189316623) (lf 1117004865827602462) (lf 990900775981645894) (lf 26941189316623)) (node (lf 14497235140) (lf 140754333827084) (lf 14497235140) (lf 14497235140)) (node (lf 2023543) (lf 792710506539778060) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 139647037456438) (lf 8560280126788628873242) (lf 2214797333)) (node (lf 34638307680279) (lf 117659421818926) (lf 34638307680279) (lf 34638307680279)) (node (lf 51133398229021) (lf 140752723329050) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304358953151) (lf 8117261024846317568014) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 34636696870935) (lf 1117018059967332357) (lf 7010510435711887654948) (lf 34636696870935)) (node (lf 13624713411) (lf 117661435084876) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 103360737443900) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178789) (lf 990874387567788052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3391845) (lf 140753058463764) (lf 335889)) (node (lf 11745468587) (lf 136347495743516) (lf 8117423177522647384120) (lf 11745468587)) (node (lf 1062970472097464460) (lf 8855419057754612645974) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449731119) (lf 6936651388628737638412) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 245767) (lf 6125039693076896153626) (lf 1187857)) (node (lf 7010555477762724118670) (lf 119853613269022) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118211661586583) (lf 124804636262420) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 1153025967607234572) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50029859676187) (lf 14630469639) (lf 8560036935707285307424) (lf 50029859676187)) (node (lf 94905178124558541550665754) (lf 9372080992216517935150) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909873183) (lf 137999447474208) (lf 52232909873183) (lf 52232909873183)) (node (lf 17249018097) (lf 1153009475066789902) (lf 17249018097) (lf 17249018097))) (node (node (lf 1297054836638056472) (lf 125351036698652) (lf 7010591501604692099110) (lf 1297054836638056472)) (node (lf 56630151012419) (lf 14362132566) (lf 56630151012419) (lf 56630151012419)) (node (lf 136905372803241) (lf 124807723745348) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178801) (lf 747685501624123412) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384593) (lf 3457387) (lf 7969714098252183502870) (lf 1384593)) (node (lf 33538124849165) (lf 981880382318559262) (lf 1044938474622943292) (lf 33538124849165)) (node (lf 130855776895118) (lf 9298239996915272777818) (lf 130855776895118) (lf 130855776895118)) (node (lf 141303419347177) (lf 693631313797922828) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11879587985) (lf 11543814188) (lf 8560036932408750424090) (lf 11879587985)) (node (lf 132503030849705) (lf 11543167020) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711885015) (lf 127558583386132) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315186392) (lf 1153049057351761932) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 18143888236557) (lf 16912523388) (lf 846764696245076000) (lf 18143888236557)) (node (lf 9224227823600260169882) (lf 981902372551442486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17181638816) (lf 1022421580158320678) (lf 17181638816) (lf 17181638816)) (node (lf 3326217) (lf 7010591488410552565774) (lf 3326217) (lf 3326217))) (node (node (lf 11611185315) (lf 138546787041308) (lf 1153030367398641702) (lf 11611185315)) (node (lf 7047028807) (lf 16107044966) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 124809334456400) (lf 614443) (lf 614443)) (node (lf 3350935) (lf 1044925280483049492) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20aa384c6fd0bba092c2da870912ca2fd45f488b7114e1c8ca168355060a02225f4c71517fa1b2432a871717d21ab43518867116a16bca0583dd0ab2138c5ee543981da00cc20383db077a37ec0248d0302861dee034877b1106210427d5437997e381c30c845d1bd610f45e154359c0e186401f803b08ba37ac65f843d1325350630786868f87225c3e14bb782aa022252cc71718ee1c645db8a5902c635040bbc7170e3205d60bb802502e950ce28084e6a8631574622542f853e0e52a16cbfb0c622c32a15c6ab0d46175c380832b0b4d50a612a838506c1509e17e866505c91fee1b087fb0a51509611681f6a8471c5c333842f0e9a1a9c298542187860ef425d53b98e2a19a49dc47fb8ff62004428541f8e220e749e754078da6501aa0ec7170a9e1ca29bbc71326ed20d644f8834a5bb129496e482590b62092a0dc8010ff550663f49417911a21b29bcc711073a4de2a0ac711062a0e6c1ae4735916a1fc438687350d360d72a09d311114d50461f08df8a81f4e6c30e53818b0a4e02a06c27f1d6d502e36486550e65502607c80d6a80f04841a3540587c216ba9ced3cd2739500e2128458a8031054044454d885212942a68536a7ff1eec9fed36d00d11fb644b87eca7f709142f453f990861fbe42c87eea7ef127426a53df89fa4f7a9fac719075a1d2a9f9c6390d0d4f6632793d8a7e3193c39953ef8cca1a3243fc87f0c014fb63308744a7d7199417053e987c23e629d3c6d90e894dee38c86b506420c8c9d38538915312c4018476d8eda22a23b9c5410e1e22d445c87730eda229c424937b0be21c8a9c6c70f083a18bc9c653e78ee6229c38f53e584d218729f1c71904d20eb4334874d0d520dfa9f0c3d908b14f6638793cd27b24e729e2d3c510694f7e25184e6a7bb1ad425e53db8e3209a41d6866906ee1aa43a653d9908e1ccc3b98693114e1c729ebc8b7108d4e7638785250a4617dc9ce47398e1a1ce29eac71904de05bc1be53d38cc21d2a9e8c12121854f3e3668736a79b1c2c45a88b90ee61db445388490a4a148c2f886950e394f2e085817289d7042c099430d894e12a40184309861a01fc18444e589d61a9c27253c98cba1c3436683a70e694f1e331861ca78b227c45d53c3886210b401853c18e1a1c743ee93bf8e1a1b2432a8734a77b16142d953bb884a4e3a9dcc3ad0e8d4ede11f82390b4d4ed62c7821a90f71dcc43d8600909f180445388b710f51dbe3b7884ea767142c04453b18c5e14f49d7c55d0e1a4eb438e88a70ee6211c45a9302a75b157420f865b0e1a1a4c34a8733261a14829d5c8ab10914ea6051816d274f10cc01853a58856109c018530da61a21229d1c02d02e50f1605183c5022600c29d0c3910c8a0aba9cfd38311754e7634c8732a73716342c78030a7331b2c2b18732a72f22bc40dc88d10354e563138487083602b422353938cee22a44558886a7234b8c442538f8c8e4d2a9c6c8b90eda212445a8773114e14f438e86950a414e2e32793898e1a1cd281dc58b0c7a169a76fd1952076063c76f538784d20b929c2c58b0c824d2a3eed37311691dc63b887dca707227c435487d90fa18029c0c3e10b654dfe436888d106d4dbe39d936f05894df6300884d111a21fa9bdc70f0a82148434a8720a6f30c541ae47338e1a1cca9bbc5530e514dd64239373916e229a9b8c88d0fb54dbe3ed888d117904b606e80db004a01f4096536d91061dea9b5c3bd07dd4da6027823b059a086205ec03b053e02f29b3c79726cb22943db416b895614ca0b4c16b001e05a29b1c0e903b5059e003800902cd4d8618d8376a6bf199406180bd0c720264135861ca6bb1aa435a84e2a6b74d6c8b0823722dd4d6e119823522f54d66205840723594d5e208933ea6ab07ac1055353847608e4157534fa69e467420091aca6a335541fd8d56a69f10242029196a69b103422c534b8e32098c30e534982aa105c9a14001802600041e55149a292457c1129152a29308ac1189148a67f013c99f5347846a08c48a553458022000413b81f6a687013c11e8088a6830ebc33483b2a67f087401783f0a67b05440f3533b80a210440445339a37a19cc8d75337853e0c4299ac113094a05ca999c71907654cc699480bf0c8e0aba997c36b02e14cb607d81e6a6571be43428357010a17a2994c03b01791f0645287c0a64f08e402781eb04394c961669320a647013c11e821d003a0222990c04f0476087a407c8a3101d4c7e38587f10ff21dcc3b788a7109e148c29286950be21c9298ec0fd017d4c6e38686cd07521cea98cc895113e1fd298bc4a50a8e4bee38b92faa62b4bc42ff8448890719ac24153138dae140c2715311916e1fc2987c70d062a1b341b292f50e694c363b688b8a5c34b8429c52f18c664bc2985c31b06654c262c585a4a60f1e9444b878ea60b07cc1758284a6071c3432d841f0e661a6429053018e1a0e8c0ae838304aa0d8297fc16506c94bf609081d0a5f710bc29852f984124bde2c583d90b554bd645c92f391561fca978c0ad05114bbe20a85e8a5db1c3442388490ee61db445388b90e3a17b439952eb885e12ac29c52e98c0222e443ec8ab10f94b9e35c862f0e3d4b9618a8362a5c722dc45a52e1896212cc01852df87820fd296ec54f0a613146326865118a1178e03e8083062117862f080870bc5) (ReplayFast.packedGroup 6 0x9dc75347638ec6005aa39c0f307f61862a38c0d5013a51be04f861c822f01a408b87970eed51b66048b4b05da2c4aa35c3f10b1a0f0c35b54699cb23ec40c29060a8cf00b40128436a8cb19542d843c187820fbaa31c6a50dfd518604f80d6a8bf159c622545d8bae1bfaa2dc70f0e1a3212a29d45300a21392a2cc305268531a636486cb18d1515e7c982bf23f1515636b84ff0e05514e36b84e509ce0f0c1f75451894612fa8c7ced9206a063c8c749318a2224c2a27c17d031e3a0aa26c14f029a1c0a282c50509d14ee625b86b6a63b198c975c42508fd47c625286b6a37f300c1f08be4a29f453c0c981971ca1453e82a818f1ded3b567498fe7033a463a751d04b1e2611ac8224cf19f224a5c2359292995b008401181728fe31c2c3f848478b0a19643688846916b1af412c87f387421fca423c2110b611fce32e87358e161cd23edc03f0fb51c7e35e86290a5f1c2c38f406b92fe1c2c01f85a506aa01ac70e896311fe18a435e89250a5e250c12a83850fe61d1c4c287f126f11d1e36a87468fe70c5470e88ff070a095401f85a512c61af4314870b072e33c2297c925007e16944b186bd0c52199438587f3288a26141c088cb263a1c9445388b7108e22d48df852f10db0ea446e452f84d20c6c1bf88cb007a0cc4656852f0dea453c76a8ea28a5f18740ac86b710da14bc4ae4cada29e32b28dfc7f3130a0dac46e92eb263619544b450dfa1ca3f3a436c61d0d6e106424d85268fe71b549dc47d5911a1f523edc509098516ce01d803f08c508660c28d2280d725fc01f85a500d6007401e807906aa437c39885b312c624644a185830cba09641d08219124a0ec4366831512d208448f891bf0b2616c4434886d115622343f987e926f20d0c1c08349066916ce86f870b007e169403a807912c624642c186290d7a1974a22892507020e3436683a7060e23fc465896904a24c741088725115e229c44688b70fb621b445a82c70b6616c439d846f0b6a25543318688a88b00f498553e7a1c23f840c28e8ca6ff198c24051df8422477a390c70b0e41437e4c286d527d93f7e86f8e8b030a3f7a9b9cff526db3a840c290f4a687198c3464ea3807600f475152eb8ac215a42b3895d12aa4bac4ac518b893a156429147358e3e4dcc39a4823911a208a818c5590e653b5601d8ed50b263b7681c8edd031e464a76ac03b007e40c48c5818f1da94c7601d803f0a76150c2318950a1cb39ec748818521c939ee0be818f1cf533c61ae87f1a7ce1fc2656c03b19e232b40c78d4ea29f01d401e831b267a0cc27fcc71104b20e641ae4ea39ff2453c0c78ea2a6331b541d94e1d807600f417e825f05613846309868c9c0f4dc43fb4895913e126c44a4dfba6321a823ecc8b70fb137ae1128d8a9bb751140344db585960b441bf4d8f8cc61a1a3a3c6610e8d359630982b09a43140437f45a58b161692435c86b113e20822d2c5d70b490d5669083549a8313fc2714d21807e1ab46814863911a218a681c509097d259638a871905a20ed249bca97107f0ea45b0478b8caa16ba3bcc8970ef201a2351c83103ba1ffc3de4619892e183e4b2806886ab24dc35193431a82177c307868d06aa1864494866d1aca20fc37e878b12611c26034870903ed32fe35e86290b060cc419781f30702165c38f893f90c2227c456478b9b6a051470380f101fa03e41808cbf19ba0234021893f019a1e2c45187b503c524fe38a8719036e0ed46ed483f9c0e1a8c4948d6501e21b747088407028e125c4158897107e13ea49bc6a3268635042ef860f0d1a0d5430c89290cda1b742328e071aca03c470e87031c22101c0a38deb07e624dc6fd80f9009211a4044814d1a06348449f8d8e9bd7381c708840708ca1ab435184c509f220fc44b882b093237ac49b84e901f205340444deb88720fbc9b580291bd610f498e8cbe9c3b381c9b68505011203e466e846d1c394db6703846507e637ec2348e1c925350ac49487029b1f041426784f9024a267e41d87a191461e8249fc7150e320ecc68e81b31bad24c62898088925b505c426492982a24db230cc60f0b6a160c30c804b00a211f449486fd125a24dc49848939156224c35049379c0e37ec2358cdc92631ab402680510d4613a44cf8e11099e37ea496c04d1a4124a630c804b0c1e014423e804d0e2e1c54351870312523484496833d1b6924b60278d8e925313bc49f8931126e24a432a855d0a0224b424e83e126fd512e0348779112e1f8c17a544983ba50dea1b87a4a88f20f43cbc8a50f2d5116a178776a8871ee40f25441820a0492999c71526654d960a7812a8f034d943c0543f91761f9e44f87e6a87b227c44ac8950d4150ee44b883ea873228c3c55437912e1ee2a18d4372862318aa1bc5590ac631329bfc6cf09a64dfc2d75435905250be4528780a857054c9b6c0ff01110d5630783550bae1a1a9a1c60f0bba1a1a1aac3551ba24d0c38c8b96a6872fec1c38a1086ab0d5435185090e0535de28787028e131f043bb43559a821774a15870926da369ca1a8355065635dc1128d8f26860c04990536d845a0cac6bb47098c1e1c243464c9f8d5a12f252cc06926da2102384c719285e50ac6a094350dfa38447038c9f0bba29641c086190dba32fca1b943908be14ec384542d80d212644b2c9650ef12fa641f8965912e)) (q (ReplayFast.packedGroup 6 0x544e0a88356aa2305741af550f86360cbaa86c36b02e9542e36c874caa1343540d88fa2aa0f0a9c30e5505829604aaa81c2092a0319042d554ff871e1cbaa7ec66b0c3953ee1b583b2a9f3098c1bb54f786361adaa7ac269076d53ce3b788bf0e6d53c636086b9278953be45c876d0e3953b631486bd0e3953ae04e80dca9d3098c9b054e784da5396137830ca9c7025c99454e183fe0abaa6fc151011151c62149470a9bb14fc292541da5ba1824a0e53c5a5da14842f885f70e3a1f7439944d5a78a1352a6dd2e30a4217dc39954d981923e4aa6bc4ef0dc5535625284baa9a71f7429754d1877a0fb2a67c52f28260d7aa66c23f0435532e458871ca9934eac29054c78796203403454c58c7a1ca2a61d1f10dc6530642d8898a97f0d2419654bd81360352a5dc76d113552e62a88576a96f042ca5ac14d02555096a12802d07dd21be12585e490731aec2dc86e4904b107c24e886910de4eac41288390a5211cc0de84d68fa31ddc3e88212a967154c25e426785ca0b9c133821ca96320d442554af8fca1ddaa56c26906ed52ae04d80dca95308241965337a66e4b6aa53d3750e4952963b2878ca947049ca50c7a10ed1527e2a883d9293b128c27e84baa7c3109431f855127c1526e31f93e0a933026ca0454978136035aa4ac42508f1524e33494918daa1d12a47c5b90b29523611f82e0a917129429854898cd24e9aa43c6690e955216317871ca90718fc1ec9308a90318f49bb547f8d7251f6317853d28e64dd438e547b90462132a3cc667274d51de32185550e5151ce24e853d083a1482a38c5490a6151967af81b31e65513e12485e4a883107c2905429821604aa17bc7770fca0bdaa12c4e509c612bc0955405895614c29e7c2490bd14dbe33387449043208441a84d2a6bf03e406d534584a221da23dc61108f54cde93786e125ad4cc61de83f0a65f1d8c3b4532b809251ca65fc70b197d1fee38887faa61f1c349b75303809651c297fc03b26bd4b8638b92e0a5cb00ec99851f18d9e50128c5c247265539ee2ae93029b6b1c4497f48b7873a4c3a455c58528c9229638b91f09147064ca27489f8e3236d244ec1911cf5225e02294408f1716143c548918e1a462a282c6d70a0922363889428911700dca12412d809a04b2441c70d279d2206116934490ff02549974879812a4cd243ac0fd266d16562c185948b5f16142d741f9806e07e20fbc03703ed0f3601c83cc879700e41e543cf80720f3a059c033016502d601980b4815f00cc05740b1806602c205bc033016d049e0228126824b01140924129808a04a2091c0450245046e01a811a8197010c06540cf8086033a066c0430199085602382148427011c109411d806a04721e8c03907a107ee01b81fa823300d408c48678e224b921f2c04907c90f9e02483e687c701241f143e980920fa239bc70d0e6d16c62c285b090bf22ac42f46a1916e1a8242dc8b710cd20ce45b8832802f220c00b4809910620223e7c8830f9d1f1644187c48f0b220c3c2482d910621d23c8c8830f212056441882c9027220c40a4767912e1d9a403c897100d1f3644b87cc8f4b225c3d24799912e1e62400c89710251fae40087ea8faf20043eb47b390021eca3d6c8010f5920e642d8838903b216c40e47b190b61ec23d5c85b0f5521de446887e90c322344454859913e2272429c89f10c11ffe3ff8852901b1ffc40648558ffe21e2422c7ff108920c63ff883090331ffc40c480590b221da3f2c8590fc91f4642c87d08f8f21643e34765914a1d923e4c8a510091ea645287a88ec7228c3b1477f914621523bec8a30f911a8644886a08c03220430040698efe01a23bbc77d00d11dd63bb80688ed31dd403440178ed2005a3b5c76b002d1d9e3b380168ecb1d9400b43618ac20e8c0b2835f0d3e1c341b085ff0d3617e439d8849917222ac424852886bb1c441ae43658e220d921afc71106bd0d8e38883628e3b1c2c38e47258e161c92391c70b0e454b9e38592e68e771c3439d45258e1e1492294c70f0a51148638785208a471c3c29145278e1e149a2cbc5830b2d16662c185988b37160c2cd43c180a20f02a30c04b28c1516631d9458a6cb01349b247478e2a1d1aa04c04b281151d631c93428b6718e42d943558e260d52a13c25f284d4f4e38a93d2a7db1c549f653f58cd24fd29d3c715274d02f607e80bca76f162c9db536b80a24daa9d0c263274113ae02684eaa733196c9cc416b8e2e05aa9b0c71926c14d5611c9354a6af08fc9ab421b809e086a10ec04f04390886027822087e301441f843f580a20fd21f7c05107dd0fb602883ec87e701441f952df80a24b7a3a4c7150e911d2e38a874a8e8b1c543a2474d8e2a1d3210fc04f043d082e01e820a8a6b1c5c29a45338e2e14ca1bfc71906fd14e638b85388a631c5c29845378e2e14da96ec71725b91cb6389872c818300ec06040bf807602fa0f8c58f03e1036602580d881bb012c06e412f809a04ba099c04d026504c6026813081b7012c06d40d58096035206bc04b01ad030e01d80c28257013409545a78b16169a2d4c58b0b510f6e01f83da86ef1c641bb43798e320de21bdc71906f50df638c837c8b57162c2d5472f8e261cba395c7130e551ca63898728a8b71c2ca2d454d8e2e15322d2c6350b49387631d8e1ca76b013c9da4ea784f6) (ReplayFast.packedGroup 6 0x64c67f4cdd8b16021404185e494b322bc45388612622552c33a49d18c9e1b049c444e1808a138479949c994b213d24a6c6030c160b9249dc813108113de320930889c3011c7b780491f36047c66e8cdb09ee138426d84df1f4a0c4c0f7831b043a088411f823d29123eb47c386e1127625344e889c90d9a0e741a3943f277d4cfe2a3816a89c3011c7b780491f364cfc27080492cfe3e6a27bc4e1008e3dbc0248f9b0012015c36e8f1702361e7c42284f726ae59fc0a6814f0e0d13de0248f9b00ae016c26284db09ee3e92270c087010a1382b40c809108159fe097802d07e159f6217847e89c3011c7b780491f36337466d821d005607bc09784df89be138435b49798dc225e2b3dc7b70f2e0462b3cc7b903c54cfe0428083267d59de11e821caceb03f49945673864209b41bb56718b56091498456298d7658a28e5cecf239609e490f566f81fa1172b36c6f10d6d59ae31c80fb08bd59a607b94bcaccf186c13688a90a614dee35a937aaccb186c136826f25c1598e24e8528acc31b349c4565f897e114c25e565d89461adaa53d4730a7a529a348d4d30e651a3e34886030d1d596e2c291f0acb3052c0975657a6ea149ab2ac71d26ea5102a5dc71d29761b8aa65c76f0c46532aa61c6510b0a16f4a615653829a04c2b28c85b114d593e45788610ce94dee29c843526f5593625584e2a0631b2c81854438ef2510ab25c641056559262e286e2ac8f15543975645878e1652b21d41b11824e22b20c783015d58fe07582ef015e50bc3f054c18dc653042d7563d8dca2164444563b8cc24e9ab1cc41507b558de1f093990ac622f4b1ac82308e158ce2da82eb0ced58c6125835690e3193c36085c510e24e22a72c6b52c2653941be52f98c8e4be297ec3a925f958be45e88bb297f218c42c85970dca07cca5f5625ac4a22f2b16c5a1097d58ae1048641055d217e42f8886ab5b56b445d489b8b8a165c44d86e4ac5317142ca489b90be226a447d2e327111f5e3eb888eac4f0adc15981ff04ca00c2b12c8610ced588e3538704ac4310bca45553587b213029c8c6412a6921c69c886748fd7211c10888710fd60d1ab0fc12f2c3b043c08686b6ac37024c07a9329017e56dc06a9619884a19acaa3561790321e4ab0ac0f703cd5826b048768ab93053cae44463820a046a22dc6030c22117222bc4630c12116a227c457089e1872351c0f10d46124ab09c32104da0df2b08c7ef0f3957b61fc83b9023257b41e5560f8b5a0852b06c0f11056124c23295b6ac1703a4019813f023a1e6c3c293fd000e02c2b04c77d04260ae406a5607806603b43b444d989b20fc2b02c0e90066011408287750f2e57fab01c60b0c36117ab00c15101ee5002affc18f023157f6083817d0231575e20a86392bad57ee31a85e6abf315bc346448187720f2a23dc47b090157de0248045219957d63bb87e505e1559e0419566802b048c00a8212abe710441f952eb8cce4baaaf8c6a7097957be301861108bd551e3239546abdb20343cf55eb8ce64b6aaf4c6fd0bd1579e0859364a727188c9c955e587fe1de2af1c087061d5786304861b055d577e322872eabbb12d435b55db8a32070454655d9822202541b68178abaf16741ed55d582221adaae9c1050231574608c957b112d573e11c821a8f0f16842f5406180ca018403381f70f8e1e743c395cd8232572e00780aeab8f01940308011002a571aae4c4db025d571e05795690231571608381850231570e3c88856ab83025405f55bf814205caadec7c70f3956ee04680cd016250bc3c655b9811a033aadbc09301ea035aadad3892b674bd41ae55b1885e14e29c9d3930e3956be121820aa80300fca0055ad90b21b92a78c55929e156ae18684beab5317b49c455a7927e1652ad2c0e501c645a2ad1c0910199568607880e71e91567e16d83b6ab3b101c7014d879bde361c2d68e0cab3702140438356ab2b01fcaca5599829a0d5aacbc6c9277e4e7c3c5559580fa0d5aac9c08506ad56462069330ab1f216445d558d83d207daac5c29b0415562616880f9060d53d618d837d29ea0de2ac3c6310e4556163ee8722ab0711ac26b558181f6030aabfc14b026155f607b80daaaf71e5c3d15579812a05caabbc1f325e155d604d8172aae703d406155718cba1ceaab7c1bd1e9d1cae1c7831b0e56182c1be556d86fe0c8c099556b8d721c82ab4c7850f35559e03e830eaacb09a41bf5563883a1122ab0c8bf2aa9557e3178722aabb042c097555b82420d12aacc6c12a75555e292876f117e55545b8530f8cba4c3aaaac3a91105554e2ff8364aaa30eac39b554f8756197439c554d8d8650f2aa5c5f306c5552612f82e4aa8f097c30e54198c5e5062aa2c6d52a87142437f55418cd20eb43a6553f883e197c239553d86da1ada3b8d3c30c391806064841b058e1dc4300553b8e3a1f7439b5521870e058ca90552d914e1074a9655398daa1d22a53c62f294d54de976939caa6b08242d354198c622c5a1a1d419068554ce18d837897770e6c5dd553182be4f369e68736a68b197c9a2552f84de0deaa96d3d70a4954ae07893ffa7fe076aa94d37528e5549e30d82b2aa4b048436993f6aa470c541af5521a63e0d7aa8fc14f0261547611e821ea81f05bc0b68375281d546e04083daaa331294a385517894612f2a8ad3750a49))) (q (q (ReplayFast.packedGroup 6 0x105490a8411242e0ee490c83f7010200942679707101e5b64232846b2ecd57b601a91d3004a36546cb810b220a061475a961b017e3dcc21c9734818f403401a91d3004a008c6ca8d97018e426408591052eca5e3c8b1814b2f2657b40c281891d6a4874b8980fb2c3602fcbbb84111ee610e490c9215242e5cd60739734abdb403406390992f265e44bc7916302965d948e98103004a006cbb78117242a037c99d9217243257b407684392ec55e4e0a19788af2300acbc8576f818e4264bc7916302965d9480691d30206008c6ca8d972ede500490b80df0092045abc7d78f24315e460239760af1f031c84c810b220a4034bc5c0f102fa04fc081967b035e487abb2cd951b2e5d9490b976f2f1e4852063cd951b2e031c90b976f242a5e2cbc7c40124315e363db81dcaf17031c90b900d026e011401a91d3063e118c3cd93fd065e006c06f933b02a25d448b155ab804a008c00d802b2b555dbe20880250046006c01585a1061a0c7c19786b70dea179a063d00d026e011401a91d302060094011801b005600b4bb297472436031c90a84152e520c3408d965f0f363ad49fe976981da4862063c137006a0ee423184cf008a474c08180250f2a1e6c40787a127fa0f8cb8280df08ca031cbb3576587fa5e22b83c137008a474c012841524324854b0397071d69474e8e9976f24094c1e9838122ae7b054cb89562d863e0cba8e9c22300565da4011801b005600941868223005a36546cb900d2eca485c208821d23a608948e1973d0dea1364b1685e6af0f16842f35765aeca4264bc39789ae8e486abc3c4cf00ce018cb7cd6f908c55a06b4084f4af0b4264bc1c4cb243d5e0610d91d2aeff50dcb49577d82aa0d5aa1bd43703c55dee0c2975caef310441f85777830a3ad407d977588a602fabb9ceb508725dc607d80beaedf088c01582292ec15db69b381daaed703ec9945765844600acbb29769a44208acbb057659b2a365cbb2961caecf035c7b95765821a088c197814d0dea0d5abb1c0bf1d695d8610e91d2ab87039c2368519019a570c2b5575f81da10f4058575d811e02c2badc13f036a5d2abacc6d92e215d0e4158829100250bcba196d987f60f8aa24c13903525124092557b826e55ecb6c5757811a038406647478ea61d1abaac40f07d95d1eba3921eae9b1edc0f2574b820a5bb2ba3d74d2e8e458c27e850b2e96403490c80f12eaa4264aae910502fa041cb3d5755820a458c08d87970f6e078aba9c09301ea02faba8c0f124315d3e122933aae9706bc0da974aae9b5d1c8b1813f20195d2e84c9719220923de252853291eb23dc47a8088ae93199c3a557478aea488aba2c4d12ba15d0e00980b0abcb0124af257418036008c044573f80320084044573d864e1adab9dc3fb08d2124aae6d42f2b995846b08811cae7311040585737877e0f6ab9ac0490772531ab99c24b0bcd5cc60da9692abfb04fcafe572f822612940bc572d812e026430e572b806a07943db87b90f2e1de40048118a7f313ec9fc8350ae5316841ed572788da06e406657258f72076ab91c46b01995c860de95a2822f00d408b571f806a050c2038116ae3b0a84184571b811a10f405956878c765a1ab8cc14f2ab95c5e4ec89dd0aba279ab8ac0f526515c4e01d80fb01115c46333874cae1f0e4caef570d8c6a363ab85c47508ee187216ac2cb05aa1872b84c107031257b2b83c3f70102200c2408439017d5c162678124ad8b041c08c428b84525b12141c2830be60a2ab81c41107811e1e20a8786869f1fbc1a75701827204240d4944902455bfe08381892dfb050cb7dc1192df3511c27a56f7804e0352b7ac22503d207e2b79c4a309fe12faae8c137020a07040c495d0aaf755ec08c56f190264ff400283e2addf03bcb3f56ed832659eeb3d81dc913b227471b81811c855bae15782b501fa02fab74cce70b5a33d2b73c4cf1a3d5b9604d939a926f24dc5d08b7707362ad249bc9372dc70e741d18a84adc3038c66956df8ce6355ab6ec6b1078e12fab6dc1372db3041409156c586720d3a5fac5bd17e937aeb628de70802380a6b3cd671bd635cab6bc6850bc15b560a3813f19f15b4e3cd8118ada303d4b67c09301a95b3607496cb811e02bab64c55507b5564e2c5824b2b26179a6b3c2310456359ab63c039006e35b2b62c409080a377a384c1e90e115b0e07480f119655b063bc87750f0657363cb95ccad6303e4168830e99575ac4655818f19dd5ac60c896b0ad7f19141c996bd8aa61cbab5dc02100da02fab5cd3fd2d6f1e6c08d56b5848e0d5ab59c09301b14d4e9a9821cad6306546504d799af2368c1138d8a9af308d41158d78ad5f1e9c09256ad9aa605f469656ab94be387ab54c6731b3d21c63108870ad4f052c0f356a58b6e301ab51c1252d1b267c27a4c018b6e3002529c5bd0b8a294a52fd68d14bd5a86a1c80caad3f1e040ee569d8c8a4ddab4dc3fb0ee95a6635884baad2f009405f568dad1a5a562de8a12ad2704e4092569180920114689568f8d6212f2b46c58b2d1729742dc8a54ad1317fc2935687860a1a32530c8050eed297e2c58a5794ae29842db8a5ead0b22e4979835e80e7162c03980710bc932deb428cb7031e33eab42c193032e3282b41c21d05c159fe3bc9678a95f52bc177554b9be638242678d1aa65711ac995543f9c2e) (ReplayFast.packedGroup 6 0x5ece2559470af63009c0158172ac7b58f433b57af804e0984b7554d3ab1e2742368d4d327110d0e3688211068616dc42346018cbe1802b95c13f2e554fe60a493f8a81f1c64a0752e98e1a4ba2a77c62329dd5a062019680869f08bc1a757ad827e59eaba5c1392e95043e076810eaccf09bcb3356f180925bc2b76c13f2dd9582e0c7960aa9871b3ca6148258abe2092a35c05128d5590e3669642aed3102cbb442e7837a0b9aa24c1092891570e04895c2a4371b0490d560582725812b1bc65b2c6d1fae36887eaaa431504a90579f862a5e7abd5c64f2cc15e3e1fe978eabdb102caf657a982820472bd3c1412d8912060738480ae4f039cb935705827a5c12b8dc0e72e3557fe09f95feab770384add560184965802b07c22b2c1d5e9611781f6abd3092caf448398d8620e2aa2c7552a8947c632b91f0af3303f4bcc5795829e5e52bc3c2452f0d5a7e1c7969e8f0f09143c35729882a5ca2bd1c23f04395636112958cac531884b1456cd82fe5b32b2dc6572cb556e607095b8ab170904ac555a581ce5692ad0c0f32b415066311941891571b244554897826e225a3c5c6c90f1521d61238874ad43039417a96a10fbd5e4607a9790ae2b1d6ca3b53078eba4c1ab59c0932e29138602184e0ac8f03d4b5954d18c86591a303c40d29a10d563038354af4310349b55355807a4d52b21c39d2c864de2bcfc255073a0d72974c58525d24efabcec1b1036a3e12a77d4ef2cc15d0e18f9742ae431b54b90579ba61a1ceaadac5ed0be656d25dbc247176d5e66120829b06215e5e12485eaaf2b13740975793880e03cc3b45787882a5e1abc8c0932b6e19ac06a493b89925e3c49d84f4af1f132423483e2af17011409e8778af13021c040866b2f0b198c18757838026033aa37c26b05ba51babc0c6630d165dde304847eaee7091cab38356aedf041c0a1818902315da611b81490ef15d9e31d868aabdb0524af657658072201c3bc800d07955d8e07e92e4aec303e4a5e55cb823209c4ae555c7ab8e0182ba8c78103c95d1e05180a10c394ede9db821cae870c740185735805e082aae7c1eb2b9d5cc633184250c721872b91d2e102da00c2b40d68107955c863a993eca9ef1c64a7b5707863a0c7c9e156fb85aa319607c93028887106c2214c478d4e1c0a568cc4715ba2b442ab8ae6988f5bec623855f18c95bee2b2855b189d4c1e31b937685cf5c84084930685bf0b9c30982deadb318f4397569fa6c25a4e305872eabab15940648f2f1f46133c7cc5099a132116297ec56725f9574e9cd83bd0d6e0c840185329915e218c2cd41d3a652074a4ffc6cd13fd55ee07b9496a5fb555497e93298f6222fa97bc0fb25cb025499452219db6067481b521d8c720924a008458a4371ae4348521984b222da90acfa3258a11ac95d50998c8e4ca422b4eb58d4e14c2404c1052af50ade09b95d2821f5cec2349742818f4ff442084f8815702ac06384c5101242640418130818f043c90a8eb52e8e486c15b80c7201a040cb7d4eb590124264806810b220a02ac03f80250312061490e97751d69043eba3880921320f1c08784be856f00b44049099021e043415b921890132024bc4411382265752404d7831011470e04691c2a42f17848e9c63f25ed470e07080b09ee711a4b6c48099012458c0558d97810601fc0f34809808a474c081802d0272202488281130222403401a921901e20adc9fe87a72385202608181a92d261e843da88090272077a6cac03908024ff2404c17d20191366b4f80b089030244b9142b787ee0fec90b8d951b2e101c90d84d90d6d02ae90c82b70902042c88280ab24425d1c90d840b018e403401a91d3020636546cb8809030a3ad4b0d8f7300865ae2404c48125ca052c15b80ab24425d1c90d840b018e40348e98103004a008c00d8117023201240218007001a1e6c90b8f730f0a202407b8089081a4854baf977307954b96240810b220a4b9480642b79b2a365c15b9218abdb1b8427d52e5a2c65e2c90c52058872124a3f7c81900d1120684c80ab24425d1c90d840b018e40348e992192f06011401a8d951b2e272415bc0ed01ce3ad4b0d8f72818f5e4c80640aba01a008caf680ab027e050c8b180c7243502aebc482b70156403408181190f36202490284390fde4854201848107a2485c2c884110bcd481680680ab2f2257b4b4b91d302064b923f7c10302321e7c422979123a6008c90c971f080e037c07884f52802458c0a59784856f1b74055900d23a6040c08c879d0fde0adc90d86fd06a2481215bc0ab0206403408c879f108a1b7415b84faa5cb037c97255ed9d6a5da40558103201a5e448e9978925cb5c7c90c51c3ae62487a063c4172e7902ae80695ed2e0e426405591632e8e486cba882b7026e011401a91d302065ae2055d00d2bda5c1c84c80c725ca3ad40ce921d01565d048e185712435470e90c80df026e011401a91d30206101cb5c40aba01a031caf6970721324b9475a8137008a470c01a91d3020600ac0a9921b02361e6c3e280ab2b1a5d82055d1d301564ff415bc40724310ab6156860b056d4b9609b91c323a6040c012802b01f64ca4972827104be046c3cd87c52b1a5e02b83c023021644140be818522c63ad40a59712abdb02041fb8411082e105490b9219243648540a197072bda4262b83c4172436)) (q (ReplayFast.packedGroup 6 0x158c5ed58e38cb6157439d55b58cb6158c39d5379862a0e74ada852f26f2638ac7ac25f05c563ce30486110d1163c6ba982e2851b0a3414e861caf975f2c1b258ef89de15fa90cc65d2431592e131964ab1db0f7427258eb819215a47c858e984a20bb4c18553f819254fac73c263060d63963538744b1c756d43685379914e17e49889378b08f0574a675689862a1c3c0b2983f308e5a22c0ac42f302a4dba449c10d0265223e1ae94130e4917be44985ef0bea223c38e485f8b8a217abeac5c52fa96386311871c8c030e942c28600b1bf0e9cc5658dd87065e7a0f0c2552c85077e015817080bb077c02e81e0afb358740994837afb220dac6dd4850fba4e62c6cc14d025d53be32794ee90f7096443d58d7a64e0b82300c2110c0160ae12f962aad135a241b254b18242156c0af93f72962148aad4c71104aa106cc154dfb847e087a6dac21130c117ee2ff85fb1bf636d2449c70b112650f445c88ad2b5160fe1cd831502ca60fac6ac5bd0b5d634e36093f0a61b4c3481858d18c9e40c2c67d74702f11a761c182550c4e1a72c66c5e11c3d632e04a9770b19305741d196852711542ea858611280921ee32f841b10f561a620f9868b18f184c15955a9ab521c72c62c65b0ad21cca455c5b91155630e31d82b2a77b19549de47f3870a095431887f2b18303dc06b58bf84760c2ac5ed7fd0d1962ee36c86b6b1730ca435b58b782fa409ac5ac03d06654ba632a92e8b1670dfcc58c6a90e9962be4589484b15b19749c458ab8c9e188c368488f911e229a9f2c66527c91fee33287fab153104427244ad89ce139425683eeb14f08ec183584f8b0a107cc2758a58db21d22af1c0812bc5628e29886a70e9962868db9059031e3beac4fd28f1f1a072c85e589d86de1872c4dc639306d1176212845ca94352840925835ae8e60d2c4cc19b1ce5625e1d694acb12b00fc01e85aab1271b64271589182fa6172c47c6390a926236214845eb117161432b841f10ed55362c2954ca60b18d434593050b4d622633283b6b10f1e644155885ae5a0302c41d37529d91a7634e8362b1035d0c35b587f82ca0574528587da30a15cc943587b86360dfaac1c1210da6560c0eb587988121de2c3bc1851d3561d6335847eaab71b4caad58738b6a0f1c9845871876e53a2c37c6a90e0961b620d8876b0d706f47d358698cbe21da233c46710ed1f3e30d82b08427084c3e787a6b0331934c0c5867810e086ac32d4350925618e0f985a6b0c319342de86c30b61617e36c964c89b3023c074817f09b1617608397acb0b716f436186e4b0b3596cbf98676b0af194433b569780fa5a5ac2ac42f0a69110e2438442b0a718b42ca5851a74a1162255c4ab0d6d613e32b887ab09b1944c24584b8cd611e2c24c4870ce9217eb14885f0ce9611e3fa85270bf650f2c22c5e32d69610e0b18ae6b083047c2764261863a0982c1fc71110962144a1e941b0bfa0d92b06c7792c1920961f088252cb55f0e8dc8f5d03964212130c2612f850ad6304861b056960f601e803b055960ee014802d02e160e62098578b06f109422f417b805a05eac1ac11302f51a7634e8876b06718243455831815a18cc143582f810601f41835183a0523b340c79182b05b45b487081c120e560ae3198876b053091c18358279e0a072c7d84f57a0fe072c7ab58259e9a41dc0e59184af3b066c0ce9182877f0efc21b51799eb242040e591b29f173d2c85d8f2383723c8a7a5c1b503623e2a790cf2122f241d40e58f4a9e435e7485981b91e41608ec0f819b30433ec47f881cb1e09607e74e8e2503963962c0ec26306360e341be54e9871a53a2c0dc41f0a5160662de8676b02f4cf403f951286f709a41bd58158d4e14e2c09d0132216061475e4455889a115430e5811875a5592c07d56724c9226e310889ab01b06440ca8e52b01710742935809ae5a02fac03d7b302e55baeb75809505695ff607e80c2aff7180c3088458ad275a4c1be518faff65ff40c9918eb00b194c33b53a380524e8ac01c0691062124ac00c0812fff02140f3518faffa06248704ed5a31e3b540c981971c895ff67e581831fc15fee8b5901302fa442abfcd01d2226061476157f7a6aa0b8417497f584825992bf9c85b11095fc617082df0cd6525abf7c14f025d48e67bd846f24715fb62f1926581fe079a857d26b215e134493255498b7a3222641c0a3012a117a639c2b32ea6552262dcc8318b6155c63957eb8d4e184429848a98e320dfc35b811302de22a2bf4c2e128120ba2bf3d35d26ca13b2bf2c3212f620dfabf1d6710bd24c22bf0c5a725de16aabefc6410532169c2d58415279d5f761ab8330afb70ba4b32c0f906214deeb32937b06fd5f66a0b93bca99340c424e8559299222e2bebc09501814dc69b887e8a9c30984a7057d590c621842cb82770ced5f4e2da83490dc95f461349360af9f594c19757cd885218e4a0757cb8bf24e22be4c6290d7a165abe3c42f281d12c625884330a615f16214938eaa2b107429e951529d95f0e0ff81f0af83165cbdfc5b52ecd5056297941328295ef62b0854102be4e72bddc63b04c60ababdcd7b12c2556b62e295ad13a15896327862113a21714b1257b78b72211a3fdc25f0c7618722fbc56102ca1ce439b85f90bee1a643fd57b58a5e1f74aaa41d38cba15a406481d30e75) (q (ReplayFast.packedGroup 6 0x145c5a6825f05fa0eecc27835f072e509cba982b104125efc5fe584f82b2058c5f997e58a8e23dabdfc2fd04be199431d94272ea60ac40f997bf2f910eee12d8a1b0fee304435c97d3162a0e1c97388a72622145c5a682fd0cca22b442c88af10c618ec18a87110d8e10e497c855117fa1a2c2c186292c8a16d4a1e84290dca1b8c2ca83bb17e54b9e38f92e717fa4be45e557d3870e18c412a852f114e4c44be988670a8e058c5f9503b8b6a4e441c94895883a106c5f9931717b11fde12d93071816154c4c4898514360c5438886c72d7e2c541c182552fa61fdc3fa886310361f54430889517fa18f481d85b52fca2f2ca9a91d307b212a41019850afcb189c05692f103e616ac1e3956317e64c5cc268bd8aac714fcab1557787b2130a81dd483207655dc5e557d384aa0e0c433815902c623dc5f94ddb9bb65b32be0c66504be0bf4c7882b2a6cf4d9c08e579d8c721a32b44c105022d5a0620e887686c30e8c1b0563b8b166332b19c70f309d4f9638c93e4ac5f063cbce560984da5f92ae1c1c52b8556d636595b4a77b1b249de445d8c721172b00c04b2c0157a620b95e88a971d442a5533ba6760224025847aaba7011cb0455538d7658baa9dc0512ba5453e03f85ea991716e46454eb5a29e46cc7f8819d1d39152e2a587290c06182475a8744aa23180c9d3541f873229e290ec6390d0e487434653418e8a4d043a452dd8242431a0f6c1ed044148663ab8a14a3e31d443ab8c089ff30b34c5348718eae2f821b2c39b06c91dae31e98948dd701e401e807706ae0cd22fbc315073654422f9d4ed2ca25eda2f7c7572c75147e1cd96888a2f0c547fc439397fa1714605425b8726096c1ce93bf13a26402250d2dd0c121cba1c9c39d04b64efc25085170a8e0e4a28ec93f0e39145e1ce825b277e128436393890bf2147428f83938a2e0e74363825b271217d42f685f9283e0c5438883928a3f23dc217815931fd14761ce86c704b64e2432d8bd7321a282a28bca0f321a2fc2250c6b918050e4e1c983650fea506ca1e88b30a2e1c74c854393873a1b1c12d941f062a147428c85ef3215096e12d84a1062a1b1c1ce88bb0fce58cc45c92f307264c1c2a996d90e5e182496e851f31ba23f45858b0f10e22c3228fc8c9141e28544388a1089430e4c12d86452d79096e12d98fd2d020e1c4f5825b31fa0e1c35c88b90eda22ec42c88bd10c60e4c1ce86c7062a1c442508a110b0618a4a76943d0a76126c44a8a150be6283ca9d851f141227cc17e98728be763f41c38711062a1b1c45d839310b2128450888bd10c622e43b694ed0a76225450a863b0d72160ca1e849b0c52643c4f9825f05fa0abc0f999110b6a5f22250c6b90941096e45c839d062a096c5f285f317e217dc24e85592aa517ce45c92f31432637458988bb10b20e4c36384a50be61aec5fd9391322e16d41a486eb09de64622f9c25b17ca22e49798a1931ba2c4c45d8859117a505c1c986c7262e2f5c2508bfb0b06300c2dc91f089434e44be9991684b722e49798a1931ba2c4c45e886107260e7418a991b0bee48641b28b4b049e17cc2fc991d17f61aec45c92f314326374589991b0bee48645a58bf112fa0c54363839d11761f9cb198393117a21841b2824f0be617e4c8e8bfb10e2302417e866504b609742fe88630e226454a1e834b093e12843b587c703ee5f02c8ed5ad2c560bf4604591b894613f4c8cc5470979645e1048334b22b216436386e50b6a4e445fd8839180564261de83daaaa74bcc9d595528a37146cc8459138c9e19d258dc625163561ce3329873097a13bcbdf86e2b223199434558738c8e199412f82b308a61a2c2da86e309de12fab22c68b08b216d4b2254d7a9060f642da94d709751dc63318770ad4704f4b51448d891a11c2b19c047008a0d1ab12c67530e611129d9c4c1097a0f5c9d955ada72258ccb154871873a274445d8859117a218c36383150e22160c35d96252b5a21c4b149649287a03cc1a6834b080612744e458df897a130428383da8a3f0c5438898df243222f428f88baaaa7554c294586d8c5e61b2beac5830c565f5228fd43d0a3e5f52be5c3db098154ee317853d2a7652142f7851d114e4b8c98897cab21f5f5420c8530b21b0e1cc7e5681870a63f244ac85911290eee1a683bb093a5a02beac7110cba096443b48958b061aec44a97d4b2131c4412a862710ed63fe1ce83150e220d9445b85310fea17d444a57d5ac5259241e384ef0975592635d9648aa471aecbea4c738826130262ac25f18e5165e35d862b0b2d230627e85768bef642450c436186c24bd42fb439391824c5c1c0839d31fa0e4ca91990b1172315497998feb2170e749df8c02aa470e04c7e839317e1318e2b38c629183230462ac38131fa0e4c50c48c187020e4cc7e839d1182315445c92f32a4664260b18bf098ab0e74363990891831b1c1c0839331fa151c252839d062a14cc0ac835f283623049c493bf0cb63152c84cbd731c62fc2c83c66505c5641625184fd09ca640ebd084beb1fb1b1c35c9378ad0b16f4b2d43938726640c9838381073a0c54b428b0f0a9e63f44e8590387020954b2186550c9e64069838bfeb1ff058ca91568587020e4c4f58b0f2d0a2c2ac7ec8b925e6548c0ac88f6ad0b058cb4289d0b1f7058cc05c53f301563e63048530b1ef) (ReplayFast.packedGroup 6 0xdd4a0796eb03fe4ea29cac6810c394e4e31c93e4a65f1b0c31185bd29754c1631198612ca21c7297fc5592f362242450c41f114129862eb868e8bab29842ea52f18cce11e2973c64f0ace1b2c399521d881e0fc281dc6d70e093366ab482b698cb151c52cd31709fa617c4c4d7a1098524fe1ec845692773eac0d890da9143196ca6448958d964fc242ec541050d214e25285470a61211e2ab947c90171564a3e47d38ebe51723e6c6c10e651eae25194328e1311fc21697788dd3563c818467d8daa1d32315c82308e517e61128708802b1e943e680148be702340654597853e5d8a2a6c0f918ca5e1406d4489826204ac36b961c890b104c01f804b01f22eda1c8c3912bbd110e191837e885303f418843c98c721a2a12bce8f033a3f8a0adc15b18220d7c5d0825717e6153c252838f31f21cba12bc15b18220d7c5d0825717fa0e4e31e838f2d790d36426881b2ac50b3606097d704de0df2144c211180909ce33e972c84af056c608930706be2e8418d815b18220e3c12b815906fa182cb5e42578d8e056c608835f17420e3c18d94d1179618ac2c8839304ae302c20e8a1b0a7e1aec2c1870f0a4e149424f8c050c9a0a2444d86e52c7a07cc45082eb10ee4e841398b148513193431586bb0d8e0d241a6832d03e6165c42e885310c6216c44488a10b5e19d4371828387fa24ea12bc6bb109a52fc42542538ca24e4a0adc15b1435069e2ad947c82c3198c9f9415b8d721c6c1af8ba10e321b740ad8c0b0ec2188c0b08257162a069c38e8253115e2f64a0b8c050b7a36d4b1d96191699069e0b0815b0e361b743b0835f174215045f997b30a9a05b40d38be7156a04cc0cf81211f89094e0ad8c0b0c461ae438e88af10c2056c605865106be2e8412b8b1504c6188c0d383812b5a094a12bc389034d07d613494fc834f056c60586230d7214bc456885902c21b1c0d386e309de07d4129cbfd115a21640ad8161034e1ae436386e506920d7c5d0831b197d07d62a89576834f16d4a41839282c32f2c0ad8c0b0d72150ca4288af10c21f5440d8623130e260c44a81f517b24c5c5f98253162a0e240568449088e0f1c248848f02c216d41c986730b5207cc14141618d72150ca4288b10f56229c9eb88ad10b21b1c37186e504ae0d2c6ca89c90f761e6ca3e849d0ab6602c0f181610236069a129c6b90a8652144568859115e218c1af8ba10d8e094c372834906360e3419694a903e6165c5fe425382b640ea0facc0b272a19442438443162a19d41e385b509ee0e4a0adc15b1809068e3b798ae82b7056c1af8ba103462c541c6981d0c76098cb7581f304124c9c5fe97c10b725f245a6885d10b65eda0d1c15b1796150c317835f174219b435c8989130a261c4c186c7071202b439288af115a22c4431881b0faa505c42c87ab05122f6433187d3169a094c5fe85b92f9207d4c2983c9262e2fcc20e844704ae186407882cd0345095e363834d0dd2051c0a181a684a709a4056866d0e32162c31a93e50832112422383c7080216ac98481f3040616d414192f10ee203cc2fc825704a6040c24b85af10560ee43b342898d72056c5e5862f0a860e2439288af282e206c056841b08920f1c2148bfd0c6a056c5e585430d7218bc1c48725115e206c056841b088e12242428449078e1c2c2c29345282e1f5433686c705122ff4214c5b92cb62f9c1efc4fd28a10b360af8ab485130f1c32b85910b564c240f985b5050616bc2d883df044e0f3c17a87e51015056e0ad85f3162a18c435c83890a5e22bc4318c050aa2115c1e383d9291e2ff2143c49d0aae51020adcc050c7217cc58a863107121b741af8ba10d7210a429788af0faa505c05382892d6622b442c88630e32261c4c186c70fa62d34134884705d61a14bb19675050e0a0cc3d808b2e5a17e412981f3156a0b342c58d6717fa16e42ca883919b2380c3718d3d0b5e100c1dc834d01ce056c99748478c721a2c17185b5041a08fc10e85b10b1e195cb988bd88fa70944bdb884717fa16d498242898cca19e45a68c0504a25edc144986317f910a658a83890c6218e4385893f0c261844325860d0cc619945ec8b4d180a09442c2821108521f4c34785b5108e21a43b6887d0e4a107c29d8bf3280a12943ecc6db29ed1f4e053825105d65d8c143987b0fa60e5c3ec82c4885357bc21485490e4a2fccb1988a6927f2c541c486310c721c644c493f30d1a16d449f8301243a185497f84290e4a22bc431855108ae0f1c1ec8a58a43b18e4346830127e609249f2858b0bce02142a8921c927f092458a83890c6218e45a6830701fa10a4392893f115d2966c298bfc885314ec2a0845f08522fca49fc5b5282e211c60245f38c720d7c5d094e90be624fc34682fd076d24fe1af8ba1311253a23fbc5510af917ce1af8ba1071a53a4c0e898513121fdc5f9854104c624fc332867d169a3014b1585f317f924fe4c2898929d260743fb8bf30a82098c1c68639076e0bf4157982b2ece07cc5fe85b510cf5f2449f94ec8fef6224be643bb81825acc04c847e86bf096c50d87f718220e1c35c898713060c5436397d3162a0d7c60586230a5e22bc45688a710c221649888517309e219c2fc903b14b219dc37286e3080e03cc1a6834b295d0d7e12d8a1b0fee304435c97d3162a18ec1c3831525ce22bc45388632622))))) (q (q (q (ReplayFast.packedGroup 6 0x322c6494d859b0a102c2048dfc9b0b56747064c059c0616b46c249cd9a8a16b46b046ab8d4a1acc494977908261aac121815506ae13fca3589cd1aea01cc70f8d8d180a37e2bbcc9cd0b16090c49480730d4a1ac42c686ff287f0d5c042943e939b090ca08858f0b16082cb5f81f312520f1c4e6977918224ca631486bd265253b2bbcc6b10a7612f2ac9c40508163782a08c1550df60d5a602c5ad180935d62c796769ae7133c0634c0f87de37724e6c58b17f924a649486b1097d24a649480731363055430686050a125ad434549299252552460549298b1e162c494824304165afc03986b11362387a494cc0b2a92286c0398d7312521acc4e68dcd181e5afca688d75070609fc5d082cd197535d6b5f8b14981f01cc49489cd1b9a286c35886170d6618143b084e90df60df425d85730aa23584b7597d7032a32ea4e6c6b113461c9c4d8cd030ec1268e35884c0925301cc2c58e1f1bd235d42c98bfc82b7056c607428985122d32274cba12ef23042039c4e900e622241258cdd2802564c3588d0289d3564c37c86fd12521a9430686150d6201340258051139a11f427489a3282226c2494d92d2b26177437c824b0d4a64bc4c28928b25f564c37c85dd0dfa1604358858b0b1a4c4c681428985122ddac96d5930df21834302868cae830534ba094b4b257105cc9542198432063c0bf8ce0b2570924ad959298b16163cc8c56c98c2a162c302858d2d92649e22f83da879318342c5858d010e091c1e483dab247162c1259922b24b597c1ed5923882a179ac90cca31a8e09e46a142198432338ac2cc07900ea0c1ac27c41f309d5aa62c684db07e150fe25e93138aa20f6a6d2c6cf0b61323e2ba856f287e358228ec51d0b29319e07a808898a75aa470b4c519aea369413c8cbc84a71d6c2da860d0c2a104423c82529113162c040807f0bc9221e11493fc84a71ac42c5853b2626094c6448c8f18a63144633862330b1094e4438c9718ae1af412948878c42193433b8889110e4e0c3b694ed18ba596c63a55498b162ff42db8c04992b55242e285b7192955262c595491919647e35285090e0964762c5858f05326466120820ab22f183430b83b52c2a0b8ab6fcd612dbe351ac8ac6b13223104c25e4ddb9aa632bc69680e9027e376ac87c703082e513ab72c10b2dc9643626d8478b2171a942c585e1047e1c0c20b85e4af5f1994bd75901894613f4a5958ffb1fe43d40c68ea0b1ff060c0cb8e88b1fb63f47fa81971ca963f60c998fca73f502c9cf93bcb1fb06747504b0b96820bb458557778c065dda9bbc75b26ed63e63aa8744a9e31274a78564f8c5e1ae42de964f290963c62ee85df011163769648fa708d64afac66cfa108de4ae2997c6b9265d62be96892c108d63eaac4ac41b2c6d1f3632d87ccafcf103c23c487d8c6221f2bd7c63b05fa1a32ba7c03d2e9d529620795c909b600b41f654038c820804bd744ab8956302c55788530ad210bc5e9533f8d525f9a4b9d4a5019922963239402868f1b2410893c9074e22f445d94170fce0d1c9de44ab97364c5c2558aae90e34e6c45244ab90e22f4c2b28be112e625c436c933f06e605b40b7939b095521c643885472a1521c6c4a8aaf0aca21c43a598a78c22214ac4ad31717a5074e1d581d2af07132426790daab7702fc061863b2e594dc623695ba858f501c9b882c6a9bb1074a6e481980d21de440c878f2f060f92162c6590589620e1c282550742620632e8734b0e714f4a4258698c620e2439258638aca04848665861883e0a1ca3d84729d8f063c763552f81aa52f4a97585f83563e42c0dc49d3035614e36585670e754e063679380886b1c5c30a843531015f56bea88bcb0a31b2439d54158c625052c27c55f0a49213e07c830e8fe3160c314884f0e3d0d8e3f88362ab67162c2f347358e6a613c34b95b2b09f4e243498734b0930e14bcf5847873a5eaa3fcc3850c6209543fc88b10a82058c3928e078d2e0d8a162c3990a2e084470382c4b083573c10d823d06596056122820a84db0c84136837eafbb0ccc19782432a255f4e1ea84c0a703195c9c057cd893a156436593c4a3bf0e948ef57c9b02a199c1b5874aaac31dbcab057c1812a00c2a79d4f30a49503e1c6940e89571c5c25557bf807a0cc2bdbc079007a01dcbee540f863662d4a0747678f321d9c02b8118af6717142dc8bfe85df08b417787e30f861de400581f6af3712740b28528911b0e144469413a8261c7aa60c6c507c2195ca60540fa81e6072bc2c387308d58ae328962aa68b160c9a2487b8e2221eabbcc3871435503ea0794e8ae6303e416798a682b7056c5bb56bd81923cca598c3a9166159461d48b74a9a71b04a695633874258cab1ec3810e3d22ae45788ad282e216445583391071534ea699648a98316e4a605633874e2d82b15c5c53091586696885752355536e9eb94daa68b18b49a249d387560e9c4e94b3587522cd2aefd38d2aa9563e36098d32b1e5922ad6d29b036e3e9a521c6cb14854de61c29378aaef03f4ae0487d84a221f2a7ec25930d1533ec418522a97f1d5c9f648378bce1a3a1a3c34707ba6102368c83709ad1a6e1c3815d0da21a6ca6752db8bc24b6aa54c6cd16e5523e3278738a8fb1274b2a541584aa0e14a0a48258d9e2092a20c55b28e550ce1cb94e8a84f104412285eaa81f) (ReplayFast.packedGroup 6 0x1f043c682270fa2354c09f886f057e333c02582b90f2e163c2c694bd013601d407a8031195e040caff486f9bbe21bc281944a90df56746f447d190de000c6cc8d751b021f446e982bd0c1a185c17086150c0a21d46f1845913e629f60c4819d1a5a570465748758ae637a2437c0031b3235d46c087d11ba60af4306861705c203dc6678ddf0c1a18546f2847f039e11b453e47d182a2000c6ba86a50c1a1f4499e80fb195e06140ce819b1a5a378c6dd857306d61d14c8b47d182a2000c6cc83c90f8235d46c0878d285e1f44a1f47e181f64cf23e8c701015e0234667874781ee4cf2380c58b0b1e09c413c95af1ad9000e00187cb1aa5000e0018ccf0e8e32bc04683c90f8235d46c0878d008e140ca178035027e1c040c78d6d044a1de43dc81dd036e374c6ec81ab1a2252dc69647478006333c12383c90f8235d46c0878d008e140c01a858b0b1e562c07e8d6d044a02f414f8597060e34b415c8091267a354c09f81ab0ef21e3c06540bd8b1e162cac586b30665000e1e4879700961f2c6a9813f000600ec049939b020602f46dd81910231000e01a8d751b020f243e0878d0fc235b41128503008e1f2c6a9813f0ef21ee43cb942f195e063cae58d6d044a03e412383072b120c4415c8dd30fa20d04688814d2d6a1d1c00183a926c51f860258247079250bc2c5858f007a082cac5832b04e232bc6dd819b2b9a5b2c09b8d2d2dca34423e5c15124c91e366ef858b0b1e03cc07380ed1b32333c657958b191235b4138958c879335d401a8d81008e0f2468881371b0e140c3ba8ddf01da32bc359858b0b1e03cc0738d99199e562c05e83328a070fdc2c5918b1bbd0f263c6814d0792374c66e87e11b3221bc3e58caf0a06333c16880d5004a04aa3e5c78d19ba1f846cc8c0f07ee01ec437814d2d6a01346c080470f9600d4359858b0b1e562c6b6833303d2089443a821531e2379c2d68ddd081e513a281c78d19ba1f846cc8c0f07ee0534b5a8d81008e00d407081310a0637840a19592981f21bc123974090df163404080f901fa333c6ef8caf2b7211942358c0e8fc3360402380350c1a185c2c682eb044e1f84171886f185e020406880f707de354c6ef8ddd027e5a6a617c14d0c2e183417587e105c604ac01280d7026221bc6c08227008e00d46178de102861dd42038dde985f183430a990c90df03cc6ef47e18fc2037c07580e5195e5b3c66747e19b02089c66e814d008e1f8401a93a72a9221bc3ba8143185e3782437c2eb029a01342c583f7198a379c125886f0df20224336803d0076314417855499b02011c01a858b2a921dd41fb8cc52e66379aaa4c14d027e079c6a953a7829a01fc1ab8d810792374c0a680350c1a55246f38cc51b1a050c6f086fb02624e9c1db55498df237a266ec14d1b02011c01a858b057233746cc8227057e333c095802501aa020406f80f71aa6377c09f87752317101c6f58de10dfa5cca66ec2b90792374caa482472b32360401a86a50c1a1d14b90918b19ba50441878de71bc2037c0a18d8caa930ae41db43c9829a36041cb954905720f2415e8ccf1b3203e4b4c800305720e5cc1494e92c655a6612396b50e8e0c3aaa4cd810fc255246cc82271bbe03cc6f482f52b3b162c33686731bce1be42f05549aa9237a2ac9cd870ee95526123814d1b02011c01a918b19ba379ca08822b289f37840a187751bbe03c40768d53287f4cb4657537781e207726c3c227045636646c38de69c3f13142c684cb09a2378490e8ddc9bb3376466780f905a252f469681a9267a354a6ecc1cb1bc93636023822b0ee9361e2c58de90df25b5a3e8c0471ada5b1c0f487d09aff0d2464789b099bb162c1fb8cc518fa379a662c3f72b260ffc64bd6a91bb9323e359991d065d32260499674817b024c05e4c7d84921a142f24701b23a64a46dd8271032a02ba1e4c58f05720b0c1108d8085f71a94c858700851316e4b52425383623312039c1a90356330a001cb7700e6000c1d28ab480072d349bb8073072e183430b858b00064c9c17082e905d664a417e82f905f6012c1e4876105121bdc66e944f2802302c12996988d57227c1ca407380e631f43554003800626c263ec003323a26c635983308793000c2c589b10bc20f224d8c6a50b16643c380468984760872039c0730d1231f41d98c888d1331f400186ab0d4a056c1c68a1b1362323c34449b18d66162c2c789b08d13000c352860d0c0a1c0434483c8991f323c3824c9382be2fca645d87f3086279a644c60d0c2e0b844948dd898fb16d400186a502b65524380875f1815223e18a8255111d30be280813080e701cc5a649b1b02a0cc2494c58f2f451aae00186b3065d0a260ad8003323d01ce15c82890b1e0ae411083b71afd000e039860d0b16163449480030d560f249f989b1192602141ed46ab8a12518a1e4cc8b1c3d000e9bb8d7500e61aac6b389290d4a183430a86b10b1616341e486dd0df650fc1ed83f7081a5a3c2b9854708f2138c6178d871b1a27340a384fb01e25674420800900064ff2617c58b1912325c6178c7d18ae31ac35e8846ab3b361c27d883d0f2e046cb748cfea87f1ac4ace43c98d62162c2c6876113620f24a1f559d8aa212f29bbc15b0c0a4dda6c6cc051bd927364e68d54992b1194bd04c938c1a1814a3196b50d11322e64a858b180e)) (q (ReplayFast.packedGroup 6 0x27342ea4c519a92358435284ef0dc21c145194c159ac227d46a486a50972356438286e1191e28ce30686052dbe1a2c60349f59ac2355c2c5858f0486082c1958ce313ea35640a1968f146628e62299752946700d46a682710812185c3028ca3056603b40cd95cd1b1a31446a249f5809600fc30a858b0c0a163420984b902aa0f6c633845e8b770bdc2dd48d18b16163c138981532411e3621c8d571ac21024079849910561e6408c82b7026a050468480891a925aa411e89cd14b916ee001878d0b76183400186a50c2a1ac42c5858d0aa20f6c20684e308f237e47028e0f1c3611a4657485f8b16163420a93128f1b15dc2ddc4b90a6e183430a860508be13f4ac884792b6e336a276c40d26250bde27682f68a0b188442f44ed89da000a24ac08d2d410bde17b8003092a14146628d548a0b0314001860d0c2a3054062860d0c2a162c23e8a330c2a1834062847d0b16000c51c84150d6227d42f3878d0296054c28285ba8f1b000c20a858b0bca23442c683db0b6a1854a0097132cd65b2429d878c93eb03143068617049208fc6cd8d8305c60afc4fa4a39818a183430a8ccf08fa37dc306858b0c0a28e2622c785015d28e651a8a330b6e16e451b8a390ebe1a1a61ec1372d1129f626296528f1b147451d45bb94fa28ba24ac2f7092914de358858b0b1a64441ed44958c2a0f7430680c508fa282a17bc0030c2a1ac424a85bb1a4630f46ab82f71ab614dc6228439198a35543c68d5c998b03146674c459aae031430686150b1616341ed8081081a030c23e8d552d7e311217bcd5701ce010c2c5858d0972114c6ac87ed19c60f6c9ac81431ac200d40c380811a9a030c13882a5053e351c9a396df05ed30f610c8ca28b7712542dd8003018a30f46678cc519e61854306847d19ba000c25c8d2d030a32d46598d11197134b600184b919ee33f467c8d1188d632ba679cccf09721a9435884e299bb32c40c28cf4999f183430a8c14998b000c61e8d31018a34bc2358d2f0c2a000c306847d097234cc35286b109c634e4657c4c9179930f6c8a8c3c988b11ac6074c3d8c2a162c302858d324d30be09e84cf139116ee06280030c1a18542dd8c1588fe5e822ddc4950b75303e6078c170a823052607c53f0a8631323c6c1c5181d16ee001878d0c2a1834062847d09da03ec2dd968f02a6079a607c0e709021e4c418973a8b771a94358800301f614ec25c845309c6030cb5f85731bf2383c69f8d010992061c2dd478d81f634e46f98e010f1a372467e80350312384c25c84530fda38240618e1902860a9414f8d711b4208b4339932a8f1b061c67e44ed88ca5e843c64495818a000c3068615092a11fcbd0878d0d4a303c43a86b10006183430a80c508fe5e84276887f25ee5afc6178a7d1877054c9964c2f8c1a1854062847f0d6214c461d8c450a82384c68c81cb1589303e00186150b1618142c68c0f322a649a607c0c50006183430a847f2f42303c3c6c78d1c0211ac6f94c0f800612e4bd086b10d4a138c4fb8a7d1799147635e86290a3929f6aa58a7d0992132c6894a7d9bde134468b49f7829655722ddc60d0b16181461e8c3f188a18a435e8725115e218c2ca85b50b6e16e43439463180d125602180c500061a9430686150d62162c6ae8ce3006a11fc6ab97a101ce11b46aa9351092a14ec25c8d5909c6050c2648c3d187e15fc43f8ca3033635343938c450c521af4a7688af10c616542db85bb0c3121fe2c5858d012a114ca8d9774892b5e846aa8ce31aba356c0ce819f194635342cb88751a121344c1c97a126a2355467186b1097a142424a4875809a042c4fb486f8dee178224ac58b020a04dc2c683db08725adc6ab858b102a5bc424a82230bce5b7a3f6c6b10b16163420a99248f1b11b42378dec8007000c6794503832e0a2e09c81dc800721fc6e9878d0a0621d46a981931bc6303c6cc80ef000636ac0a08de50376078c3dc8de90fda15bc14583511bc23604370886e90ff1e3428188751aa606446dd8c0f1b3203bc0018dab2d5a30bc657814110fe040c0858de51a2206d470f977e90eb30bc65780fb0f1a140c30a860510ea378c22c8a7c992f0ce45974c2f8f1a140c0ce8de3031e21d46a94c0f800635fc6d5478d800636ac119822f1b32323c6b645039bbe000c6d581410a06344408281190f36303c3e2878c981f04140228ddf000636ac0a080350b1a1e543cd87a127fa0fdc6f583fb1bba0fc42628127067a24a46c0450380061acc281833093ef163c2c6803b2f81140e6ef8c97006a303c0018dab0282140c66780430eea50bc617879b009a183430b858b0c0a163c2c6803d191e366408c8103001e041c0188d2d012a32bc0578271302a4d546f3868b1b020b8c33982bf13ed140e617879b009a000c6d581412f4e046469681030a065b9264bc0031b5603cc6bf8d98985f377c3e28c2f0f1b03cc073878d1b32333c6c08c898476314616793b4985f00d46ef8c0f000636ac0a093fd008e360400186b3264e0cc2607c3f7080e0fec64b8de090df24a46f347d1811e03ac05747018f6e1e5cbd4450380ee04aa1e4c2d12979000e1e487c1006a35d46c080470f1a000c6cc82270fa2354c09f886f05720afc66796d1181e1f446ba8d810006366411380470a0600d465787011bb5303e0018d991aea360401a80470792) (q (ReplayFast.packedGroup 6 0xbdc2c5858f2b1635d46bc42f79aea359a002c00519f202ccb6a828909da010400188d11bfa03c46c288d91a660bdc43f8cb485ef00140598d852daa33e46fe80f1051213b402080350eea1e5cb0295ff1a2e040ca5a42198eea50bc40040058512361427680410166051c002843904320bdc1f489c9099a33d42648cfc899b01040a383e90eea1e5c4e48147023a063c65884c919710bde46880031b0a0a24276858d0b16001421c82190d460f6c042808100820bdc05981470692183430a887f2ea602fc23e8025099a00d446c89c91a5e1314267812f1a0913360a3858b19ea3384660846b09021e3c3c9943b0ef220c427a84fb006e268424b84cd0dbe226a351c0410166051c4618cf7006a272210cc0b30baa5d4cb6140058006234405986a311a2361417b84ed000a086467a8cf708d233f210cc8d10006361414482f709da01040598147006a01a43bc88310f722314494845313921dec46186dd093219b42de8218925332cc658973b19712316059818f03c920060bf975c87d300d40198ca0808335d43ce40058166051c001803f0b160fa446288c3092620ac4188799287613ec020800519ea00d4afe80691a5e010cb4896e519a1001640095e5000a0f942dc85511321230e4618dec91b305f44bc48c5800602cc351c0df0baa5b0c049977487d3051c27a883b101e1a8c07880ef0baa37b46ce83e919123012351c4f510821fb4b788dec89db000c49488d085ef02cc0a380030b16163470180f105ee5e84206959108ca0f6c26284390fd90bde059814709da32ec70180f11b0a37dc02480330eea1e5c14489c919fe131417b95ff029a185e081812e89db37dc02480b31c0603c40a38d8519fe00d44624289800623446c280b30b161634351861709da0a247068e03197603c42298cff07b600d42068df7009223164e4877505ee1e5c43a95fd1a790a2600188d10c2e13b405986a31b0a162c2c682891b6236bc6538ceb01e2114c01a83db081a36b402489c90eea133c3cb8d0b2bfa21d469342898512185c27680b30d46361446c88c492f3041c08b48c591a202cc46280f10baa1544ba98cb285131a94382860d0b16181401a850f19f2323c370868b0511236600188d10c2e13b43528705008625e465a8a3919a9231646880b300061dd40348797108a57b467c8cb52bfa21fc69946178c2e162c302858f0446231411a8237046208ac6c88d691af6082cc8e9352918b088c2c78db3045208746c544ed816603a46c284ed118a5cac67f48c58166063c67f44ed816613b4462818f19d5231600188d109da02cc07480330d4636144948dad0092510a276c0b30d4623446c288c519f202cc07480330006162c2c686e109da1dec0248cf4918b02cc07480330d4a1c14351800311a236140c78929118a1b8446c9442918b23146f749298b16163427648c5846e02cc0c780e9006601243ba879702390a264e38289137d230e2648e008b7706ac2dd45cb8b9634d40be8cfa8b97060c0c98ce08b8737fc0c98cf6808301042c585cb0b72170c46180688b9701042c589bb118a172c03448d1816607642bc48098a3238023f6c40709262fa427a4481835612023cec049008e360a3c6c43f23851a8e0a381451b61175607896e08b7711ac351450f806a00dc672434f8c1a185423c964685ef3834b738df68433162c6148c2b0b8a309a0f4c33b101102ce2dd80b30aea1ac42b984bc816716ec17b8003199207a420a821901661be4c9142198b1631f2059c0030b760bdc6648ce31a9205046ab80350b1616340f4841507b610e46a380f304660864ad986f71ab21fb42038ca311a224a46a280470eea50bc3cb80b3001e046a10ccd491a8e08cc6ab80f319c6050401a858d0b1610541ed804b007e1854302858f047e09146a28d43008e08646ac84b908be024c018810302361e6c3ce93fd069e4d4419e96a91a1108660238d4701e6338c01a84ef080e1fb446885f883d335846ab840919c6175465180ed043207a40a081431a9212146ac41e98a1e350c6448d4503d2011c6b08231006e00fc3ba87970f1a5714691478d9912351407c804b01365b9468495d306820f246a742199aae175465180ed19c63584204850f1a8608c401b804b007e1a9430686170b1618142c78d472dbe1a2cc9082b116562434596828904325b9468481372bea0ae461e819d1ab612e438283530bf2086c6a24219994608644f745d599c6012c01f860d0b1618142c7858d01ea024c01881030baa050409b81431a9234246ac96e50826121469183db1a8e5b7c34589cd0f191756025858d0b1e00fc0498031020603d46718d571ac2143c6a182310d6217540798d47191235140f496d105722714b728d23139a04643ca879b0efa1f14b0781f71aaa09c420696a92cbe55ca4e6c1892eea356a4e2c6b10d6604542cb83328bab35842878d43046200dc6ab84090baa1dd43cb804b0b1a163c01f80930062040c08d8ce28bab1ac42c5858d009201146aa8d09081a5aa4c92450f9ac2012c01f860d0c2a162c302858f0b1a355c20489f51a9208dc60a8d5b19c6323c29b80350282351cb6f868b08be03cc07a80930062040c6288d590a1e1b742ea8117138a0a244de45d5833e5acc1528d4c8a1f104c6ab8d4701e65b7c6b08409007e28cc27f850f2b2202246aa82390092) (ReplayFast.packedGroup 6 0x52720f6c0d90ac2156c4d740d991ea23ac2ac88e680a7011c02195f721263cbc06c805305ea39b41a782f30c7218fc9aa83c12112436417d90a304f224340f690ce85f703e4c5f42f381b257dc17d863505e6433c0239093069e036417d863526aa422417a8e6d087a240c4ca82790b26428c34090d885f7433c17d90d903da0fa217dc2fb069e0bd4736805301b2010c7978047212608fc2ce859f2192422421e890304f2428c07c830a87d30d3c17a8e6d121a266405688d485f70d3c17a8e6d008e424cafb93550782422486c81ed137a26642c982fb321243221a7c2f51cda036402390932bee191c31d8641078243641a782fb219e07b44cc434f81b2190432395f73212432486795f7008e424c06c863b0c820f0486c864705ea39b40f6843d13310bd606c8047212657dc867834f0c8e0aa431d864121120f0486c81ed05ea26f21e0c23f082217921a7c0432d663cba17dc40d219e10f4864405385f609c40239093264e42240218f2f059e428c15c805300aa015c02d82ee85f7011c84993272112010c79782cf21460bec13c96b31cd90bee17d80431e5e011c84982db01b2180cafb890b121a0d3c489874d0cfa1b6448793570b7a43621a7c04700924e7a17dc04721264c9c84480431e5e0b3c85182b901b21824005805500b2347468d866d0ff618e4ab98e6d04f20bc43f187c303ed0bd62c982f3a1920b5e206990881b3010c7978047212657dc68e8d1b01b2020417982d705ba03441e0861c85e7036403f8047043e424a0f6c2f30ce6428a06cd5f7008e424c17a8d1d00863cbc06c8d1b03da5c2a06cc0d90052009cc3383ee85eb010c7978047212657dc68e8d1b05ae51bcb8580d685e719b4023909300863cbc167823b109d094ebd295bd2f4d08965a6821387462ce205ec0e71b2902ce14894e280e7000c1e389a280c7132c08481c12d45017eb6e800280bb1f1cb7a40418426048a002d5fd0f2e1edc02e400380e6000c00284b90a6e1854302845f05e6094c020805f1c06368c05e82331b65017e020807300c6017c11b82351b21018e20483ff044a37b202fc05f05e6018cb9580b280bf094c17986050006001425c85370c2a117c0598063027e00d4039843900be170c0c988750812367c6298d19046a1264022860e80831814039825305e6000c00284b90a6e185422f80b300c604fc01a843905f60fa405e840905ea13f40c9959118a60104a1640bd80c6000c00284b90166385c05e819300920fec1a743e980e6163c111821d1af10d3e0598063027e236461e8d3d10ea347a17ac2f50c1a181403982530d16297a05ec0630006001425c84130166385c6fb96a901790bee17a80050c1a181403982530d16000c25c80b30b86297c70142f58a120012129c0050006094c37e992284a70bcc3028003000a12e429b861508be02cc031813f006a104c2c582530bc222242f286f709fe0bec11182452b221e7417a834f00be064c9728d6f1b1237c413883fb0bf10d3e0598063027e0794b9587b707f61e5c1f442f580c6000c00284b90166170c6d7870105e9094e17980b300c604fc01a80730006001425c84130c1a162c302866d0d1a1bdc2f38223047e094cbd0879d069e1e643bc83e907f6170cbd48dae87d3018c0018005097202cc6f88dad03265ea21a7c2f30166018c09f8003000a12e429b84390f7220ac17a849907f637c40c981e485eb0bcc0598063027e000c00284b90b860792179c073016603c40778d9c851303bc0f242538c2a183423c822580060894002406380060014031822589fa5642031c0b30006001430284b90a6e185467a845f00c6017c43a8cdf0272025421c807319d203bc67b83fb044a126441887bd105e1f940f181b1198203d406a96b3057209c417940638006001425c8537087202cc0398ce901de33d467b83fb044a126441887bd105e1f94302861508be01740f2806302720bd466f82b910ea33840d5834f19810896039800519d2162c33686731a0221bc67f40738006001425c85370c2a1814039845e817b3864bad8d1e80e702f42cb80030512001425c8537087202cc03980f11bfe33dc69895fd0f3e1ffc404854480e702f42cb80030512001425c8537087202cc0398cf719c2089466081ab04a61e4ca1c88310f6a07740328493198a11ac67a4253816606ac00184812b46325467a42258b1e162cac58003000a01cc6728cf7017a165c28784b90a6e10e420980b3007e1ac4359804b01263224242939b19ce33ac08a8047044a0514b548cf507f65832039c0bd0b2e03f40018005082600fc30686150d621acc039804b01264e6c08a96a908f2035a039c0bd0b2e0a24039858f0b16562c001800501fa00fc2098bb7136101ce059813f009a01441f484cd020a5eb40398252899b000c00284b90a6e10e40598d13198634141fd85ba87d302cc2ea8003000a12e46ff8cd31a2a06c4ba542f787f64ff2144c003000a12e40598cb700be165c1448cfb033233ba144c003000a12e405981930322371202fc003000a12e42e580b2800b000c468885f000a0a241f4800505ee08ac14480b300c6017c111858b0b1e35d46738ca51ace082c138818f09d90bde002806300be088c14480b30b16163c67f82f704160cac1388dcd0322133465d84edab9a5d321e4c0f907911336144800507d3)))) (q (q (ReplayFast.packedGroup 6 0xe421e8401298d006600c801f1232250c01e86a10036007c00e803b1232249418a8399007e0d241a18968807f007400f8919007b24942ea801b007a0cd41c094130a2d00ee03589852e4225c200ec0191285006e00c801f00ea00ec00e803d007e01e400d8917129216ac2d295030c6a086c491894711f60c2c4a582ed118e2e6405682111d51006e01f801b2a06258a00dc03d007e006c2d58962803723fc2ea83850032258c31a82c512e1006603589850c7e01dc00d812b00ea00f498581e70032007c06a831b2f6e01e400e821b071a00ec48c88ff1196249446e82ed12e20bcc4b480ad0422389c74581b11cb518fe18d97b7003e00f4985838d30b201dc03a801901aa079c2d98919119623744aa80c91e9200ec714818f1e0d17e67bd922b058647622e5c1b7039241ca2d9c6d50eaa4dba2d4c49d0a4d0bce179806b130a25443a9863e8a1f488c760827f23910b1600f891911fe0bb416242fb831e05f473b42c5803e24644b48943124a096416242f385f60bca240c21127010ec68078eb7031e4592035c6df0ed61b7c035850f12e2007c03a8079061e1974398803b007a16a447f82ed0902250c49283b103c250348e245a98dbe01ac287801f00ea01e4187865d007600f4322983d27420ac41c08943049e590c4924593830a443a2c8c43f245d01ae035930712fd143e035897e85eb0e8439a406b807600fc2c98457007e164c26184ef0a1e16442e582f50fb601ac327803d13361ae4351958f0b6a16a44c945938a1e15444a842f5807600fc22b82f48a1f16cc03586230c9e16442fc85930a1e63842a188d28a1f1ae435e89b713661f6c28788d30a76241c1c487228bf316442e5803f134a14f4c3987230d720e044d585f9316916ce45392e30b9616442d993c9125601ac9e486e88b6701ac327801f1236164c48e406b80d616cc2e589a88b67007c03589210cba16cc2c98591136917e635a8d0280d701ac00f867d0df61b9c2fc88f88dcf01ac2d9867d0df618bc32e87931212252412883850dcd1e4e035867d0df623fc35e87f30f260e2446347938d7a1fcc38f88a725c64f2449146fb807a4c2c1c0801f12c6246438f88a725c64f24492406b807a01ac375c38d261501ae31d806b128600fca8185b30c5e007c4b188b5123101ae38d803d007e0e04c5a83350dd61ad403586fb097d1dae1d389248e6b0964c4045b392e216cc4a846e787421cd22fcc91f122e245435e85f88b6715442d946df803e246231fc63900d517e636693788b4b00f401f863f0b55143e01e803f2a0107b61ce8385111d01ee35e94a6803f01ec00f85f903d90bee2a987da803f007c01f96f30a1e00f449982fb1256474c2d289271272193c2c986de83db01ec0f68963003e00fc2d2897083db00f401f86e703da270ca80891083db07b44b146e78a1e1b344bf86e710da4e2a373c6270a1e22e4979876d309200f44b1894323a651144a883810e46150c46541ed8a1e193c00f803f2de600f48e985ab0c82241448085930b22241a06cc045187901ee03d801f0a1e00fcb7987db0b2214ec2a8855329da26e44d6899d083a532432a89ca80f7007c01f96f30dce1f6c68185910a76126c28786cd114e01eca6d895c80f7143c398807700ea01e403d80d903da159c4d246e7803e00fcb7988a725c6143c49586e70caa24d2380c5090ebe1bfa374c64f0dcf40c436fc591125d1a8603b807906ad17e63b58962867f087416f401f8b9616444ae82f30a1e007c19f89590ab251fc4bf45cb807e0f7a2c8c03f094a151c26042f3807e154c2e584c0803f0cfc287803f003e14ec2a38553136e273c17983df13550bce365849d0ab2164c9e2864f0d7a301c33e89c0803f0cfc287803f05e626ac00f89c10ed619f44e784c1180e12943278593136d007e17989ab067e143c00f89cf260e17e460389b70c9e1074a64853f11ad007e19f859105e626ac21c850f0d7a007c40589b6803f007c25298de8b27107429e94c8867f00ec01f833f0b26266a19fc03d007e01e403d833f0d42264c2d4867d0bd11a8e360803f09860bcc26084ef131a129437186e9131d1a8601d803f0b250cfe01d803f067e164e2a88456867f1aec2c1850f0d821a8c27784fd067e226445396490dce265c1a48e1d260e24044ce862d0e3a14ec2c9433f931a143c38692e310664e644c59317131e0bd424e93f70e6e1a8419f89268d4700fc261853b0a8e154c4c7899d29e251444c64681808a528a33ec03d007e18d42d545f9894a00fc2fc46158702557a287c50f1309183e13d91c68a1f143c46e45f98a9e13022f3cfed1d320614876450f8baa1c6c03b80750036006401f807900f6079c46585e71a06143c4bb894302e205741c385f9072a540c70e84c1097e258c2f5856f2f66451a2fcc03b21bd179e46585d50036006424d86b5094a128c4ae817312b2057c2ad85413022148c4a1876f070e22c43fc88ff1c3a25c42f2c6230e45175601f897f0aa613043ed85cb8d6a5eda2e1c1c5037a420a2ddcf5b03823c6a2c9c03f2f7e163635a84c08a1f143caa0803f0a6f1a9c260450f807e4fd4aa086a70ade12fa276c6b5097d1336873956f20f112167f7987721dd12061c7944487d3390c7f2817f1f9d0f060a2901a869f159499b42fb92661dac49e42f5931a15644c742f3807e) (ReplayFast.packedGroup 6 0x222e4458e9322fa066c7f3488b929e064444549699d9e40ac0c791848f571b5c3d5403f899600fa4b3ca6b1606057c4f44963a21e44d44b0c673228d23561f088d492bb0734838495b8dae62a437f4957adee086a4a9d06d03623d0239dc65b0e7656d447e86cd1701254618d838f2d25253e763902292931504be6494781ba036c013807f043510d62198434928758d442644c78d8a4e0c42c954d0b5e131c371488b9fce065472247e3a1a610f473847df848a092c19847d198e612f23e1c0e50fc61f7c3e19439111600440654767848e090c156400d801a002c0048007031e1d9cb2044f98fa25c9201fc13d09f2267c01f494181da5dea020c5530aed00565e282ed1675003e11380150f1e032c007801100810e861d09570927b090419648fd8caa6142432c41d30e614f4b2b46338c661f5440d80ad2629207e1769804903b1c3cb4047d3867a5c02222c41d2991069622281a510391eb636b85010fa5069601980351192150449e896111fa21944a78941103e1eb40d2815f11b52196464893d12c2150443249418c5e251a47ec8c907020e1c1c4894111fa082497c82630c825bacc0e493d8a822522432c55112791c0e28487550daa1c0a40ec95b12ea14242228967262e151c25294d52f422544464895312ae0f8440e896f10ca51c44a748658a86121c959481d92ce25d4284854729aa4c5cbd08951088a255c4a983e111921294b9089830ac651c44a78543257d11164b3897d12ea11143ad969d11f911163ad9715006600e4983896f129e189c2a994c512c2250c432881d088a254c98b88c92ac6256a4a5c6332ac5006631d875f28b200646c749438c42250a222c0330072106c3128487088913562b3812109aa252a4acc3e130c525562eb970c80d701f403549518dae59324a5c5672635252601b80392651251e0198039083a14f42244943806e00e42db8598927b00e401a83d9207924e62a0872326ea0a1a49ac64104c60e34c0e820925f25baa499c14d00ed24c6ac687c50f360ada410c6cf07c2195c2ab841f093a2084238492f827a050c7df4019803263c2438c01910e110d600c8434925700649bd492980324eca493c01926751dc600c877091530064454492580325f1a491c0192e0d248600c9742923f0064b91491d80322eda48dc0192a75246600c9666922f0064b1349158032539a489c01929c90f1600c83c492230064498490f803250aa486c0192785242e00c93a8921300649d2430d80320c32483c01925c1241600c934880630064018408980320222481c65d118d16464818591247a10f4918459188821642481cebd1d7610ec75c49018a7a283a3a9c90101ee03fc3a986d511f60ecc1db837506d6240a3a9c75306d652fc1d94753920203fc07b88fb0ea60edc1d9837512074c2c99382e28ea723ec3a9874492035c8448083b3267a543a480d33d06d6079c3af851326321c0a47fced304f2473247dc661311123e60518436915718a435d94ed11564f0247ac71531750b5613487192fd20ba4170809b013e0bfc341889f0d660b52475c21f2a3a08fc38348e78d621a9c35697d891bb19a410d48d9a8ca07240db9086824704ec0914767806a1d9a46bc62d2a450bde02482f68fcb18c43f247d186821f4201ec0e9007907b631881ec8a0703a428148d58aae618243ec70b10f91fc638587f091a71ad499f48d18c4258aa465c6bb2981231e36592fe918b1c3ca7e488f8da6223a0fac71903e902f602180bc84270eac10948258cae2092461c55b2a4922d635c9304901706ec405403b886200ea2f9c0e10be5014e0228052913718e4b2248998aca560a34ec7110d39223e24e94b0891b194424648898e1661b243fc3ab31d521d63af868e90df006420b82492855006e21e97650f0602c40038013003521b614d976285ef03c417b43e3839604dc08284d107c65aba435c86b232a46ec0e78f5e90d721ac95081b71f5521ae0dd81b91f25217e36b965c8bef0e1c2fb446180320f64254830d274a02e4230484f894613fc25e48338a865212417d0cd08d6433a405c04b009a20260db81b31e5d20068d58f5b08d646923fcc0c927d11fcea4a847b2f2257ba3f2c255070a381c29747db86be2ac216ac2d50a9905860b09475049218e433184253136116407e83c700064eec9f283068fa30af411380148f7b0e541b683308f3b05f4bd3479384f6062c3e8477781265dc23b5c4d1289108660198218803b00745328c810a7e30d200ec01d0a8614f452643e38f22204c066801307c51cd608297048df700cc07687768dd3128c36b8d408dcf020403f85e88dbf1b1432883e10b7a16bc43584708d47006435386ff188e092ca6f46a18d821b2463d467d8de2044a31fc0e9100117562008409254916ae24e85570a8259522d2caa7155e2a8c20d84870b4a2ad4b1b8aac8b4b2abc31284870ca2169443086750eaa2ac42de8aac8b4b2abc31288af0ea21d545598ab10d721c7428bc54313a90e662a089d486874c5c552430b844e101c0a480f313910bce16082bf23e90b167bb8f69057a3e3a142c6d71a4109ae313825105da0a120bdd02f031e3b4a052c02902f501e60a6848880ef1224acc4075863e0cca035c095300e570201fc13d024900f60bf97512d9900ee13580d30149007e19d96da803b28a42a08c208037)) (q (ReplayFast.packedGroup 6 0xd9c35b49f593ea468483e8feb176e46b267fc73d2bb933f61168233229927d633989f4985703cc6154ce99dca19cc7704ce580721de43c184412e72004ca6343d199a201140038e5d213e42941e8909c99a333f46684219828a164410c80392eca531c3c1801319ca02c475d4ce58072051400d8e7719ca33a210cceb90432441a66ace8d22ce41cc9a78cd522d128ce7f0916720e628cc8b749f593ea0fec8d34cc181da330267ec401081248ca67dc401288533e67f086731fe533de4fa8673198133d68b0867322f50d469ad83511fd533ce9a780d920f933be0248047211933ae02380431e3933a60a2952a99cf08bc11b9152809f013c11d808899cb3a340d48e5c99c338a472e81bd1ced337e8b88f7d0362429a66ed1710352429a2e5c5cb11b332e478f45c991b23e4c8ca81b1218d0f4621e975f00361e0c2e4880707a10f064cf83c093df3f848aa916f045633024e3c08d2e4d1dd69a789ef138e1dd24e5c141027e04dc83a49c79396271a66dc401079d33663cd87852ef5335609d801a8a1b055411e93230a1a0d5a2e7c5cf0b921704643497f809625fa669c0df01c6012c0444cd1a482101491749bb936e26ec0db81b31e31333e66792d307fe4ae2667c40907f64b0a664c1bd213d331666280e901e23aea662ce8d01da45a2071c0e3198a03b40738e24998b3a5c0708f5481c703a407880e31c59151628c854487a70c34260811507a5330e87a8f5f037a421a628c5c318a133068b4916f20e6102406c4cbba0fa072c8d54cb9836206d47bc4a6b9f4206c48694795806a04fc602811d1e421e543cd943914d632e466081b51c623e9c65d8fa89983388c7968f31197710fc11b84092c1532e67948f9d2eb63e7a535c043165629ac0dc81b1046e033c867848b27f932de0a281391f6532d602580f5011126562e1899499673f2c80990111e0e570c80a4cb1ab4a56847ba49fb952e0e7455a497b92f627ec7804caf8482091c1984c979e9241cc0e5916c8b97172c0d8909a992b4004805900f192a325a2d2c5a51549329e870910b1f96442483195a12e95329655885c51555328675b9229201e459484d922501da5d6a64ad00105863c1a647ca7916822cfc5a288251679322620a936a99031c7c35e95a698fb1f7c2f44015802a2c1263dc2ed169131ce7f58fbb03623c3a633d135235e06a48694c538b3a1922526c13f14990d460a0961106a131467818fc703623eba61ec66d28da32fc5a14c2f83fe0c32615c0e51ea930a61fd92bc8f0306c483445038e2a04bc39f961c83f708d433980ef1c9641247dd904b1ff600cc0228139036a09e428187b70f721f040fd8778816f03bc82b8fc31ca63ffc82d843f036a02dc3c08502984f413496592cf2eb643420edc13f03b513e68268ff31f86401c81c80f309f102de13c80b69843010c7934c159d3e03ac60a4127820a049a60ad153210a3a7c11682792b8e0362602c13f2eda04725dbc3ff01b10f0e30383ed078613025c0c045185d1dae82d8fdb1f861dac8234b43961a0bb45a14b2da10a461c7ae8e9f01ca2cb2598d0dd03623eb2596c27b011a02ba595c1b90362436253dc1b903623f02535c08d0372297e0d88e6c949b050c09b907e89f306cc27c4a398272051c7de497b836206dc7db496d92da16f44bd4a33880a03620fdc5c703f527ee0d98f0a928310fc4a049f59fe6036484249ef808e010c7a349e9a66624ca4e7c9cf13d208d411391e693d3273c8e8822b2421273e1148237046647624e6d1e9044e484a4e5c22b046e455a4e3d15f045245ea4e2c1eb26d1270e11b987889ab1b2c26a48d38646234a4e0c9c1150e0e9c53d49c187562cc244ec3e9032a22724dfc0ad2ac526f60c3818b1c710fa687283e89377419487381b11e7526e61d28b38936f26dc0e181ad037e3c6a4dbc4cd035606a4792400f857e003a4dac17f02fa39522e1c5bb0b8606a40d78f2e9367280c4ea8165141d16ee4d985c30b7526ce79a9061039643c21f1c3fb08d20f8a4d8cacb0ab63122057ccd9015d20a6237882891ff62bc23684691f35143e2878ea711fd164e2c98ec087a70f4c01842c7842215941f082c6935f1b2c4fd49ad873628024d5c31b1405147e369849d0a7a147a4d4c909271d269624e855b0a45268e12f858b0c8218724d0ca090a7a1fc698b8a0e8fd3107c32887f08c5718c4c4142c78192197ca0382c70fd217fc315482981c20f8a000c43b080203b4249882b1052201ca1780012e71267e0a1814702923f8a4cecaa7156a1564554499b813602841724999806a5b0231fc5a12e6a5ca2229c4532b81136607484d90c7e0194c324997ac3a59622e1c1ab0b85265679b90e10362418a4c9cfd121ce063c73e41ef83de08724c8cf5522b60afc8b4498f82c62a724c6c18302fa4152364c6cd0d921b2c5c0498b88364d124c2c18502fe3f9a4c1c40709f525fe07c80888fa740847fa8fdd1caa40247e2817f0fa525de4bb8e4b01e238e24bbc0ed01d23faa34ed26d087e49a2337c66f1dee39440c48e848cdf19bc89e819d1fb119be0c2818d20a9111e426885110361f54a0d8447306219bc34e4975a0ba05f48dd4971833606547f8460f86ee0c8c0b9427fade60b5c3744277a396183c13b827f1d7d183e3078ea492df5c5c2b085691461253e2ac855d145d) (q (ReplayFast.packedGroup 6 0x140c1d7954705762fd469c85a48577342467c83511a3e463c0c4819d0ce63a1a0eecd470b8e173c3dc81dd231e228c0fd42a18b8e34244f785cd0ce6463a147c01b0e8207a403985750a0e142c38a84ef05320a84147861d00e619b49c883310a060c7c18e858d2e6e2424038804b00da334c1878d2d057231442dd88a30f29006e283866d0036178437b85e9279e1904a80807105620f5413289210661006e28381e92fca01cc2ba83810e2a006c25a836d05260a641539391317207fc102873d043a18744e782e12e6e10aca8f80dd0575202e6a18d09170e19cc2e6436d86da0cc4354874d0c0635921b6c1e90aea141c285866d06621aa418f812f0e9a57bc17c8207899a169200dc50707e607a4bf280730aea142c38a858d0a6e13dc3a68669066262e40ff8205053212a446e812f190e006c1038eb5231e2fd464781c7057a43fa0f4c50703d2180c30482a70c82191c429836d06d60cc405283db0b190db63a686a9066107a603981e90b1a14dc1b687150e820dac19898b92e8e5cba1b6c1e90a6e1d34308885306d91fa68ce91b51d3e46e47ae8ff3235a10ec0ce937086db0e340ba420791de273c2e385bf18022fd42e68cb72cfd07a6283866d03d21e1c9e782b10f9e0dbc429817483d312d4039871503d21d0439f8bb72722044c6ab98ce83d312d403985750a0e142c1c087150cda3564131836d2bba1cf4ba3861d2aba081cbef8d5705f22fec5fa81e919d227545528aa9154e24e455941e9a32646d474f908522f617547f9819d03d1081e131860700e619b464382b1264e273c17094ab02020aecbe28d570b4a081c494896d1016173215dcc870c0e0efca418bf50b9a323c67485f9154a2aa45558ab305761fa26adc19d1d1935669c88d5702e9173667c85cd236a067474f4d559aaa2c4241fc3a3107d355e25294710962637a6aacaff06be2c02690c8f9077e348263dcc7b1621354ebe9803093730e6c4dc4d4f804e0274b414cc9a21233247ba4d49a15249541a091dc8f9f18243e74d21894e13025fdc6230c422fea67acb3d05da2c1a40cc48f24e249fc8f6925724fa49e48128f89057a05041ff85ad08de00d4072881899ab483c8818f712b864832615c40507fe4a8a60ad1bf17ad1bde37b8c209323123c67c91ad132245cc8d08f55150e30ac8ad803502820ffc2d68818963748e49274a938282045a543d1ab1eaa11bc8d044d98c46189c58d448f8092011c0218f668037273c22b87512fca305400d848f19de34746528a8d15262a1c29e92ca891f1364339848f1a72237c46d96ee982b171c4e78cd5269e3054b0c8d1d235241f4aed90ea982b34840228c1499cb0904bed8308821f421421f810e99a30a641844c21882e4fea60accf51a3e3484339813b1d3e33948ce4c01806a00e40198e468b9b27bc2e3cc150b9916fe2df85c7256e0fe495549cb809230821e8c233045a3fda10cc9cb1f6204ec7f1401b89b230541e88cd10432006c9054bf598022fd45fc4ce9965633a47d44cf38b9a4d3c6798cf899d306ec0da90c48037136460a8ce900350be607c897f05f2035406d80291a63027c67bc3f125e13316b98940903e2243423c410f89a2043a26ccd491a61006e904801b1d65123e66885bf0802122c2478d39198a136467b4d498272051484b8673216933a660a83d1043133166748eb8992f16ec4764c1581de33122e6ccc501e603ac74b4351992e4d6c67c8c150ce63a5c8b9907d01d60d442e680d88b9f173c2df87789a8f00d401b80331c7533066a380ef198206ec0d990d89a8f493c85281cd245535160d99036982b45bc60a8ff2970f45948b681cd20e516de2db85c5170d350e6778d0b1a7219cc6884d4186e61ada69eca7905da29b266ad35b198a33548b04d399a7206a40d790d89a7341bc0da91429a5f070483e49958b8626546978d358ce633ba699c47b081e345a650c09b08fd321e6438ca101de3304339929720664a54bad90be99834a7c81c929d2eb64312650d1930ce6463264bd35b19f245a46608e8c990f328491348d991b2325a2eacf5d0baa4212519cc2b13ea28ca2eac1c92325171e1fd85d48b7f171c2e685bf190d347668e925d217e0cf48f94d1d9a3a42b419c908e9a3b0cec1a091e093770cec1a091e2899b26ec2664cbb99763d52478cd1d11e229ec7864ce78cda178467385cf22f534c609c8145215930062e28c009a5f2cac7a141db83b61edc3cb82b72bfa41ba696c07111c617a4a414d27a102420c83095c31e3533be67781a9035e433a691c90d0c39348683986732109347e8b58673236934769b381e4817b19cc05e8f149a3754042f04ceb808a33aa68cc1b91e3133de8958673225133ce67b8cf29a2f199c67dc47f08f610b41f8493196563db478a8f3112623d8a17bc0f103ba1ee43dd877905ee1752677d133036a41a2478c03901e233ea477c04519dd23b633685a491d311bc93148e391de23a447888e3119623b268ad19b1ea246648cb95c321d132c60778cb0936f19a413344cd899a26dc79a81c920c133e667c8fea9a2727bc615cc2b196127be4fa89ee9a23418c0d790a29a1706a40d981b5224932de09f8cb691b3236465c81b92145329e659985d194d342683e8feb235258648d0974521d534161e38003054a0aac14b85a72e6e18725dbc7150e7e) (ReplayFast.packedGroup 6 0x16362c6946a85e716fc02585070a16006c2e687cf12fe091c17945cd886201cc38a8c2f317116fe699801a8b4b39ac0c78fbe89f333e42e682950ce6116674b819d23510ad6978847b056a09044bf42f392460cc2154c2f305890a9e725819720910a860c781931dcd0a568b58d5b1fc10a460dd85a48037142400d428f894a12c4a8c97ca83b70414b5c411785220a8c30e40bd854e325a05bc55728fd025e39f94f680e301c404b8ed103323be204bc195032e4a22038ce9f230e06848da401b822e141c05e8641003619b4bf183d900e25d4c05b82b280e302f428386410cda5f8c1ec8117003601c40ed86e70dee02fc04b82ae83b74e4405e4071817a01c42ba951f0a0e190433697e307b2045c1e1801b053a0ab437b81db051e26543f441178a0e02f433693cf272102f605e95b7022e01c42ba850b0e6219b427785e1049a0f4c1508131051b34e40ee424d8cda178422c4239a04a05f488c4117817a01c42ba85070a1609c4398866d09de03f4bcc9797009e045c1e9951f2b6e0a8449881dd93c2277c4ed89d91196278a08bc66d0a0e5e5c2ba801b0f8102f62ba801b053a01c4283850b0cda0db42f083d3022e02f402581db03ba01fc09781fd804a035a0eec1dd0111076e2e3829d021e34e40ed876a83bb5654097810d065d045e283850b05f202f6398857500e219b42f0801b053a0f4c150951f1a722752055c5370e9901c6283850b00360a342e7860f2aba01c41e18641012a15d428380730e2a19b4bf183d92d765704ba99403101601fc06f95950dce040c08982190e7e315410e89cf0156344c0f287b70f2e046464a897b049a13e2055c335017a02ac0c88199192a19cc82440ab939e02ac3398818817b0cd467c88f1033e0772038cd570a16006c2ba828d0c1e55742e7850700e60a5405d82a92bc21134adb88ed00e2088c121823903fa242408182190cda0db42f085bf091e22041e98a331962079461381170f76405c05e903e910319b42f087c197ea0cd649483350322066482b4335a512064c81642a9a71e05d214ac01b051a183c38a95c1052a0cd208ec3d304320aa40f28c270f6a1edca1c87970f820474816905b1ffe3c5480b88812e4d0aa68b78ce713e90a5604a8073052a0aa4690861c866b565419a48f1a2c619cc8bf460f812a184c308874110a6183c0ba45cf851a01cc00d87150cda03f4bcc82912b8223c422a85ce9253461c7f9819f236923c607e95c12a32025438a873d0f2b044c0b9428d80360a34285955d0aea0ab433686f706da082447181e910a60a741e9879491c71824a9347958a0e142cbd887952746026c025830d31bd043e8dc8e9f235a46d408791a68f2b171c156829d0202238c6138795053a30044768223048608e410c88ef11e20bda476ccad0111238e67c8b2d22dd237630198c690170c346a9428d8a0e19b49e7939105191fa6b4a89e2853b202c14e87e91c7206847f7480b901606540c881991c9d202e8c18193032e390a3f4c19f2c5e3a6a14ece912c5e3f92146c50b00361fa414e8241051a5464641835702f30cbca87831f02f10a363f4829d00e61c54405828d1aae1c54ba3946702e5202e308874110a653a40ba47e98a0e006c15a885303d2173c3cad3a307b5173e2c683328a07461c7f9819b1d3d0f4e33683d288b32fd421bc43708b244fc0be905688b3064c0c18fda886f33e487981892369086665b821887ab3fcc74f818521e50f4e5298a56849b19cc126436d881e0fca149c2932a0d0d46aee845680371d4400d430f8b763294150d0f3235a46d47ae95c32371093668e8ab10b7a2a3a103c66931ad07764e78d1f132102de12f94ea8037141c336801b03ba0c9463e8325071a0a7c03985070e2a081c67f80b6840f4e4428383f30aea142c39884ef098256dc2548207025e09344ca88e311da02e405d83d326460982126ccf91a1216ec6938d151a3e329409b843b234e5c248794207812a5cba0fdd5dd08b1077600d82a5055601cc2ba850b0e2a19b40ee83311a360c7c2f095b7025e474c1ea96bb12425cb404a8741040d077600d82a5053e01cc2ba85070a161c5433684ef27220cc46ab831d0b1a0c7caec95b7016e04bc3348741099a0884471824d011202ec2d240b7852e1154682401b8cda006caf4801b00e615d4283850b0e2a1cc41b685c727220e3419583250786355c3e781dd2bba1cfcaca932306ae088c0f483db005200b405297950542202c47780b701ae0d420f4c64708bd077628383c32722355c2ba850b09de130425481e902ea10dcaca9323025e23bc05b8bf51a7102de2e381dd184e02dc451830f20ad07760ee813f03f510de22b918f0b2228a45128a1f1446232c50e40b7980a02da0f4c4c10952141c1e193911aae142c0f482a1ab2a4c8c0979149054107a626084a92e5e026c0f4436d8036142cb5a41e983d205d409785ba861f064c0cb8e528577063c0c98e2e83d32fd43f4401b80e6141c38a866d00361cfc0f482bb061d0d468c78ca6861f178437b85e90c82540403882b107aa577413289208577141c9e742a7932a1692147c575192d07a6147801b0e7e1d040f497e500e615d4283850b0e2a0aec14982a70c3a62e410284a7096a115c21b809f02025cfa15dc50707e615d4147801b0e8207a4039850b0e2a19b43e7981d2722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0686e90a70ce6434a37bc341067a49821b8d0c7212a0ce485b41ab86e21bdc0d587808def3cf40d48f2885ef0bdc2a182f70a7e2b922f1cf77214206f488545cd85a24d7a2e5c24d12c6060c2424351849a258c0d48c6706a219cc86e45379d823bfc3398eee83b74dcc5fa81db144a3f72286d01920be19cc82744c183563e4a25ac9d9144627744ed882113c11216966924d0ce64b6221bc29f2ff90f0e66183c31e8a06c4838443185b6255a1e1c1ab03523cca1b8d07d1eaa06f4875435199ba443a162c7e909090aa615482c5132a489a19ad87b07290c3e80c817d221d0b2e8248eeb030a44c2126d33922e101c689e81a921ad006e12680710ade006c39f82ca80370934038866d00364c5c187809b02e6044499a866702ea5ec42b780ab0ea21424283811d0aea5c64277921d292a11e4c6f86090c364edc1bb8c7d0b4e33941958c87139e1734087430f9a6601c2165c6670e2a01ccb1081132f6232b4148c173121a3282126c75100e2006c336824d0612047401d880b0bc60c2409886670e9a34cc35486a700965fd4165856f022a1304ac88cc4849b006c038811d0ade199c14684ef00e215d4284824d003604741ca83e9021d093600d8071023a15bc333824d051b5254ac88456849b01c42b780730a12006c336824d051a1cfc333856f0a12141c38a8d3300960a4403996131226130435b8c5306e20c8c691429186ce31f2146d3e30cce1c54c598d330dce182c981424d803601c408e85750ade10dc28484ef021d07ee76b818f20650476b59866708fe4bac21880c0821f286450989a1265e285a05ec4250c86117a05dcb2b11da3cc2055c4b12745003e09d800e80e302f42858071015615d4aae801b25ca037c03f9763017654642b796b30cda14241b6810f29065ec4aca820b0f82047205ec0bb01561d442ba856f003601c4b59866d0a121cc4277810f290602f4b3a80252fde0c3c5fa83350519043e37b9216817b520c126896c815715bc039875100e2006c38a8395063602ec05e89cb06de043c22a80aa821f1c5430186110e7a07ea05ec0bb0ade141c3a8801b072a0c6c2ba80712d6619b428484ef27c6547c184866d18fa520c44040bb803615d403896b30cda1424beb80c301825ff401297ef0dce02f2038c56f0cda142405d83510d521a9c3e88c7d0a6e0f641b6873f2a3e54642ba84ef2c06043c14e807126c212d2087c0bb2c0619b428483510d521a9c3e88c7d0a6e0f641b6873f2a3e15d400d84ef0ea20e54c3d829103ba0f4c2e5810f29323302148c0bb2c0614241a8873f0ea2006c1ca987b070219b435486a70fa231f429b83d90e7a547ca8c857509de0f0ca0898452b2a08f4bf88295292e51b4148862312710f0e3a8866d066227bc99397f719ca0a4469e829486a302eca8c85750a12006c38a866d09de547c286829d0a0e115c1a883c307b20c6c2f081dd096b0f4c0ba84b48a1b1c543a8835106360e5225acd39021d01c60ee8ca500e10bde560854115750a465fa85ca817714242ba84ef0ade1d4405d829d12d902ee285850901765ad405d801b0ea20e542b7951f0aea142414886a72a8219b4af4836d09de5044a8e822312da13bc2e6843713963b52148c5750cda142405d95e900361d441ca856f00e6547c1b684ef176e5654a08850d190e088c2e6896c8177006c3a88395063615bca8f836d0cda14242ba84ef04320cc437b84b5180214dcaa08309264e171c4e788ef0522272c21b80bb13c60bdc4788c26896b19b400d8751072a0c6c19886f70ade01cca8f836d0a1215d438a84ef096a57745db873d264e0a44184826919c90a46148896c9467518429c4a29a64e07bc19849ef8cda0cc4bfb97f512da2fd461e82948a0713bc4b64295852a27bc0cb81931c7d10de21b89f4856b0ad4281476b83b628947ed42fb8ed60bec0bf8e3e944b063c7434a2393b2121c4eb496d9432285c5058a0d12da284a2e5cce90ba913e62e58b868523273c643866d1d6a0a4427c49f593ea288c725817f1fa5288e0be818f1cfd27d68758e97030a3faa15dc2bb1e2127be75e818f202524e65538aa512722aa24f1c5c7113a27ba21bd18f0ce610da1a8c07306a1277e137803093970dac1ca49bd93d60bb44f94995858647523cac7150f292646490832e92f742148dc81c121e51336ba984cc92db1ae4a61400f867a003a498c6672fce33da494c045139523c617b8c2b27fd23b60da8fa891970124022907a910322045fa843703b9227669c8d35103122064ca85ba903334440da81a92219202e1688d328fd3228c7eb817f1c9d006e2b7801a87d322741f489bd31323f1a3b5c2fb1f9516fe73c818f1f9916364ea82f3952e0e1c55940bba6b602ec67942b5b01a3b440c7902c83b705f40bf8e52817708642e38c0126b633e49a79469008a076a00dc01b0cce0ad417980b9084a525405d959121310bce15a801b0a0e5d4c68b42b580360ad43239836856b141c285801b0b7e0bcc15a92f10b1a564429b458d8cda142c2838509056a4bc42c6860f055a509c3c386412fc5183e124897e8b1b0ad497887150c1e0b5c2c6460fab2213da15ac475056a238a179c01b0a12141c33682f30a6e564497897372fbe173e10487ce8b9b3ad427c81bb155a2ac45518ab30a864cba179c01b0a0e1c5417992f12b22) (ReplayFast.packedGroup 6 0x11b42348f52992b188c9ec42c985920b4c30e4c3ba2f230ec86b81b11f4d323e0e28f4e990f515c15e82c11edd320e0e681cf1e6524ee863893b2541164e2c9901892a7254c64181bf03863cca641cf45039241c24a9cf93218e06f489343b987720fe41f347eb93e627e43f58a12927324e480c45c3901e0f9a2ddc5c30b76254c0da8d1899031094a304c3d830a258a1a8cc3d1abe34940e38d50849b0d44126493b839607347c9435186a224ea63ec10b2af126d64da89cf0ce634ba639cf8b304920a6a8e8828878304fc1e045c382b2170a633c70f311531863148c8098b70e6ca0f40e98abe54fa006c0e90019207e313881e98ab1574c7b4463826e118a093c137024d28e609f8a388c7f091431f49558ebe2552628c6252c490bbe01b82ee8d370e8c34d4c4b8c9a593a48dc7191235310e860912303824a6a61ecc3d035e06ec6954c3d9bae06b469d4c27984e45e40dd81b5218130ee0da81b91e59309ead691b2844b309c0ba4213844a084c1cf8ba0985f410c89681851dcd30ae165846d0fc512d61b584b4984f1c64a9e4c219cb206747d84c059c4a067478245ada19a43642d69092970b0cec19c90908a6b6154a30853496635f9498b957a957703b466c4a8fa5a257ac9284a6ba30a46cc0cf8ff0888311049648ef7087a4ac222cccfd229608bc8b042a1854211624a7ca6b129e28c42b18a3e94d7291c52885571479289662d8a250aba15646214a259896158c63047e98fd244c2220c4411dc610ec7764441887e110495449cfa37245b433991aa936b4384879867321d526864d080f101de48fa4d0d16d01e646aa4cac13f0231263650d897b941e15645064957a36646ac21f8e9c91ff405482d8673209523b690f928d0ce649f2451c8a311da43c40c48ff091db26340c98fd8914744f482a817d236520a6ae78221063a0cb23f4d10b0ce644fa22cce49032e410a162c2c50fd21164739819d1f8d11660c681891c710a9e15384591fd50a9e153818f03263baa310c6210c4e2c323f1cf111c5e061479f40718fc601c40d781b520d51f8e8779081038246ca3e9ce731cb2070474e46a58d4a43d484381c123751a9651281a9035e436a281d8ff236e3bec0bf914085b32aec95941db951e44d200dd51f0fa6154400d410f9a6620a200dc2d9003619b40ed810f05b203f4ae08503003606ac1e188fe86a306e40da8f3285b3140c087850912ae1f4c00d87150cda228cadb979101ea5b449b7974905b21a9422795c12ae60d4425c87e29147006c33683c311da025445186e7017d255e087801b0e2a23fc9b786a52c3634ca47fc10f2b6e006c414c36d0ee91f8e6108d1a8fa7140c4ab477589ee2a92187c30f22e1180e886846d1e6d140e61d810e89ef23fcc6698ae896b0e541528330890b12144d08ff4890b064c4ca41dd81ce03cc7be410faa3e043c2a881dd0cda142400d810f1146520c17c866d13aa0f4c8de90dd036a4b6a0eec15324ca043c33685090036228c0a9857108ae520c5989591292a13bc29b850d090a067433681e703ba0f4c07b8fad21ba072c96d42f9b1fa628205dc0bb2f85093684391bb03963d7a0cac5430a7e2e12087d51f0cda006c087819503b75d2469982d10612578cab382f8832b006c087819503571734a43935e832b006c284810f0cda141c9e78c050aa6151c25c882909de06540ba81db09ee0e541f48a0913aa1f8c0d541958cda142460288290036043c28393cf0aa6151c28584b9180213bc9fa93212d6a0c2413884f703b653a41b58775032a140a0edc1db14d508fe69c897a821f547c284801b0cda08fc9b786a9139e006c41489b5180a14242778553021d08fe41484b5180a142400d84ef0cda093420b85e90dce57a411f8553292e1f4c087424d803620a425a8c050a8e09340ba93f5295509364da850d049a171c1a8985d12c512d6a8f8c050036142433684b5082e17a42f084b92ce2180c3a286a918f912d600d8829136a301469984ef0a8e23b425a4c05803620a42be496d81d603b492148298ae214240a9801b0cda079c93280f70dce14dc2868485033a006c699836d12da547c414496d91fe10fc50e417b82f64622087c10f12d9273e20b8c7c936b273c12647c1a6e626d43e08fdc92af006c2be47e3980a255c21e87e3036a3bf2602cea1087a467a414cccf21a63bbc82792b925a220a47d04bfb9ce2063c7e24b318ae257ba0cac195304660920cacb31032a064453d8e2096633d2c79189688eeb08643ba89d502f62cb60ca81911ca91dd60718ea10eea50bc8d7919f2e363d7a595ceb5165645e40da85a496572cac0dc81b503263c02595d81f033a608255dc46f1f392a3e7d081c525a129ae1e184b494af2824529c4871415289683881b5228916fe2df817f02fa3902511d14120b2061477d47d38b8e1f4a4eccc731976063c4ec4819903260b24f7c383070e2c4a4f1c9210665276673381b11c5919063209834939f14dc0c7850c91db09345988cdf0ce623b24d0c199205d26560cf918892af3e540d890ca9273063c76048f1864200c2163c3a5058d23b653591ae83f707ec8c648a3882e17a41229216910305f40c8912085f70bec9f34483884a120a3f4c8a3058a060c0cb8e368fa71f4c3f4936c904306140c38ed29017191c15947e98fa605f43e0c18f1d11)) (q (ReplayFast.packedGroup 6 0x11366a4833b0672422a1dfc44d077d26ee4dd8b852161125682a819b1ded117e1198494832f065c0c98e20801f003c889442b8c7210ac22f4dd3880e13d45f484969b9b3aac801818f22b128e638c989c880b28e420242ab9b9a3f7a14bc2970556187263dcc7b180d36ce20380629adf3b346d9911c801f41ac79f910b001e43ea64bd7f9192e06340c48e40992f39e40ce8fcc950f1b04a5446438c8a190cbeb42d985b211a42368f96949b325c5434405949a35bc09e8fb087830f046e992c7080a4a9a6eece6f031e3f0a6ebcdd71c9a05fc7ea4dd7831e05f47404dcd9b9a38f40bf8fc89b9b063c0be8e74933f375c87042399b9a08e21e0c4071bb905161e0899f0289376e6ed91809bb3376483b4ddf97222f541af8b6891ff03f4169980891db23fc4764dad9b5a2fb20a2d175028205147f64ddd880210249574dd38806102c95548ff91fe06444e741479ba6460209fc13f1fca050c8c0413f828e04fc8134239847245fa6edd8b7223537667da818f1cbd375e0c38fe09ba7409c0c78eca9b9b37340c081911fa5373687581871fd529ae53592869b93128cc8198929b8b101c4e44dbb9e1205f479c444fade65e8437440b381fa02cc2274db3830a40a2225c4bd089612fa22ac45509851e463c897569b63061482843f586da0fd2585cb0b17d936be1d38b6c9a2b127468a4dad979e121c5e04daba4424a6a6cfcd9f0aba368e2ac8bcc9b4336849064b4398f658a45a14da1a2c2064c805425784ae40748bb818f1d85095e12b8193032e390266accd52415367ec7b8bce9b3b0b141b58ed4962747c45ba8c03181a2c4c5a584c78b7a131a1ddc6632d664c741dd4d9b8b0a196440e42058afe0e34985950f040a5df21fad42107e9361e35c98e098cf18e422f4b19ab0e55acaaf8b18815302a43b14627914e4b8cbd58b6a888f189c12a81631b0a14fc20e80ad088d2c561c181e08fbb0bb459f40418ea2010231bc6370eba1ca2371c5530ce31d6c6cc45c19df64a2c0cd9058851b57bc14644d38d721b8a230c509297108068e994d704021182245c48b17dd1236a818b1489171f343ee956a88e74d341f9425d87c2195c3678585093a155c20f8d87109a212c4119417106a11cc238848d2cb6134c26b867109161704bc588c518ce1e3c12e80ca9b3314242bb47218a821c826c3c5571b0d31460cb8c5088c3191c2304d95afe660623a7c74f283924b649696848bff058c2a083630be21492263cdb52fe6207a19bd85b066e131a1b1c52f114e4f5c0b185410a4a148c2ff869f06c536463b788b12abd363620f937d050d362e2a794d49b134a1485e84cb251d361e0b1981a9b0b1274c7d4d798ee6502a2dfc5bf1af1360e15091a29b0309a4c734d7f8d7212744324d7b8da60c54a1e45558a7e111205ec5550179264ea0d88b30bc926164c989851d2605f4722497592ea45126bccfe31d1e06148714a019dda412c0c791aa8e4f3ad439389699aea25a2242c48514024a2a6bac9711d3a06447284d69a312220481740e58d6a35a2007c0e5001d0b0e16082c323ad184630486110d0d12862a784a0929b25349f74d358c46561261ec50d187a14da5ddcbbb1a6a46426b8cd4321ce07348304d6f947229347f64d6d845208cc8ed4a93846603945494d69922a0dfa5facbf517ee5ecc6034d67806a00cc721437b86f654ba052d50f014a26426aecd5d1ab206fc7974d65846658fa6b0d1b1035a4a626aec1c31ab110466ae84112f01357e30486110d1535763318cfa9ab701240218f98977734d45dd4d599f2244940de90c2988744f486b81bf1885355e94c90d5037e44e2658c6391961354e09e814302923eca6a8cd51035a617a6a8d125036e3d0269acd351a1641b40dd90649a8b1bd435b4d438382071c83c4d39a1ea3d7c0e191948de31bc40a6961e9a6b06b40d490c282470cec0914d2fa54206cc86d4d2d94f63c4a52fce9d14be38c2693cf91218606c48c84d2587524f42208c41108f5348e08296a29a431714aa942f5870e0bd268fc6b92f690a6e14d81e8977743c40df908289771a9c25d4a6b94d6064482a4a01890a46dc0c8905893a727cc4e98a0096032c045dd4d1d8cd6268a376c6ed0d6d29a625284bc94b729a44338a5a9a3702048a74bbb96e22eec5794a0193ce0e94500427384e659d2372c6b92ab11aee35d86e49a3358e43454d158c9e4c342944cbb815a048497e8e5f033239aa580ccbb173527be68a89ef16020e245cf4d15940627ac1c28a188d231af43484849883e2124c714d139eb607248414d118c764f1a684c6090c221a3223ec66308fa51d2682d05d1dfa063c8dd4cffa02a063c75f45a58b4a420267ed1451dfa061482e42bb85763d623edca850fb62a5a679ca03142e096c4fc4ce982b62e545b6825b17dd339e81a9123030a3b624efc9df1fe23a740c290f093bf277c7ec817f1ca1277e0c7817d1d09045608a826d13be0dfa41bccc5106d337e86b986b2279337679982bf2129336686781b3252d334e6a28fc0998b105c3474cc397360d7c5b8447dadf611f2660c90d08fd0c0617f830101110c161818305011132ee1ce8b70996f198cc198478996357bc3454721a75a1c8445393d725c639ea24ac2c10929077e01381de994f61141984bfb97f6421a650d5110e510bd631182f4992f) (ReplayFast.packedGroup 6 0x1d5460880030a8e340c266857f0eaa2ad425484a70d6a1ab424d94510a76033cb1186f10d9205640ba95bf2f624cd443c83c5013602ec4ec867311b20b4c1bb83810bca229c9eb888715a211ec6b8847e85a753ec1db88ed05a611fc56846c9800608fc2dd961b13ea2a5433989b5048e0bea067c7551a06126ca2886c92f624cd443c83c50116026c60088e701c65ec40ba81590df2051431186dd13b237cc79084072a1e0e042f288af114e21849eb80cf110e61d456848878a462fca067c4fb107650e42da94cd19d61dec1198229045e236433b985719a2194c0678f608d931be43aa8d030d5a514436488e7000616ecb0d83b315291b2668186b50d5a514407288e70006051436e85bb2c3630042f389f50b7e101c27d8841076e0b6c44f82ab0b8e011c44344cd9a06151c2bf84cd1a06514447344cd8c9e1cc4a2884cd1582189c692887912d253ec4d646278ac2318a266c73128a214ec26686c92c462dfc4d3862711da328e2b0856717b5269e1e084051aba34943688223048e15842b38c010bce171c4d389c896ff245439886b50a762dfc6ff873129f626744764b7f81ca244c1cb83811a6a34fa364c4cd0df21b22266c73102ea0ecc5bf883f09992dfe398858d1bf91b2632786b5122a1b246fc950f07022a2c2f28ca30ac2159c4538b7f25c659826fcc7311bf237fe1bb83811bfb26745454df98e6253eca8746c98c9e039448983970702179445392e30d9135764da80e4951717946ae88a725c64fc444a86cd15152b065728adb0aaa2b026fbc64d31a937ce6f98f57037206d47954df3aa1246c26eec57f0eaa302a680cd0112d1339676e8ddd039a06cc8dc4207a64e33941034df1885e61d26f7c8b90eda53b45084dedb08e280a4d7c5e5114e4b8c9c597ab135d37ae5068563141526d611f85bb2d62206444e89b49a2b0e1c5cd43b1876634520fdc3b103f5349636889de8c4f13ac1c094fb0c4e2f945ba85671a49189e6ae85e51946159c3134de780060c6cb36950e9ae35e241f84d5d8bca229c97192e72aaa2daa69fc64f2f5634fc9c448ed92d255dc47649adaca226b2151c003054535462b4945e9a9f19cc17d47c18ed610dc3e042c980060c2413482c90669133626689848fbb1f745844d438ec215fa685d56b157d14865dd85211ae2342c8324a95977635c468581bb152934fe3658a8a9a0306ec0e78d009a2b0fa4ba988fe94871b045214d019a7e3d32669ccd31fe132f636086cb15b1323e0dd8d7091ff23fc64781c70376073c79a4c8f91fe354487881c31eb523fe47f8cbd191e439a65ec1af03723cea47fcd5123210a8ebfe82a311fd328e2b383a916d52e064ea83a913f12dde2b48567145d281e45393110bee2dda4d6cde71db524fe5678487158121c64d68a068ed30edc19a46d1aea61b442dd46c98d924e22368c1312d2e04ca367c003052e6212214c4010851078e09c81e2836f0e5c0db44478ab234521c1c383088d11ce96f84728d6705646ae460d8aa224fa302c8932f9d14860d78d4286cb0c541b243bf81320efa0d1c53d271a4fc4349841d0d32068c29045c3863621c216ac66505a9099e6a782668b1f1b3c368458b87fa2e02000c19d000110a621e80ed2ebe50d424c40738b861da2001c00300e5017e2dc9552800710a4306805f0ade15c400186051a0264ac343858b19465aaa2c5c56f000664ac2b8860d0c0a1a1c0018cbd2d5510a621486b30b16163c680958b06653406680805e8853017c2b780030c1a1acc3028d01053e64ac34384289a0315bc30686052bf2000c2c58d009bd3006c50a486790ce2aaa6b1c83f13a91ac65078a1313aa28344128a0a83c706c40f140038d62000c1e38d028e5f190c39740b381fa02ccadd4d3f9e0a066c71242ef84f20bba214ccaf085134065fa963a997b358c680817d031e34fc2cb8cbc9b77198422c45a7b11a169c1ed4db182be05745ca4d83883a53ca42bcca5155d19ee33d939486e30dc419d88569adb575c3474d4d8c7e0f5269cc30d0979338e7788db1226d316e5428c5b152d27366b689cc995719e433f972c836f34e40db81ad1e89314e69e8aae970b06147e2445188a2314a54ad0791cc205fc8324a9195221b1c3668af695232a443608a94919701240228b851195328e6558ca31a9a066c6714c05af6208721d8c3b10ce63b722eac4f90ce63b746ee81b30ba90aee0cb8ed5036e07246108c26832f0aec0cb8c049853009c010802504ca1dc24cfc1631551220631d86612d0e602237bd1f90dee431a3b5cd6911021dac7fa495b9b763d3222cc68f2bf61a32150cd8305423fa40ce8e948303256c4cf818103223f2a1e8c45904660f44116817d21ed256e8b1900d02fa441223ec409080e30a222ec45d084a564423e445580e61152273cc0716e22bcc12d8a9c80a31b5c27284e700a2256c3514ddd9bba4212644d6f319121ba26f3d037031e46426f2c665060257e2543ca8702b5352601a80392081215e1a091e88b83170442b81a1033e395242bced3033a40ba3c8c5512ea511362268d4921720cf48f5456d8ada1e4442b4dd7a04a3b240c7917e910322040c390f4965b05ec5968ea103363fd23b5c1811fb9045625184e509ce12fc1de86a90229179e6eb85e687ab1dac1ea4de389fa15fa6f0c60b1c212e167dc817d20cd))) (q (q (ReplayFast.packedGroup 6 0x22c4ab189712abd0f061e08b711816158437843c182be249c00187190636379c42f838117ce156c1e0458f8d3e163a059c0030cc21c5405995bb010201fc6dd495b9efe3d9419e8f2487bf0fa4ba9895a819f0f7c06789b58eae15fa4cfcdb11337267c54b481d8cb62e049c443df8a8e0f7a33cd7d70cf10f7e1ef8a19019e15fc3af83df133620724d7ca1714060d7c4fc499b8a76262e50b899b1315269e510856113ad266e4ea8561141d262e4a78a088507286c50b828312f6253e3178b810dc90a0e1418a2091fb2e0439b473b8e7623f451a46c9941e28343648a128d6b55acaaf8c368bff18ec35a43df87be17fa345c6350d1522765f88c0d179215840af841d0d825944a79481d903a056a245c89d09162f3a44ec89d0e422f5244ec6c10d724bb4bde46b5a9d223eca0746ad8ad22f3233cd7530182030c2dd802500fa04ba33aca6d07122aca2ffc5470bfe1a8406785470cea17fc33c899d000618ecad584bf0d5a1ad42538c29006209840ff833131b216ecba9959f15291dc663a855b190919e6350800302ea098c0bb97b10c7656ac3b845ff8cea151c40e853b0cf260742ff8d250b1919e633c8879097d19e60ba838d12d117fe692889d1566540c2ff4675819e15fc2a3881d0a7619d40ba839513de253c4c58ad1144a50c462a86b91632229c9eb93110cf22eac5909301158d262e1ca817507760fa24a7d87d223e05f48154675819e15fc2a3881d0a7619d44a78891061b25f4186498195b61564572497d99462672186c30d18ea32142ad8af8929f033c40e85470afe19d44be88910a8e14ec4a7898111721db458c89df2ea60304061802500fa04bc2dd8acf0cb62b024c0c9df2ea60304061802504de01f4c3d812f072e16ec65e873692fb033c40e85470afe19d41dd89de91230e04a7a46758e3225f433a86a19b3e2b4233cd7cd2f7a2b1233ac6752fae14ecad581731aea000c0ac945b129e19e4ba386830d4222445678adb11422b92448c09b02b225a4a86899b1122313443f8b588d43056458c88a727ae4b8c9ce86a1158e4e6456946a1aa9e25a4a86899b16a24e645aa46798c96199433c8ac118d222443998c23189a31dc5938b59131622f233ccb19114e4f5c971939d0d421cca33ac6350cea19e4984497d8cc656ac148d7b10521253e608830d861a2c6233ac0030c6a5d1c33a45ff8bfe2aa244ec89d15f117fe65e807b0d7253c497685ff153501ee5758abf00f62b62448c8910ede22fc5a583ab120655443608c70913b2274573492daf626464a86930a91231494448841d1839207606786998ebe15fa33ad5ab02e50e9e54683a714fd13ce60e8c17185a24b414344f1893e284a248ca1307074cbc264849e850728b4a788a1e841b1ae4c7088ad10b222bc4308623265e22d4625981930b6011c1138491129d033e2a3820d019e31fc5318c31083a0a0c64c91f10afd0a0e578815f0a761584aab40cf841a151c0678bec849f17dc5b840cf819e08345578c0728a2083e107855b17c1083e5f0947f17890836067820d1432151c5078a1713aa282429d94510d72638445393d728822832106c0cf0a8e0a0c5f882831566350c34c82830a762f24a288b7502be2f944d2884b106a2134362849d0ab6048444784d709e213cc6018861282e2f943628625130225f42c2864d0b7a3694c0c8db5182a20741078675041a0bac0798b4b295e199c12782e107060eb45cf4699981a0a0e141854717de151ca288bdb16da14ec5f583378d72638445688590e1619342de833711690a0e29d89a70afe1d84a28828315460a0c20e86b931c2229c9eb88af282e2a9c6c285a9152e05649f18a8514f236d45564283a8a20a0a24fc6c31bed0a0e35c98e1114e4f5c0af89a5177e1ae4c7088a727ae057c4d2841d3016149434c849f17be1ae4c7088ad10b222bca0b932f189637dcc2d8149050526b60af89a5309e149420e8c12934f14ec558945102be2f1c4d3855b17c5269e20e95150a4a1dbc45885e507122fe4a818b1086170c2c33a494f82923712493c5611929244e57c864f158123b60ba88ed1766322c89a48ed984a121c62748c782be532cc27489d95ee2b0ca3f8adc8e732afc55c8ab70d7251f2067c0cf28a2151c6ee8c0917da1ce45b8488796e2302c3668bed0e722bc461886270752057c6c147398de215642b08ad68de32abcaef8bc48d93195446343c198220f045e545dbab2e2bba291cdb11a7512364ce848d0c9e2a9c55484cd8aaa2a8a246cadd15ce2be456195290bca53b41c4848d17f9111600194f6841f083c2d843c1aa5a1792186c8a727ae2ad45f38bf328822f2a169c7550afd03963278a0f1412111450640cf9a06126ca2885470a76033c2bf875501ca056426681571436193c5c082d2847f34b4c1040e5a8a2239c072415782ae291c2ad8a5082af15842b38a3e81cb514426680e50766148a072d451099a16ec11f81572c460394489839707020f041db894f072e24542da86b501a20b6c069830d03e207cc12289270bb6296c4d786268783286c327873911721db42f28a4f14561114522423f80061ab4a2886f90de20f042dd961b047e26d4291c98d177508fe11f8223048e206444e85c70ce641f406c8cf8899b27744eb89e513b6279c2ac81a285a71ce445c93ab0a46283a067c4cd0afe) (ReplayFast.packedGroup 6 0x186c97840b7878e0564109820f045608346038acb15ae02dc55e420d8c46090c12f855715b22ae4472820c84bf2b245668ac5066e2a22121c69f0e71083e00182390e2a083caa08225022652ac0b980950d35083e00193a311f21c54354873d041e19e414b94f8841f1cf435493a311f2090c12e8c07041e31242b28c5e84bb13ac12e9499292e1b9c0fd425d80064e8c47c89d90d3628e40a380e30c9217542d18ca68487000c5008969070228e430f8723114e4f5c4d68dac8473000c38a873f1a81084e00181590e2a1194333829102060c8c089873f2b224bc423d84190c360ddc1c082130302229c9eb822b0b522b6455c88e515ae08361068ad484572b4c5468adf15c20cdc5714213ab2213ac08d9753028e038c10481fb180e083c5f641fb99ca07ec0e681bb109a2e1a08dccd32ea62804202814701c6046c672847d0f36205410489a1092e28043398cff139d08266579664822b2b6c567825d15dd02ee5728aef15e2040456d8acf15ea107c36f40878176021c08a87da83fb2afc54f8ae31b0a2b6208ac0cf0a8e02ec0a381148303557c68541478636607449a838d065e4e8cacd83da828b2af453a89bf15c1045606784b70a8e02ec043853b022904fe6d78b40822b000ca7b81450cea0f1c09f8ab3022a2c6445788a710364b8c0a3839730f609a453683a7138202b44a54147a77e2ab209fc3c70afe045426297d70ec204fc4e58ab300060dbc9d197b10d7e1c641e38b19115e229c40d92e3028e103416b83ef0c6a198c9db970b14720ba420c8181138218bc22480ad14d90606c5693bf1501051e00193a30d7e0c6c1e384e5021650a40b994b5010a020c04d80a306620f6c514937f03e618d416a8a390c964e241d389c10e4218cc537413f827e4c2ca878dd71ace051c31f8243264e566caca840709ea0ad46e697411076011c1158dd90f42371444b8976822b2b0c57c8ae70d6a29dc3178114828b000c3ec40cb9632229c9eb92e3133a4e741d387368177033c25b85470afe1d7c36e80870a7605140ba82f301962ad405d86e905ae1ba41ee86d7272208242da86f919120cc435783131246347462d825f0426176a05dcab505e602ea065c2f3072a0fa411c83df1bb604fc06097fd01ce260c0458181107650e406680cb08da0ae416083b524e5051600180cf096e151c2bf875f010e14ec38c814503fa2ad405d86e90dae1eac1ee82d727721224b0e83130642053481d85b51912243468e825f04262aca12fcb7115da0d1c54142138bca22bca0b878b155907f638c83811bcd0516001853b019e0f1c043857f0ebe151c33a8145096e02ec36b94f68177267405d414595e62b0c57c8a7715ce13642f28115815a4e5cab14101927e2bc2071c7df25dd02ee05d8af115c21bc45b840bb9516244a017c029005e10cc4834087869a033c2a3808702ea02ec07182fd0cca5d9c0809753076623fa080c003082a038c17e825f0c760ac4104973707660d443fd40e3876a084c30a40bb872a0ec2043c0cf0a8e0d3429d8087303a000c38c857f017619941578115320a038c06080c3310a00a404083c081c7000c262826930f61c643af83e913ea179c1b3840709be038c44f82db05f6171c1558047044e051419881011a990516aca81fd296904062f38145061a16fa071c5e713ea101c332875f01c6040434282ff264a0f54acc82ab091e05142df822b061b272437081a48203040417193270662566c0a69322855f000c2bf826930f6199438c875f0776277c1f4838106ce0c3415784df26fe11e4068889f0c1210b468c8cb707ae18fc2ec974106610abe00185bb09ca0b5c31a970a817702ec1db88ff29d661ea08ac6790d42277a05dc0030e32198c1dd89df07d20c6c05283b70ed2045430d84df08f102964be8bf30ab62f9a043c0cf096e151c1a6853b2746021c31d8263014a199417e97672e520ac415797532a1a0b92052c34d0a76033c2a384b730e2021e00193a30e325f5c04380a50cca09a405d990511f250a49f28085078318d41ed40bb8006131433684650522042c272840505ae18d4b8580e30175029604397d70afe1d7c1db80a529561a6c1c083c102b615841fbc569179d0f060ad848b1139029600184c52fae1c6433684650cc60a44012810b09ca10141e082d70b8e18d4052836f2e1602ee6f98dd313b1021e00197d727465ec42bf875f0a4a23e4303877127ca1a0c31a867f0b8e0f6c0408085010e0fdca4b9429041610144948df3017623646a3959b046a1dec3708f208ee35f5ca558003076e1a6c36d82248d373404445452580061c643318291022615fc3af86da878319b4342982f2ec202ecb5a80e31be627642058f21092e2fa4af640a580061c6405293611116565430593031a010d361e080cf0a8e0f1c29d869b18122f245f88c110c4a057c20e856121e23f64292818f06991a6e2a3853b02b22f245f88c11083a1584292956116e9189e31387708d27084484a461591fe5d4c4c243c187821852217c42f3095185629d85470c2a2fb46058b9b1a2a0d8230acdb10c461854493864f172a0e1c34d86930d2e632230acbcb09d22e84503955e8783033c2a3853b096e15fc1e087610e322db45f68bf317820ea4bd588b90eda18546f343c18afe0f046a1484d8ce641f234fc41d0c5e1494426876f1036)) (q (ReplayFast.packedGroup 6 0x151ca8f848b06b619849e993f5013e34cc2dd83df2a1a0dd408d863b0c6a24b441b930b048a1a3a04fc09f00fe03e46dd435b810a15442a3951f091614ec1bc83b705060934ba9835a86f312dc04285510a8e547c245853b2f5e19e41bc8282896f131c04240b3810a151ca8f848b0e3602cc25b87db09b3006c55740b38a8e05d42a884d90fb64f4c05983af2f5e0e541f489d489b3151c0ba951f076216ec1d983af05a252fc34786a90fbe124211ec23d2fe1131ea8f86a480f72b8c03d855915b112de0ba86a4813f036c06a8029013e24c21ddc3bb0d4912466628dba891f37ac50d448b8a120212244d75306f111f62ad8565189111e69509195036a431a1d8cbbb191e14821b1c3b106c511765688c551b4504c631d813088932e745cd8b99171e1124625444f813e046a042c55301090c963308325317911265c88487173510ce0fa83b6885b057c4c744059412284c6258a1487bf14b49d188f887af1b549a043d58946624a1e8caad150a084453c43c182422dd21dfc55b22890eeea5e824c805f60ec01743b18ace1ab21d3c563154d0de61ad94fb16590d8e5f3856517b10d6e6828bfb039a3b7a1a6c15f02c62a82001c0030cf50d1e0018caa866f000c22e43258006220214bc003052d0c4e0018d4484e7000c139430d80061bb208bc003022d0bfe0018d1085f7000cb0f42f38006190216ac0030f290a4e001829285a7000c4d442c9800627a215ac003132d0ac6001893280f3000c03c4077800601da157c0030cf907d600181f48557000c9c942a38006217a148c0030911097e001854c84bb000c9dd424380064f9211cc0032e8d08ae00188a8844b000cbe2421380065cb2089c0030225083e001970a841b000c26f41fd800659720fdc0032c39051e001961a828b000c981413180064d2a08dc0030c39045600186b68203188cc8940e982be613a072c0030e32515403c87aa81c75ebc4f540858aa20212067cbd1160e2f4c5b48bd5098e2cf205bc3e101d1026649a8674810f0e1c1b14085810e0214067853b096e02dc2bf8a190eaa285c2f7809931260f7435c871d115e505c2789218816f151c04380850a7602dc2bf8a19141a283c50b8a090d7261cc457941728fe124490c40b785a6021a04cc6230c5e289a043c085010e26bc0438547010a286c50c857f0ebe14ec5048a03142a283c4fc841d0c5e0e746f694ef142622e434a92e927561db4293835b2abd021e2a380850a76021c50c898b1435021e00180cf096e021c38c8547010a14ec2bf875f01321ba436b87ab05ae137cb0e94b5064261bc48d844f121a167413781f52e160edc47f89d48133286c0728a14810f05640678547010a14ec0438a1b170202ec05b80e3277e22e43b689a70132293c2b089e48133026450b40e393c2158452440bb8d821b344fe40b7970202dc5158d83149d02de5c08a17279a253c51040998d725212043c0030a8e1c6425b80870dd21b5c3d582d70d6e044c08f94b5062605cc382844f014616d42ce81f513a61faa043c6dd131a13ac202808714362e0494b90372532430c04bc40709f6511c15b408782b214ec1cb86c91435021606784b70a8e021c04286d90afe4f7c04b800301761d0447a810d31260b5c1de87150256020c03e8099075e02dc07180c3077e268a071c3e9072a268cb819390816f000c1d7874111ea1c5405b81ef2ea6030c15198f481330c841b3803107d202649c280c2817708e40ba4097aeb23722042c547012e05d4043857f0eaa1d5c06784b7078e14ec04280bb02360bcc08a817502360bcc4fa85e707d22614080839518b6060433488ad114e1d3442c93d70d5207f407183d527221b846528ae910722bb208dc6d111fe2a540998131004a01f406b40bb8006181c0ba87150e7e1d041d786b701760bcc38a83c702360456053814515ca2bc455088f3022905160c082430455046e00182f302ea27d42f383e902020e540c098b9064a229c2df93d703fa1b841ea84150bc24f3c3e789a28177000c44988cb080a0ebc15c86d10b7627d42f383e90b9a101c1ca88190b8e09c4c5c832507a2351ca5740858a8e05d43aa8757096e021417980bb2e225644354847b018a5d4c1ef839501c60f549c888568177000c33381750e2a1cfc35b80b72ea6248c23f40858eaa1d5c36883e9072a02dcb888a952b221aa409892f101c602149c89736816f000c38a873f075e1adc01d892312420ef49784097810e15fc3aa8757019e12dc2a3853b016e02ec9f1820d012e083c55940bb8a76033c0438547096e15fc3ab8755016e046c0a28ae515b62b3c2ab80ba828b12dc3aa87570a8e14ec8f88145028e5f5a0a2c00304720514aa0822529561a6a0a2c6a90e7a09745008bd7090e308c2798c34823715fc11c959109d61194333971108f60a443548103156615fc3aa87570236051463f855b18d90516ba9814701c608240fd411bab2215fc3aa8757023502de0018715016e4f8c1068097041e05141df821329ed090e45788a710364f5c557862304be558c42e8ab884271c54354873d06fe0de430586ce828b27d41f48381030222bc40d831b07d20f1c1bf814701c6182c30d941905920f546a78144841f1b4447f812d1529025e0018096841b000c38a8667041a1cfc5db86b72f720fa419197531981083633398b32b22) (q (ReplayFast.packedGroup 6 0x4a6b46812883bb1ea4bc6413f83d65e8a066c13f17e5004e009857d019a492427e81dc819b13bc2bb8013819a492427e80cd249215c49218013214e4064b8c830f22e203c4247985d221d033600990a7009a13bc04280cd098a0776009957f214d033600990a7009a13bc042814b285203348879243080e406409cc1072df904660a184f4819b004c853804d09de0214921840724a2369c08c81471efa07742368139221e02440e280cd0f1e50ec3f084f50292484a09cc10b31960254c0389f68233004c853804d09de02142c9809f82165412009d243002645c4078848f2032041404f89392f59027e80c8105002645c4078848f0232492404f817d2f59027e009857d0f22004c887810522e203c424797ad002615f4928813909a248ec20784c522e20644911809f03ea0e34beb41f58a924e8c1f8409fb076027cbaa4139802645c40788139091e50dc44b4119b1de004e9218013221e042408c857124a249240e084cb080e5a8a08cd019249a04dc009910f0212062408c879f0ffe490c92895d10a8a1314268843b2476564491a4013a486004c91a81f51efa07741e5843d203249442bb83e3247613f4303443d879607d40099235087a11ea1e5c1f51efa490c2b89251249240640e583bd8996101c69141f5a486369c0a396692af63b04232896d203204dc08281f524760fec1e5924d085e0ef21e5c43f033a124cc438118877b490c0fa923b07f659a480c81051b4e051c760811f0ae205d4928924909ca4fd4268898d2d46066c0e6922306d648b20fad669203204dc6d381471d8225b4abd866b0942004c91a9243008a0ef423a925116620f2c16b9481134610f42b88175249207d42658dc51ada11442d192530462472221ec8c12b210f2e2a888c10519004e80c8137248610f46d384b70026051c760896d000249342b89251091a4922009d243096e10f42008f7d03ba124c4158827100e50e41e58013019a072c92844b788ca55ec7be846d24a110f621c843d31963b02247c48f214e06d492844a19b4e00cc0a38ec0891f49440dc81af03763df4887922d021652d404d817106d6543a246c4cb0fd912262448f8524d211ac933448989123e042348f82891311b4474410f821e42ba230c82f1e5d0106060804088bb1994180868c85c70edc47d82e2889f1eb421b827e822f18e4212866328ea084c08b9674886f1d7c230442d89fe40ea202c9fb07520e6c5d043df84f6066cb1f43c38cce639497d43bb8b7a2e0a1d3c1fb26c90e8ea3c801b06f10e46280801a86f302142bd43619b2a36d217dd44d05f50d6e35c854330d10d0e0fd813285ff1894c2642838d721b04c5542459a4227420c0c0850af10376a75844f01b9058e2a38a68818718c429740c18aa60604396838f0aa6060439486092916091427e855303021ca4322872d28ee520498387130a1614240ba8163028e10dc06080c32b02009468d812f0b960f0c55e8ae10a7e10b48a04163848a13f40ba855303021ca4322947729024c1c28585090506058c281926503ce03dc68d977706860d6c17f434380362a3c22e88ec85ff306c60f8abd085a0efa0b1c2ff02c62c5c00d8b1c85ff2c8c00d8b28850709142a981810e521914a3b9481260e14242778283160a058c1a18b2282c705d429f914102c6259a141c24502ea154c0c0872d070251dca4093070a1213bc1ad8bc115461cc40af82ff05062e9217fc73106c20bfa1adc0ad1df63a240c48e54868729cc5818b25161a0e8ca6942ff95322e8c5d48ba70ac2563a141c361228214fc6194245a60e13f46f4855303021ca43049481260e142427e84ef10a6286c4c68a15142e563c508418189fa1d440c093070aa613bc122815911ee285450d89d5141a283c327849d09aa27e2122c1810ea24c1c2a9850909fa13bc1418244854b290c52386c514cd0a0e0c087510aea4c1c2a9850b0a1213f4a8c84a50a66128498b955d135e0e44beb836b142a27545048a57091e33644ab4245941e285450b8a1b141a2634223958f08321074508949b141106063a8850902b61d442ba855309fa0a0c12281810ea215d498385530a0e142427e84a50a66522c25093170c120a3c1b187272fae5704152807f2fc1091627e8245074e13f4122875106860292122c5091562060417f8575260e154c2778aaf15462aa4327958f31a6522c98b8aab117a182420c8aa51036218424392c918a246aa0c0c7510aea154c27e81812a321a8412242ff8a2a1d442ba855309fa0a0e05282459d6a228c0ba864329fd08660d08199303d060638984fd017a051c2a884250fe611fcbbb934d26625fea087c4cf0996499a065c6b929750296052899c81673784171409fa43a11ea03dc0850916151c2a884b9016601ec04f84d90a760a0c38d848d110d027ea8f853b013e006c9fa8c070d4a09346a483bb2f624e8cba997612956037caca86e70442487423297490432273466788ef2a1a18645968404813f0a0c3528489049901ee05980850a0e122c122807b27ea027c087407b848a02cc38c80850aa2151c245871b0a762a44141807b076e2ad40c0815929d22a4438d8675019506063e0876b12ea3784684833505fe1a8203dc5070aa2151c28584ef0e3614ecbd783011bca19d43478635030216d4456885909a601ec57b424581661c6404285070aa2) (ReplayFast.packedGroup 6 0x185c3b14037846e00dc1ff97191a5233b40fc95bd0f39013e0278dc10826171c130823b1b9609046be8d6b2a3e160c345805d102d013e07f814b00ee36a46df867f0b121614203814d009e02246be8223049209040238dcb1ad6174c01b887310aa2014034877d0df6039c10a8ca919960ae4b67414d8b0e10542068dcb1b7a174c439880f2f1e371a03bcc9d029a091c03b469f88060f3a0fcc5890b0607e22e9c5850b061b8411b840b0ba50f3e2c38583079d08ee11d826087ff136c6de80490cfe1a2c1ff87ee8d3703c46df468b8b0e161426284db1b7a0ffc1f3467f99da04dc68681431b8232741d3467d9b8215d46e7467ba06e3f640df8fc08cf3067481b8fb703963c2a328c137006a01141fe8d728c93356432481c503823c92324cf3b0396419231ec6d709461112312d63d06f909fe36b945d04fd11c64de8a1484d709ac3eb881e8203040450b84711416294c50986c10c4a16f4c89888525c62072238c24b143504a62b48565148d04061258a1b0202294c505841b025211c431e93b1141d18f62a3867888e3128c36b84710aba18f452744718ca2192445e882308e20f74374464993fe1cca080c1291bd628645298a0b02021afc20d865127e222f441184710c922832080ca0d276214249cc9895117a218408085b50dfe15bc5348a488cf3129436b858f886a5012125c6790722282c36a87150e0655143aa8577010a092ca49957d056213dc3d584c6858f0b1c090856507c2163a33cc1291416284c33d8a650d8619e41ee83e1148a13f41ea467b94a6282c5098a170872312c361867907c213646328a0c8cf318942de8df72fe6613231ec43510a504a62a986e31416106c5298a17025218f43a88ca114261b7c506463d94161b8c094863d0a96283a31ec557141a1d446504129943604a42b489d48253285c50d87cd117a21844688a110c7a53fc4d74061880e132c094403f821200fa008c045045e266415b80610f36004462246779ce238cc0d88ea08c9712cc018425d8cce09722e1d3d50b85192650583e11425005e00b96d28c8b156cbcd464386861906a8f95f0892b60bc93244498e5615bc4a8442f892a4a1a1f8d05d03363bf21e1c15f29b9069e2eb868a805f00bc21c87510eaa1d5c1a68b9d173e2e4c50186b90a862a5c0d38b95262e11221a6c56f0c3d00be3349491005e2e7c2a9834c86db16e42de8bb4869b19042628a9716c2280c09086330a9605d45ca8db10a7e41aa017cb9d0e360db41a68641098a2e441e1807b005e10bc6f883f101a25ffa1b6c6410c8611942628b9907c24b041f9836d2be6566c99b46438c82159454b434d8c820d345b18bbd153e2ec4a20884b106a230c2778bb102ea190a1a6c641172a19140ba834c8c8b2e5432086b9034e2a5a321c4c506f22a5c5b08a032afe156c090815f20d90d362628b65140a2a84090853f069a156c447906d09de55fc1bc4641a9122e4a319d51f11ce12f230fc4fd2a2d18760af8541134915660b78558832f36740cb81cf1d691856535823f0c17067c63945ff818252ca16ac66105a9030e1c480c28bcf2c2c247448b8ae2122a2b7c5730ade060208ac717014712c447b948b094a0454051802085ab607438a863b00da08e42f382d48223151c2bb4021804204421aec02106b908060108200874700841d141818042060222ec02108b90de60108378805f008401745e7804217fa03dc02100f5021601080848917008424545db804234e2180c02106010c1601083048bb300844c845d58042278a169c02105a5006601080188b9b008435145cb80425cf22e3c02110dd170e01085c2886b008421a45bf804224aa115c0210455167601089248ab3008448f44ff80422472225c0212e25109e0108918878b008448b43758042245219bc02128010c0e01083c48577008448842618042243a08bc021121502fe010890880630084018408980420222036c75700da0e3433086390d1a1a1c12487f701fe4fd4183406f8e2a1b640fe406d80da1984bce406dae420c6cc4b86610c7201b4c0e837d305e186cb5a832d04820c1cb3797870d0d01b69e980210e2a198431c83750236109c11c831b312e20a4036826106060f144c8977d089501b6c1796b5065d013608b833680430084470404b858a0a741b582ba80430084025804d09fe16ec2bc85471959008e73681bd1c61008605f951900de01b40118021009601340b981e70b7502fe27f88cf00420134025806d017e156459545938a860b622bdc1c920d915662b7824c8a9b06d47a74549a5ae5e0c960452fa1aa06f47d1452d857e004a295c12119b9149e1288d9a81671994059452581920e944ad45219ed611ac900450389e648da27fc06f00da079a0b8c6f92c61044608888f102e10b6616c98dc89e73de4235923e89e35df42bf44dfa142492c2659244870b1aec1a48cbe86bb248408a425584aa0e144c9835c89bb31ec24744d992022822269d80107e1133e32e9852898f0db4af986fe8983510429e8d90896f44440e090a8894308cc11b86768427465426091268077084c01d448f8612004a0c8d0f1223e06447ec448d828e16ea0fdd5052afe1b640fd43a7874e1374a8f447b8a5605ca228c14b2c5a04aa21ec18328910f2e1fd93fe861f101cb0341f592de5c5c528855f147907ae16d81eb2999))))) (q (q (q (ReplayFast.packedGroup 6 0x5eb4033805d24f5019e000928f250205ec03b8067002246240278005217a40bc082813708d213441f181251f1a1e9cba9881524090176000876b02f601dc207808910da03f427f805d2399022603b8013044e08d411691ef252204fc8e64077800246240278005217a40bc09b8035008a01dc7c6928101121de43dc81e280ef01dc9408089802200048c4804f000a42f48178105080249dcbd680010972121203bc011000246240278005217a40bc09b8035008a02249ff401180ee000600290bd205e04dc01a80451ba2054c2b89281251e4a2c046989f0382073407b912124ea59a40a3957b07920b6c76985c108ca004c8f780ed087e0004113980324ee0fec204927b25225804ba7925b239a143c008408d93aa15c40a9932d0b8102266e8814702f501de8c48005217a06d49474073aa322efa002c077011201cc8c4808d01225c64817800522410246044807323124a3c0d797192241023604480732e3235a2044c0731bc501de1bc807380ee40bc0a581e701f62084039407780ea55fc26292852502101c817809f0272448203ac4fd2a3d01ce04f912080d30b2403f933c80bb08bc92d404f81e24a0201cc59f302900de55d95c4805b298c13589f0803f10e431f401780d236fc01c8d4b01e2005c686801f195200b46768105031e5eb2016c0171a1a00e40168d4a803f00e46a580171a1a00b46df80391a96013c00f8db9006e03d42298dc319da005c686810500b900de676803700e6370a01bc0371b82007c25c8db880e7005c68681050072352c66581b11b7e017607896ec809f00e46a58dbf002e34346948109035201746658091009d017601c8d4b002e343469481a91b7e03c400f8db90cfe17d42fe805d0116023c65480f500e602243d48075087a4ddcb8084c50f6a1dfc03b8dbd0c0e371c23285190ad6590c0b440779b7e00e46a5867f26ee1ed440780f1003e36e401b8dc10826005c68680450b0e16141fd83cb07ca088c03b8465196a364cb23815505a20b3c2264075803e01d46dc40898072352c02e808b011e32a407a8073002e34340d48dbf01e21edc1454073803e02246dc405d8072352c00b8d0d0352042400f8db9008a19fc2c485870eca1edc02e8ca901ea024c0398089830601d6bba8dc280e700e46a580171a1a06a46df80f1051501760bf9362807319f401bc0171a1a00dc0828cec806f00e400b8d0d006e332c0e58dc6806f36fc01b8d4b00ba01cc694867f19da32740a38ca92af6119403480171a1a011407684070b12161c27a96fd0fda02a441d407399da101c03996ff1b8501ce2b98dce80d300d467640399b7e00e4676405d802e01cc686404f81ce007c6dc80171a1a011433f85890b0e1d9402787a308ca11ac0928dbd098a181a01cc0391b8d013e2c4858712e500e600b83bd1a1900de00b8d0d005a36fc0788407002e343433f8dc70996013a00fcdbf003e161c2c18cda805b06d46e3401f80ba33b401c880d006e352c03a802d1b82200c3d0880f002e3434022867f0b12161c2c281050ec603bc034808900ee332c6c9808d195203f400f8da909fe36fc2078dbd08d60f9200fc0171a1a08bc114801f1ad635f44e28db681df00dc34d8d4a8113005c68680750f3e011433f806900ee364c0448db7079257f4694408981f2005c68696db020a048c1a08da91afa0b3c48295cf1b9608c46b54077844e08b46be93271ad501d600b8d0d008a19fc0d481b1036634a46658db70792364c0778069044e08d41168d7d1b9607ac6b540738996371a01bc03700bb10046df40378cfa00b66e387c9107a005c686867f099613d200bcced005a005c6dc867f0b0a55fc2628037102220f41dc8dbd09b6370420184f4806f00b404f8d29020e005c6dc80390b12161c2c187c90d3e370426d8dbd00920fe43b283cd0122023c21c8ccb0eee32a2016cd4b19da00b46e095e71a52371c0be8076805b33b400b8db90cfe100c1e787c9101a20f43cf84f52bfa13142758d28802f36fc00b8d930b0a160c01b957f2a0a043402e882d005a372c11a84090ce61742016c025005a3274039405d806e54140868025005a55fc64e805d1b9601ce2ec84af06265e1c03a405d908200dcabf84c519da00d400b8d931b7e03cc33f823508120ffc27a8dc0806f01746948ced002e364c33f8d4b02fa00dc3dd8288806f36fc2c38813006e547c26284db1b8e3dcc6de4037902633b402e8d291a9605f401a8dbf002e364c33f85870b0a370420380371b7a01cc1f38a7d1b5100de6df8dc1080e1f14416881500ba005c6c980f3193a00dc262860711ce224cb2984651b52125c11985d303f219b46e78dcb1ad60c343c340379b8233b401b8d2880bb33b401a80171b2636fc079867f296e579c2758da91b821314119840700ba210c42087c7100a4ff40fc85d3008e35ac6e5813f1af901ce11980ef00920ff403993fd098a1e6c0998103132901de0d789d480e7161c2c283fd00e5017633f84f4809f13d4a1d9678806f5bfc0428dc2802f013c0c0804f1a9601dc6d48dbf0cfe16242c3814f082600dc6e582490c1e0cdc66580fd008632a4019808d00ba5c64097810319da0fa400b405d8b0e131426d8dc71b7a271cb0b8f72806f053c078867f0b12161c11b8409006e35ac120808912fe03f46658ca9008600ccb03808d07fe) (ReplayFast.packedGroup 6 0x6f47d5426b8c9207340e781c71e3109960e781cd1e59090623283ef05b108fe79f81cb20d508f6a3c8d168477154c0a64239885e40ac0ce8ece846f15cc67e4235a536072c7c7422fa8da1504585419b8a1a14dc0cd8000845b01fc11e41eb827a1f84a87413d827a14240f5413d8302543c13182ad064e0ddc99e80f7027a237415681ff076e59dcc7a4229846608a48eb4227956a2aac5578245156107ae0f5950e84470f4cb458c0683d71d9ca898263318604f43b396bf0ec213c209ec2ad03e6098cc6196bf11c62374b25813d03f21aa435386d50db21cfc1be84eb044607ac3b3951283d74f6cb3485e1044e15dc29d847f17ea08b4547878103d6072c7d6422d980e2f845e9834f155d089e00d8d330ae214c45fa8be117a62abc5f6882517fd088e0fc86d511ba04f439f950f0ece13c210cd4bd2956020467b4215820228220fcc1f92a1d07ee61d821918e507e646e874504c607e42b7964b10160c6c1be80ab0ece5044acd83db098507e646e98f883df608453d8f01036a08fa0f5c8671565069625b9258827b62c4a7c40c78c4e260457c40b3907e21c203bc699089e01dc99e80ff01ee104203bc69902a2079c34c80ff01ee01dc227875f0d1e57cc3ba407780ee1a6407f875f01ee07ac059868f089e0d5437a82fb0dba0694af980df2e4207bc1b189290b6a48542308ea3027a07e40fd80c709e619441138520818f48dc95a91fd044e101c06341fb8cae0f84b2d8f992706072445d985283f32f9c3fc8b4c83df5c8422783630d3203fc3af868f089e0d5437a82fb2be62f343af854880ef1a6407f875f01ee07ac059868f089e0d5437a82fb2be65c840fc81ef18ae01dc61f41ef83de2d6caea8c6a83df0edc2b48cf110fe2cd20f5c6990ebe03fc347844f06aa16d407b80fb00fe5c840f7831311d625343a984a503d507e627b8ac883d71a8467e86b083c71d7c29d8d988367136450c41a780f615f2016c02d04d6318452a4183aa32283a0bdc62d0d2105c6365849d29b6229c39185ed0be2532205cc64729c202e413285da8173191ca7082b30172176a026c639009905a65548b6d02422f6a0a7c15b0c9e2e3c0f08b66829b03042bb4141861211c4009413fa3ee48a415f8f90807f070401f41398e2235ea099c7dd17c1043e08f810e825f1c5419241259b3a0a72091c68304e5045e00287e2820b267c4d94103822e156201dc239007503d638a81fa81e31a9caa040ef8286061cb6240e18ea22c4a054c1a708b1029e64f845481271c3c6c6409180862a4a046c3710ded00464dd80108113171c2bb40778ace1522033cedb1c56072c73040618c8e1c5497581470ade60da002c005028e3854002814700c2375469b81c70e2e1c644cd4061800a4ccc0a3405d859e4d7a008c01123e9013e3d0830e802326ec860833d24bd001633782c501ee0014007805d002214d402782ca80bb3efc0c28e6a809f0b140f3815319c6101c99e8c97026a011419d8109067a0704265803f19ce04941a587a111b6266cb039793303a3ab47fc8ebc80230b14007800501ee288c0088e4f1f7e00cc0c581091ade15d4671892f03ce4cf46cb8c970cde0b2c26580ed080e1a0411782331ffa013cc094011800a0614162800f1cd6288c2ba8ce3028619bc16581c100c1001616280f703ce0b147eb8e830022054464b819b1ade0174033800480230b140a98ce3029600448354067810608cc117910b009e43e202ec0ed2261001609a82c5029641ac7eb8e83000a04140a98ce300661a042039130809f0a641949665305e18dc3554005814e06140338004801f03dcb534005800a029c16281850fc601dc007806920d6024409b8185014e003c3f180e1008600143c787a5112e013c0088ce2809f029c162819b1ade061401a82cb267a03fcaca98130dfa013cc3c913e801f06140538c97058a003cb53906b0fc600140f3815319c601743c7809280bb061419e90fb01c2010c00280a7006a1e94bb488970e6a0172007c0a7192e0504162819b1ade01dc3f180e1008600140c2803501fe604c165804f011a43ec00782bf2afe17cc262878f01121de467183fb09b630ba046c0a7030a066c6b7804f059605043f180e10086001401a80930f1e50e43bc89c3011a5e4c1fd913f20d6338c61784db26ad024e05387e301235d5c615913c811b05040708043000a061405380350f4a1de44e1889707f6017602e913e80ef029c3f18077014e339c002819b1ade0b140c2815103ce029c162815101c203fcc09832b058243e411682790f860bc43f48171228101de0538ce7030a00143f182c5192e0cec19c906b21f6052c03b80ff302604ac22f802b2f461fa203bc0a7058a061464b833b2d4e41aa002c0a700ee1f8c070800480ef029c0c28067858a03dc6cb81e7267a052c64b906b067a0cec87d843119cd00160c28d37014e1f8c0028ce30cde072c1d3906a800b029c0c287e300860b140338077011200148354089814e0b140a18035029601a49328c970596604c1198dc480ef1f8c67381cf2279019e26281212afe41aa002c0a7030a00143f1405d985e13149ab404f846608b464b832b21f10046265913c800b072c89e4001800200146c4801100024a1400290bd205e04dcb7c401180024a1420392808003001485e902f020a00048c4804f0022)) (q (ReplayFast.packedGroup 6 0x33840c68602833b115c1ec85eb17ea2c6a016c2bf078e0cc465981f3036e0f640168189033a39da016c9f313da088c01641b7981e06dc51d853d14390afe22b8591181e2872159d801075a1cfc3a08715063611140fe84a7056633ea15ecebd1eee178c92584df0ad90ace38a81fd01ee34c406a428793aa11c42f141f9875a5654bb9838d303a57040fc4285880e5e2a13fccef219e33640d883c91f3d0926089847b0889091e3c1975c847b06d472b4213953a03245d641b794420404525403b8cd600ea0c8c50906f1055600d8378822f0de418d81170d1e1f7c197977d022e0c6c34783790dfa0cba08bc31b065e045c1bc81550afa122c1ab414d87822f92097c2c31ed60af47bc4117848e24f2088c6dd302d03f65c08a1a81970e5400040a59ac6286a04cc1b7042501be0af81908083275406580c100822abc04c8aa901fa01bc55388a1154a02941aa8aad009a195426640a580822abc3af80fc80df02645548041155e030407e80a513aa128c36b806f0eb22acc08b8773022101be07e86d70946032c0378041155e5154142835528ba0c4c2da8aab09da0f1c28e8ab328ee09fa052c731089e029207ec0c10e6201bc0208aaf01322aa455886c1025e15740528aa5260e03f4559818115562ab435c863527c219545519873115e505c0a6856f1b1e4d0c2da92650b5e052cc76414d80de545a097c0c115621b040658099155204bc55986b92a6e05640828ab313aa030404c8aa9303a2ab433a8d78825f01049838aae8223502c55640fd80822abc9838ab30196030404c8aa90d7a5f34553844f15622ab44558a84819727540208aaf01322aa42a082b281832ad405ec041155e0acc0498aa500822abc04c8aa92e422ac435c85ef0eae2a9c2ab8847155a2a8c1f086390aa211cc960409380de010455785b30eae26d49e998011b2e08f412f8dba80df01045578099155213bc283930709fa14242858ab3154e2ac436286b901262ad43ab811100de2a8c317884701962a9455685b52e1a16e4555409380822abc9838ab30a122ac435c84fd154e026405e8aa880df0104557866101322aa4bce93f3060a0c04307824914da29e418392eb0c62094407e8aa50c1a197c55585830125010602080c11566026455483991566010404c8aa909fa1424553801b156253c455a404181322aa40208ab3025e2a9c0378ab50c9e40c445c93ab029a2a94113c85d13a905360378ab500822acc04c8aa9025e02940d18aa3154e4f8455586bd017b25244ea406f817a22140378ab12a8a16cc3aa85b5154a0bfca5c8aa2825f01bc55886d7094602f445380411566188c09781170e4504be0208110817b010405e811181322aa41cc8ab2817b4b8c9eb806f1562026455480bd154e63441438ab50b662a9205ec06f15620104559862301322aa405e8aa5275e2ad4072c7552912629407283ae817b01bc55886d70946216c2d984e3156a2ab41ee878b0b6a550c2b784bc80df010408888ad10b222bc430941715661ae431180991552237c46d806f152e27542a08087155a1b0c2de864d0b626064c2d932f07060c2a037c12f00822acc04c8aa913aa044445380bd115a216436e86b90c460c6c0378aa70b561b1455293e1155632941c2412f80822acc04c8aa913aa150408888a7017a4f5c45787d51546107418d806f154e16a40ac93e3303a29e4536867531d1044655986b90c46026455483990e3902f655a86c10c9e19b436e80410ec20264971885b13a2634c1cb80a5155a16f42d8849f07ba13949ae87db06f20f4404f95648083154c33880410aa605343a887da8083112405e8041156902f64ea81590bfe640443c8aa70c9e02645548555088e2a8c20f80bd1549026604c8547094a044436c858e822302642a58ab302222abc2a39621154a1294a388aa30036060459894d50c0e164c4ea411181321d3c55985472c422a9425284b12a32522c29986090832646c553875727a604445568a850a16141c2c28657023229e41d7848102da0dac434812f10fa29b418283c482331d5c304845c822f11142c640998a8e0b0408c8117155e0afc5598623156a2ac43b086c1000227542c6867506360264a19822685830e0408b8aaf057e2acc3119317154a2ad432781191562486c2b1861f154d0afe15f87db262e2a9455a8117155e193c15f8ab12a322a8c24380c11b160f1c282839315550afe2a78670822f045c159d3071565045e08b9317055a2ac435c8ab5154a646c553851731b50ab62a38119894a142425e4117aa322a8a031c75f00ee1c1a01fc03f029615cc7388153007e15cc77a803f0ae63bf401f85731b663bba01fc11902a60acc08c89d500c63bac0ac81171c9e041c01a814b1cd605447618119026a3bdc0738407008a11b4265803f05ce0d2ca504063823205640a589d5055a0624725840700c619ba159cef11c9a06244ea41198232070477682b302a604640df81c1021206f4022815902a2020c728866f1de63b147188edb04be3afc11980f32e3d0466159814b02a638d473482ad1cd65dbc3cf88450ffe39b42a295171cce101c21d81191cc61324ac88e648567052c15985731ce10ace0e082b284bf259412f9588856715cc77e425fad620b4431d825e855b39ac0c48e34853330342a18bc68517157c2b08bd8851307140e08f3284e7) (q (ReplayFast.packedGroup 6 0x188c3148859161e2f141008bf6805f1d542b7875700220184016831500820e6c36386b90e1600bca8c809317da283c311978481270c541cd8092805f01843aa856f0eae004401680410736131418a86b90c6600bc5e286232f0a2822017c0610736048418a86b90ade1c54317851f005e1cfcbc280a3141d00be86190c10aca150c3f88a0a805b01040168b952fca546498b8a5909d62e3c5c88b93005e159409083af1372430a016cb9b01c200b41d7802f171e187c00d84c3078e0f645cb85c50a3a1504501402d805a2e4cbac84fd13120f52016cb9b173216f428a8041098a156ca3f802d253e2e3c9f085e081c314540208397137219a40178b990e9a2e3c36c801b172612ec2ad9591292a00b2049c49d0bf6191424e983e80c31d540088b9d0ea230345b98757180e15bc0308bd501c22f1c020809317de5f9452c84eb17c6159409090d70532092a070c75516e61d446068011173a01845ea951917de0104049c3150abe0e6c07040618eaa00445ce8751181a2dcc98b809317de0e6c0b2810f27c201845fc888d1621043e3aa8751181a1d5c0498011173a4c5c5f7816516e60e6c3338315180e15bc5e3853d04aa2c44087855b069a2f8a087cbef0a7a1c54a8a929b227a2fe439f82f281e359a4b3e40e1aa42285a016c5bd0d72188c0168b93010e2832016c623008220945c880870d61007641285b529060db200ac41f07c2155c4a1966280230044016801d002a033e1d88040813b006c0c04015805a056400e80110eae15bc3a8875529d2033ca11975901c203c404e96d1051a15e400a82950229027618d809d0692043a078c31b29d20822070d7590cce508c0ac92eb01c209a409740e1a9d20c2400a88d90081005600a8c7a819f00b4a74801d0022033c0bc80f10eae0c242b787550082038461d81930a8654640c640f18022033c0bc802d0ade12c4081967302da109ca8594e906b21d5c3aa866905d2086407881f9042e628c0f9859728e20c4430485790102169c09f4179863602741a4810f295504fe00d84ab08822f12067c02d019e52aca4c949704d219a4170807f1809033e01680cf04d219a4097c2e904325ec434440cf8022007401694e90eae15bc3a8817900810286097813e803b004438a83a7030100460168011013e09b42ba856f0ea2081a008c02d0aea1d5c2b787510eaa0284c008d9729d25fb40cc822d136e033c3aa87510ade1d5c016809d0aea02841a480ab300253a4bf68199045a365c4db821f00220fbc27285e9044608bc5b8801d05da2bfa00ec75716e200b43aa87510ade02746cb80ab300253a4bf68199136e087c11683ef063617a41a485f90a0606742db832d16de0dbc8e981f102060072117c3490a4a0102111c4e5165e29e459f8b450aca04842d6419d8eae2dc401687550ea215bc6cb80ab300253a4bf68199136e087c11683ef25ee17a42fc85030b6e2dbc1018103033a007600e83bb0b7a157c2ab8ad48023090415480111665066618d809d069259a4087c1f9066103d635986490af63d02050d4e92a660cd430995f10e99027601687570ade1d54050831b01ea043c04e837f1b2e184ca898198821f028407a802d29d215d42b787510eaa365c08795132fa207e43de410facd202acc008d97045a0fbca89821f09ca1224111810f169d06662df93e30e621d34c5986d904c6066204ed3e301ee036c06a8667013a62ca116d7591a2d088e1f784e5021e122461f8b7d23be2b1210cc669270d081ea749533066a09bc2ed4015a8da04cc5858d7f002907f627e8180821f043c85790b3099242aa0f9c1f3279e52342f441f3882e06020c6c01509f20102050c041005a02840f9831b0eae15bc3aa818d0662026ca7498452b2a52f406b82690cd20b84a1197b1045a08720c6c0a103e60c6c01687570ade1d443aa818d296e0cc20c6d4e918763c840c6830909f251b40fe81930a86546400a41fda9d205e20c6c2690cd2611417241798612309c0c684f881431d5c01681f303f215bc3aa94e903fa184c30d836f0e9a628c36c84eb0142186c055821902f25654972829d032627520fed4e906121c549b0832b03fa081c12b8471240e483c0dd9160840f051c9728f2100fa50a20fec30913aa314c6d041f9805a53a43ab82690cd2081a0f9c02d06360dfcc0894e90eae15bc0f988ff29d65d642bc951f076107ce18d981106122754629918e836f07040e28f2c83330c2466a8b0b18a604cc2ad911500d73e140de90b2805b15bc01681b70eaa1d5c3a0873f00820dcc1b583ad072e01ac0cc94bd2b2a0cba0ccc1992bce06020ccc36b075a1c540c9950f03f2044c11297b105a5064e184847111b101ae0fe806b1876064c30a406b89d6042ca14806b0249064e0f98199032606e478441fdada204920f9c1812bce182cc1341b7805a060402081b7005a15bc38a84fd058a547c24641b7805a060408ac4fd00364862016c31b05661d542ba87570ade1d4401680a786d65f72016d8010e7e1114253831b0e2a07f41f68375022a03d41d6957d1b2e544c3a08731303a0df41848381014e00b414382d9057a31eca368b0b026655ac4578863036e00542608d3d159506de22b83d9078e2d0c4d8866e805b0454016818d845e11c2053c0a72b0100b6253871503fa0fb408a8731005a06740d982f71992) (ReplayFast.packedGroup 6 0x301a078c39f02ca3e4ca559126816f09bc122824b0482088c116841f016e51ec32240db96722e641098bad11aa2eba060c54116f102360468ae0817b275451b8a5d14820b1c4f940ad80820044c52801b010d026600887492fd61d2a043c01105e2029cc5287490132021c0b18174814f075cabe8084811b317c5ab8c49058e31e2036c287029a5af4159404d83fe0de2014c6d9002200a41bc801b034e08bc00886d90052069c1548011010e0eb436c8029034e1c543a1808d028a013405e811d06f2547c036811706d65f240d489df0ab6086405681ae811b021c008802906f20eb436a808d010e1b64008802906f2547c398811706d616ec060408d8356036c03f84908053021c36a86a9014e00a404383ad0e86004436a8d9730021164c0e84948053010404383ad005259a41b586d92afe004403680011b2e603c10f801303d60b04238838915f614ac57f402980825f9404386d92afe0eb4008806d011a006c07881690ab645142a481bd1f5603dc06a802909a503c686d855b303a179a046cb710242436c2ad8bec810f00449fa86d9010e13ac020801105e252ac2e480f106924f4c6cb980f043e004c0468c87165d03c604382f100221b5436c82e909d652ac02085c9302e49847c381c9216d021e17880110db21aa43989811010e030404cc0992afe254a06ec13f09b901b600893f50db22cfc36c801101e2045438a874300da2c240ad863b01ba04c496f825504ba3dbc8ff920308de2f3212ec4f7187e08445be42559bf64c84c79415b8db21b5403680111612056c12a8b6b17be2f8c5f0862300360d841bc82eb071a07aa0adc6d9167d045636c8b3f0e2a1b6400880f10e861b540368b09028a09745df825516d62f7c5f18be104220e8c45a81150a7a2f6a0a2c63b2d0e05140ad40f1802201b436c86a905e203c404394e915fa29c4a6c8b1e85e30044ba440f1954e2cfc1d28b6a810f0b4ca55837e80db1b6436a827105d2021c36c8bdf05d22cfc32c82510b0a0954318870b0022283436a8be316d61a9c330806d00822efc300835b179a22bc2938877034e2f6c20c80f10a710ba61d68011290d021e09f8086858f084432c82c684e7451413990da85cf09ec0478d6485cb41c40e58f4485830b0424742e18a1221e425e42d983961532169c26929d50b4618d85c2829f1c5c325835c818f053c06341b3829e06ca0a6c14f02990b3e0a78d50832b053c0ca42cb829e12d2164c14f13950b0e0a784e88583053ca36413f829e04fa15fc14f07290af60a78bc88567053c5a542a9829e286214cc14f166d0a560a78b8c851f053c5c4428d829e326a143c14f17ad09be0a78af084af053c5af4255829e2f92125c14f18d909160a78c588483053c5ae423d829e317211dc14f187108be0a78c08845b053c5dc4223829e324210cc14f1845085e0a78b7a835f053c59341a98fa606a40d7823c835339b40d48e8484130c8c018412996ee04a451e4207829e27ba100c14f181907fe27e801128f21b64c0081ff095a01f4a12950483ff6004b5384ac83f312c425285d50fa2080c14741f38252055c98b8b77147904b609694ab076107c68a2856f227907862a08bf283af55f42c0419d829e2fc2065c14f0195066689c9053030a3bca043c309010d05e60bc89f8832710cc1d9418d8242135c0eb83dd018a120a0bcc39d2f3e4bd4441416d8a2a060a0adcd8f0e124dfa0a7c14f047502262be8d09011218420a7c75d0ade00443ad815b029e64040b6818d17c25afc1c7895129a22c3c0ac84eb178a28543978178831b05b4c80814f0eb60044543815b0ade5afc1c789512d3e0c6c1c994d10c4205642758397271606346908b11178e2f8cbeb8179142d06360ac8b0d17ba2f0cbeb8a1102f332ec020416d80221d6c0ad8a87029e1d745b88b730ade5afc1c7969f06360e4c3108397048a2dba0a7c75b00220634202814f1bbe05b4c8d815b008215a41d9819882db00443ad815b0082053c6ef8569031a10141d9871302da1d742b796d9070205e412d8b930242190c861414f80220634020875b02da1d742b796d9070205e4661970f1aaa064c45c93ab02b6096c0ce8b930ace4c5c9f08ce9029e0f0c4d7419d8022063420283b300821d6c0ad991b19d215840ccc175020a44920c9c15b080a27420c6c75b00221d742b7816d2db20e040bc8cc32e1e35540ad8b61135e0634b7189d0831b2d840ad88b925e64c04020417982b62e745b98c070c9e0784b878b1082db00443ad815b02f21d74603864f2d7e35540b689ae82f300443ad815b0eba15bc6618179008220fc4e894d3117a13bc4319629078e130a0bccb9706be2dba0b6cb9d162a2dca0aac56f002504fe0088760805f151c01785768267646c0aa412fb002365c2f44115a6de1a9cba486672b621674b349776819727bc065410f81ee55ec51940e181c234bc8dd40e1839a06ec84340a3813e579c1bc40878266004a030c541118d00b618e81ff06650046008856f0ea21c5401691f1173e00bc0208a1902ba545c3218be5029a01845348bf080c314542ad817520d900be27e801a805b018400887570ade00b45b8861f00362dac3118b6100821ae44fc8a6916da156c043402d8eae00bc2b7806100821d54008802d0146187c50640a38d72505418a839b0d8e17dcbc287f50c5e)))) (q (q (ReplayFast.packedGroup 6 0x533a01ecd15045d009e50a804116e21b341d480250ac208bc2a09530804b2fb40208a15004a00f41ac84ab0a8e12941178027180e1ae45b88c0b2aaa22e43b680c310662c3c5e282252fd6111201ec02900390096024803d0a8e009c5b884e7008e04845808717004a190c0564049804e04fa023c027180e00945b88baf04b631ba01ed3170a8e00945b8801d0c820fd40208be117a625645ff4027855a2fb2012d91b17d9007600898a70e89003606481d300f63e9a005d1d3040654d425480bf293500263c9956901dd001e004800b128e014c00582db05ba002402e80070256020c03e826701ad001e00384ef00120094c608180800f002c004805d2b6e014c024894705720b6c0038df5074e4aea003c053000e015402c94a5248e414c77983df2506009c00e831f0652541402d91cf04f20032013c4eb2afe44e48d88d613121007626d8e0b0419002e02380092b6e3abc005915d008e40140c788cc80170024029815b3181002602380090272002c08a802721f90026029800905b60072013c94512be05940204009801601240139293022a44bc0049759126d00260248053208a002402a80572afe46940be81ad2cf5009e0298027006355fca8f8180804f014c993802700560434b3b8330804f014c26d95050301002e08a80530016034c134802705b609b41bf8323112600c41f588d2804f002c0238115200a43f4068802722ba05f44664027ad4e014a005c053003a003c005401d803a03540138220803b01fc03e821b005604aa005c053018a5b4403783690e320454023804923fa43f48ae8eaf08ee11d4107803d00fe01f407c91d70562011c87e817f00a6002c8f2812b00564014058801d238102c638c8293041618d4238403d808e48048ae80532da23abc0bf804923fa001c02a805701aa0094ae4814d23ae079401e87b704f250bc8e080b12ebe10e48fd85a305ad0536b8e86830afd0316029813b022a01bc0628719119a11d423b89df052e5aca062c11506b2014c024912f252604ec8d2814d29d2031209dc0f70275056e0129504829b015402b81ad03ba059a062c17f2d663ba2037c1150272257c06288df00de2332062c115008a011c02480c503b203dc1bd88df072e07543d7941701ba261c9de896a81bb004406e413baa0a009406a411582720454029405b80aa015c02d8e9d22da0bbc8a8413980a6646c27588e72b6104de09d8137203d04c69508fab0392436a096c2cf047904766cb85092a25019e33c806681fb021c07e407b83b201ea001c11d0bbe17742eb843706aa14240c88c4701fe360400197371a05047637e8076823308d486040e181c211e208ac09b2795014607b805081e3004427e804c81bb00a49b740398d1e00e43464093802e283200ec27904a5006666f81b7047d005e00c8a030552286c00b89f3003a18ac4f5401d8032286c262801d131a158c06e401d803a1614509401d803a283c00c8a1b0d96005c4f98a03074222f432e82590552024c504888901bb4c5c50540938306007600b89f314060aa400c8a1b0d960e8445c876d275622f443188bb04e2197412c88c9119a1c4424e947314124be450885830c521af4a768877118a50f429d84230842282c18c83170ec622943df83c70b2a166c11881f6802f006450d82a9098a280c00e8a0f131a12740498a1531a2068c45d8a09002e4be450885830d7a04e44fc40178032024c00e8a0f14362854c6888b90eda4bcc45e864f098a26341548a03040e0afc4f58171002e146c3f240938032131400e898d01260064262801d131a283c50d82a901e203740b840f18552006450d801d141e0bf424e84c5131a1b2c1c0982b14221af49e280dd83c626ba049ca1b1406081c0bc89ea803b007498b80f11429007600c8a1b1406007421b875f1412029450985850caa4c5c50595b501ba22f200ec9af0033045450a801d0032058c429850b0a0e046200cca0f022a285415489d514061c44008801913f2285c3698092822b0044262801b13aa058c0ba8a0f020a0efa078c16d0429024e35c809281c7004450d40198daa0062065c75f0033006415440b780ee1bf41a9851104c21a3a00cc019086e282c0718a088033032c05b81e3142203c400c81511aed03c635e85b31436280c4f581ed13f1032e07883790a26006406540f1886e28241548a0b01c7113c50681e3140602dc50885830d7a038c5018207083652fc16189d51ac65ebc32d98532faa27ca071c62f0e4a22bc45394bf10f6286c4f9865b01bb56a407140b78bae1c02056c3b3218d026650b8099015a02dcc3840db8ade093205bc201015a00a404c82630e320bacc0e838d126a11140ac811317f2126c16881730d7a2fbc04a886510162f1a056cb490082026400e8b9d015a0a3c17a8b8a815b057412c865306ca22dca0d828d11660e1c2f2871f0a86323497c8c36803b0ebc00e40998cda0372046c0892915021e0089487003b00449e98041003a02b400898a505e2021c04c808d16e1021e00898a505e2021c2b8812d10d50076008801d00521d2200ec0ad0022629417880b7003a2a0c5768acb15ae036c434848116e1036e9d58226803b0bc400898a5015a145400e8b5318822eb423e839f254100760568b4705e20044c5280ad016e197c06480f117322ebc06d88250a7a16d45c7801d2a8a) (ReplayFast.packedGroup 6 0x8cc30c858b08ca181c89740a18052050c7ec40978052101c899404580e200a402180070dba01142ba8099227244cc2038097221a03cc33991430df244540a482330ef5010e01a8fd8800f010c0038f40812f00a40388045226615d489c81f1013215bc36e816524ca04d40a5906d1fb2025c337819f053e447a022d145005301c40208005005201140ff957f05c90116014800500820114172807980e20214abf807928a90116014800500e2365c0209513008a052ca829265021a3d1405081cf224e114419883b306d24c9c0978168808b00a400282e5008100a600280711b2e02140a380f7001e1d1c0f3813502a600a4020810101a2097c02240d1808241c40809117067a0edc16d9100805301c404281471b2e60040438029021e097c1eb813f025e30f203ac07101ee079c0a98576800b01c42ba856f0022013ca8b807101ee14d4020813b018e0012027c041009e15bc00c807100ea00442b7804102765f9406340758ade15d4a8b404f8ade01c4042814b2afe541403a810d052208340088041014e034414583f717e5011689d801320e23a2488b91351fba132c02281270466013a063c041018e328c0f0413b82ae6154094410f802200a40ff80928203257489340f9827609a40d740cfab62043a050d13502fa004a042d333010a1c6438b80410a4601c402080a1038e07140e08d0f001e3332050c071008234ac0e681cf1a0e003c66340858e321c5c38a8041141e286c08285611a7501c602080710e321c541d9835080eb14cc0b588e680e30604020807100ea16ea038c1fd010a15e41d38085028e0b14bf285090126607402080cf035201c41cb89eb02b603e42be8819002209e413e8157054a02840718737117a218c0d9860d0202115c2da83c70b3228420adc2c52fca010403880a1036632040ad40858ade010435283a7010907460a180368143029c352401d85be1a84050801d056505fe81b8fd903863c4a02cc17f00b23c940dc907881eb09ac07a41c98132015a058c0b11a4d06dec8d8172835f027c22195048357646c507412b8c1630ea061cbf30a8214fc11d405b951e258c0e0878080af098c38c838d0356029c02b812b0186051c02d93270049015e0d580a700ae016e131838d26c2016c1db41ab871a08140d581ad8f96543a0d5c38d03d608120d3cb2d028e09320c8c29d012502c64048d12805300a400a80b0823304641328fa70392435a0c7cc210b4905fe02c81bb039e3c6a0bec961009904b695081c31f55032e04986d7019501ce020991b025a01cc09485432a323062039d91b0082159c039812d0a8604a20bcc9eb143627e415182510d9a26349878211142505c61198778804b641c01240158cda0052001c003004900e601c8024811b023401240b7816e00920a2c1450049032e0658024825f19b40974089811200920b6c1e3004905a6171802480ef01dc0124117822e0092031c0630049059ec478024828319b40a041658cda5fb202dc05b0049058e21b802482c3113c012415fa7d600920aed7af0049056e6338024829b35b4012413f9b76009209cc347004902a6054802482673784012412bb1860092091c42b004904566af8024820332c401240ef9a120092074c1230049039633697f481bb298401240d792aa009206ac1610049034e155802481a34dfc01240c991360092062c2430049030ebdd8024817f21d401240bdae42009205ad343004902c69f68024815b19b42f440a78cda04fa04cc75f0049022e342802481071994012407b8cc60092037c661004901b631c802480c318d4012405785fa009202ac687004901363478024805b00a4a5f8014803b2d345a08b3d27622cea00dc32104110056014808701ba007400d83ad13e600b400d89f30052015402b804102be01844258851106a1ecc59e8087088a0e5c597849b009a2cfc44c80151689018600d89f301d218745a7804d8022013202bc01b1681015600d82b2809b07fc037804c805b2d042a082b2804f428c88681bd1ef1006e008801b0b660ae4012839101ca01040138bcd16d2048401680552afe23ac3498bd0805b03942d98bcd00820484012828714160e44a9c8397179e156c30e815f10a21ecc0e881d906f1009e00d85b3057200941c880a701ca00a426384f68037009403d801b057200a438c8359004e029c020844506360d0c0308141020209c41c6981d005a0004089984100ae05cc43c808b07161ff43c280b50cee3ac4719980f0a59018603d871900520d0c2228041004e009400d82b9014e020c00982ed013201b435c80ad00c20324799816909663eac02b8565161102b6012831b05722f3467a8b69071a00b4090984119b9020e012801b301e0de203dc2b928f207fc026804100df01bc35294ab049901be38c83a680bb1574424402f802200ba02dc02905a901660e682d880af0e3416840158cae005202ac011026501261d584ce808f00443a2403d800e356a013c01126dd009650a8027007a0104012822f0a82057c0238b9b263e093a013c027181603740788049008200942ad855f1881012602080250a2a00f40088001010e54345b880f105d2037405e815f228900f6012822f007a150450a403d942a00f4023c041004a156c0138c0b01e22f8201ec22f07120104012815f004e00f46058b0f005224d42228bf70936)) (q (ReplayFast.packedGroup 6 0xb24514815e8057059c2b784b1291628244f5811508825ca413b4021a62e003c0028181013656dc01081df012660ec0a7854705f21bbc0534021a62e546410a8547000a4c5c0079497010256dc020803109620fb41508eb5024a0a9c23481cd037601cc840400f801e0274020803101b600c400485bb29f600c42dd84b10042040c0b781f88043024c009c12b03dd003e0188041001200c42dd8007262e0604016856f013212c4baa803318e60084009802b03f6072409482a501c6282c4f598c50e1a196c007846104f609d414088bd197206c413f8cd708ce3e62010c007012a00841d981c92a320b32019c5bb000e53ea016c031049900ae595809280530eac1d48298804f05d4038401f805a007a012c5410a862f02011c1950182085a00fc007002f05d40024013b03e297c0da81b91c45003e5268800801301640584007800e021c39f85470119001e0378046800b01040388007001207040e380050026003c8638007008200240e080711b2e0064002801f002602140a3800f01ee079c01f8b850ae2600412f810f00b65f9400b80510159004e0028041000e00240e081c51e6601c40a581e701be60046cb844b24ca007c2b88005000e010400481c7038a13847c981db1f4a3c5c0098e3300d2101c01a81432b8a3e1c3cd823327f9007e0028041000e0024042801f05120e9c2bb401f80ea001600280088033002400f804f003e0104003800903820714038801924ca052c7994019803e001c0208009038e07147c980713002365c00c813f003e01040038009038207141d980231e65007e00c80711b2e600400f80870022097c09f401f80e203dc0f38153003e00942b79516804b0104003801f323601c407b81e702a6003c2728085028e00fc0478d970012071c0e090c71f8a097c0c290d3026607d4214820f07d60534865401f800e0024bf28016803301c46cb98010082001c00481c1038a026400c8079003e03dc06782bb0b99007e04c8f32803302f40b080178082055c6518c92801301c4004814b3002365c225803300e26004004814b1b2e112c00b8019072e00a4277810f003e0aa450d8a0f004a068ca478a0911721544306876d2c064f743128a10804b01c400c810f0012005c011c00f1b2e052c9329505076e00ac134821d0049007e0388009323655fa00bc007002e01c400498010296365c2258032803301c40428019003e051c019401f803201c4003804102fe062401181c3003e4a6a011c019000e01040bf818900e23e9c00fc5730259006600c80fd254100660438009000e01c4020856f003e4a6c0e180191f4d007e03880090052001c07e9037252e101cb7f84c52afd006601b8040801301040038009010a03d40a38019005219ec00f8c432ede1e6c3c28941219e06fc94b401f8012010400380710ae6436c0df92a0803339b40df8eda802f024cc8d8104801300a4003808500e2365c00c8017028e03dc3a3825f03ce00fc0c5810f003e00240aa8044803f062c1c0901f202a09ec17389eb057204f41da40178032001c0208017030e00f200bc071002e010200cc0710082007c0218017802e15cc13940178052001c020801904e6005c011802701da10fcbae87830f325dbc01e40279f3e06f486740178052001c0428071008203ec99e8d53007a01acbb7879f108a57b401381bd1f3e3ea420389832dfe1b7400b80a700ae04e4bb54027aede1e7c42281071e5e433c20389832dfe024436e8017004e029c02b80e88087007c003804104e615bc00c8189007b3c4c0de8fc0803f01c40428147003e00ce11b866e803f01c40428147000e03dc0f3803f1b2e097c3a38029007a010c6a98053006601140758233003e433c7e0840712f1011680a924b247e10fc0e8401f8466007a019d01f24d21a740e8401f81d600cc00f9055209610fc1428246803f03ac047801f04e202ba00fc2bf06ce0cc415b80d90f36102c20184070f0a4b3c954801f2ef5010e0038071010a051c07b81e7007e00a43a380530ae6055482e810724de08cc07592d12e3e417201ec071000e02140a380f703ce00fc01487471b2e097c0298041243e069485d82330212097c90f80eb20565c7c93e403781f202ca014c02900e2365cc008085008200dc2ba82bb0a02098407b803d0de60ad4139403d951e02fa01bc04300524b5c2b7884f00e2021400380451de64b1407692d70ade4b5421f975d0f1220c43c18071010a001c0228ef3258a03b40198d973002010401b849308ca0fcc01e9215001e1d1cabe8d5721aa04dc93582db04be08a43bc403787f6100495d9331255900a601b80292589010e003808500e201140cc403780e2001c042802925ae15bc05392d50086011477980ed087e5d743c488310932019401b9052808b365cc0080410896051c0a5852e80870624829402980e2054c0f380f70aea021402083a704e5001e0388029000e44e42ba9144800f00a40428097000e44cc07380ed1e82051c7424007814201c40148043000e3f64045877b09f620f43cb80450296118c8364045808a00a40388d9724ca443411983572229022e01480a1008a01c40218d973002022c93281e70896443489980f71e82451474280070ade19bc0f881110f1a44540b88782811713bc003814b02a241b488a91450dc215bc05391432a2e130c899808b221a) (q (ReplayFast.packedGroup 6 0x4026801701ba0c6ca7480190661005e0168057000200340268013000a0c6c19880170033605400397b0802f004c016831b0662001402b92f7002e60046cb8001003e00340778133009a018410180a90b424edc06280b508b61b6cb34822b0039005e0208001001a004c002809f005a646c0b0960900ae0c6c1988039010600a2009c00d005a000418d800f016e544a006c005013e00b438c8001008207242b7857525ee001caf896090226176c00981230019005608e80011b2e01dca89400d801a0462004c0090002007a004c005001215bc02080a301c2001c002950d0012001c01380010ade045a009c02f000900260028001005a002404c816302da058402084eb0026012c61397d702ba0eda009c0050002058427580410e32051c01a4009805a001402b80092b2a4b940928041296e005a004c02d0012049400280572a1e0dbc16480410026026c00b8005021606dc00c401380660102004c02d00ae543c00282c92d664b9403e804128520022008ccaf060d0036012819d0a7e0af2000c001001a029c2b782e1000900360008013000e15d42b78011014e00543d584bd000a5ec499a830301360034a7d80310d425ddc0c9400d8002004c05380150f5600142ba856f097a4cd404d80072f620c0c25495bf1b2e00b402093dd00220ddc08c800d018e05946d581e901860ea40114015806e004e000856f002201040028007004e0054009829d024a53ec1b780170c7a0062009c001000e009c00a856f000a02ac0bb8041012a051c63e81730036004c00482af059500560538000801b001400397b1008200042b7801129f6046419f8067001a15040664001805a1c640008041000a028c00a836b034d005600280a300820384000c007000a5ec404f98011b2e01040108571002a1c6418d803d00560dac1db950f2fba06b419987e103d6066c10586f50b3e092401d9453000100f618d8005000e59a407b874704d2543c198950d071a039499397f0804315f40108037813e0012010c57d0aee01040a9802d000a365cc0096150b9600842e04035802e0492019c197053900c62178239033e0684728402d805a0012014d66900550066275956c802f3ad40dd81cd031d00360148257074a0a52005c2a9001600c4049801700ae05b40b180990e320574006807b0289005e0188017000e25ec049800b003200dc52188fd11724eac01a938d141a282424e80d3083200cc2944037800e283c005816d02c600c400b800712f600f450494730ede22c445f94ed1422035c5c0873a803300c400589f3007e058c01a8a0d0082005c02488b927565104504400d802e01044f983ab0062001c4bd800b006e006436581592956240c0068a30807f005c02083ab13d618c4018800712f6024c0058a432aa222f44318a170d721b945078a0d0a7606cc24e803f141600640ac805c807f002c036871900f64f84c1b842501aa284407480c8807b00c450640378062005c51f8bbf276228ba01ac007141d00c601881aa8067056400c4031802e002c0b080bb0062002c0b0805713d6005c020856111fa00c41ac89ab002e15849c686310016058400b8a171412284c4fc949f1a3e28441c0805e8063005c00580cb19e5005e005801f1435002e15480170126005450d80350c4601042b3889511721db401b8033007a0e0438f8723142214ec00580308067010400b8033112627e45c092dc807b005c049803329f252b40a04037806a01042b3889511721db41cb80370a7600c401f8381007900fe38f800b142100f601a804113f204842b380170066181486d40378ace225445c876d117620d43f388bd10c21b2c32786230e3a361c34a869713f2048426a955b09ae0ff425093f8806b283400bc0353236005a01ac63d006e06ac15480410ac2068c327803500ae02ec4f58733117a2e0450b8a090506154400588d7142100de01a8015143500d607889ae806700440198a0d0ade010404982a903e600d4c0e89eb006e002c071864f0d962844448817a806f00cc02081f30552085450493171436068c5074035806e00c40ac8033008207cc50682a90ade002c0718895117e1ec445c876d117620d436580a70a12024c508871f0702060c28a849d088e106420f8a0b007a27e45c0818d006900f605c829b0dd500de019804103e628342b782a9006e002c0718def112900de0ac8033008207cc1548215262e286c64a8a0e806b274c4f980a70066024c18d8719137a05e2019c0a70066280c50d80a513f237b43668315117a22eca0b87e70f561ba408f83dd068a0d2421685b50f16284a019c63d014d00c610a9317036500be0039574805b001c0ba402186d600aa007ccaf0fbe0132003d91b094a151ca458435001e001c04480990db5003e156800e800300ac1b5800106c60fc2007d91b001e4c5c02080052afe55ec01080a700550086010800506e60dacbee800e805704c4641802b1f25008698b800f32360014abd957f0082029c0108087126e24ea015c1cb218d008601783b2801f646c007809d003d003e010800f262e0014adb949902ce151c25884a5291600ac0c882bf0b9e637a015d317001e0014a4c8021292e06042a3857d00fe56dca5582d303925044016829d001e008498b8005293252aca4b807f0302151c2be82d30392504401695b7008204a4015402d800a) (ReplayFast.packedGroup 2 0x58009005a0014000836b002a543a000c02d000a004c00180572a1e0dbc00680010636003c198801701fe00449328153000e0004041802d00ae1c6400296090416018408d80552f0e0c0c25f4003802e0034016800124ca054c0018062802f004c006802d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33738 : (runProg 6 (evenMask 217) (s33738,get4 s33738 0) p33738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h79 h90 h91 h96 h104 h106 h111 h112 h115
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have good : Claims4 f s33738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7095 u74 74),(R u1 Z4 1)⟩,⟨Z897,(R (R Z4812 u78 78) u91 91),(R (R Z7620 u104 104) u111 111),Z897⟩,⟨(R u4 Z1831 4),(R (R (R Z5644 u32 32) u96 96) u115 115),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R (R Z6662 u104 104) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3809,Z7198,(R u68 Z170 68)⟩,⟨Z1096,(R (R Z4932 u79 79) u115 115),(R (R Z7758 u64 64) u104 104),Z1096⟩,⟨(R (R Z2028 u104 104) u111 111),Z5835,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2898,Z6774,Z2898,Z2898⟩⟩,⟨⟨(R Z384 u104 104),Z4142,(R Z7331 u64 64),(R Z384 u104 104)⟩,⟨Z1218,(R (R Z5102 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u112 Z2274 112),(R (R Z6166 u64 64) u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3100 u122 122),(R Z6884 u74 74),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z655,(R (R Z4463 u32 32) u96 96),Z7448,Z655⟩,⟨Z1500,(R (R Z5476 u91 91) u115 115),Z1500,Z1500⟩,⟨(R u112 (R Z2506 u104 104) 112),Z6418,(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3373,Z6985,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3683,(R (R Z7127 u64 64) u74 74),(R u65 Z24 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z4841 u78 78),Z7650,(R (R Z969 u91 91) u115 115)⟩,⟨(R u53 Z1888 53),Z5684,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),(R Z6713 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3862,Z7234,(R u65 Z218 65)⟩,⟨Z1117,(R Z4977 u79 79),(R (R Z7795 u64 64) u111 111),Z1117⟩,⟨(R u57 Z2102 57),(R Z5958 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),(R Z6792 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z512,Z4238,(R Z7361 u64 64),Z512⟩,⟨(R u121 Z1279 121),Z5140,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2316,(R Z6232 u64 64),Z2316,Z2316⟩,⟨(R Z3181 u64 64),Z6906,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z672,Z4529,(R Z7468 u104 104),Z672⟩,⟨Z1568,(R (R Z5520 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2602,(R Z6482 u111 111),Z2602,Z2602⟩,⟨Z3422,(R (R Z7026 u64 64) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R (R Z7151 u64 64) u74 74),Z88⟩,⟨(R u68 Z1008 68),(R Z4872 u78 78),(R Z7676 u104 104),(R u68 Z1008 68)⟩,⟨Z1942,Z5721,Z1942,Z1942⟩,⟨(R u117 Z2786 117),(R Z6737 u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3886,Z7261,(R Z279 u78 78)⟩,⟨Z1137,(R Z5000 u79 79),(R (R Z7831 u64 64) u111 111),Z1137⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z6030 u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u57 Z3000 57),(R Z6828 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4369 u32 32) u96 96),(R Z7394 u64 64),(R u4 Z560 4)⟩,⟨Z1358,(R (R Z5239 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2358,(R Z6292 u64 64),Z2358,Z2358⟩,⟨Z3246,(R Z6929 u111 111),Z3246,Z3246⟩⟩,⟨⟨Z718,Z4682,(R Z7498 u111 111),Z718⟩,⟨(R u65 Z1698 65),(R (R Z5590 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,Z6549,Z2673,Z2673⟩,⟨Z3489,(R (R Z7050 u74 74) u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3778,Z7173,(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R Z4898 u78 78),(R Z7704 u64 64),(R u117 Z1056 117)⟩,⟨Z1975,Z5793,Z1975,Z1975⟩,⟨(R u117 Z2834 117),Z6755,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4072 u32 32) u79 79) u96 96),Z7295,(R u4 Z335 4)⟩,⟨Z1177,(R Z5032 u79 79),Z1177,Z1177⟩,⟨Z2235,(R Z6106 u74 74),Z2235,Z2235⟩,⟨Z3072,(R Z6857 u104 104),Z3072,Z3072⟩⟩,⟨⟨Z606,(R (R Z4445 u32 32) u96 96),Z7423,Z606⟩,⟨Z1471,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1471,Z1471⟩,⟨Z2417,Z6342,Z2417,Z2417⟩,⟨(R Z3312 u96 96),Z6946,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R (R (R Z4746 u78 78) u79 79) u115 115),(R Z7582 u104 104),(R (R Z782 u32 32) u48 48)⟩,⟨Z1782,(R (R Z5621 u32 32) u96 96),Z1782,Z1782⟩,⟨(R Z2713 u115 115),Z6610,(R Z2713 u115 115),(R Z2713 u115 115)⟩,⟨Z3546,(R Z7070 u74 74),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R (R Z7106 u64 64) u74 74),(R u1 Z9 1)⟩,⟨(R u90 Z908 90),(R (R (R Z4826 u32 32) u78 78) u96 96),Z7635,(R u90 Z908 90)⟩,⟨(R u4 Z1837 4),(R (R Z5648 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z6678 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3828,(R Z7212 u111 111),(R u68 Z174 68)⟩,⟨Z1101,(R (R Z4955 u79 79) u91 91),Z7764,Z1101⟩,⟨Z2034,(R Z5856 u115 115),Z2034,Z2034⟩,⟨Z2907,(R Z6778 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z398 1),Z4166,(R Z7337 u104 104),(R u1 Z398 1)⟩,⟨(R Z1230 u96 96),(R (R Z5118 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6174,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3105,(R Z6891 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z659,(R (R Z4468 u32 32) u96 96),(R Z7452 u64 64),Z659⟩,⟨Z1520,(R Z5506 u91 91),Z1520,Z1520⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6434,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3380,(R Z6995 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R Z7133 u74 74),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z4846 u78 78),(R Z7657 u111 111),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),(R Z5698 u115 115),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),Z6719,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z237,Z3874,Z7238,Z237⟩,⟨Z1121,(R (R (R Z4983 u32 32) u79 79) u96 96),(R (R Z7805 u104 104) u111 111),Z1121⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5989,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2938 121),Z6806,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z518,(R Z4328 u91 91),(R Z7371 u104 104),Z518⟩,⟨(R u90 Z1319 90),Z5171,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2321,Z6253,Z2321,Z2321⟩,⟨(R Z3205 u122 122),(R Z6911 u104 104),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z706,Z4606,(R Z7475 u104 104),Z706⟩,⟨Z1572,Z5531,Z1572,Z1572⟩,⟨(R Z2610 u122 122),Z6493,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3443,(R Z7034 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3735,(R (R Z7159 u74 74) u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4878 u78 78) u115 115),(R Z7681 u64 64),(R u68 Z1015 68)⟩,⟨Z1949,Z5728,Z1949,Z1949⟩,⟨Z2805,(R Z6741 u74 74),Z2805,Z2805⟩⟩,⟨⟨Z301,(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7269 u111 111),Z301⟩,⟨Z1157,(R (R Z5007 u79 79) u115 115),(R (R Z7837 u104 104) u111 111),Z1157⟩,⟨Z2194,Z6042,Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R Z6842 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4398,Z7398,(R u4 Z566 4)⟩,⟨Z1394,(R (R Z5244 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u112 Z2376 112),Z6306,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3260 u111 111),Z6934,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z722,(R Z4699 u115 115),(R Z7511 u64 64),Z722⟩,⟨Z1724,(R (R Z5596 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2679,(R Z6558 u111 111),Z2679,Z2679⟩,⟨Z3498,(R Z7055 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3786,(R Z7182 u104 104),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z4903 u78 78),(R (R Z7720 u104 104) u111 111),(R u117 Z1064 117)⟩,⟨Z1982,(R Z5809 u115 115),Z1982,Z1982⟩,⟨(R u117 Z2847 117),Z6759,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4088 u79 79),Z7299,(R u4 Z345 4)⟩,⟨Z1181,(R Z5043 u79 79),Z1181,Z1181⟩,⟨Z2239,(R Z6122 u74 74),Z2239,Z2239⟩,⟨Z3076,(R Z6866 u111 111),Z3076,Z3076⟩⟩,⟨⟨Z622,(R (R (R Z4450 u32 32) u96 96) u115 115),(R Z7428 u104 104),Z622⟩,⟨Z1475,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1475,Z1475⟩,⟨Z2421,Z6358,Z2421,Z2421⟩,⟨Z3323,Z6967,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),(R Z4754 u78 78),(R Z7587 u64 64),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z5626 u32 32) u96 96),Z1790,Z1790⟩,⟨(R Z2717 u115 115),(R Z6626 u64 64),(R Z2717 u115 115),(R Z2717 u115 115)⟩,⟨Z3577,(R Z7075 u74 74),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R (R Z7112 u74 74) u104 104),(R u1 Z13 1)⟩,⟨Z935,(R (R (R Z4832 u32 32) u78 78) u96 96),Z7641,Z935⟩,⟨(R u68 Z1854 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R Z6688 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3833,Z7223,(R u1 Z186 1)⟩,⟨Z1105,(R (R Z4963 u79 79) u91 91),(R Z7768 u64 64),Z1105⟩,⟨Z2046,(R Z5864 u115 115),Z2046,Z2046⟩,⟨(R Z2911 u104 104),Z6783,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u65 Z430 65),Z4182,Z7343,(R u65 Z430 65)⟩,⟨(R Z1234 u96 96),(R (R Z5124 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2285 112),Z6202,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6897 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z664,Z4489,(R Z7458 u111 111),Z664⟩,⟨Z1535,(R (R Z5510 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2560,Z6450,Z2560,Z2560⟩,⟨Z3386,(R Z7006 u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R Z7137 u74 74),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z4851 u78 78),Z7663,(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z5703,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),(R Z6728 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z250,Z3878,Z7244,Z250⟩,⟨Z1125,(R (R (R Z4988 u32 32) u79 79) u96 96),(R Z7812 u111 111),Z1125⟩,⟨(R u121 Z2126 121),Z6002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),(R Z6817 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4340 u91 91),(R Z7384 u104 104),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R Z5210 u91 91),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R Z2342 u111 111),(R Z6270 u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3211,Z6915,Z3211,Z3211⟩⟩,⟨⟨Z710,Z4620,(R Z7480 u111 111),Z710⟩,⟨(R (R Z1601 u91 91) u96 96),Z5563,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2635,Z6514,Z2635,Z2635⟩,⟨Z3465,(R Z7038 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3741,(R Z7163 u74 74),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4882 u78 78),(R (R Z7686 u64 64) u111 111),(R u53 Z1027 53)⟩,⟨Z1967,(R Z5738 u115 115),Z1967,Z1967⟩,⟨(R u53 Z2809 53),(R (R Z6745 u74 74) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z317,(R Z4008 u78 78),(R Z7281 u104 104),Z317⟩,⟨Z1163,(R Z5011 u79 79),(R (R (R Z7841 u64 64) u104 104) u111 111),Z1163⟩,⟨Z2207,Z6074,Z2207,Z2207⟩,⟨(R u57 Z3014 57),Z6846,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4422 u32 32) u96 96),(R Z7408 u111 111),(R u68 Z589 68)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5260,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6316,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u112 Z3293 112),Z6938,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z728,Z4727,Z7567,Z728⟩,⟨(R Z1738 u42 42),(R (R (R Z5603 u32 32) u96 96) u115 115),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2689,(R Z6568 u64 64),Z2689,Z2689⟩,⟨Z3505,(R Z7059 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3792,(R Z7187 u64 64),(R u68 Z162 68)⟩,⟨Z1076,(R Z4912 u79 79),(R Z7735 u104 104),Z1076⟩,⟨Z1998,Z5814,Z1998,Z1998⟩,⟨Z2871,(R Z6763 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z352 4),(R Z4112 u79 79),(R Z7304 u111 111),(R u4 Z352 4)⟩,⟨Z1205,(R Z5052 u79 79),Z1205,Z1205⟩,⟨Z2250,(R Z6134 u74 74),Z2250,Z2250⟩,⟨Z3085,Z6874,Z3085,Z3085⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4454 u32 32) u96 96),(R Z7433 u64 64),(R (R Z646 u78 78) u79 79)⟩,⟨Z1484,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1484,Z1484⟩,⟨(R u112 Z2493 112),(R Z6390 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3339,Z6971,Z3339,Z3339⟩⟩,⟨⟨Z859,(R Z4766 u78 78),Z7597,Z859⟩,⟨(R Z1815 u115 115),(R (R Z5630 u32 32) u96 96),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2724 53),Z6638,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3589,(R (R Z7079 u74 74) u111 111),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R (R Z7117 u64 64) u74 74),(R u65 Z20 65)⟩,⟨(R Z964 u91 91),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z7646 u104 104),(R Z964 u91 91)⟩,⟨Z1871,Z5662,Z1871,Z1871⟩,⟨(R u117 Z2749 117),(R Z6702 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3858,Z7228,(R u65 Z208 65)⟩,⟨Z1113,(R Z4967 u79 79),(R Z7788 u111 111),Z1113⟩,⟨(R Z2056 u48 48),Z5871,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2921 57),Z6788,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4202 u32 32) u96 96),(R Z7356 u104 104),(R Z462 u42 42)⟩,⟨(R u57 Z1254 57),Z5135,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2299,Z6218,Z2299,Z2299⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6901,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z668,Z4499,Z7464,Z668⟩,⟨Z1564,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1564,Z1564⟩,⟨Z2583,Z6462,Z2583,Z2583⟩,⟨Z3415,(R Z7019 u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3722,(R Z7143 u74 74),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R Z4856 u78 78),Z7671,(R u68 Z999 68)⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨(R u117 Z2782 117),(R Z6733 u74 74),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z264,Z3882,Z7248,Z264⟩,⟨Z1129,(R Z4993 u79 79),(R (R Z7822 u64 64) u104 104),Z1129⟩,⟨(R u106 Z2173 106),(R Z6018 u111 111),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2947 57),Z6821,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4354 u91 91),(R Z7389 u111 111),(R u4 Z551 4)⟩,⟨Z1346,(R (R Z5222 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2347 u111 111),(R Z6282 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3235 u64 64),Z6922,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z714,Z4642,(R Z7486 u111 111),Z714⟩,⟨(R u1 Z1663 1),Z5582,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,Z6537,Z2668,Z2668⟩,⟨Z3471,(R Z7046 u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3756,(R (R Z7169 u64 64) u74 74),(R u4 Z146 4)⟩,⟨(R u53 Z1038 53),(R Z4892 u78 78),(R Z7694 u111 111),(R u53 Z1038 53)⟩,⟨(R Z1971 u104 104),Z5748,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2819 53),Z6749,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z330,(R Z4039 u78 78),(R Z7290 u111 111),Z330⟩,⟨Z1169,(R Z5026 u79 79),(R Z7851 u64 64),Z1169⟩,⟨Z2223,Z6094,Z2223,Z2223⟩,⟨(R u121 Z3037 121),Z6852,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z599,(R (R Z4434 u32 32) u96 96),Z7413,Z599⟩,⟨Z1447,Z5290,Z1447,Z1447⟩,⟨Z2413,Z6330,Z2413,Z2413⟩,⟨Z3301,Z6942,Z3301,Z3301⟩⟩,⟨⟨Z758,(R (R Z4740 u78 78) u79 79),Z7576,Z758⟩,⟨(R u106 Z1755 106),(R (R Z5607 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2705,Z6594,Z2705,Z2705⟩,⟨Z3536,(R (R Z7065 u74 74) u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3800,Z7193,(R u68 Z166 68)⟩,⟨Z1088,(R (R (R Z4924 u32 32) u79 79) u96 96),(R Z7748 u104 104),Z1088⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5828 u115 115),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2890,Z6768,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z366 68),Z4122,Z7316,(R u68 Z366 68)⟩,⟨Z1209,(R Z5056 u79 79),Z1209,Z1209⟩,⟨(R Z2267 u48 48),(R Z6150 u74 74),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3096,Z6879,Z3096,Z3096⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4459 u32 32) u96 96),(R Z7441 u111 111),(R Z650 u78 78)⟩,⟨Z1496,(R Z5446 u91 91),Z1496,Z1496⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6402,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3353,(R Z6979 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R Z7604 u64 64),(R Z888 u26 26)⟩,⟨(R u4 Z1822 4),(R (R Z5640 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),(R Z6650 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3595,(R Z7086 u74 74),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7097 u74 74),(R u1 Z5 1)⟩,⟨(R u90 Z899 90),(R (R (R Z4813 u32 32) u78 78) u96 96),(R (R Z7631 u64 64) u111 111),(R u90 Z899 90)⟩,⟨(R u4 Z1833 4),(R (R (R Z5645 u32 32) u96 96) u115 115),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z6666 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3823,(R Z7199 u111 111),(R u68 Z171 68)⟩,⟨Z1097,(R Z4933 u79 79),(R Z7760 u111 111),Z1097⟩,⟨(R Z2029 u111 111),Z5836,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2900,Z6775,Z2900,Z2900⟩⟩,⟨⟨Z387,Z4143,Z7332,Z387⟩,⟨Z1221,Z5107,Z1221,Z1221⟩,⟨Z2276,(R (R Z6168 u64 64) u74 74),Z2276,Z2276⟩,⟨(R Z3101 u122 122),(R Z6885 u74 74),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z656,(R (R Z4465 u32 32) u96 96),Z7449,Z656⟩,⟨Z1508,(R (R Z5483 u91 91) u115 115),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6422,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,(R Z6986 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3684,(R Z7128 u74 74),(R u65 Z25 65)⟩,⟨Z970,(R Z4843 u78 78),(R Z7651 u64 64),Z970⟩,⟨(R u53 Z1891 53),Z5685,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),Z6714,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R Z7235 u111 111),(R u65 Z219 65)⟩,⟨Z1118,(R (R (R Z4979 u32 32) u79 79) u96 96),(R Z7797 u104 104),Z1118⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5970,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2935 121),Z6797,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z514,(R Z4314 u91 91),Z7366,Z514⟩,⟨(R u121 Z1280 121),Z5168,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2318,Z6234,Z2318,Z2318⟩,⟨(R Z3182 u64 64),Z6907,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z676,Z4552,Z7470,Z676⟩,⟨Z1569,Z5526,Z1569,Z1569⟩,⟨Z2605,Z6486,Z2605,Z2605⟩,⟨Z3424,(R Z7028 u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3730,(R Z7154 u74 74),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4873 u78 78),(R (R Z7677 u64 64) u104 104),(R u68 Z1010 68)⟩,⟨Z1945,Z5722,Z1945,Z1945⟩,⟨(R u117 Z2787 117),(R Z6738 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3950,(R Z7262 u111 111),(R Z280 u78 78)⟩,⟨Z1146,(R Z5001 u79 79),(R Z7832 u64 64),Z1146⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6034,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u57 Z3001 57),Z6835,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4370 u32 32) u96 96),(R Z7395 u111 111),(R u4 Z561 4)⟩,⟨Z1363,(R (R Z5241 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2368,Z6294,Z2368,Z2368⟩,⟨Z3255,Z6930,Z3255,Z3255⟩⟩,⟨⟨Z719,Z4686,Z7502,Z719⟩,⟨(R u65 Z1700 65),(R (R Z5592 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,Z6553,Z2675,Z2675⟩,⟨Z3491,(R Z7051 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3780,Z7176,(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R Z4899 u78 78),(R Z7712 u104 104),(R u117 Z1058 117)⟩,⟨(R Z1976 u104 104),Z5794,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2835 117),Z6756,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4080 u79 79),Z7296,(R u4 Z339 4)⟩,⟨Z1178,(R Z5033 u79 79),Z1178,Z1178⟩,⟨(R Z2236 u111 111),(R Z6110 u74 74),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3073 u64 64),(R Z6860 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4446 u32 32) u96 96),Z7424,Z609⟩,⟨Z1472,(R Z5428 u91 91),Z1472,Z1472⟩,⟨Z2418,(R Z6346 u64 64),Z2418,Z2418⟩,⟨Z3317,Z6957,Z3317,Z3317⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z4748 u78 78) u79 79),Z7584,(R (R Z783 u32 32) u48 48)⟩,⟨Z1787,(R (R Z5622 u32 32) u96 96),Z1787,Z1787⟩,⟨(R Z2714 u115 115),Z6614,(R Z2714 u115 115),(R Z2714 u115 115)⟩,⟨Z3547,(R Z7071 u74 74),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3639,(R Z7107 u74 74),(R u1 Z10 1)⟩,⟨Z913,(R (R (R Z4827 u32 32) u78 78) u96 96),(R Z7637 u104 104),Z913⟩,⟨(R u4 Z1838 4),(R (R Z5649 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R Z6680 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z175,Z3829,Z7217,Z175⟩,⟨Z1102,(R (R Z4957 u79 79) u91 91),(R Z7765 u64 64),Z1102⟩,⟨Z2036,Z5859,Z2036,Z2036⟩,⟨(R Z2908 u104 104),Z6780,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4171 u115 115),Z7339,(R u65 Z424 65)⟩,⟨Z1231,(R (R Z5119 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6190,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6892 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z660,Z4470,Z7453,Z660⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5507 u91 91),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6442,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,(R Z6998 u111 111),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R (R Z7134 u74 74) u111 111),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4847 u78 78),Z7658,(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),(R Z5699 u115 115),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z6722,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z242,Z3875,Z7241,Z242⟩,⟨Z1122,(R (R (R Z4985 u32 32) u79 79) u96 96),(R Z7806 u104 104),Z1122⟩,⟨(R u121 Z2121 121),Z5990,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),Z6808,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4334 u91 91),Z7375,(R (R Z540 u79 79) u91 91)⟩,⟨(R u90 Z1325 90),Z5179,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2328,Z6260,Z2328,Z2328⟩,⟨(R Z3206 u122 122),Z6912,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z707,Z4610,(R (R Z7476 u104 104) u111 111),Z707⟩,⟨Z1573,Z5534,Z1573,Z1573⟩,⟨(R Z2611 u122 122),Z6502,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3456,(R (R Z7035 u64 64) u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3737,(R (R (R Z7160 u74 74) u104 104) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4879 u78 78),(R Z7682 u111 111),(R u68 Z1016 68)⟩,⟨Z1955,Z5729,Z1955,Z1955⟩,⟨Z2806,(R (R Z6742 u74 74) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z302,(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7271 u64 64),Z302⟩,⟨Z1158,(R Z5008 u79 79),(R Z7838 u104 104),Z1158⟩,⟨Z2196,Z6061,Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z6843,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4406,Z7399,(R u68 Z577 68)⟩,⟨Z1403,(R (R Z5245 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u112 Z2377 112),Z6309,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3261 u111 111),Z6935,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z723,(R Z4702 u115 115),(R Z7528 u111 111),Z723⟩,⟨(R Z1734 u42 42),(R (R Z5597 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2681,Z6561,Z2681,Z2681⟩,⟨Z3500,(R Z7056 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3787,Z7184,(R u68 Z159 68)⟩,⟨(R u117 Z1065 117),(R Z4907 u79 79),(R Z7724 u111 111),(R u117 Z1065 117)⟩,⟨Z1984,(R Z5810 u115 115),Z1984,Z1984⟩,⟨(R u117 Z2848 117),Z6760,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4090 u79 79),(R Z7301 u104 104),(R u4 Z346 4)⟩,⟨Z1182,(R Z5044 u79 79),Z1182,Z1182⟩,⟨(R Z2240 u111 111),(R Z6126 u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3077 u64 64),(R Z6870 u104 104),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z623,(R (R (R Z4451 u32 32) u96 96) u115 115),Z7430,Z623⟩,⟨Z1476,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1476,Z1476⟩,⟨(R Z2425 u48 48),Z6361,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3325,(R Z6968 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4755 u32 32) u78 78) u96 96),Z7588,(R u65 Z840 65)⟩,⟨Z1802,(R (R (R Z5627 u32 32) u96 96) u115 115),Z1802,Z1802⟩,⟨Z2718,(R Z6628 u64 64),Z2718,Z2718⟩,⟨Z3579,(R (R Z7076 u74 74) u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R Z7114 u74 74),(R u1 Z14 1)⟩,⟨Z938,(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R Z7642 u64 64),Z938⟩,⟨(R u68 Z1859 68),Z5654,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R Z6690 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3835,(R Z7224 u111 111),(R u65 Z202 65)⟩,⟨Z1107,(R (R Z4964 u79 79) u91 91),(R Z7779 u111 111),Z1107⟩,⟨(R Z2052 u48 48),(R Z5865 u115 115),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2914 57),Z6784,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4187,Z7349,(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5125 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u112 Z2287 112),Z6206,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6898 u74 74) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z665,Z4490,Z7459,Z665⟩,⟨(R u90 Z1544 90),(R (R Z5512 u32 32) u96 96),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2576,Z6453,Z2576,Z2576⟩,⟨Z3390,(R Z7008 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,(R (R Z7139 u74 74) u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R Z4853 u78 78),Z7665,(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z5704,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2763 53),(R Z6730 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z251,Z3879,(R Z7245 u111 111),Z251⟩,⟨Z1126,(R (R (R Z4989 u32 32) u79 79) u96 96),(R Z7819 u104 104),Z1126⟩,⟨(R u121 Z2128 121),(R Z6006 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),Z6818,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4346 u91 91),(R (R Z7385 u104 104) u111 111),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u122 122),(R Z5211 u91 91),(R (R u90 (R Z1339 u74 74) 90) u122 122),(R (R u90 (R Z1339 u74 74) 90) u122 122)⟩,⟨(R Z2344 u111 111),Z6274,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3232 u64 64),(R Z6916 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z711,Z4626,(R Z7483 u111 111),Z711⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5565,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2639,Z6526,Z2639,Z2639⟩,⟨Z3467,(R Z7042 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3749,(R (R Z7164 u74 74) u111 111),(R u4 Z143 4)⟩,⟨(R u53 Z1030 53),(R (R Z4889 u78 78) u115 115),(R Z7687 u64 64),(R u53 Z1030 53)⟩,⟨Z1968,Z5742,Z1968,Z1968⟩,⟨(R u53 Z2810 53),(R Z6746 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z323,(R Z4018 u78 78),(R (R Z7282 u64 64) u104 104),Z323⟩,⟨Z1164,(R Z5021 u79 79),(R (R Z7842 u64 64) u104 104),Z1164⟩,⟨Z2210,(R Z6078 u104 104),Z2210,Z2210⟩,⟨(R u57 Z3015 57),(R Z6847 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4425 u32 32) u96 96),Z7409,(R u68 Z590 68)⟩,⟨(R u90 Z1435 90),Z5264,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6318,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3295,Z6939,Z3295,Z3295⟩⟩,⟨⟨Z729,(R (R (R Z4736 u78 78) u79 79) u91 91),Z7568,Z729⟩,⟨(R u106 Z1743 106),(R (R Z5604 u32 32) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2690,Z6570,Z2690,Z2690⟩,⟨Z3527,(R (R Z7062 u74 74) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3793,Z7190,(R u68 Z163 68)⟩,⟨Z1077,(R Z4913 u79 79),(R Z7738 u111 111),Z1077⟩,⟨Z2003,Z5815,Z2003,Z2003⟩,⟨Z2878,Z6764,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),(R Z4113 u79 79),Z7305,(R u4 Z353 4)⟩,⟨(R Z1206 u32 32),(R Z5053 u79 79),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2252,(R Z6138 u74 74),Z2252,Z2252⟩,⟨Z3086,(R Z6875 u111 111),Z3086,Z3086⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4456 u32 32) u96 96),(R Z7438 u104 104),(R (R Z647 u78 78) u79 79)⟩,⟨Z1485,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1485,Z1485⟩,⟨(R u112 Z2496 112),Z6394,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3341,Z6972,Z3341,Z3341⟩⟩,⟨⟨Z864,(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z7599 u104 104),Z864⟩,⟨(R Z1816 u115 115),(R (R Z5631 u32 32) u96 96),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u53 Z2725 53),(R Z6642 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3591,(R Z7080 u74 74),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7123 u74 74),(R u65 Z21 65)⟩,⟨(R Z966 u115 115),(R (R (R Z4837 u32 32) u78 78) u96 96),Z7647,(R Z966 u115 115)⟩,⟨(R u53 Z1874 53),Z5676,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),(R (R Z6706 u64 64) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3859,Z7229,(R u65 Z212 65)⟩,⟨Z1114,(R Z4970 u79 79),(R Z7791 u111 111),Z1114⟩,⟨Z2083,Z5872,Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z6789,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4218,Z7357,(R (R Z464 u26 26) u42 42)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5136,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2304,(R Z6222 u111 111),Z2304,Z2304⟩,⟨Z3158,Z6902,Z3158,Z3158⟩⟩,⟨⟨Z669,Z4502,(R Z7465 u111 111),Z669⟩,⟨Z1565,(R (R Z5517 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2585,Z6466,Z2585,Z2585⟩,⟨Z3417,(R Z7021 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,(R (R Z7144 u64 64) u74 74),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4857 u78 78),(R Z7672 u64 64),(R u68 Z1002 68)⟩,⟨Z1935,Z5717,Z1935,Z1935⟩,⟨(R u117 Z2783 117),(R Z6734 u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z270,Z3883,(R Z7254 u111 111),Z270⟩,⟨Z1131,(R Z4994 u79 79),(R Z7824 u111 111),Z1131⟩,⟨(R (R u106 Z2183 106) u122 122),Z6022,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2948 57),(R Z6823 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4359 u91 91),(R Z7391 u64 64),(R u4 Z554 4)⟩,⟨Z1347,(R (R Z5235 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2348,(R Z6284 u111 111),Z2348,Z2348⟩,⟨Z3237,Z6923,Z3237,Z3237⟩⟩,⟨⟨Z715,(R Z4676 u115 115),(R (R Z7487 u64 64) u111 111),Z715⟩,⟨(R u1 Z1668 1),Z5583,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2670,Z6538,Z2670,Z2670⟩,⟨Z3472,(R (R Z7047 u74 74) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3763,(R (R Z7170 u74 74) u111 111),(R u4 Z147 4)⟩,⟨(R u53 Z1041 53),(R Z4893 u78 78),(R Z7696 u64 64),(R u53 Z1041 53)⟩,⟨(R Z1972 u104 104),Z5751,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2820 53),Z6751,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4069 u32 32) u79 79) u96 96),(R (R Z7291 u64 64) u111 111),(R Z332 u79 79)⟩,⟨Z1172,(R Z5027 u79 79),(R (R Z7852 u64 64) u111 111),Z1172⟩,⟨Z2224,(R Z6098 u64 64),Z2224,Z2224⟩,⟨(R (R Z3050 u91 91) u115 115),(R Z6853 u111 111),(R (R Z3050 u91 91) u115 115),(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨Z600,(R (R Z4437 u32 32) u96 96),(R Z7417 u104 104),Z600⟩,⟨Z1455,(R Z5306 u115 115),Z1455,Z1455⟩,⟨Z2414,Z6334,Z2414,Z2414⟩,⟨(R u112 Z3302 112),(R Z6943 u111 111),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4742 u78 78) u79 79),(R Z7577 u64 64),(R Z779 u32 32)⟩,⟨Z1761,(R (R Z5617 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2706,(R Z6600 u64 64),Z2706,Z2706⟩,⟨Z3540,(R Z7066 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3801,Z7195,(R u68 Z167 68)⟩,⟨Z1090,(R Z4925 u79 79),(R Z7753 u64 64),Z1090⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5829 u115 115),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2892,Z6769,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z371 68),Z4134,Z7328,(R u68 Z371 68)⟩,⟨Z1211,(R (R Z5060 u32 32) u96 96),Z1211,Z1211⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6154 u74 74),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3097,(R Z6880 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4460 u32 32) u96 96),Z7442,(R Z651 u79 79)⟩,⟨Z1497,(R Z5452 u91 91),Z1497,Z1497⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6406,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3355,Z6980,Z3355,Z3355⟩⟩,⟨⟨(R Z890 u26 26),(R (R Z4804 u78 78) u91 91),(R Z7609 u111 111),(R Z890 u26 26)⟩,⟨(R u4 Z1825 4),(R (R Z5641 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),(R Z6652 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3596,(R (R Z7089 u74 74) u104 104),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R (R Z7104 u74 74) u111 111),(R u1 Z7 1)⟩,⟨(R u90 Z901 90),(R Z4824 u78 78),Z7633,(R u90 Z901 90)⟩,⟨(R u4 Z1834 4),(R (R (R Z5646 u32 32) u96 96) u115 115),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R (R Z6670 u64 64) u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3826,Z7200,(R u68 Z172 68)⟩,⟨Z1098,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R Z7762 u64 64),Z1098⟩,⟨Z2031,Z5837,Z2031,Z2031⟩,⟨Z2903,(R Z6776 u111 111),Z2903,Z2903⟩⟩,⟨⟨(R u1 Z389 1),Z4154,Z7333,(R u1 Z389 1)⟩,⟨Z1224,(R (R Z5115 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2278,Z6170,Z2278,Z2278⟩,⟨(R Z3102 u122 122),(R Z6886 u74 74),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z657,(R (R Z4466 u32 32) u96 96),(R Z7450 u111 111),Z657⟩,⟨Z1509,(R Z5486 u91 91),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6426 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R Z6989 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,(R (R Z7131 u74 74) u104 104),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R Z4844 u78 78) u115 115),(R Z7654 u104 104),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z5686,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2756 53),Z6716,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,Z3868,Z7236,Z225⟩,⟨Z1119,(R (R (R Z4980 u32 32) u79 79) u96 96),Z7801,Z1119⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5978,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2936 121),(R Z6803 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z515,(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7367 u111 111),Z515⟩,⟨(R u90 Z1315 90),Z5169,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2319,Z6236,Z2319,Z2319⟩,⟨Z3183,Z6908,Z3183,Z3183⟩⟩,⟨⟨Z677,Z4590,(R Z7471 u111 111),Z677⟩,⟨Z1570,Z5528,Z1570,Z1570⟩,⟨(R Z2607 u122 122),(R Z6490 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3425,(R Z7030 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3732,(R (R Z7155 u74 74) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4874 u78 78),Z7678,(R u68 Z1012 68)⟩,⟨Z1947,Z5723,Z1947,Z1947⟩,⟨(R u117 Z2788 117),(R Z6739 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,(R Z3954 u115 115),Z7263,Z281⟩,⟨Z1151,(R Z5003 u79 79),(R (R Z7834 u104 104) u111 111),Z1151⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R Z6836 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4371 u32 32) u96 96),(R (R Z7396 u64 64) u111 111),(R u4 Z563 4)⟩,⟨Z1364,(R (R (R Z5242 u32 32) u96 96) u115 115),Z1364,Z1364⟩,⟨(R (R Z2370 u42 42) u48 48),Z6298,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R Z3258 u111 111),(R Z6931 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z720,(R Z4695 u115 115),Z7503,Z720⟩,⟨(R u65 Z1703 65),(R (R Z5594 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,Z6554,Z2677,Z2677⟩,⟨Z3493,(R (R Z7052 u64 64) u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3782,Z7179,(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R Z4901 u78 78),Z7713,(R u117 Z1059 117)⟩,⟨Z1977,Z5795,Z1977,Z1977⟩,⟨(R u117 Z2836 117),Z6757,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4085 u79 79),Z7297,(R u4 Z340 4)⟩,⟨Z1179,(R Z5034 u79 79),Z1179,Z1179⟩,⟨(R Z2237 u111 111),(R Z6114 u74 74),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3074 u64 64),Z6861,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4448 u32 32) u96 96),Z7425,Z615⟩,⟨Z1473,(R Z5429 u91 91),Z1473,Z1473⟩,⟨Z2419,(R Z6348 u64 64),Z2419,Z2419⟩,⟨Z3319,Z6962,Z3319,Z3319⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4749 u78 78) u79 79),(R Z7585 u111 111),(R (R Z784 u32 32) u48 48)⟩,⟨Z1788,(R (R Z5623 u32 32) u96 96),Z1788,Z1788⟩,⟨(R Z2715 u115 115),(R Z6618 u111 111),(R Z2715 u115 115),(R Z2715 u115 115)⟩,⟨Z3550,(R Z7072 u74 74),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R Z7108 u74 74),(R u1 Z11 1)⟩,⟨Z917,(R (R (R Z4829 u32 32) u78 78) u96 96),Z7639,Z917⟩,⟨(R u68 Z1848 68),(R (R Z5650 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z6682,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3830,Z7220,(R u1 Z176 1)⟩,⟨Z1103,(R (R Z4958 u79 79) u91 91),(R Z7766 u111 111),Z1103⟩,⟨Z2040,Z5861,Z2040,Z2040⟩,⟨(R Z2909 u104 104),Z6781,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z427 65),Z4175,(R Z7340 u111 111),(R u65 Z427 65)⟩,⟨(R Z1232 u96 96),(R (R Z5121 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2282 106),Z6193,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6893 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z661,Z4478,(R Z7455 u104 104),Z661⟩,⟨(R u90 Z1531 90),(R Z5508 u91 91),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6446 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,(R Z7000 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R Z7135 u74 74),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4848 u78 78),(R Z7659 u64 64),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),(R Z5700 u115 115),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),(R Z6725 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z248,Z3876,(R Z7242 u104 104),Z248⟩,⟨Z1123,(R (R (R (R Z4986 u32 32) u79 79) u96 96) u115 115),(R Z7809 u111 111),Z1123⟩,⟨(R u121 Z2123 121),Z5994,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z6814,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4336 u91 91),Z7379,(R Z541 u79 79)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5183 u115 115),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2330,Z6262,Z2330,Z2330⟩,⟨(R Z3207 u122 122),Z6913,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z708,Z4614,(R Z7477 u104 104),Z708⟩,⟨Z1594,Z5538,Z1594,Z1594⟩,⟨Z2623,Z6506,Z2623,Z2623⟩,⟨Z3458,(R Z7036 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3738,(R (R Z7161 u74 74) u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,(R Z4880 u78 78),(R Z7684 u64 64),Z1018⟩,⟨Z1957,Z5730,Z1957,Z1957⟩,⟨(R u53 Z2807 53),(R Z6743 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z303,(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7275 u111 111),Z303⟩,⟨Z1160,(R Z5009 u79 79),(R (R Z7839 u64 64) u104 104),Z1160⟩,⟨Z2197,Z6068,Z2197,Z2197⟩,⟨(R u57 Z3012 57),Z6844,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4411,Z7400,(R u68 Z580 68)⟩,⟨Z1404,(R (R Z5246 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u106 Z2379 106),Z6310,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3263 u111 111),Z6936,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z724,(R Z4708 u115 115),(R Z7530 u64 64),Z724⟩,⟨Z1735,(R (R Z5599 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2683,Z6562,Z2683,Z2683⟩,⟨Z3501,(R Z7057 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,(R Z7185 u111 111),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4908 u32 32) u79 79) u96 96),(R Z7727 u111 111),(R u117 Z1067 117)⟩,⟨Z1986,Z5812,Z1986,Z1986⟩,⟨Z2859,(R Z6761 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z347 4),(R Z4100 u79 79),Z7302,(R u4 Z347 4)⟩,⟨Z1186,(R (R Z5047 u79 79) u115 115),Z1186,Z1186⟩,⟨(R Z2241 u111 111),(R Z6129 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3083,(R (R Z6871 u104 104) u111 111),Z3083,Z3083⟩⟩,⟨⟨Z644,(R (R (R Z4452 u32 32) u96 96) u115 115),(R Z7431 u111 111),Z644⟩,⟨Z1479,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1479,Z1479⟩,⟨(R Z2426 u48 48),Z6370,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3331,Z6969,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z849 65),(R Z4757 u78 78),(R Z7591 u104 104),(R u65 Z849 65)⟩,⟨Z1813,(R (R Z5628 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u53 Z2721 53),(R Z6630 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3583,(R Z7077 u74 74),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R (R Z7115 u74 74) u111 111),(R u1 Z15 1)⟩,⟨Z940,(R (R (R Z4834 u32 32) u78 78) u96 96),Z7644,Z940⟩,⟨(R u68 Z1860 68),Z5655,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),(R Z6692 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3837,(R Z7226 u64 64),(R u65 Z206 65)⟩,⟨Z1108,(R (R Z4965 u79 79) u91 91),(R Z7783 u104 104),Z1108⟩,⟨Z2053,(R Z5867 u115 115),Z2053,Z2053⟩,⟨(R u57 Z2917 57),Z6786,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4194 u91 91),(R Z7350 u111 111),(R Z436 u74 74)⟩,⟨(R u57 Z1248 57),(R (R Z5126 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z6210 u104 104),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6899 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z666,Z4491,(R Z7460 u64 64),Z666⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5513 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2581,Z6454,Z2581,Z2581⟩,⟨Z3412,(R Z7015 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,(R Z7141 u74 74),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4854 u78 78) u115 115),(R Z7666 u64 64),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z5705,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2780 117),(R Z6731 u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z253,Z3880,Z7246,Z253⟩,⟨Z1127,(R (R (R Z4990 u32 32) u79 79) u96 96),(R (R Z7820 u104 104) u111 111),Z1127⟩,⟨(R u106 Z2164 106),Z6010,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2944 121),Z6819,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,(R (R Z4350 u91 91) u115 115),(R (R Z7387 u64 64) u104 104),Z546⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u122 122),(R (R Z5217 u91 91) u115 115),(R (R u90 (R Z1340 u74 74) 90) u122 122),(R (R u90 (R Z1340 u74 74) 90) u122 122)⟩,⟨(R Z2345 u111 111),Z6278,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3233 u64 64),Z6917,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z712,Z4634,Z7484,Z712⟩,⟨(R (R Z1603 u79 79) u96 96),Z5573,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2666,(R Z6532 u64 64),Z2666,Z2666⟩,⟨Z3469,(R Z7043 u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3750,(R (R Z7167 u74 74) u111 111),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R Z4890 u78 78),Z7688,(R u53 Z1032 53)⟩,⟨Z1969,(R Z5745 u115 115),Z1969,Z1969⟩,⟨(R u53 Z2817 53),(R (R Z6747 u64 64) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4035 u78 78),(R Z7284 u111 111),(R Z328 u79 79)⟩,⟨Z1165,(R (R Z5024 u79 79) u115 115),(R Z7843 u111 111),Z1165⟩,⟨Z2212,Z6082,Z2212,Z2212⟩,⟨(R u121 Z3026 121),Z6848,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4426 u32 32) u96 96),Z7411,(R u68 Z592 68)⟩,⟨(R u90 Z1436 90),Z5277,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u106 Z2391 106),Z6322,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u112 Z3296 112),(R Z6940 u104 104),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z730,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z7574,Z730⟩,⟨(R u106 Z1746 106),(R (R Z5605 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2691,Z6588,Z2691,Z2691⟩,⟨Z3531,(R Z7063 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3797,Z7191,(R u68 Z164 68)⟩,⟨Z1084,(R Z4917 u79 79),(R Z7740 u64 64),Z1084⟩,⟨Z2016,Z5816,Z2016,Z2016⟩,⟨(R Z2880 u64 64),Z6766,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4118 u79 79),(R Z7306 u64 64),(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),(R Z5054 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6142 u74 74),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3087,(R Z6877 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4457 u32 32) u96 96),Z7439,(R (R Z648 u78 78) u79 79)⟩,⟨Z1487,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1487,Z1487⟩,⟨(R u112 Z2499 112),(R Z6398 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3351,(R Z6976 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z877,(R Z4773 u78 78),Z7601,Z877⟩,⟨(R Z1817 u115 115),(R (R (R Z5638 u32 32) u96 96) u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u53 Z2726 53),(R Z6644 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3593,(R (R Z7081 u64 64) u74 74),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z7124 u74 74),(R u65 Z22 65)⟩,⟨(R (R Z967 u91 91) u115 115),(R Z4838 u78 78),Z7648,(R (R Z967 u91 91) u115 115)⟩,⟨(R u53 Z1879 53),Z5678,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),(R (R Z6708 u64 64) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3860,Z7230,(R u65 Z213 65)⟩,⟨Z1115,(R Z4975 u79 79),Z7792,Z1115⟩,⟨(R u57 Z2095 57),Z5914,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),(R Z6790 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4222,Z7358,(R (R Z466 u26 26) u42 42)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5137,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2308,(R Z6224 u111 111),Z2308,Z2308⟩,⟨(R Z3179 u64 64),Z6904,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z670,Z4506,Z7466,Z670⟩,⟨Z1566,(R (R Z5518 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2598,(R Z6470 u104 104),Z2598,Z2598⟩,⟨Z3418,(R Z7023 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3726,(R Z7148 u74 74),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4858 u78 78),(R Z7674 u104 104),(R u68 Z1004 68)⟩,⟨Z1937,Z5719,Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R Z6735 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3884,(R Z7256 u64 64),(R Z275 u78 78)⟩,⟨Z1134,(R Z4998 u79 79),Z7825,Z1134⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z6026 u64 64),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u57 Z2951 57),Z6825,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4362 u91 91),(R Z7392 u111 111),(R u4 Z555 4)⟩,⟨Z1349,(R (R Z5236 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2356,Z6286,Z2356,Z2356⟩,⟨Z3242,(R Z6926 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z716,Z4679,(R Z7488 u64 64),Z716⟩,⟨(R u65 Z1689 65),Z5584,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z6541,Z2671,Z2671⟩,⟨Z3475,(R Z7048 u74 74),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3775,(R (R (R Z7171 u64 64) u74 74) u111 111),(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),(R (R Z4894 u78 78) u115 115),(R Z7699 u104 104),(R u53 Z1043 53)⟩,⟨(R Z1973 u104 104),Z5752,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2821 53),Z6752,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4070 u32 32) u79 79) u96 96),(R Z7292 u64 64),(R Z333 u79 79)⟩,⟨Z1174,(R Z5028 u79 79),Z1174,Z1174⟩,⟨Z2225,(R Z6100 u64 64),Z2225,Z2225⟩,⟨Z3052,Z6854,Z3052,Z3052⟩⟩,⟨⟨Z602,(R (R Z4438 u32 32) u96 96),(R Z7420 u111 111),Z602⟩,⟨Z1469,Z5308,Z1469,Z1469⟩,⟨Z2415,(R Z6338 u111 111),Z2415,Z2415⟩,⟨(R u112 Z3304 112),Z6944,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4743 u78 78) u79 79),Z7578,(R Z780 u48 48)⟩,⟨Z1765,(R (R Z5619 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2709,Z6602,Z2709,Z2709⟩,⟨Z3543,(R (R Z7067 u64 64) u74 74),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3803,(R Z7196 u104 104),(R u68 Z168 68)⟩,⟨Z1092,(R Z4926 u79 79),(R (R Z7756 u104 104) u111 111),Z1092⟩,⟨(R Z2026 u104 104),(R Z5831 u115 115),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2894,Z6770,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4137 u32 32) u96 96),(R Z7329 u111 111),(R u68 Z372 68)⟩,⟨Z1212,Z5064,Z1212,Z1212⟩,⟨(R u112 (R u106 Z2269 106) 112),(R (R Z6158 u74 74) u111 111),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3098,(R (R Z6882 u64 64) u111 111),Z3098,Z3098⟩⟩,⟨⟨Z653,(R (R Z4461 u32 32) u96 96),Z7444,Z653⟩,⟨Z1498,(R Z5455 u91 91),Z1498,Z1498⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6409,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3357,(R Z6981 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z891,(R (R Z4810 u78 78) u91 91),(R Z7615 u111 111),Z891⟩,⟨(R u4 Z1827 4),(R (R Z5642 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z6654 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3602,(R Z7091 u74 74),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z7105 u74 74),(R u1 Z8 1)⟩,⟨Z903,(R Z4825 u78 78),Z7634,Z903⟩,⟨(R u4 Z1836 4),(R (R Z5647 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R (R Z6672 u64 64) u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3827,(R Z7201 u64 64),(R u68 Z173 68)⟩,⟨Z1100,(R (R Z4954 u79 79) u91 91),(R Z7763 u111 111),Z1100⟩,⟨Z2033,(R Z5854 u115 115),Z2033,Z2033⟩,⟨(R Z2906 u104 104),Z6777,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z392 1),Z4158,Z7335,(R u1 Z392 1)⟩,⟨(R Z1229 u96 96),(R (R Z5116 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6172,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3104 u122 122),(R Z6889 u74 74),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z658,(R (R Z4467 u32 32) u96 96),Z7451,Z658⟩,⟨Z1510,(R (R Z5500 u91 91) u115 115),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6430,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3378,(R Z6991 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R Z7132 u74 74),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z4845 u78 78),Z7656,(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R Z5693 u115 115),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),Z6718,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,Z3873,(R Z7237 u64 64),Z228⟩,⟨Z1120,(R (R (R Z4982 u32 32) u79 79) u96 96),(R Z7803 u104 104),Z1120⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5986,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2937 121),(R Z6805 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z517,(R Z4322 u91 91),(R Z7369 u64 64),Z517⟩,⟨(R u90 Z1316 90),Z5170,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2320,Z6250,Z2320,Z2320⟩,⟨Z3200,Z6910,Z3200,Z3200⟩⟩,⟨⟨Z678,Z4591,Z7472,Z678⟩,⟨Z1571,Z5529,Z1571,Z1571⟩,⟨(R Z2608 u122 122),(R Z6492 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3427,(R Z7031 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3733,(R Z7156 u74 74),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4875 u78 78),(R Z7679 u111 111),(R u68 Z1013 68)⟩,⟨Z1948,Z5724,Z1948,Z1948⟩,⟨(R u117 Z2789 117),(R Z6740 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z290,(R Z3994 u78 78),(R Z7264 u64 64),Z290⟩,⟨Z1155,(R Z5004 u79 79),(R Z7835 u104 104),Z1155⟩,⟨Z2191,Z6040,Z2191,Z2191⟩,⟨(R u57 Z3003 57),Z6839,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4374,(R Z7397 u64 64),(R u4 Z564 4)⟩,⟨Z1367,(R (R Z5243 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6302,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3259,Z6933,Z3259,Z3259⟩⟩,⟨⟨Z721,(R Z4697 u115 115),(R Z7509 u111 111),Z721⟩,⟨Z1712,(R (R Z5595 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2678,(R Z6557 u111 111),Z2678,Z2678⟩,⟨Z3495,(R Z7053 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3784,Z7181,(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z4902 u78 78),(R Z7715 u111 111),(R u117 Z1062 117)⟩,⟨Z1978,Z5806,Z1978,Z1978⟩,⟨(R u117 Z2846 117),(R Z6758 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4086 u79 79),Z7298,(R u4 Z341 4)⟩,⟨Z1180,(R Z5035 u79 79),Z1180,Z1180⟩,⟨(R Z2238 u111 111),(R Z6118 u74 74),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3075 u64 64),Z6865,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z620,(R (R (R Z4449 u32 32) u96 96) u115 115),Z7426,Z620⟩,⟨Z1474,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1474,Z1474⟩,⟨Z2420,Z6350,Z2420,Z2420⟩,⟨Z3321,Z6964,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4750 u78 78) u79 79),Z7586,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1789,(R (R Z5624 u32 32) u96 96),Z1789,Z1789⟩,⟨(R Z2716 u115 115),Z6622,(R Z2716 u115 115),(R Z2716 u115 115)⟩,⟨Z3575,(R Z7073 u74 74),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R Z7109 u74 74),(R u1 Z12 1)⟩,⟨Z926,(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z7640 u111 111),Z926⟩,⟨(R u68 Z1853 68),(R (R Z5651 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),(R Z6686 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3832,(R Z7221 u104 104),(R u1 Z180 1)⟩,⟨Z1104,(R (R (R Z4961 u79 79) u91 91) u115 115),(R (R Z7767 u64 64) u111 111),Z1104⟩,⟨Z2042,Z5862,Z2042,Z2042⟩,⟨(R Z2910 u104 104),Z6782,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u65 Z428 65),Z4179,(R Z7342 u64 64),(R u65 Z428 65)⟩,⟨(R Z1233 u96 96),(R (R Z5123 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2284 106),Z6200,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6895 u74 74) u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z663,Z4482,Z7457,Z663⟩,⟨(R u90 Z1533 90),(R (R Z5509 u32 32) u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6448 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,Z7005,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R (R Z7136 u64 64) u74 74),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z4850 u78 78),(R Z7661 u104 104),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),(R Z5701 u115 115),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2761 53),Z6727,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z249,Z3877,Z7243,Z249⟩,⟨Z1124,(R (R (R Z4987 u32 32) u79 79) u96 96),Z7810,Z1124⟩,⟨(R u121 Z2125 121),Z5998,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),(R Z6815 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4338 u91 91),(R Z7380 u111 111),(R Z543 u91 91)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩,⟨Z2339,Z6266,Z2339,Z2339⟩,⟨(R Z3209 u122 122),(R Z6914 u111 111),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z709,Z4618,(R (R Z7478 u64 64) u104 104),Z709⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5555,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2634,(R Z6510 u104 104),Z2634,Z2634⟩,⟨Z3464,(R Z7037 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3739,(R (R (R Z7162 u64 64) u74 74) u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z4881 u78 78),(R Z7685 u111 111),Z1023⟩,⟨Z1959,Z5731,Z1959,Z1959⟩,⟨(R u53 Z2808 53),(R Z6744 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z304,(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z7280 u104 104) u111 111),Z304⟩,⟨Z1161,(R Z5010 u79 79),(R (R Z7840 u104 104) u111 111),Z1161⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R Z6845 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4421 u32 32) u96 96),Z7402,(R u68 Z581 68)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5259,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u106 Z2380 106),Z6314,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3292,Z6937,Z3292,Z3292⟩⟩,⟨⟨Z725,Z4722,(R Z7558 u111 111),Z725⟩,⟨(R Z1736 u42 42),(R (R Z5600 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2684,(R Z6565 u64 64),Z2684,Z2684⟩,⟨Z3503,(R Z7058 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3791,Z7186,(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R Z4910 u79 79),(R (R Z7731 u64 64) u111 111),(R u117 Z1069 117)⟩,⟨Z1995,Z5813,Z1995,Z1995⟩,⟨Z2869,Z6762,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4104 u79 79) u115 115),Z7303,(R u4 Z351 4)⟩,⟨(R Z1203 u32 32),(R (R Z5049 u79 79) u115 115),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,(R Z6130 u74 74),Z2242,Z2242⟩,⟨Z3084,(R (R Z6873 u64 64) u104 104),Z3084,Z3084⟩⟩,⟨⟨Z645,(R (R Z4453 u32 32) u96 96),Z7432,Z645⟩,⟨Z1481,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1481,Z1481⟩,⟨(R u112 Z2492 112),Z6386,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3337,(R Z6970 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z851 65),(R Z4764 u78 78),(R Z7596 u64 64),(R u65 Z851 65)⟩,⟨(R Z1814 u115 115),(R (R Z5629 u32 32) u96 96),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2722 53),Z6634,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3586,(R Z7078 u74 74),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7116 u74 74),(R u1 Z18 1)⟩,⟨Z944,(R (R (R Z4835 u32 32) u78 78) u96 96),Z7645,Z944⟩,⟨(R u68 Z1864 68),Z5661,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),Z6694,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3854,Z7227,(R u65 Z207 65)⟩,⟨Z1110,(R (R (R Z4966 u32 32) u79 79) u96 96),(R (R Z7784 u104 104) u111 111),Z1110⟩,⟨(R Z2055 u48 48),(R Z5868 u115 115),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2918 57),(R Z6787 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4198,(R Z7352 u64 64),(R Z461 u26 26)⟩,⟨(R u57 Z1253 57),Z5134,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2296,Z6214,Z2296,Z2296⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6900 u64 64) u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z667,Z4498,(R Z7462 u104 104),Z667⟩,⟨Z1553,(R (R Z5515 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2582,Z6456,Z2582,Z2582⟩,⟨Z3413,Z7018,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3721,(R (R Z7142 u74 74) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z4855 u78 78),(R Z7670 u111 111),(R u4 Z990 4)⟩,⟨Z1919,Z5706,Z1919,Z1919⟩,⟨(R u117 Z2781 117),(R Z6732 u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z254,Z3881,(R Z7247 u64 64),Z254⟩,⟨Z1128,(R Z4991 u79 79),(R Z7821 u104 104),Z1128⟩,⟨(R u106 Z2167 106),Z6014,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6820,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4352 u91 91) u115 115),Z7388,(R u4 Z548 4)⟩,⟨Z1343,(R Z5220 u91 91),Z1343,Z1343⟩,⟨Z2346,Z6280,Z2346,Z2346⟩,⟨(R Z3234 u64 64),Z6920,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z713,Z4638,(R Z7485 u64 64),Z713⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5575,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2667,Z6533,Z2667,Z2667⟩,⟨Z3470,(R Z7044 u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3754,(R Z7168 u74 74),(R u4 Z145 4)⟩,⟨(R u53 Z1033 53),(R Z4891 u78 78),(R Z7691 u104 104),(R u53 Z1033 53)⟩,⟨Z1970,(R Z5746 u115 115),Z1970,Z1970⟩,⟨(R u53 Z2818 53),Z6748,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4038 u78 78),(R Z7287 u111 111),(R Z329 u79 79)⟩,⟨Z1167,(R Z5025 u79 79),(R (R Z7847 u64 64) u111 111),Z1167⟩,⟨Z2215,(R Z6089 u111 111),Z2215,Z2215⟩,⟨(R u121 Z3028 121),(R Z6850 u104 104),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z595 u74 74),(R (R Z4433 u32 32) u96 96),Z7412,(R Z595 u74 74)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5288,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2412,(R Z6326 u104 104),Z2412,Z2412⟩,⟨(R u112 Z3298 112),Z6941,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z731,(R (R Z4739 u78 78) u79 79),(R Z7575 u111 111),Z731⟩,⟨(R u106 Z1752 106),(R (R Z5606 u32 32) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2703,(R Z6592 u111 111),Z2703,Z2703⟩,⟨Z3534,(R Z7064 u74 74),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,Z7192,(R u68 Z165 68)⟩,⟨Z1087,(R Z4920 u79 79),(R Z7747 u64 64),Z1087⟩,⟨Z2022,Z5826,Z2022,Z2022⟩,⟨(R Z2881 u64 64),Z6767,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4120 u79 79),Z7309,(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),(R Z5055 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2266 u42 42),(R (R Z6146 u74 74) u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3095,(R Z6878 u111 111),Z3095,Z3095⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4458 u32 32) u96 96),Z7440,(R (R Z649 u78 78) u79 79)⟩,⟨Z1495,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1495,Z1495⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6400 u64 64),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3352,Z6978,Z3352,Z3352⟩⟩,⟨⟨(R Z885 u26 26),(R Z4780 u78 78),(R Z7602 u111 111),(R Z885 u26 26)⟩,⟨Z1818,(R (R Z5639 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z6646,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3594,(R Z7084 u74 74),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R (R Z7125 u74 74) u111 111),(R u65 Z23 65)⟩,⟨(R (R Z968 u91 91) u115 115),(R Z4840 u78 78),(R Z7649 u111 111),(R (R Z968 u91 91) u115 115)⟩,⟨(R u53 Z1885 53),Z5683,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,(R Z6710 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),Z3861,(R Z7232 u104 104),(R u65 Z214 65)⟩,⟨Z1116,(R Z4976 u79 79),(R Z7794 u111 111),Z1116⟩,⟨(R u57 Z2100 57),(R Z5950 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2928 57),Z6791,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z493,Z4230,(R Z7359 u111 111),Z493⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5139,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2313,Z6226,Z2313,Z2313⟩,⟨(R Z3180 u64 64),Z6905,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z671,Z4520,(R Z7467 u64 64),Z671⟩,⟨Z1567,(R (R Z5519 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2599,Z6478,Z2599,Z2599⟩,⟨Z3420,(R (R Z7024 u104 104) u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3727,(R Z7150 u74 74),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4868 u78 78),(R (R Z7675 u104 104) u111 111),(R u68 Z1006 68)⟩,⟨Z1939,(R Z5720 u115 115),Z1939,Z1939⟩,⟨(R u117 Z2785 117),(R Z6736 u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3885,(R Z7259 u104 104),(R Z276 u78 78)⟩,⟨Z1135,(R Z4999 u79 79),(R Z7827 u111 111),Z1135⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6028 u64 64),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z2999,(R Z6826 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z557 4),(R Z4368 u91 91),Z7393,(R u4 Z557 4)⟩,⟨Z1353,(R (R Z5238 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2357,(R Z6290 u64 64),Z2357,Z2357⟩,⟨Z3244,Z6928,Z3244,Z3244⟩⟩,⟨⟨Z717,Z4681,Z7492,Z717⟩,⟨(R u65 Z1692 65),(R (R Z5589 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,(R Z6545 u104 104),Z2672,Z2672⟩,⟨Z3488,(R Z7049 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3776,(R (R Z7172 u64 64) u74 74),(R u4 Z153 4)⟩,⟨(R u117 Z1053 117),(R (R Z4895 u78 78) u115 115),Z7701,(R u117 Z1053 117)⟩,⟨(R Z1974 u104 104),Z5792,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2822 53),Z6754,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,(R (R (R Z4071 u32 32) u79 79) u96 96),Z7294,Z334⟩,⟨Z1176,(R (R Z5031 u79 79) u115 115),Z1176,Z1176⟩,⟨Z2230,(R Z6102 u74 74),Z2230,Z2230⟩,⟨Z3066,(R Z6855 u64 64),Z3066,Z3066⟩⟩,⟨⟨Z603,(R (R Z4439 u32 32) u96 96),Z7421,Z603⟩,⟨Z1470,Z5312,Z1470,Z1470⟩,⟨Z2416,(R Z6340 u111 111),Z2416,Z2416⟩,⟨(R u112 Z3307 112),(R Z6945 u64 64),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R (R Z4745 u78 78) u79 79),Z7579,(R (R Z781 u32 32) u48 48)⟩,⟨Z1777,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1777,Z1777⟩,⟨Z2710,(R Z6606 u104 104),Z2710,Z2710⟩,⟨Z3545,(R Z7069 u74 74),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3806,Z7197,(R u68 Z169 68)⟩,⟨Z1093,(R Z4929 u79 79),(R Z7757 u104 104),Z1093⟩,⟨(R (R Z2027 u104 104) u111 111),Z5833,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2896,(R Z6773 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4138 u32 32) u96 96),Z7330,(R u68 Z377 68)⟩,⟨Z1215,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1215,Z1215⟩,⟨(R u106 Z2271 106),(R Z6162 u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3099 u122 122),(R Z6883 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z654,(R (R Z4462 u32 32) u96 96),(R Z7447 u104 104),Z654⟩,⟨Z1499,(R Z5473 u91 91),Z1499,Z1499⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6414,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3359,Z6983,Z3359,Z3359⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4811 u78 78) u91 91),(R Z7617 u64 64),(R u90 Z895 90)⟩,⟨(R u4 Z1828 4),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R Z6658 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3613,(R Z7093 u74 74),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33738 ok33738)
