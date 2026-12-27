import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s35467 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 1135026961187029022) (lf 7046897705) (lf 7046897705)) (node (lf 127008023060679) (lf 1022408384407977998) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 8560136008302017871892) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403029131) (lf 3375445) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510375) (lf 117659824472116) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 124809335046180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 7674701303260138422298) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 13690994764) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486509076) (lf 1022435876628267088) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9224480056518695862450) (lf 7674701321951836094524) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228112407) (lf 126452897726560) (lf 4228112407) (lf 4228112407)) (node (lf 68723570860077) (lf 9150548943038434689100) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652608213198) (lf 7010438366023221690382) (lf 139652608213198) (lf 139652608213198)) (lf 1007675))) (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 119858310889516) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 1022413882368851988) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 7305658333195195957270) (lf 893027) (lf 893027))) (node (node (lf 918828891447050372) (lf 3440987) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 1026919677798645812) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448463) (lf 1022424879364341808) (lf 14027448463) (lf 14027448463)) (node (lf 17114718415) (lf 7010609514903689986084) (lf 17114718415) (lf 17114718415))) (node (node (lf 83573018345606) (lf 9060483102) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638307680295) (lf 14630469716) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577650887) (lf 6789068428839538032652) (lf 16577650887) (lf 16577650887)) (node (lf 16980549813) (lf 7969930296323065118788) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476983971) (lf 1026916379263352862) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148511) (lf 131948912312404) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 7674638246268285353998) (lf 1876069) (lf 1876069)) (lf 139104664395965))) (node (node (node (lf 319495) (lf 3178809) (lf 319495) (lf 319495)) (node (lf 90673421184014633310388236) (lf 95663954509870) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107537483) (lf 1022421579084578838) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 7969840199041750106134) (lf 1958115) (lf 1958115))) (node (node (lf 927837190347636870) (lf 3408231) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030833297) (lf 16107044918) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461298454544) (lf 124809335210040) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177937) (lf 7969840207837843128358) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393367) (lf 14362001415) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 14630518874) (lf 101716906541208) (lf 101716906541208)) (node (lf 136354006221000) (lf 990882087370522636) (lf 136354006221000) (lf 136354006221000)) (lf 16712130775)) (node (node (lf 125905692598437) (lf 102261024309278) (lf 125905692598437) (lf 125905692598437)) (node (lf 4765294659) (lf 1035953265466703968) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 7010438369321756573716) (lf 1892455) (lf 1892455)) (lf 17114833137))) (node (node (node (lf 1646727) (lf 3342661) (lf 1646727) (lf 1646727)) (node (lf 130304812884133) (lf 918829987938271278) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827885064449117683724) (lf 1022424877887946778) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693645) (lf 990882088310046746) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 3391859) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 119859250413626) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 1044938474623098940) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 990896383437815856) (lf 679987) (lf 679987))) (node (node (lf 119859250946186) (lf 17046741118) (lf 119859250946186) (lf 119859250946186)) (node (lf 103916399648939) (lf 138553766936676) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733373595) (lf 990900779068473356) (lf 121510733373595) (lf 121510733373595)) (lf 136905775456441)) (node (node (lf 127005338427555) (lf 1080976068271767582) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840311491) (lf 1022420478901846028) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 7010510426915794632724) (lf 62129454243941) (lf 62129454243941)) (lf 3211529)))) (node (node (node (node (lf 155659) (lf 3293463) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 1035953265466703902) (lf 15637749927) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 1022420479036063758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 990906277163565076) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 3359063) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 126455917625396) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 1022420480646676518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 990900780007997466) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 139651667968076) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419557713788998) (lf 120960775381080) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121131093) (lf 7969876248729490063420) (lf 8121131093) (lf 8121131093))) (node (node (lf 34636696870927) (lf 139647037456480) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107765) (lf 9150611993433217990732) (lf 8389107765) (lf 8389107765)) (node (lf 17047404750) (lf 6125012664882062114830) (lf 17047404750) (lf 17047404750)) (lf 2056379))) (node (node (node (lf 1597603) (lf 3457327) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 131952938975276) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 1022420479438716948) (lf 14027399367) (lf 14027399367)) (node (lf 1007727) (lf 7010555464011580047382) (lf 1007727) (lf 1007727))) (node (node (lf 43433863667727) (lf 3318163) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688745) (lf 1144013269855109172) (lf 62125695688745) (lf 62125695688745)) (node (lf 13893165199) (lf 1044959919931719728) (lf 13893165199) (lf 13893165199)) (node (lf 62129856716849) (lf 8560136017098110894116) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117657878806662) (lf 11677319173) (lf 117657878806662) (lf 117657878806662)) (node (lf 93696104730989123407855638) (lf 16107044948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 990873291277369356) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 8560226107782356140102) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894308389) (lf 1144009971319816222) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705567) (lf 1080989262411497556) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280612) (lf 7674674275065304383502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 1720444884832141422))) (node (node (node (lf 1368199) (lf 3309881) (lf 1368199) (lf 1368199)) (node (lf 103915728511147) (lf 8855274920576303972398) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 1022435872735952918) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 7969849206241004863510) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 3228009) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026295952) (lf 112156629106742) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595529) (lf 1022421581634715708) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 990910676418101286) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14564139161) (lf 786439) (lf 14564139161) (lf 14564139161)) (node (lf 136351858360472) (lf 136354072559706) (lf 136351858360472) (lf 136351858360472)) (node (lf 1117012018962432152) (lf 7010555458514021908492) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1144050661371723990)) (node (node (lf 8412490009117514285188) (lf 13825064990) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 9150621013826612281444) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 6789095454835348815892) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 139654890193136))) (node (node (node (lf 1253521) (lf 3260743) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 1080959575597514798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301387) (lf 124809334964250) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177957) (lf 6936768489915630878746) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 131953878499386) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 1022431477373730878) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 7674692312553558081592) (lf 2007251) (lf 2007251))) (node (node (lf 221197) (lf 113258758144078) (lf 221197) (lf 221197)) (node (lf 105015911276699) (lf 138553901154406) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 5534689832924518449166) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 16712114361)) (node (node (lf 1035923583082487942) (lf 1035941170838618142) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1026930679425286276) (lf 1022425976460066828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 7969786154746709934100) (lf 66528037642343) (lf 66528037642343)) (lf 3326217)))) (node (node (node (node (lf 548883) (lf 3244321) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 95669054717996) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 1022431474152505358) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 6493947550754970746902) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 139650057355316) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920481182758551622) (lf 1022435873809694758) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449731119) (lf 1044956070164627482) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966046916740) (lf 3473791) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002839869819446395028) (lf 13825212494) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 127558584336488) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 7969930291925018607676) (lf 8389566517) (lf 8389566517))) (node (node (lf 794655) (lf 783720896249823262) (lf 794655) (lf 794655)) (node (lf 139100906021037) (lf 9298194954321929224270) (lf 139100906021037) (lf 139100906021037)) (node (lf 827491) (lf 7969687072256372719630) (lf 827491) (lf 827491)) (lf 1711436586065756220))) (node (node (node (lf 303109) (lf 3326257) (lf 303109) (lf 303109)) (node (lf 6862972516324592599178) (lf 9298077842039919706156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 1022435872601735188) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 7674674279463350894614) (lf 811051) (lf 811051))) (node (node (lf 81605370723245044590043142) (lf 3490145) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11216124826914795094032) (lf 12482723894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712209) (lf 1022421581366280248) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 6789194543922755797030) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410071) (lf 12080021511) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136297) (lf 119861129461846) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287332425) (lf 6493947545257412608012) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800679) (lf 8560262142076933308496) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274414891845003001860) (lf 1116991671687872542) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 1117024657037197396) (lf 69823216607263) (lf 69823216607263)) (node (lf 134705812644005) (lf 7674701296663068655630) (lf 134705812644005) (lf 134705812644005)) (lf 14093884496544902529086))) (node (node (node (lf 335889) (lf 3506491) (lf 335889) (lf 335889)) (node (lf 103915460059277) (lf 117659421818926) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 1022413882771505178) (lf 13893197963) (lf 13893197963)) (node (lf 1663147) (lf 990900779739562006) (lf 1663147) (lf 1663147))) (node (node (lf 5435957261) (lf 3457387) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1135024762163740726) (lf 3959857203) (lf 3959857203)) (node (lf 1080978823360118984) (lf 1022425979681292348) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 958563) (lf 7010609521500759752752) (lf 958563) (lf 958563))) (node (node (lf 6107160603) (lf 15301640199) (lf 6107160603) (lf 6107160603)) (node (lf 94905178124558541550665770) (lf 15435874400) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1558312547387064346) (lf 7010591487311040937996) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 13872496543863466164312)) (node (node (lf 1368103) (lf 786462) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1022398488668962828) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 7674539170375017906196) (lf 128108608413863) (lf 128108608413863)) (lf 16913465584))) (node (node (node (lf 1646745) (lf 3457357) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 1035926877187260468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 1022413883442593828) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484325) (lf 7010591495007622332442) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447603) (lf 918836585008037946) (lf 103916265447603) (lf 103916265447603)) (node (lf 981902380672499858) (lf 1022425980218163268) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023635) (lf 7674701319752812838968) (lf 2023635) (lf 2023635))) (node (node (lf 4093861901) (lf 125351037140999) (lf 4093861901) (lf 4093861901)) (node (lf 9224227824150620029082) (lf 139654083887216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16913244378) (lf 7231790287708884205582) (lf 16913244378) (lf 16913244378)) (lf 16712016089)) (node (node (lf 3288670247) (lf 117653516222494) (lf 3288670247) (lf 3288670247)) (node (lf 47834058006599) (lf 138003474382860) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 7674674278363839266836) (lf 62129454227529) (lf 62129454227529)) (lf 3260687)))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 112161729380396) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 1022399588717477908) (lf 7047028807) (lf 7047028807)) (node (lf 9150634525732254580904) (lf 7674539171474529533974) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112711552868493) (lf 3293529) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 963869282075836468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 846773493613166640) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194287) (lf 990888686051000356) (lf 16175194287) (lf 16175194287))) (node (node (lf 84022336846697872777953286) (lf 245765) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772796951) (lf 136353267253326) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 990869992742436876) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980582645) (lf 990906279982137406) (lf 16980582645) (lf 16980582645))) (node (node (lf 2617548835) (lf 837765192095219742) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198956) (lf 1080981565829988436) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876195) (lf 7305658328797149446158) (lf 1876195) (lf 1876195)) (lf 16980549821))) (node (node (node (lf 1351813) (lf 3522869) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 810743594062610478) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 1130488178931875862) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 7010609507207108591638) (lf 1941731) (lf 1941731))) (node (node (lf 783705509597364358) (lf 3424613) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030849709) (lf 688182) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 972878681226281016) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194321) (lf 6936804525309719674918) (lf 16175194321) (lf 16175194321))) (node (node (lf 466969) (lf 12483354682) (lf 466969) (lf 466969)) (node (lf 11511308765289750265880) (lf 131955757547606) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 7674539165976971395084) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 7986798647)) (node (node (lf 99517413499043) (lf 126450682740766) (lf 99517413499043) (lf 99517413499043)) (node (lf 17047216314) (lf 9150611998930776129622) (lf 17047216314) (lf 17047216314)) (node (lf 9003074085041039229092) (lf 7969930266636251168782) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 17114718399))) (node (node (node (lf 79791760605869320014184452) (lf 3178821) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511117) (lf 136351119769646) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 1022420479841370138) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 6789140494130157486106) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 3441009) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 1135043453861691446) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823360086160) (lf 1022435875286089788) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974931) (lf 7969840213335401267248) (lf 974931) (lf 974931))) (node (node (lf 120409073868939) (lf 16107044869) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124557991190806554) (lf 17046683744) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832853203) (lf 7969840193544191967244) (lf 14832853203) (lf 14832853203)) (lf 16712130793)) (node (node (lf 88858040197222780681601030) (lf 16643981342) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 1022408384273760268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 6936714443421567451156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3449251))) (node (node (node (lf 1006739467) (lf 3457359) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 9371783757939645825076) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 1022424878559035428) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 7969840201240773361690) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 9372080998813587701818) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308436063486623812) (lf 1044959921273897028) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056371) (lf 990910677626060856) (lf 2056371) (lf 2056371))) (node (node (lf 2080595991) (lf 1026940568519524359) (lf 2080595991) (lf 2080595991)) (node (lf 1548349) (lf 112156629172300) (lf 1548349) (lf 1548349)) (node (lf 14698602703) (lf 5682272792713718054926) (lf 14698602703) (lf 14698602703)) (lf 9187586568371679461560)) (node (node (lf 3825541157) (lf 138546787287070) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 1130485979371716622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 7010609506107596963860) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195157))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 125351037239326) (lf 11342766245) (lf 11342766245)) (node (lf 118211393151171) (lf 1022413881966198798) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 990896381558767636) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476770955) (lf 3391829) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155307) (lf 119858847760436) (lf 105015240155307) (lf 105015240155307)) (node (lf 8117504253868195217548) (lf 1044959919126413348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 7969849208440028119066) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704458261) (lf 3473789) (lf 5704458261) (lf 5704458261)) (node (lf 134702591025317) (lf 125358016593996) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 124809335406672) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 7969849227131725791292) (lf 2007157) (lf 2007157))) (node (node (lf 4228112399) (lf 131948912312325) (lf 4228112399) (lf 4228112399)) (node (lf 8389107771) (lf 1144026463994642508) (lf 8389107771) (lf 8389107771)) (node (lf 14631485646) (lf 7305586271203111387150) (lf 14631485646) (lf 14631485646)) (lf 2072827))) (node (node (node (lf 1597579) (lf 3375405) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 11543511084) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 828743701940862996) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 990883187553255446) (lf 893003) (lf 893003))) (node (node (lf 918828891648401540) (lf 3473755) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 1035926877187604532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893198023) (lf 1022431476434206768) (lf 13893198023) (lf 13893198023)) (node (lf 17114718383) (lf 7674692301558441803812) (lf 17114718383) (lf 17114718383))) (node (node (lf 963853893275631750) (lf 11543085061) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307680279) (lf 786516) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430036119) (lf 6936642381429482881036) (lf 14430036119) (lf 14430036119)) (node (lf 16443547829) (lf 8560226106682844512324) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013854883) (lf 1080959575597105182) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705591) (lf 138546787385428) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139018789) (lf 990888684574605326) (lf 57731139018789) (lf 57731139018789)) (lf 139104127525053))) (node (node (node (lf 581639) (lf 3211577) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 1116988373153005614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107553867) (lf 1022424877619511318) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 990895282181341206) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 3424615) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 16643981366) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553901350691461164236816) (lf 120958628094008) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177905) (lf 990895283255083046) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563877015) (lf 14630469637) (lf 14563877015) (lf 14563877015)) (node (lf 136351858458792) (lf 125358956118106) (lf 136351858458792) (lf 136351858458792)) (node (lf 119311374549144) (lf 7010510422517748121612) (lf 119311374549144) (lf 119311374549144)) (lf 17114783975)) (node (node (lf 125906229469349) (lf 1080966172666970142) (lf 125906229469349) (lf 125906229469349)) (node (lf 13356277955) (lf 1080989262411497568) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7969669061156398088212) (lf 57731273252903) (lf 57731273252903)) (lf 17114800369))) (node (node (node (lf 1187973) (lf 3162439) (lf 1187973) (lf 1187973)) (node (lf 130303739076749) (lf 927837187193028654) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531386380) (lf 1022425977399590938) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389501005) (lf 6789149501329412243482) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 3424627) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 12483035194) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933395) (lf 1044959920737026108) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 990906279042613296) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983751221386) (lf 17046757502) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648923) (lf 139653278580836) (lf 103916399648923) (lf 103916399648923)) (node (lf 14698569931) (lf 990906276626694156) (lf 14698569931) (lf 14698569931)) (lf 136905775325369)) (node (node (lf 783718705347707014) (lf 113255335444510) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125907840344261) (lf 1130506869958737932) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 990883187419037716) (lf 66527500755045) (lf 66527500755045)) (lf 3227913)))) (node (node (node (node (lf 286731) (lf 3326231) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 1117018059967332382) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 1022421578547707918) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 990910675210141716) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 3408215) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 131953475846196) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1022421580158320678) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 7969930273233320935450) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 3383707) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 13825114190) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788950) (lf 124809335472216) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131061) (lf 990899682778054716) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636696838159) (lf 1035953267547095140) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107757) (lf 9298185946023162839116) (lf 8389107757) (lf 8389107757)) (node (lf 6510288977) (lf 6493947546356924235790) (lf 6510288977) (lf 6510288977)) (lf 2072701))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 136350985551916) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 1022424877485293588) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 990888685111476246) (lf 909387) (lf 909387))) (node (node (lf 81604190059559036492267526) (lf 3375457) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688721) (lf 9150611980239078457396) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405532684431) (lf 846777891659677752) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129454063665) (lf 990896382632509476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 11678048302) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 16643981396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 6124994649384040972300) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 990910678565584966) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528894341157) (lf 98959670804510) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638307647519) (lf 1117018059967332436) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076771388835266596) (lf 7010609502809062080526) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 14093884496544902529086))) (node (node (node (lf 1630343) (lf 3359035) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 112161863598126) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 124809334931478) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 990896381692985366) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 3309929) (lf 5435957263) (lf 5435957263)) (node (lf 1080961228892078224) (lf 1135020364117164086) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 882808887701962812) (lf 132505178595473) (lf 132505178595473)) (node (lf 16174948529) (lf 6936804530807277813808) (lf 16174948529) (lf 16174948529))) (node (node (lf 972878684850667668) (lf 1106016) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1116994424494424216) (lf 138553095848026) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136354006106264) (lf 7674638245168773726220) (lf 136354006106264) (lf 136354006106264)) (lf 2039929)) (node (node (lf 8412526037914533249156) (lf 688158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 9372063007504822370404) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 6936669407425293664276) (lf 131407277777095) (lf 131407277777095)) (lf 17047716088))) (node (node (node (lf 1384593) (lf 3342663) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 1144009971320225838) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 138003474497562) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 7010555466210603302938) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 136351925076026) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 972881979761164350) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 7969840217733447778360) (lf 2007219) (lf 2007219))) (node (node (lf 499739) (lf 6443139077) (lf 499739) (lf 499739)) (node (lf 105015911211163) (lf 139653412798566) (lf 105015911211163) (lf 105015911211163)) (node (lf 139103053766861) (lf 6124985643284297842702) (lf 139103053766861) (lf 139103053766861)) (lf 136905641238745)) (node (node (lf 1035923583015338118) (lf 1080977167783411742) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 1022431474018287628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243913) (lf 990888684977258516) (lf 62129454243913) (lf 62129454243913)) (lf 3162383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 98967589650476) (lf 15637815465) (lf 15637815465)) (node (lf 4899528773) (lf 1022435872199081998) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063176) (lf 6789095455934860443670) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3211609) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 7600977391653600460852) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322920481182758551566) (lf 124809335062566) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194343) (lf 6936723459416915230756) (lf 16175194343) (lf 16175194343))) (node (node (lf 98966248267908) (lf 3506559) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857884217955877012) (lf 125358150811726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384967) (lf 6493893502061884063756) (lf 14564384967) (lf 14564384967)) (node (lf 7852564565) (lf 990906279847919676) (lf 7852564565) (lf 7852564565))) (node (node (lf 794649) (lf 11543085086) (lf 794649) (lf 794649)) (node (lf 139100905971885) (lf 117654187327572) (lf 139100905971885) (lf 139100905971885)) (node (lf 843875) (lf 990876589946519566) (lf 843875) (lf 843875)) (lf 1711436586065690684))) (node (node (node (lf 565253) (lf 3375413) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 94564443127852) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 124809334915092) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 7969822184643240591382) (lf 614443) (lf 614443))) (node (node (lf 96216999387275) (lf 3514795) (lf 96216999387275) (lf 96216999387275)) (node (lf 11216124826914660876304) (lf 102261024309302) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412365) (lf 1022424879901212728) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194345) (lf 6936768496512700645414) (lf 16175194345) (lf 16175194345))) (node (node (lf 5972893719) (lf 1026919677798285319) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136281) (lf 14362083414) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769429) (lf 6789095450437302304780) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800663) (lf 1044956073788506192) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274414894044227608580) (lf 442398) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551866543) (lf 1144050653250650196) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108474179749) (lf 7969849201842958352398) (lf 128108474179749) (lf 128108474179749)) (lf 2089207))) (node (node (node (lf 598033) (lf 3522875) (lf 598033) (lf 598033)) (node (lf 103915728511141) (lf 119858445107246) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 828747000475746330) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023323630321834) (lf 990906277297782806) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 401425) (lf 3285391) (lf 401425) (lf 401425)) (node (lf 3959873587) (lf 139646433230902) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 936852083230507068) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958547) (lf 7231970450385677025328) (lf 958547) (lf 958547))) (node (node (lf 6107389979) (lf 15301927012) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 16107044960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547386998810) (lf 990893082486964236) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 13872496543863466164280)) (node (node (lf 30239724216359) (lf 15301640222) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042054213) (lf 1022399588180606988) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 990876590349172756) (lf 131407143297191) (lf 131407143297191)) (lf 3162371))) (node (node (node (lf 1646761) (lf 3490125) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 1144013269854765108) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1022418281489170468) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 990893083426488346) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 102261024522298) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369477) (lf 1022431477776384068) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023603) (lf 990896383974686776) (lf 2023603) (lf 2023603))) (node (node (lf 172045) (lf 1035945571099918422) (lf 172045) (lf 172045)) (node (lf 9224227824150619963546) (lf 139654620758136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297944780) (lf 7305577264003856629774) (lf 138553297944780) (lf 138553297944780)) (lf 16712016057)) (node (node (lf 3825541159) (lf 6443139102) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 1044959917515800588) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 7969822183543728963604) (lf 66527500738633) (lf 66527500738633)) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 113261241024556) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 1022401787740766228) (lf 5436416069) (lf 5436416069)) (node (lf 9150666052579047833768) (lf 7969687076654419230742) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 774698310208405636) (lf 3342681) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 98962489638964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 1022420481317765168) (lf 14027448519) (lf 14027448519)) (node (lf 17114718439) (lf 6936804524210208047140) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517438318590189256710) (lf 1089566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930791) (lf 138552290541646) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 5682263784414951669772) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114405) (lf 990910678028714046) (lf 16712114405) (lf 16712114405))) (node (node (lf 11208532131) (lf 11677319198) (lf 11208532131) (lf 11208532131)) (node (lf 138551150149804) (lf 1117010363385823316) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892579) (lf 990883187016384526) (lf 1892579) (lf 1892579)) (lf 16980484317))) (node (node (node (lf 1613957) (lf 3359031) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 98967723868206) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 1022418280549646358) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056429) (lf 7231970436092025864214) (lf 2056429) (lf 2056429))) (node (node (lf 927820697673220230) (lf 3457381) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030849705) (lf 14630469686) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192721) (lf 1022435875017654328) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194289) (lf 990893084231794726) (lf 16175194289) (lf 16175194289))) (node (node (lf 729113) (lf 13825515598) (lf 729113) (lf 729113)) (node (lf 11511308765289616048152) (lf 136353804124246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297449857048) (lf 7969687071156861091852) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 7986667575)) (node (node (lf 125905692565667) (lf 136347495350302) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650796044462) (lf 8855473100950141190230) (lf 139650796044462) (lf 139650796044462)) (node (lf 8707908163813707907236) (lf 990906276760911886) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 2089151))) (node (node (node (lf 1187975) (lf 3195205) (lf 1187975) (lf 1187975)) (node (lf 130304812916909) (lf 138550143057966) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 1130506870898262042) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 6936714446720102334490) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456911) (lf 3457393) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 113262180548666) (lf 12550824099) (lf 12550824099)) (node (lf 1080978823225868432) (lf 120958896332860) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974899) (lf 990895283926171696) (lf 974899) (lf 974899))) (node (node (lf 102264984453258) (lf 16107217008) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559987) (lf 126459138850916) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832853195) (lf 990895281510252556) (lf 14832853195) (lf 14832853195)) (lf 16712130777)) (node (node (lf 88859811084653856798556166) (lf 16912449566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 1022413881831981068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 7231862348601457147924) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3514795))) (node (node (node (lf 1812045835) (lf 3244369) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 112162266251316) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793800333) (lf 1022425978070679588) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 990895282449776666) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 113263388508236) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544182333624451366932) (lf 1022435875957178438) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859795) (lf 1044956072177893432) (lf 1859795) (lf 1859795))) (node (node (lf 2080595983) (lf 125351037239303) (lf 2080595983) (lf 2080595983)) (node (lf 33539064504365) (lf 1026932871938080844) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114554583) (lf 6124994650483552600078) (lf 17114554583) (lf 17114554583)) (lf 1024123)) (node (node (lf 7046766629) (lf 139646433132574) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821735768226848774) (lf 1022401787338113038) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751456828358694338600) (lf 7674692292762348781588) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227925))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 548869) (lf 548869)) (node (lf 11879653543) (lf 131948912312350) (lf 11879653543) (lf 11879653543)) (node (lf 127008023109831) (lf 1022418280012775438) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 7305793440084505690132) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3424597) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 12080382004) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 1022413883576811558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 990896381961420826) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704687637) (lf 3506557) (lf 5704687637) (lf 5704687637)) (node (lf 134702591025301) (lf 131955086458956) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587159) (lf 138003474939984) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389599349) (lf 990896384243122236) (lf 8389599349) (lf 8389599349))) (node (node (lf 17044242358287) (lf 131948912312327) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094074925) (lf 8486529206778466173004) (lf 4094074925) (lf 4094074925)) (node (lf 17047437526) (lf 7674521152677973508110) (lf 17047437526) (lf 17047437526)) (lf 2089211))) (node (node (node (lf 1335443) (lf 3440941) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 125355869110316) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 1022418280415428628) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 6789194535126662774806) (lf 892971) (lf 892971))) (node (node (lf 25840603766799) (lf 3490139) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 1080962874132398132) (lf 1450033) (lf 1450033)) (node (lf 13893197967) (lf 972874283179769904) (lf 13893197967) (lf 13893197967)) (node (lf 16040714415) (lf 7969840206738331500580) (lf 16040714415) (lf 16040714415))) (node (node (lf 963853893275631750) (lf 11543085063) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 15301640276) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 7010429357724455305228) (lf 16577650839) (lf 16577650839)) (node (lf 1135043461982748852) (lf 8560262135479863541828) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12013887651) (lf 1116988373152940062) (lf 12013887651) (lf 12013887651)) (node (lf 34638576082975) (lf 139646433230932) (lf 34638576082975) (lf 34638576082975)) (node (lf 64328208785445) (lf 7010591488410552565774) (lf 64328208785445) (lf 64328208785445)) (lf 9335178535360133824700))) (node (node (node (lf 1171591) (lf 3227961) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 102266258800686) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893214411) (lf 1022425977131155478) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 8560136009401529499670) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 3457383) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026328744) (lf 16912449590) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 114912858317001) (lf 1044959920468590648) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175145169) (lf 990896382766727206) (lf 16175145169) (lf 16175145169))) (node (node (lf 12416393365) (lf 786437) (lf 12416393365) (lf 12416393365)) (node (lf 136351858458776) (lf 126458467762266) (lf 136351858458776) (lf 136351858458776)) (node (lf 136354006220952) (lf 990883186882166796) (lf 136354006220952) (lf 136354006220952)) (lf 17114783959)) (node (node (lf 125906229502117) (lf 1144016568389681182) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 1080990361923141728) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 990874391325884436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 16980582641))) (node (node (node (lf 1253509) (lf 3211591) (lf 1253509) (lf 1253509)) (node (lf 130304812884109) (lf 8486430111093989425198) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124496039062568972) (lf 1022431474957811738) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389500973) (lf 7010510430214329516058) (lf 8389500973) (lf 8389500973))) (node (node (lf 936845489248256140) (lf 3506547) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538930286613) (lf 125356808634426) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 1022424880303865918) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 990910677089189936) (lf 2023669) (lf 2023669))) (node (node (lf 981886983751221386) (lf 112159246516300) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399583387) (lf 131956831289446) (lf 103916399583387) (lf 103916399583387)) (node (lf 14698569883) (lf 990910674673270796) (lf 14698569883) (lf 14698569883)) (lf 16712114409)) (node (node (lf 8486285992611741450374) (lf 981897974504865822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 918844288368394372) (lf 1022421578413490188) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498697) (lf 6936768486617095995412) (lf 57731273498697) (lf 57731273498697)) (lf 3260681)))) (node (node (node (node (lf 548875) (lf 3178785) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 1117019159478976542) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489772093574) (lf 1022424877082640398) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835899561) (lf 1044956069761974292) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 3424599) (lf 11476885643) (lf 11476885643)) (node (lf 131404458762415) (lf 136351522422836) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 1022425978204897318) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 990906277566218266) (lf 8523735119) (lf 8523735119))) (node (node (lf 83572884127876) (lf 3408255) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857885867424759972) (lf 117661569302606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511405016791359471638) (lf 138003475005528) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566565) (lf 8560172059089269456956) (lf 8389566565) (lf 8389566565))) (node (node (lf 253977) (lf 1035953267681312868) (lf 253977) (lf 253977)) (node (lf 103916399665325) (lf 8855473095452583051340) (lf 103916399665325) (lf 103916399665325)) (node (lf 193520556769360) (lf 6936669404126758780942) (lf 193520556769360) (lf 193520556769360)) (lf 1711436586065756268))) (node (node (node (lf 106501) (lf 3244337) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 138550008840236) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 1022425976996937748) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 6936804516513626652694) (lf 909355) (lf 909355))) (node (node (lf 81605370651179753903570950) (lf 3408225) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11215841098488869093392) (lf 9372062981116543303732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714383) (lf 1022420481854636088) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510992464) (lf 990910676283883556) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 95666572099630) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 16912449620) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 7010438364923710062604) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 8560262136579375169606) (lf 8121147479) (lf 8121147479))) (node (node (lf 88253503491431971867082756) (lf 12080021534) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 1080990361923141716) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132901) (lf 7969840194643703595022) (lf 130307766132901) (lf 130307766132901)) (lf 1720444884832141374))) (node (node (node (lf 139269) (lf 3391803) (lf 139269) (lf 139269)) (node (lf 103915460059301) (lf 113261375242286) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 1022407285701640218) (lf 13893198019) (lf 13893198019)) (node (lf 2056395) (lf 7674737329858134196246) (lf 2056395) (lf 2056395))) (node (node (lf 139277) (lf 3342697) (lf 139277) (lf 139277)) (node (lf 1466419) (lf 6443139126) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1022424880169648188) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 7010591507102250238000) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269787) (lf 15301640197) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 139652607492186) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 990888684440387596) (lf 1794139) (lf 1794139)) (lf 66528440295513)) (node (node (lf 8412526040113556504708) (lf 14362001438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 138001326563388) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 7010456383720266088468) (lf 135805324288199) (lf 135805324288199)) (lf 17047716080))) (node (node (node (lf 1646737) (lf 3375437) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 837768490630168628) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 1044959918455324698) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 990888685379911706) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 138550948364346) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569923) (lf 124809335259198) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 990895284463042616) (lf 2056439) (lf 2056439))) (node (node (lf 1812111373) (lf 6443139079) (lf 1812111373) (lf 1812111373)) (node (lf 102816351084699) (lf 136355548954736) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297944780) (lf 6936642382528994508814) (lf 138553297944780) (lf 138553297944780)) (lf 136905641238713)) (node (node (lf 1384489) (lf 1117005965339246622) (lf 1384489) (lf 1384489)) (node (lf 1026932878649892996) (lf 1022435872064864268) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243881) (lf 6936804515414115024916) (lf 62129454243881) (lf 62129454243881)) (lf 3211535)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 11543167020) (lf 15637881001) (lf 15637881001)) (node (lf 5436416071) (lf 124809334865934) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063144) (lf 6936669408524805292054) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167751181) (lf 3227993) (lf 5167751181) (lf 5167751181)) (node (lf 105015105872015) (lf 918833286473154612) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920480632667160590) (lf 1044959919260631078) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114734831) (lf 7969741127546529169444) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 126457662455886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577667287) (lf 7010402336126691033100) (lf 16577667287) (lf 16577667287)) (node (lf 7852564533) (lf 990910677894496316) (lf 7852564533) (lf 7852564533))) (node (node (lf 794641) (lf 810743593928343582) (lf 794641) (lf 794641)) (node (lf 103916332548268) (lf 1026938369496236116) (lf 103916332548268) (lf 103916332548268)) (node (lf 811075) (lf 7305649321597894688782) (lf 811075) (lf 811075)) (lf 14020088513050675347516))) (node (node (node (lf 1155205) (lf 3391797) (lf 1155205) (lf 1155205)) (node (lf 26941055131661) (lf 8412679162496524402732) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564335817) (lf 1044959918052671508) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 990893083158052886) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198713999) (lf 3375461) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524526761) (lf 13690830902) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434573) (lf 1022425979412856888) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 990888686185218086) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 204821) (lf 442373) (lf 204821) (lf 204821)) (node (lf 11511025036863824265240) (lf 125358687682646) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 6936669403027247153164) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800631) (lf 1044956074325377112) (lf 8523800631) (lf 8523800631))) (node (node (lf 95119098552483) (lf 113254932594718) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819316910) (lf 8486529212276024311894) (lf 12819316910) (lf 12819316910)) (node (lf 130307497435301) (lf 990896381156114446) (lf 130307497435301) (lf 130307497435301)) (lf 17114783935))) (node (node (node (lf 335897) (lf 3350935) (lf 335897) (lf 335897)) (node (lf 97318390243469) (lf 11677728814) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 1022418280818081818) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 990910675344359446) (lf 1941613) (lf 1941613))) (node (node (lf 663569) (lf 3375473) (lf 663569) (lf 663569)) (node (lf 12550840499) (lf 1035953265466703926) (lf 12550840499) (lf 12550840499)) (node (lf 8855378520966094717072) (lf 1022431477239513148) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958515) (lf 7305757426680649449520) (lf 958515) (lf 958515))) (node (node (lf 50031738740763) (lf 15435874309) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550600218) (lf 16643981408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 7010609501709550452748) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 13872496543863466033208)) (node (node (lf 56628540153895) (lf 15435874334) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042086981) (lf 1022401787203895308) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 8559982885914686996500) (lf 135805189808295) (lf 135805189808295)) (lf 3195139))) (node (node (node (lf 7379454317793767374980) (lf 3359055) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 102266661453876) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960662733) (lf 846766896543399972) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906676909) (lf 7010609509406131847194) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 981886979791339578) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369429) (lf 1022435875822960708) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056419) (lf 8560145035292481929272) (lf 2056419) (lf 2056419))) (node (node (lf 499733) (lf 1117010363385823237) (lf 499733) (lf 499733)) (node (lf 9224218816401005428890) (lf 139654889193596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553297944780) (lf 7674512145478718750734) (lf 138553297944780) (lf 138553297944780)) (lf 16711884985)) (node (node (lf 7046766631) (lf 125351037141022) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 1022398488803180558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 990893083023835156) (lf 66527500738601) (lf 66527500738601)) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 11543412780) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 1022407285298987028) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052578913616040) (lf 990876590483390486) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918813498284261508) (lf 3359067) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 1116991671688134708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 1130506872374657072) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 7674674287159932289060) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546404981246148614) (lf 245767) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 139651802185806) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134471) (lf 6051198665889813790732) (lf 14430134471) (lf 14430134471)) (node (lf 16712114357) (lf 1044956072580546622) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476967587) (lf 95663149137950) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 119853210615892) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 6936768483318561112078) (lf 1859779) (lf 1859779)) (lf 16980484285))) (node (node (node (lf 122887) (lf 3408183) (lf 122887) (lf 122887)) (node (lf 33538124849165) (lf 837765192095285294) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 846759199962005526) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 7305757412386998288406) (lf 1941707) (lf 1941707))) (node (node (lf 7600842263877932630150) (lf 3506533) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849681) (lf 786486) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553310987325458780586000) (lf 972878682836893752) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177961) (lf 8560118003799113007142) (lf 16175177961) (lf 16175177961))) (node (node (lf 5973155865) (lf 13825531982) (lf 5973155865) (lf 5973155865)) (node (lf 136901614280873) (lf 138552827412566) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043081) (lf 990876589812301836) (lf 136903762043081) (lf 136903762043081)) (lf 17114800375)) (node (node (lf 125906229436579) (lf 139646432886814) (lf 125906229436579) (lf 125906229436579)) (node (lf 17047216302) (lf 9150621006130030886998) (lf 17047216302) (lf 17047216302)) (node (lf 9003056068993060733092) (lf 990910674807488526) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 17114783935))) (node (node (node (lf 1253511) (lf 3260741) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 139649654702126) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386436) (lf 1022421579353014298) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194605) (lf 7010501423015074758682) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940559) (lf 3482023) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 12482936890) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 124809335242812) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 8560136023695180660784) (lf 811091) (lf 811091))) (node (node (lf 119857170497674) (lf 16107044871) (lf 119857170497674) (lf 119857170497674)) (node (lf 105016045559979) (lf 131956697071716) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853147) (lf 990896381021896716) (lf 14832853147) (lf 14832853147)) (lf 16712130745)) (node (node (lf 88859811120682653817520134) (lf 17046683678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904068) (lf 1022418279878557708) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 7674584206371291693076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707))) (node (node (node (lf 1812062219) (lf 3293521) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 113261777895476) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1022431475628900388) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 8560136011600552755226) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 13690896460) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 124809335324742) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859763) (lf 7231979464182001549372) (lf 1859763) (lf 1859763))) (node (node (lf 4228112411) (lf 125353386082400) (lf 4228112411) (lf 4228112411)) (node (lf 4094124085) (lf 1035940071327039564) (lf 4094124085) (lf 4094124085)) (node (lf 17114554575) (lf 6789077437138304417806) (lf 17114554575) (lf 17114554575)) (lf 1040507)) (node (node (lf 3825606697) (lf 1117010363385823262) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768159698950) (lf 1130488178395004942) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487591464) (lf 7969840197942238478356) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3277077))))) (node (node (node (node (node (lf 286727) (lf 3277079) (lf 286727) (lf 286727)) (node (lf 12416524455) (lf 138546787385374) (lf 12416524455) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 846754801915494414) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803301) (lf 990900779605344276) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403045515) (lf 3490133) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 125356405981236) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 846767996055027750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 990899680496353306) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980840614172431630340) (lf 3539325) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 138552156323916) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 1044959922079203408) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 8560145037491505184828) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636696870935) (lf 138547525812320) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570810925) (lf 8855464088253328293964) (lf 68723570810925) (lf 68723570810925)) (node (lf 17047437518) (lf 990874390923231246) (lf 17047437518) (lf 17047437518)) (lf 2056411))) (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 126455380754476) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 846758100450377748) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 6936768487716607623190) (lf 909411) (lf 909411))) (node (node (lf 43432789811215) (lf 3539291) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695688749) (lf 1116991671688233012) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714439) (lf 124809335144496) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 990895283120865316) (lf 1974385) (lf 1974385))) (node (node (lf 117657945956486) (lf 11543830572) (lf 117657945956486) (lf 117657945956486)) (node (lf 93696104730989123407855654) (lf 15435874388) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 7231790286609372577804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 7969930297422576746566) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 1135002771930857502) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 1035953265466703956) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 7305739393590442262542) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 2089087))) (node (node (node (lf 1237127) (lf 3277113) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 837765194645454894) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 1022431474689376278) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 7674701301061115166742) (lf 1958059) (lf 1958059))) (node (node (lf 139279) (lf 3211625) (lf 139279) (lf 139279)) (node (lf 1080961229026328720) (lf 17046683702) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595533) (lf 855787289937690684) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175145137) (lf 990906278371524646) (lf 16175145137) (lf 16175145137))) (node (node (lf 14563877013) (lf 1089632) (lf 14563877013) (lf 14563877013)) (node (lf 1116994424494424216) (lf 131956025983066) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117012018962432152) (lf 6936768482219049484300) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 16577781975)) (node (node (lf 6641602578041397330052) (lf 13690830878) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 1135033558256894048) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 6493947549655459119124) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 139654890193136))) (node (node (node (lf 1646725) (lf 3227975) (lf 1646725) (lf 1646725)) (node (lf 6936768500368374268044) (lf 95663954755630) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531337228) (lf 1022435873004388378) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315497005) (lf 990883187821690906) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 126456320278586) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 936853182742134846) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 7010609525898806263864) (lf 2007267) (lf 2007267))) (node (node (lf 221205) (lf 1026932871938015239) (lf 221205) (lf 221205)) (node (lf 105015911276715) (lf 136354877866086) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698504347) (lf 1044956069225103372) (lf 14698504347) (lf 14698504347)) (lf 16712114393)) (node (node (lf 1035920284480454790) (lf 1026933971449659422) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412634141899923931268) (lf 1022424876948422668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 7674638249566820237332) (lf 57731273498665) (lf 57731273498665)) (lf 3293449)))) (node (node (node (node (lf 286739) (lf 3211553) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 1144050653250650142) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489704943750) (lf 1022425976594284558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 6125012669280108625942) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624369291) (lf 3490135) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221903) (lf 138550545711156) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 1022431475763118118) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 990910675612794906) (lf 8523735087) (lf 8523735087))) (node (node (lf 810731505810817156) (lf 3441023) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 119860592590926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384979) (lf 1044959922616074328) (lf 14564384979) (lf 14564384979)) (node (lf 8389566549) (lf 990900782289698876) (lf 8389566549) (lf 8389566549))) (node (node (lf 253969) (lf 1080990361923141637) (lf 253969) (lf 253969)) (node (lf 139100906021045) (lf 9150621000632472748108) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859683) (lf 7010456380421731205134) (lf 1859683) (lf 1859683)) (lf 14020088513050675347516))) (node (node (node (lf 172037) (lf 3309873) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 139649520484396) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 1022431474555158548) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 7010591492808599076886) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 3473761) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91882494582086001678942224) (lf 9372080995515052818484) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781587041621250719886) (lf 855785090914435128) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992432) (lf 1044956070835716132) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 204823) (lf 12080021509) (lf 204823) (lf 204823)) (node (lf 66524279136309) (lf 17046683732) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 990874390789013516) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 990910679236673616) (lf 8121147447) (lf 8121147447))) (node (node (lf 88255274378863047984037892) (lf 1080962874132037662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 1117019159478976596) (lf 69823216672799) (lf 69823216672799)) (node (lf 134705812644037) (lf 990895281644470286) (lf 134705812644037) (lf 134705812644037)) (lf 1720444884832075838))) (node (node (node (lf 204817) (lf 3440955) (lf 204817) (lf 204817)) (node (lf 95119232770189) (lf 11677630510) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 1022408385213284378) (lf 14698537163) (lf 14698537163)) (node (lf 2056363) (lf 7969885235038023893014) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 3359083) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1035945568885194806) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579089) (lf 891816086956720188) (lf 132505178579089) (lf 132505178579089)) (node (lf 974965) (lf 8560118009296671146032) (lf 974965) (lf 974965))) (node (node (lf 3959676955) (lf 15301910628) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399003) (lf 15301640288) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558312547387064394) (lf 6936804511016068513804) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 66527500640313)) (node (node (lf 8412526040113757855876) (lf 14630469662) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 1022395190134030348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 7231817312605183361044) (lf 135805324288167) (lf 135805324288167)) (lf 17047683312))) (node (node (node (lf 1384601) (lf 3440973) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 12080037940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 1022408385884373028) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 6936804518712649908250) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 139650460008506) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569875) (lf 1044959920871243838) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 8560136028093227171896) (lf 2023651) (lf 2023651))) (node (node (lf 4093861909) (lf 9060483156) (lf 4093861909) (lf 4093861909)) (node (lf 9224227824150620029098) (lf 138554572243056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832845004) (lf 7010429358823966933006) (lf 14832845004) (lf 14832845004)) (lf 136905641107641)) (node (node (lf 2751782949) (lf 1135020364117164062) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 124809334849548) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 7010591491709087449108) (lf 66528037642341) (lf 66528037642341)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 102266124582956) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 1044959917650018318) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 7010456384819777716246) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552835723) (lf 3277145) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 927840485727911988) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448523) (lf 1022418282294476848) (lf 14027448523) (lf 14027448523)) (node (lf 16175194319) (lf 6936768495413189017636) (lf 16175194319) (lf 16175194319))) (node (node (lf 47832447049751) (lf 95666571690014) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930803) (lf 131955220676686) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564384919) (lf 7674485122781442850828) (lf 14564384919) (lf 14564384919)) (node (lf 7852433461) (lf 1044956072446328892) (lf 7852433461) (lf 7852433461))) (node (node (lf 1297089471254298640) (lf 95661135872030) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 138551150198964) (lf 1035945568885194836) (lf 138551150198964) (lf 138551150198964)) (node (lf 811043) (lf 6936723447322287325198) (lf 811043) (lf 811043)) (lf 16980549853))) (node (node (node (lf 1220741) (lf 3424565) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 9372062976718496792620) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 1022401787874983958) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 8560117995003019984918) (lf 1958125) (lf 1958125))) (node (node (lf 113811198697611) (lf 3391845) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524526737) (lf 13825065014) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192783) (lf 1022431476971077688) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074417) (lf 8560081975002093977638) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972893717) (lf 9060483126) (lf 5972893717) (lf 5972893717)) (node (lf 94300641405253634983526424) (lf 126458199326806) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048106303450790821912) (lf 7010456379322219577356) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 7986798679)) (node (node (lf 99517145063587) (lf 6442893342) (lf 99517145063587) (lf 99517145063587)) (node (lf 139650796044462) (lf 8855464093750886432854) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229124) (lf 990900779202691086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 2089199))) (node (node (node (lf 598057) (lf 3547567) (lf 598057) (lf 598057)) (node (lf 130304007577765) (lf 125356003328046) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 846761398985261082) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194661) (lf 1044956069896192022) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436219409) (lf 3408241) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 1135033558256894006) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823360118928) (lf 972880880249536572) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974947) (lf 7674692308155511570480) (lf 974947) (lf 974947))) (node (node (lf 120409073868947) (lf 15436128358) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178115550791936065562) (lf 16912449632) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 7674692288364302270476) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 13872496542763149099064)) (node (node (lf 56628540203047) (lf 16107044894) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 1022407284762116108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 6789140490831622602772) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3416479))) (node (node (node (lf 1138699) (lf 3408207) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 837768493180338228) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 1022420480512458788) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 7674692296060883664922) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 1144016568389992506) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 124809335308356) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 990906279579484216) (lf 2056403) (lf 2056403))) (node (node (lf 499725) (lf 119855827910746) (lf 499725) (lf 499725)) (node (lf 9224227823600260169882) (lf 963882476215369804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913244364) (lf 990873291411587086) (lf 16913244364) (lf 16913244364)) (lf 136904835801273)) (node (node (lf 3288670245) (lf 136347495596062) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 1022399588314824718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 8560117993903508357140) (lf 66528037642281) (lf 66528037642281)) (lf 3178773)))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 1022408384810631188) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 6936723451720333836310) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 9150548929844295155764) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730831) (lf 1022421580829409328) (lf 16040730831) (lf 16040730831)) (node (lf 16040911023) (lf 990893084097576996) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279848181766) (lf 1105950) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772698647) (lf 14362001492) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134423) (lf 6493920523659648335884) (lf 14430134423) (lf 14430134423)) (node (lf 16980549861) (lf 8560181070686570725444) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013838499) (lf 95663954444318) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148527) (lf 125351037239380) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 7010555459613533536270) (lf 1859747) (lf 1859747)) (lf 16980353213))) (node (node (node (lf 188423) (lf 3424567) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 11677384750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 1022420479572934678) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 7674692293861860409366) (lf 1941675) (lf 1941675))) (node (node (lf 927837190414786694) (lf 3359079) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030833321) (lf 15301640246) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901283135817486237712) (lf 120958627897400) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057856721) (lf 7010609516003201613862) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893333) (lf 688135) (lf 10268893333) (lf 10268893333)) (node (lf 136901614280857) (lf 139652339056726) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762043033) (lf 8559982881516640485388) (lf 136903762043033) (lf 136903762043033)) (lf 16712130791)) (node (node (lf 99517413531813) (lf 12482723870) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796044462) (lf 9150666042126304673878) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074083391570215076) (lf 6789077440436839301140) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 17114833145))) (node (node (node (lf 1384583) (lf 3293509) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 7600977388355065577518) (lf 103915460010125) (lf 103915460010125)) (node (lf 12248998395249496195084) (lf 1130507970409906202) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501029) (lf 7969732114849716273178) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456909) (lf 3359091) (lf 11879456909) (lf 11879456909)) (node (lf 837768498751226002) (lf 117660227125306) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5839167571) (lf 138003474776124) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 7969849220534656024624) (lf 811059) (lf 811059))) (node (node (lf 119859250946194) (lf 16912539772) (lf 119859250946194) (lf 119859250946194)) (node (lf 105016045559963) (lf 136354743648356) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733439131) (lf 990899679556829196) (lf 121510733439131) (lf 121510733439131)) (lf 136905775456473)) (node (node (lf 88859811120685952419553286) (lf 927853678659469342) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112713432342723) (lf 846753702403866636) (lf 112713432342723) (lf 112713432342723)) (node (lf 1908841) (lf 6789149498030877360148) (lf 1908841) (lf 1908841)) (lf 3178761))) (node (node (node (lf 9597722763) (lf 3342673) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 12080283700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 1022435873675477028) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211047) (lf 7231979445490303877146) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 117661435084876) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 1044959921408114758) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1728691) (lf 7305766440476973973564) (lf 1728691) (lf 1728691))) (node (node (lf 2080563215) (lf 126450683084807) (lf 2080563215) (lf 2080563215)) (node (lf 4094124077) (lf 1117004865827668044) (lf 4094124077) (lf 4094124077)) (node (lf 17114521807) (lf 6936651389728249266190) (lf 17114521807) (lf 17114521807)) (lf 1007707)) (node (node (lf 7046832169) (lf 119853210615838) (lf 7046832169) (lf 7046832169)) (node (lf 118211393167559) (lf 1022407284896333838) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205353373736) (lf 990895282047123476) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326229))))))
set_option maxRecDepth 524288 in
private def p35467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fc41a47eb91ee1faa44ac89511d220423d8c7310d0e12bc1f787b111861712844c7870ae1421e44084fca10b01640d79083902a1f82840cf4d107941fe29d87e580b21f9444b507ba0f61f8a83ec4210276162c29d84c3112a41ee474887aa0f3116c58150778f120e6240bc8e9102d41d60a4807482c31e1c3c4815f82c2007c0af5073857241c634c829ea0d33d0438786230f19155e1aa90690aad41be27383cb080d41b682985690ca613bc2768225044200aa835c2dd05b64062834c85310ae229a833c781074622c27b5cf6b11392236478888ca0cb038c03a4fe990ae214a462c8dd118924263c083a31fd1212e20285d68f572424425877d0f561b6c1a850639ee623ea830c4e50a9d417e3c081550aa5417603982caa0b74024329505991fe22b2806c78907661a8c329856708aa114c806837690eb242c43a4fed8b263fb282bc7310d0e1ea282ac0db0175403616d900ca0a7192437d8568a0171f74805505182ea380a827c4c7095d41362228480a0371e2479c83751e760b6c16e901aa09719ac3e750498fca016279cc7890ca208b41178f38908b23a44225047913221264548848a08b139428550438ba21862468c6810f5118d64688634a08319bc81fc44f205d1f5e3eb88fca07b12d43584fff8efe11043318ffea07708a4329503992162272805c77f0aa61544315900a8f5f1df43d750378f1208bc0ac8374a06b1a343d750338d2e3eda458c7350f591f763bd8909121a1f743eb88fb113e40ca3edc7db11613f6602c8fd9067540ce2a985510c461b4c3c6502781ea04a22a2c6810e6a1ea22a0c665204e1ea2163c54100e21512162c2c700d60b12818c66f073540be34b865288a31144226802aa05b1df43c68fef20571df439886870f5517262c985c8a053111480050279fde1e4a812c209040616e2467c59b0b3e07923cac7950c6a23ec48588ce914b1f6c45250238efa40843c68f5d91f61f7444e89091eb94086221868d0efa1b3c36987a909ae153a80fc8ff113d406e22a901aa03b023c0ab901b88a600aa80cc44b088e00aa80bc7a909af135c44f5015804e0572809c7012023023c1e680fd0055403e1c8867904d1403616e802a9187230c487500b8db21ea2804c59d0b3e00aa803c7330f5121c646e8870a00b23f447f88d6a0073cf446a50018cf63eda7ffc90d0fae227c48487dd11f61e34369854e9ffb1a047fdc77d0f553fe633986529fef166438f86710b713fd60d181ea9fe708a414f4ff18b3219d47db4fef9fc22422461c8f111853fb61f985c89fd7037c1644fe985a60d4213ac6250c661ac413a84929fcf087416983588f531df43d44fe5913a242c4364fe3913a3f8648588fa905323744144123818202fc00f806902453f7e0f1869f03cd3f7602481e30d3e3e027edc33900b23f6642387e591a61f9218ac0390406066c0e5430b86161bac18a4fd78092081414381e2813700d412c809a9fab03cc07887009fa70b541b74fd18d32028c04d866d010a08ac3294fcf806e1c740894fcd8a1e14543804fcb81fa15942784fc9806e051403a45d38b36174c3294fc7833607227e2c30f06161c74391820f0c313f0e02583c9088a101a7e0c049043e08840f24fbf840a080c1344fbd89460f242034fbb834208c27dcc427085212027dbc7890446194a7d8c14908723ec27dac69d1f6711143294fb18092081c03a410b81de042a7d7c3b50d460ee27d6c1fd06693eae0ad815d06d63ea62b386529f4f03bc0a2810a9f4b1e1c7c1809d1f47087c33d8fa18892194a7cfc06d00d6016c0f3802908153e76290851d0e013e6e214849b09b13e6636284da9f2f1eec1dc83bd06d61a7c14e4f95809610b403a4f93868e180c0e54f9184b20b2a7c7c78907713e3618183430e36072a7c5c25f1f053e261a483410e3a0c4a7c3cf83013a19ec1344f85886e1dcc362861a9f0700d404d481591f220527c0c2030092066c0f3486391ee218a36ac77b1efe154c1a9889d0daa1f7447d87949eff1dec42588510fba1f6c47d88a50aa2154c36986230f2909160d5838504893df63be8735075e1ec27bdc43700e93de67bc879511f61f7442588df06a218c43714f798c42189437183511edf238c478884e904b03b408847d98efa0ea47b78f58848b0f5438980950b2216ac45c87d9104a21bc122863308c93dde03485429eeb137c29585089ee7242c4254f718efa0b4c39a83591edf3d3c3d54f6d9eaa16327b5c90b1155135e3eb890c89a3134403684d69ed312cc7b3c43f08c521363be884d10a21f5c3ed890d114a1ea43158552848b199c1224f6585aa0c4a7b1c52b0b193d862cc85b69ebf1e1c22485689ebb1df434684430f521b642a74f5b8f0619dc22487a50dd215a27acc77d0752053c1bf821b06a93d5e0aa83589eab3cf44554f538e2219941c3878e9ea31df43d687af0d9e187c3c74f4b8efa053c7a587dd11f61e4436786d50f5a0d4c7a7c90d1e9b23fc4264f4b8efa212c48483530db61eb2122c09504893d2616883509e8f12cc2c64f458866186a1a2c77d113a227c3ee87d711f624343c6861f0f510d0e1a2806f06853d0e16983569e831dfc270854e9e7f0f0c213871b07d13cf648589089e7715a437f83749e7315a427684ef00553cde21f83f309211856034806f0595184e30980730c29) (ReplayFast.packedGroup 6 0x21c82a50eb810e02ea874c8871179439e331878ca1cb3f8c3c848f9896623e2871c66321ae43867f1878ca1bf418c1aa50dd81ba02fa86dc5330b1943663ed858ca1af1394220854e8f2b1dec10e83830f2943560fe8fdaa19f084c30b50bd8886153a85cc4f9110a2282859c0f50241424638485330ea141f63f0882f056541b61ea85a6a0d3084c30d506181b602fa806c3c308153f9e09c8fda9fc314b43a84fd188823d023d8c77d0f613f2e3c3906c9f4b08a480645578f02155a13ac69104e915063bd85409f2708347c94f798ef63de27c8c045219d3e362cc90b89f0f1dec8344f71806a3f427abc0351f493d2601a8f869e87035483e4f3b841a3e3279bc7891e7530e61c18f4a92171e047ab48ff87463dc247cc6891e6d23de23490bc91e305d469a48ef8f023d22474c03f2121239e0248c3891cb1df47f048df8e8242ca46ec77f20c1048e023812291b70e7c7f348b18efa22c2469c50f1f95232606f8f9086ab1e041aa45a78b22169a2e2c5930b8906be01881ae836300c40d841ad806206b21ecc03307b10f5e01983d687b700cc1ed411d807e047208dc03f0235047e01f811e823300fc08c4107805e041a055c03d015502be01e80ae815b00f405640b1807a02c20edc04103b5077602081dc83b301040ec43dd80660f720d9c0310365077e02081de917f1e047a143f780860fda1fcc04307f10fd602183f487fb010c1fe43fb80860fea3d6c77d0f59171e2c985c6910723fc44148b791fe22da3f3c90b0fcd22ce48588be9113242c444483b921620ea42ec8d310b9207e469881e8fe3234c3f8486991a621a2433c8e911912076474881c900b23a440247fb91d21fea42bc8e910cd20e642b8838911f22cc44748879166221a439c8b310e518d646e8634919b237446d48b991e223ba41bc8f1106d2216478888490c323c445c485590aa2182465c8551199226e42a889a90ff215443f486b90aa21aa454c8a9119520be454882e904322a4410481991522062009c8f90025216e47c885a8fa723dc3e9481b91ee206a371c8e70dc51fa647286e28fcf237c37140598fd201623f0c7e700b11f7e3f080588fab1f7c02c40138faa004a429c85310ae24547fd489f875205541a986e10efa0d5431986db0c5a3fec48688ff113e155281ac77d20690d463c0835086b31e041ac43538f020d4a1abc78106ad1e363bd878c8f271dec3c945538efe154a2a7c77f0a9d15463bf85508aab1dfc2aa45a98b2216a22d5c5910b5509163338244a177011485d508f808e423a82ac04520a9427e2cd909ea0df012c8375073843e41ca7fac0491fe93f761018fdc9fbf01247ef409b81be026a812c5992049403e111900ea04f011c81350d38d1a401a7e9c7891fa53ef60258fbc9f8f080c7e34fa7806e3e9a085c03702153e1610a8f84a1a302047c541e38092078a0f2c04903c9079e02481e683d701240f5440b8096102a207c04b081d10260258408880f012c203440d809610320f4c04903d1072601c81c886ef1e241bb45698f0e15a27adc56b1eb5028601a80a0813b00d404e43cf8b3a0f3a088c0370221043601b810c817b011405e40c1808a03022eec59b0bb9209601b8824824b011c0924129808e04a2093c047024d02fe02280be8173011405c40bb808a02ea04fc035013d028e01a80a2821f00dc0874121808e0482089c037022516e62cc85b88b7b16642de45db8b36176a2ecc59b0bb1175e2cd85d6838f00e40e341cf8072073a0e5c0390395073601c81cc87cf00ec1f343e580760f921f5c03b07d50fa601d83e887db00ec1f6436f8f120dba1b8c78906e10dce3c4837286eb1e241ba4f538ef63d4a2ddc5990b7516fe2cc85be8f4b1e0c3d24499808a126200ec039003916de33485b6a0a71e1c82948cf8092233a79fc03b1e7d1f4e3e98012a19f02e404490cd8116194a865c55d02bd2dbe5b78a5b054e28b21e5c40b0b3a0f2c38050c98e0203fc86150c78c9608bc1168701218b13a4275802aa187192c3248091201143067598ecb063e389a85fc027003e115a85ec49709a5126606e84992177022c05d484b8e821a5c2cd8605109542e62cf864b039609aa85bcd5d02e6380a85ac16702e634f2859c53f0a4d007602f801d039542c600c801b02b942964ed819116ad4166429885721491a2e2c9868b0e7242c23d5c65f0e1a08741d387aa91fb416447e50b183ae171a3d5c68f0ef61eaa857c70d0cbe1e3e3bd878e9cc7166c731482791ba209a856c4431e811e463bd87909e9308747a44e638c0a1cfc84f4ddf9cc6059c6ef42498492194a7f0c4e50aa11eae3c78fe10f5542ae8558f0690f3237443c50ab8b463bf269ac16702e634d2854c2df0e01429e3c0821d073e0d42852c91520553dbe7b786e2a14706ac63b50a183de325284fc6930bb1227644e890b115616327f2cfe508b916de2cc871b0c0e16da45dc8dd117542764df909b875e2ac284cc3a313651f8e47487e300b1425e260907ba0f60162841c059210606b284ac8b911e2240261cc28703c92ff60cb88950a712fe661c8bfd0a4605e45fc4c3982fe05ec2918c38a1272244400c8f71001238647f88e10dc50ac602c87e311d220b415847f991f21fe2848c0e90235423e0a18120907f23c441f508d8f0a3e3a845c71511c723c447186e2906b)) (q (ReplayFast.packedGroup 6 0x7d42118c13019612fc43d88670bfa1d2c7a1921d18fe00c43f1812b06913d0e2cc859d1893121421383e894071114257828b0f760ef22e4c4c70cda111434b85c10b9212bc3dd8a030b321bec3778a350d9a0a2c1de4a358f761dcc10a8619245e10cc29392250901280e26384450d2e172425787bb0cda27d67c787bb0ca60a4c1de45c98b82131c33684450d2e1a9c51a8503201a1204910922b0e961f143e187730b6e1b342e490890ca51ec640c87e08bff1e1c2c245c9888a1704281900d090a484c108848107de1164246839d0b3a167c205921d00e2104425485850aba049c624873713ea164c24690a501aa3d0c2c584bf0e1e21ec4338b590d0e40ac3d8902d1222197c46285ff03ea17224facc6519e631f46838c4702f2168c501852b13e948c63f088a90bfd31266098d0119ea32446878c49007a032c01981f5025e41ea915c66d098e11142e08a350a06403424087bb244b1f2c2b58584a44701c40398348a44319b426384450b8228d4281900d090a1a5c327864b01061eec9109223244a3e0c914c06b245148963dd864b2002087c1db52238ee60cf436680df2445488633684c7088a170451a8503201a121434b9225068648843b982830d994896035806901be0d2c3b986cca44319b426384450b8228d4281900d090a1a5c1a187730d9a08449104a358b8219b42638697146a489491586cca45f05041a4522d80d202e2915c42d042a1d263a48618a42b3b942c58ee28e93166422287bb0f961e0c38f8653068648ac80687490b7e0bcc90a522b9f3a0d9c1dc5225946a0844912922980d20d22912c7bb2449489e0388348a01b109c8065225842228d4222866d0d2e1f2c3c1834306921c840a292230b3e166437e83bd07720ae41c781c90625488e3298283076e3edc161522184960b0a90fc1990359487612a81c8a43730d41748c82a4330df41c28a16a42f1e5c38f83e9090148563c1804b079640343cb8480946b1f143e187730ed2131c34b866d0d9a17041ce83bd057248541f183ff167a28d459f8b350e1a40b251ac65f0cca28d290ac3bd05060ee422287890ca616742cc840b0af20fa422285710901484e143917c962f1cd48dc4b05960a12cc58b521185aa45861ba916106e1483e0a38112a41b088c1b9520b882a41f2904c52b020a481e26f84fca40b1a74329520381020572900c08702b947fe08282eca33b0b3c8ce50f987161c3c87c51fd8cc247128fdc4a30a4d47e603482c8a3ef08a41bb51f5888211928f9c10509fd47b682491eca3e31ca43d651ef81fa13c4011815ca3db225c29b4bbfa3da2e642998bbea3db14bc2958bb0a3d7431c1b751e981ea04928f3c7af0f5a187c367878ca3cb1cd456051e380d204328f0c69d0e8e10142eb51df887218728eec3af1161476e16788e2a3b30ec434787aea3af1d942eb51d58e1e1e428e9c1510aa1474610f826ca39f087c14f51cd843e194a8e5c15506ad47260a891c789c215428e2c3d50b55470e0e28312a3830b548638fd2a37f110c3488494a37b0d8c38051bb88a2194a422c82d108a0cea87fc72321fd46e63c68fef0f5946de441890ca3070e0c0a99182a36b431c1ba51b38e8e1c028d8c7231ec146be38d9138a35b18bc2a751ab80fe00aa8d4c6650f19469e1c18f7f113d46963468f7ca347045c8d0c52d0a15467e0e285b8a33b164c39c88e2a3370b541b85199845e0dca8cbc3890e221e42724c17902fa39228cac129204e03dc1b851938fce23ea8c8c7e30fdd463e039918d80de152a8c5c70521cd462608b9044a30f1944136518585a60d4a8c1cf7f06a546060a1812694930eac1d08a48a2ff11142c1517d840e07a282dc15902ae0dac82d50138f721ed48098fb6a2f701a426d5179829e0d4a8bbc2d5061d09861308652a2eb071433a85bea2e701a42a551718e1e439c7f18fd0a2df188c3c6516d871e1e928b5c2d106ad45a63528652a2cf137c27c4c39875230e28b2c22306dd458e16a8700a2c308a41de515f8846080483dd07b097d457645289130f59456e39487050689456632f870d0f19455e04480c0a2ab088c7e9515381063e0a8a8c1b904d145062709140a2731cfc89c514f878e0f921a2c3450a9e188c315878d1fde1ea28a6c71711c545063878f87068a153c4869140a2973d3c3d65149842e0d628a3c85710f545163c6861f0f51450e79e854f228318ac3d4513f8bbe0fbc2eb51398c06176e2eb85db0c6e1a7c812913903c544f67f7878ea277067c0e34887910e241289cc19b0b7144de1e18406a26b439c25990d9a1b22412447c78f20c60d4a3f4c88f0fd144ce34d8743085610e42eb51318d361d0c2ee85d704121872059c22b01660a7a897c20903c544b638790e6a2570f5c42a8058a2533e442575127916623aa892c5df0ea10f8e33983e31ec1448e45287e8a1df19c48775121810e02e288fc7d711d9447610683488f2b10fc3ca511b81ea44660a08120a22f05242a551158e0e178c3a951138c2a44461088340a21f0a7c150822703cd443644688a0a21720bc3f05109828a043a883c22906dd441616f802102b5440e04380c0a2033f54087506d8cc241b287fc1c5061943f680f8fd0a1f73f8c3c750f98cca1e3a7c3d01f0fae3e1a87bc6711ec143d600987eca1e70474878c8010fa943be38f8f60a1db) (q (ReplayFast.packedGroup 6 0x97c12c8d0b1902329c0c981950b1607dc83e8d030822107407084db08e633da2f5c5990b3617ac5728ae70cae1784688877111df1a04685858b2526415a2f5c6410c9617ac2ef87730ee24c2c477931d04be09646408ca71a1633042c58d0301c210dc26c80750942082460a829d1926044c13c8a3b05ce30ca477c5990b36018402f86168bd71bbc3738d110bd626143bc85ed97de05cc0b48c331f4e31a22f5c3790b32166c1198259264225344a88a8716b617ac2f68ca7032606543f1882d055a0e9c82c88eea64317842cd819113a94c7e1c985990b362d543cf87c5169e2d445a985e11a222a149858b2302260414619531d9a221dcc98dc6ef0dce26143bc930b02264c665f78173186526165f7817302d230cc96e8c6892ff1784688497b8b32166c4bd897f0bc22612937c0e124dd20463f18810a217442c1565317829201d4108820d04d54c5607084d2a62708340e5531189ee2a6a987c0ef261b0204804530b8b32166c038806f0c2d4c262218552a60f10dc364930581c61362981c71f0f494c0634087291ff5467e391919ea08710b482147e58fca14d28a3d14709794bfe3f088491f594bf631b863f053d4bee20b83c109ee0fe429b8869112d4be633a8f60a087082482152f787860fa297ac5d503cd20464088196a5e703e409452f1840e079a977c0ed027e0492976c19b038d4bae06f8f82a5d309f475952e785b608b41b752e58bba44bc2eb52e38b7e083c7b04a5f897212dc52f52e18cf609ba96fc15923314b760a3810aa53b1c1c94e51d78e7e475c38052db81be038c24252d98eba1da438052d78cda13341ef8484a5ab1cd47fd52d3841a073a968c02503950d1639984e506894b3e37f85590aca3ce41bb52cd8f1a3f8c85e52cb913a42f27b5cf6b21b54b26167873b0fcd4b1e25b84430d0619643c6890311f621e481c849302f6154a962c02503c517c60fd85f0917b22f435652c38282049a459c8b311f54b062b2901aa57f17bc3a852bd81020dca7dac59b1f694aee79e9056a5730ef41b7529ba5361d4241ac83511d94ade7fd862d06a113d641b88b911c60bb427a8754917b22e446c48738e8e175a232c46510e622f295ac20f039d4ace16787e6a563180c3bc52af87e6434c488887909214ab61e8845ca55722944828792a55315f426852a78bbe0a9435752a5842a0d22951c6f306194a8616a8f65061a0514086529f838a19d4134529d8bde169a94dc8b711d94a66138826d03720894015529787061e4a94ac6f10ef1400e80187a8a33f19d48cf51c18f124702949d0030d594a46387878c8ed71dac3af8700a51f0b9c0d652058816101c7e19204a51b049407cc0f901ee1c02945c07f01b23e0c04e902d01724a2622286a524cd1fd643587f483c3089c0f0869f0535122e27b80e9020d120e245863d09054a1e23f846f0ca54a1616d822d06e94a0e246902c9f670fa41f286731f654a0640d81d904e602e22e5c02d01a21f52255c5cb0956102293fc5cd0a32102a93ec63f0ca2121a93dc6bf0d6a194a93cc301021d06a60d483daa4ef1c8c2df526590d6202a417c4f707820f5a157c7e1105e0aba2f8c0410062066493281db1036204c3ea85f1035d49d60378548a4e7038c26d527180d21522937c47709b549b607084d8a3f301bc8fc526b8232003c0ec52698c6e191424352678cf64732932c0310bd617848425263900223a2930c07300d6136292fc0f5211d4976907810d0a961c747ea525b88321f8a92cc0730591495e31e865104d1495633c87210f49494e23584790ca549460fc8031007e04c4824524f826e03a4283811ca49b127405e524b85b20d1a924c0fb0e01067e0cf81ca8613083c0128fd50612491e2d881caa48b1d7c28c8546a487080c0f152418a06150a91fc0ef021948f63bb8346a47716cc1f452398812180426c52378102027291ac08d02b948ce204860109a948be40d8812a4570c7c0cc81dca44b0f0c806860307d1488633a8653049e16e2909c06909a5019602e806500de087c11581c705b200aa844c6c509b102be03c80aea0f7144c20345af8b5e0fa2816c07f01b202ea36bc6d70dbe3e3e7fd8f4f06a13d0e0418ddb81c202726b8c20b039531fe10681c88e9305fc0978a0301d61fbc402811a8023412402c880710d6047400883f48b9316cc1f644bf8fce23aa026c4c70d2e19b425f86cd0f7601347c784450ca60a0c1de44bf888a19b426386970ee6085425f84af085a1d2426384450d2e12fc25786c70ba21722624c0eb023128d60a282ff0695280e03e80ac93eb00bc01980311bb521f601780331ae117263dd83bd0d2e1eec14e8229077112fe3dd804d0cda111434b89f4809b111433684c70b36166437d86ef009a1dcc10a8619085a28d2026c5c9098e19b434b86a70d9a16642ce844514060134624404f8842341a026c48d088a166c9098a03095231fc10885990b3e116490e8f430e9621f4020804d182e341c64180cb02761084018907a809b010421281f50bfa219c454887b009a31f4608813b0062031c3f0404d897e013c026902c90fb31bc6478c95180207ec21080cb0bfa12fc454887ca0f707bc83d4f4384221eec2cf8599243a3d0c3e5502d81aa41ea7a1c6fd0dce0d0c1dc8349071e32460a2831298ff08442cc859f08b234046488d0f0082) (ReplayFast.packedGroup 6 0x326c9b18ccca6cb04e46288c6126c700cc9914d718b32167c6b85361828e152a9afc10d061d4d7621883e8a6b70c3c0e54cef8b3216745d74c958c9616642ce8baf04d928f637e864b06de338c6548cef192a31b413b831b069e28f29acc13f01da04329abd35718520b8c60e535785ca0b9c63b535380de06fc089522799aa162c66c434b8696166c2cc8c91842a489c30c4bb788ee02721a5cbb70cf21b9c03187a50696190437e93530d9a084412a8c6f868632441a447b183f607d463741b38f6206ca9aac033006231e2841c423083e33ca553c19921052a8e2cc859b154e2a842f18aa2a6a7192c365847701c209a491b8bc30602306660c817502d6306a60ccc2902ce31625e2c145247d2ede33c80630c9609bc5e183012681130606680d517d50d2e33c86e700c61e9432584c1178a09a41378211069605141a44baf88f60faa1a5c6fd0b3216743738313177a0d2c0a48141173611ec1f34b9b8dde1bec2938599173630b461a8c19185630c460e85070b462ebc5dc85e9176d2e6e37d86ef0a4e05d46718cd1187e333466c850709ee2e565ca8b9a978b19e437380630f4a2f0c1808bc5268211dc268856f0afa1f3a9a8c02f006630aa5e2cbc30602018c5e2825526834ce45f0817318514ce60ba9340978b2f0c180820d0982018c2cd859f0466079c4c7cc850b364cdc9a28041267230b461a8c210b861054355898f178a4d3e0c99322a673010406a802f026a4ce4211817519361aac83e534b8032016c04e44c18cf21b9c03187a50c962e5c260934b04d24d361808bc2a69719e403186e70f4a2e5c260814504220d229a4c11f02194d1e683858b1a1d4c5e2d18b4e972f012c325859b0b3a10a4205926f04de09b401c820d01c64c5c5cb8074a68b32240ba8c1ea68701fc05e44c18b36167426092230811130633c80630c96166c2cf84c112f73efc0f344c1891a018c260934312f54d060bb8bd092f725ec99b9341267230d29a0c2110dfa16642cf86e7268a30a40bb934117a14d1621180d5005e04d40b9817502ce2f846448c5901be07d491b87e308b221ec25e5343929a4cf29a0d21d267f0c4c1a144c1891a018c119894d2676130499ed335266e162c0ba8cd8a6774cdc21184211a1d13064bd8c8509824cda642cc85195207c464a4c8583fe07d464244c181aa260c01781350fc621ec26093390d5605d464d533982ea338a4bdc04112f632524c1c0d5186230d46109339027625ec355882d13061f8a4a6c42b12994ce606a8c3518421aac159533799aa05d461753359862162c61753338856152a998c16718c14cbe0b38c64a65b01ac034834a977b01c4039834a9777340c5dac6ab194d2ebe2cc859b176a2ef42f78bba975717845b64b7d975617845d74b7b96fe2df42f18b7aa65703bc0884b678bc22d9a992c10b00ba17b28c6d18d16a14c7e2178956a31b178c5a74bc38b32167c9894bc197862f042f78bc49787178c2f48bc28bcb3dcc4194063a31a018c2f285990b362d3c5a885e32649463603185e50e9616642cd8679231a186421b84330f3e16643248481169e2c0459183d519ed4636109821503da46342f2874b0b36166430986a700c60e4c11986c5128a2524542931f26530cbc55e531f997632dc64b813b08424c8a8c6c5e50e96166c2cc84392319047e00f809c80c717943a585990b36047c98f843500c646368c68618a64f04bc08d531b90ba201a987c57f0f9d018e3cf83930b32167c08f931f086a17943a5854b00de072c16385030292050c095920f0cf23444660859d0b320fa44fa86490b3608cc100806309120964987931b098e1024993841f188a4c8c6534c45808600fc6225327840233c4650804308324c8e069907c80c7018c32584db09a61b2c246826b013a020403f8ca718d2312c60a80d30e914c7e2f2931f26464c943a7874b07261e7c1a18cc0a64b1e7c6885323823e17943a593218b32166c3628612a63f1e7c6854b9782824c725cac5990b362e5c2f18b94a63b1bbc37d859b0b3a149c24d84089f1b342c3a78cc0823f3e342f2874b0726190433c82330f3e047c688931b0d9a09644c2531ba61e16642cd8b650bc62d72987c5990b3617a42f78b5aa52706444eb520b8b36167c0f3411f8b32166c30986c712c210e430c86a700de07b410a82090a92330428181392416328c64780d30566145c4168c47100a0c7c0c8811ea41703546408ca7192625340188041241633f282cc7bb0f9d3e363cf8b739a06162c68545e58f3e17924bfc6330aa925862cc859f041e072a4aec1911359256e250902c92b313942a849578b3216741f4406380c601ac07080e31f19253e45487e0929b166c2ce8513081523be238842f07cd17961c885e50f8a1f041bc8ac30c921bec2cd8b6716e62bac1d1902b121a3d348c2814d02a615a45a445ed806e4c3a2f2c5e50b3616643098b6716be25fc5b645e5a63e0e4c2cc859b0f7e179401a895b12c2253c4ab89850cae178447745e58f7e4c7c1c883930bc917ae0a281128bcf10bc070847309b517962cc859b0bca2a445b18b6b16e21784688931d0ee6097c9858cc119020b9c0898c328bcb16642cd85eb16ca25744ac8b5d129a34442f285e70bd925464868f4d06a517b61198193032a41f465382590bda4c6a4a6c95912ba08cc2ef8771263a)))) (q (q (ReplayFast.packedGroup 6 0x4d5e61a8c25183e30bc610813900821aac991533982ea04146718c9b19aa1aac594526f8a2e150a551c6790dce018c3d2856b003a006c03387bf0f8a192c0d986490dfa16642ce935901de49bc99c877526ba483c0a3830d037e2a8c23b843504da4b6c03a4aa38dfa1b9c907830d037e0b840a3874b0c9606cc324859b0466121412a809900ea10ac7c08c450f6216642cd8aa326d64da49869345969e17845a84aa3990a1ec49b58aa3032a064c19d816b108e31840199048a673192c0d986ef0dce1de42f5833d028a0c04134826f01be11ec23b8075087616141ff8586a4df4d6437786fb0dfa16642cd86e70ee61dc49858113061a06fc30b842d086e149c9b280b724de05ac5998c670a0e30da937ccd9187e141c59940b7a66e05ac913401d8cf21b9c03180670f8a1e9437793390ad64d1400e810d26164d5a00ec67900c61b9c3d280670f8a1efc99c856b268a00740df864b0366190432486fd0b321674187833f0eea4d8c1f4842f084e11ec030826d201249bc80486ef0c921bec32580b6803b192c0d985991912007404b9008a6c73064325936304da025c0ae5363a68a192c0d986490dfa1b9c12a820b1ae24b6c242830f067e42c403a84c50b0d4d1632581b304de025c804805d021a057460c53398cf21b9c03180670f8a1e9499c86e70dde4d8c9a2864b03661bf4373826f25963064088810d067e0c3263ccccd18f20ba461553638c9606cc37e86e70ee64c2c086830f26c54d169ab9344a6c732249658c18a6af04440868301028e1de29a2c55d183102de04880db02420b2429380b70b114cee0439008a437486c67153398cf21b9c031856f0f491d260638748a66f319c2c58c64a61b338c0b58c6ca5974d2c9864c898c963222937c087095e161a931c4e12595487e022805b05460b2284ed09d15de2b1c850c3a113b9427684e83a3075226ca842cae307462af2841d35718e632b41748c249823031c6084fbf882249bc3d84c8984de35c413644bb86762a2c5428847097641225d3c5e9174d302609680e902312e3e2f48b5a931f17845c747b1a10633e420d8d06835b1ec48508c82801f003c0d6498385d2487a1a5d35119c631dc6148ccd191233543d89083026a168c020819901aa421219bc13b026a30c2033c34b26da019c19b8983131e2aaa5cdc0d900fe02e2555c67900c616742cc86e70f4a0fa41198c1926d64d64555816b19c6333461f8aa3083e00fc93786a726c52aae6368c61186e314420f803f26c61a9c355926f18c92a8e6718c9b187e335484186ab007e4d8a4c7c9830dfa018c19b859d0b3219e437387a500ce0fa49b6834b04aa0c3460c936b1556483c4128ce318b231dc6668c3f19b2168c0bc874f1415260e19b936d069619e437380630f4a192c1368aab10f731640b48be0866f018c3258679066e21ec137820b04d921ee33c864b00c60cdc7df81ed00de01ac02f859d0b321b9c3d2806707d24db40d986410b3608cc04092370bda402422c847726a203d42a58aa304161b3499b934526764cf406a8041130604d43f1887b097a1234204898e9547192c2cd859d04d20afc3e78b9b081615fc20443378cf21b9c03187a506960cdc02d8aa3246e15ac8584aa380ba006c33c86e700c6192c37e85990b3e09bc9af81ca866f166433c86e700c60d2c32586fd0b3e4d2419b806901be4ce219bc67900c60d2c9a4859d0b321b9c3d2806707d24db432581b300ea04ac19b80810bda402407a814b058e140c91b847704aa4d5437e86e7061a17b44998cad26ae2a8a499d23708ee17b40ba8933186a108c6174aa399c630a46668c3f19aa080420f8aa3007e03543ea819124c50cde095867900c60d2c2ce85990dce019c1f4936d0c9606cc37e859b0b3e09bc0e582e1061e03bc09f8147201201dc0438c9526b6338c6668be119b2302461f8425040200cc066874f007a05fc3ea90490fd6211c055833704e60c7c0f28c88a6b705dc5f98be717da2f3c212820126b53256656817717b906ce01c803504dd019e9b6834b0cf21b9c03187a500c2019c036807100e610440d98c94a67309bc0e5923f061d06ce9a482332672338c656820102724dbc12a8081246e17b463b900908f611dc9a8935701ea333466a8c3f0b46035401f81b2a6df48fc9a05339a69205d4499923f26714d6e019874f007a031c7ec49338dfa1664373823304aa48dc2f6830d183a11ec23b9351186a30946178c2b03f20b8c2d1813901aa24cc0d953498c961bf42cc859f0dce09b413485ed26b53256208807100da4db41a586790dce018c3d2864b046630649b5813926de09b464a937502d631b46288c610402034c019934908ee4d646329377186d4dd609c841100da019c0308ce31936333410080d300664dd404e900908ee03b466a8c3f26ef1aac01f907ca6eb01c49b9c01f02194dc6824874f108e0cea9b7c063183201c49b6834b0cf21b9c3d286fd155631640b48be104aa0c340894aaba6d6306437e85990b3a1b9c0bb816b17aa31b412a8baf061a3134630920f05c6168c633874f15554db61a586790dce018c3d2864b0dfa16642cd82330c261a9c363826d04d232544b0820f061e18640308411085a17b49b4936b995a05ac62a5369a6ca010c9b1d36303fa4d9e64d816b18a14d96668816b18c54d8e09c936502d6) (ReplayFast.packedGroup 6 0x3f7c2eb406583da0094032880d1dba07ec74b81970e361c740e5419780ca07b4012880d1dba07d475981e70e7e078c0fd8e97032e326c64e8fd50ff6071c0e593c70cea087c21393ab04da02649c547fb9bca01940f68025101a3b740fa8eb303ce1cfc0f181fb1d2e065c3a58c9b193a0b8417984eb01fa39a43fd87751db11fee9df8e2700ae01543fd842708523b4c76b84f709161ffc44d858b0a751fee9df8e2700aa01440f680e7004e4e2c203848d016a367499c87ef0ff6122c0838ed3275a05b4407cedb08f6351a406c19700ca1d2c9df8e2700ae01540f68017004a009c64d8c9d0ec210b43b68777112a3f5476c8eb31bca07bc74b923b1da613dc40686031f264ddc170848b0fee1ffc3f5889b101e14da406ced9277e389c02b805500a2007c00d8017004a009c64d8c9d0812102c2468503218a14dc38084a9112203ec6ce87eb1019065e0328773032d22562e881e6832f019419f81ed002e009464e8edd03f607d474b8eb31e76071c0e593c703ce078c33a821f112a4eaa032d3d3032e01946f2480fa77e389c02880271936327428193cb080e17342468bc30e02367407e880da67239a20cbc1ed004a326c64e81451faa0d1c9c992f51d6501969e993d11db207b400f801b002e00940138c9b193a065c862880d101e3acc0f381e30ba21d1c76e870103f6492c16c8e97038e072c9e380650cea0f9444ac26d08da174a407d3d11db2065c28193d3277e389c02b805500a207b40138c9b193a07d40f78edd1d2e48ec76984f7101e162c76b86c51f3a3e6c034924a901f22549ea480d83da10b420093b6832f4efc713805500a207b401393db27aa203440788010ff2065c0388427068e3b4c170848aa7b7162c76b84290936101a9e9d3d30685065e0138407091a4efc713805500a207b407380251786126c6ce8ed7275e162c08c8197101a1fac058827303a6078c75953d9954236729ebc55d0ae14f560cb81732732351a9e9c6e90dca326c64e82f30e463a5c0f781fb1d66410c76e53d183da05241a443d780ae07b41e083f507f20f5c2e084b30c3210dc76b41a980ae015424584f703514f3e76993cd88660fa29e5c42d08154f260a493c0a78f071c97c81caa78b11ec04e53c382921ddc9e0c4390a8d4efe07693bd9bca4eee07a93b982ce39a29ced39d1b394ede76e81f527614ed605d8d9ca767116422d809d1a8d4ec60f38eb2a75f05fc0bd8e2701ea39a29d6c4f707ca3b4a9d5c3c3084e0f929d4c47309a54e9e2188542a74b10541fa53a3909220229d0c20706814e7e03c80c501594e7614a8ed0a73710ac2035399993632740bf9397a51636729cac07f01b202729c9c1f303de3b2c1808e96a72302047a4538f81de307292dc04324b54e3638e82d51f994e2e00b801b00e9005600a801900e94dfe9bf810ca7133f5408642f386060bcc380538780d201b42a55385807e04b43ea8801248204729c1c0f9211d41ee21a849b20f54e06087937f9f9e3f529bec47b07c94dee3a0873f08154de602183c122553e6621b8f98a6ef0bcc0e55375842a18629b7c10f05ea0c14380536d8d3a17629b4c519201a1cfc163536585fe44229b1c2ff1f4d4d5e04180850ca54d4e21a814324dd411e29d9047067548ee219923aa5db080c9765351891e02b299ec06b00e6027c01183e4a673061450153178782170c1fb531181b23e0a92ac43509b5486e39684df0e121d5447588890a190a3e1c99254850b0a141478652905f10440368859105e116404e51238a0e046a7dfc0e108d6021404f4f7b80de01c42e8861a912b225429a4f778082346e3f08849066931e625290ba985307e418e8334983b051c0864bc38952101a5cbc06d1eed2aae2c4844f0ad12a8e0f7819903612a8625490ea92f721a4824800507e9204606988109267448c2aa48f181120a1405e48c1884e12a489b48b781c63dea43dc033083a41222e2c42f08e20f921a5c07d0155019e4788d1b02d6348a031c7210e3e072a00ec063003a0d2c0778067036721ec0bb816b17a9019e1a5867900c6007400f81b30976192c262830126a6166407780670f8a166c04e825500da185c55544c584d209bc06f809c8977192c2cc859f1912027403580df039609a21a5c01d00c60d2c07a8c18869706cc00e86790dce018c3d286fb0dfa03fc19bc55d0add06ce00e801b0cf21b9c03180670f7e1f1432581b30f4a1bbc32486fb0ad62a8c60c80f5066e1dcc3ba834b041a2f0c19f84bb08ee11c45cb826d0a4e4b6c03a84c50b0112ee33c80630dce1e9403387c5003a2a8c3df8c19066e1dcc3ba834b17860cfc106801b097611ec9a044bb834e192c0d98649090a026403a843b07de4cf42cc859b16462d645a78b5316a21a0438986570bc21cc42e285a9116e23021a5c64b04de11ec23b85990696486c63c84bb02ea041463b92270b462e7a25dc599266a4c5c60e434b8dce1bf41898599069630d499a8c1d1856168c550434b82ea24ca19bc0f500361d2c32581b30dfa16642cd859f0dce0c3c644847b013211dc9a88fbf04d2420c4bd834b0ee24c2c86782131f2a0cdc2088c45097630a4499cccd19b2489c98844bb82ea30946178c1d03f212ea1a5c23312660d2a7dfd3510dfa1b9c18785990b3e08cc12a81cb062a25840f68fbf26ae4ce44aec95d1509)) (q (ReplayFast.packedGroup 6 0xc0c0a488031d961fe4173810684cf099c31f827083bf01b4208842d086e10e42198ed51dae3b647698137032e077c713419788723b642198ed3085a3b541e084371dae1044036801f0a0e065c43193a5091a123c9da41df805e015400f8c9b193a03d4734816d1a8e4a2c04e8d9d08b2032c9bc40ff8872152a052cde5014a4eec71340a7a72e351a052c027014e3b542fb8ed3014a107420d8ed920f63b5a052c0a71daa10b46f2812d007e00bc02a8027014a49fc07f806901861f5440081df003e006c00b8025193632743bb93c9218a0bcc1a340ff885a04b401f802f00aa005c01280271f2a052476583031012201c4249049105e03fc0e582e106690c0e0a481df885a045407380270a26102c5e185d11b3a43049d7811881ff10b406a80c71dae367424e9238814b029c76a85f71da637940128ed909ee029407f81c703be3b2c18185ad0b4213dc216812d007e00bc02a80e7003e009c64d8c9d06120f7442c885b10aa200444987df0ffe122c1eb824f013a4814281811d065e14da1ebcd4704da0344062821f1dae49346ce4309803e116404e8d4708b63e6476b430389ee04b401f802f00aa039c06187d500b24124400889b0ffa122c0b98d4701c24e6476b81190b160cbc29d41df804a071c2d885a1025a00fc017805503be016442a83dd08b20c0c0348167061203ec7344309993632740b38e6901fa1d843804303803e02743b641df885a009c64d8c9d0186033406a80c71a8e3b5c6ce824f093a12ac929923281ff02942d08de50bee3b4c27b812d007e00bc02a801f05c2071424587fd10ba41241ee80c308b2027c0668d46814b029c76a85f71da610b46f2812d007e0454017805501ce00940e582e105b2122c3fb87fd1002206c82480c306063f1418785c10ba21ba475990c101fe04640ef80a527b10c0e00b80c31f2a00940e5842d004e326c64e833f0c32035406385cd1dae3674179849d09d6101a053cde5004e20341818ed90b96141c096803f005e0154073801f004a0f0427b830909160b840e585a107b6216442d88631002029c3ef43098a0e00fc02a80e7003e1fdc3fe886310024124053c3f52246030c24680a727690c0e40683091bca04b401f802f00aa009464d8c9d087217dc76983c1105e1f541eb886303960b641818fc5061e170438e83f910cb140c163482f822a006c00b8025018601d40a48ecb21820c740f180c727390f5e2d083c1025a00fc08a802f00aa00943ea805910c621541ec8459105e21940f383d72181219621c85c10c060fe42818546905f10e408a806902923b2c860831d03ce078c76885c10c020a541fb8d9d091a123c26a8ed6901b104c2fb8ed286133794096803f005e01541848ed90bee3b4c4178ecb101a2194163874b1fb5219600f80c301aa031c76b8d9d094202ea406c3c1087200fc02a80e70036005c281811d101a200c40385c110b621a482483f50186123403a853f0c32033406a85a11a8e3b5c1ec8459262920be21c803f00aa039c0a4877727164f24061850321e5203608e87fba4ca0fe2181c2d90872007c00d8017004a1ddc9e183030c3243148d945f7804e48ea184c025004e0c242e5d23b1da50c2692788030ff204b43fd848b0b420b840e54197825a00fc02a801f086e10cc76b8ed30b9620bc6a3405580aa3b2c1008edd03f23a5c0f98eb303da009464d8c9d032e17dc184419780aa3b2c0f98eb303da00940cb81e68ff713dc1e0924f26360f6a0cbc0551d9607e474b82011dba07cc759802503da065c2e792471bca326c64e87fb0e0203f49dc47fb81f64ee20d4c1790235065e02a93bf05b20c3c374872101fe4f5c76d4065849e4a1c04e4055a77e389c0f6802700ca3b540d482e105b2065c3fd8de5101a0c4c91d8ed300aa3b640a483d78eee0d2202ac3c100ae01541eb848b09ee16843fe885d07b520363fd8de5032e06a416c82e100ca3b549df8e2703da009c1818723279a3b4c1eb8ed902923e223fdc19703520b640f6802519363274079830527261c0475985f78b9e079a1ebc50700ae015424584f70fee1ff43ff886310ba226c29a85370e960f5a0cbc1a900ca3b549df8e2703da00940138edd032e07ec0fa8e971d660c040f38de50b821cfc3a387fb03924f4476c88650cde19ec2fb880c90cb4efc71380651daa06a41708025032e3b740fd8e9703da07d475981e31fbe0c046f281e70e7e1fec0e493d11db2087c1369399277e389c02a80e7004e326c64e912310063b6c3fc9287091620361f58ed28bef015428392fb09ee17dc5cc47fb9dba07ec74b81a9038a0094032819703da07d475981e70e7e0d2476e81a903f63a5c1808de500d207543b6c1731a8d075600f8f82835301940f68025004e326c64e876d03523b740fd81f51d2e3acc0e381cb278e079c0f18fdf0cea44e410f834704da194c038846d07c906a63b680651daa4efc713805703da00940138c9b193a1fec76c85070352168440681e71d6607bc74b923b1da60f044328de509ee0f6c42c886310020fe40ea924e90cb05147ea87618ec20d1a406d139068506a69df8e2703da00940138c9b193a072c74b81ef1d66079c2e085cf1faa37940d493ce8ff7052491e41a98782015c28383f910ca1fe442d81a88edb019401286e5032e1db41a1419783da3b740fa8eb303ce) (q (ReplayFast.packedGroup 6 0x77e1e093a480cb00fc08a800500d60154073801f004e04bc0328e6901fa03ec0778de5005e0d1c76b80d50a7641243ea880710c623a408e8181275e3b446ce9121052a02ec5508eb32182123476a821503be0fea1a3c0651cd203bc6f2801f068d0196097803f01ce05e49938065100d14de0cc81d88613494c04e41df8b863b72052c03308364122032c00500d6015400f802702ce05a46f28d471db603c40798309013a3b4c23b80331dae035429d9048800b01940778e69000a3b5c0528ed9002e03840b48d46814b16b40ef8d9d018e001476b806501da389c09780ef1cd205e401f805501ce009c0528ed51db617147698033083a21ec3ea88070fd614da052c1df1b3a031c03280ed1c4e04bc0778e6902f200fc02a80e72246201c43d80a51da516b60ef8d9d018e001476b806501da389c09780ef1cd205e401f805501ce10a421a842f1daa3b64769912310f6201a0efc0051dae077c03280ef069305a473440178036005c0a3843500e902960028ed7004e171476d400580ca03bc734801f02d2351c1a480331da6001406c8308800b0d2400285ad1dba009c03280f101e614ec06a80ed1c4e03bc7348179004a36742d88ed50b5e123c3f78857014a0fda2d8c34900663b4c013842707ca0d240198ed300ca03bc7348169101d0d26013806501e203cc29d80d501da389c09780ef1cd205e401f805501ce009464d8c9d0faa1fac40081190236140c2d88ed50b963674501834b091a09cc203840f03c601c486083490e7e4dfa2fbc42b00e9172e073805500ca03bc73480ed1c4e009c07880f30a7605a46a380d9025e00fc06a87d50b623b540bc88010236140c00f8c9b193a12a404e8f831db6103c9a1847f043e11bc34f86528b6301940768e2701ce04bc0778e6902f220043f588630b5a3b7401380f101e614ec0b48d4701aa006c00b80252246029476c81470b5e367406c807508623b4c1e0928307ed16be03e93508b5b009c03280f101e614ec06a80ed1c4e04bc0778e6902f200fc02a80e7193632742d787d5100216b408d8ed50a06448c76c814708721dac2a445af804e00cc0188ed324763a5a2d6c42d01ce01940778e6901da389c01381691a8e03540978179003600943f588010232046c2818895080e43042468fc9267203646ce453b8822108c20a8edd1daa326c64e841b08423b4c76c85af24fe1c0229bca0302361234281840689571d8c3b78fd480cb4ef403243dd9cd2059c6f241df92b6351a083c4ab08523b5c06880cb1a8e3674053c4a9205902962e085c327610196713803f014a019476c81071bca029c76a850703bd0f5e239809c86134f1476d41df9dba3b64212801f02e60d1c0ef8d471db610ec03693c4814f389c00f830900da10a42138ed71da64ecc05380651db2379427b803f014a3b742128107005e015401290490fbe1ff442d848b07ba0b842d085a303963a5a053cc9b193a034406580a68613389c01f80a51dba019476c8425020e37941eb850303bf00bc02a801f004e059c0b983471cd2351c76d8ed70612077c2c587e487af389c013853707ae2f0c9d78d9c8a6f009c01f80a51dba019476c8425020e37940178055100e4124255c40709362f0c76b80cb1b390f5e013840b080e1234713803f014a3b740328ed9084a041c6f2802f00aa039c012811909362f0c76b8d9d01961f543f59339016239a413981e31d660c947cb8ed080cb041c0528edd1bca00bc02a80e7004a009c64d8c9d00ca3b5421583d71dae035421193bb02e6389c6a3803f27321f543f588010236046428184070816123434e84ab03c609cc0589396895743042ec81490ec615221ebc0651daa009c83d4065803e37940328ed7068f05cc6a38edb060703845db42718942037405d41978ece1d6c07c40659bca009c0cb807100d2019476981731a8e4df476d40659bca00bc02180a51dba106402a810701aa1f7c42d801f00c9065e6f2802f0086029476e841900aa041c06a87df10b6007c0cb938b08623b4c032c3c127660f640218055014a3b7420c81071bca00bc06a87d510c6007c0128c9b193a16842d18e97039205cc6a38edb251601946ce848f1fbe4c5c759419780da065c9378e26832f010c02a80a51dba10640838de5005e03543ea880104e2065c734427182f24904474419781f603f46f280a51dba106406a8197022a0fbc0128c9b193a09c48608fdf03ce21cc2a142719f120d241a0876305e5065e017805501ce4e12083c1351bc9040e424833a814b02946f28107020600bc02a80e7003e009c64d8c9d02ce05cc7348d471db603d407e80fb0612389c01f81972732077c76c876b26fa3b4c1388ed7083641244038865264d09c607084771e863d220efc4f7275a11ec7694107814a3a5c6f2802f00aa039c00f81df2776389c096816702e639a46a38edb01fa03ec9cc82711db20c0c76a8309020e108420e8ed71da611c46ed4107825a00fc017805501ce009c82487fd112e201c083932705c20b9c2818ecb27b614ec3a583428613030c06a923708ee3b5a181c03f082e141c89188071016412444d81950a6909c69cc812d007e00bc02a80e7003e009c64d8c9d0ed64df476982711daa104c181809d00d2030c82488070a92140c99343038826116423b937901aa3b5a138cc9b193a1dac09680e70a96) (ReplayFast.packedGroup 6 0x24ce3bf8c531265476e39791daa7df1d1c84f53ed812a199c12153eb80de01a416153e99bfe05cc6ad53e78cce18d29f2c21105854f8e11182d5071a0dd29f0c38d22a94f7e0bc8e2ea07b1a0c81e53dd83ae171a9edc3b327b308a41b9447d88da11f432951f7876647da9eac4e127a14f4e73981691aa54f462208554a79f4d5c04e53c982ea05dc69053bf898a020413748b58fce22d29dec0df01454d2631b864509011db69a483748d5f1db41ba46858d0a1aba9ddcdaf02fe390a9dcd2ad1ec14056011901486930d246a351af8e36180c8d793b78b7216f421383c30ce60f929dac72d0a5a1d529d9cdeb02ce39b20c2c42303094ec60a3810ea75f081c0f253ad81c216b2894cfc705360a8c10593509987191c3258651225132fe6618cbf0fcd4e96083815ca73b4e343804cbd8a5a1d5465e8cb9097d4e662708554a72f09b49ca91cea727038c165538d879a13c29c2c6ff06c615a29bec29b20aa0a8a9bcc02301754dde16d92d706ed409681281e48b8f1cac33f85e90b8e449c3a9536f8906121c01d9018a6db32e4476935f8efe138447050698cea094c2dc85bf086641a29a8c0db05954b8e2df92e3038d4d2696b8c7ea68702040504c7f85aa4d0c0778f6518fe0c3a9a1c2d525420724037820d26bd4a8e37292a2a2a308848a8533f84523f4a09fd2c3024e04fc1875339889219b482d531b8cbe1c342d4503785aa40dc0ab84e7201220ba98bc4492001402e0a8900aa62319bc1118268a6074b5c94252fb8bc61a2a97bc21f0cde194a2abc1550f5e1eb4316862b0db2155a97ac7150bde4aba819c66f089e40ca96bc021004a057296ac0210442131295ec0a101064af289ed13d1ff54b2e2f0868aa5830b441be9178974f17bc5d352af865e1cbc3a95047827a411a8dac789236947ae3c491eaa0b71e2482d4003882e000a94ec41326f14a3e0a2936ea43f017c90f51d78b36475a941c6392691485e33b9216a443166491051a38e76468a863c789218d0f2e02583caa2e71cd48b9527f80d248fa8b3c70f22cd49e63c4938c985304bc614521b8a5a486a25dc639097549c634692aea4df156496046d78c4e1b5a8b1c2d322c5493e34d9138a49b1a0496a45d588ee17522d7c0cb0b5d492e0659350a24704cc89145b188a616c24c1c1ef1305492601a92caa48f07e4947522588664892922c439248944563959114a48710c42a352418942437276bc42d1dad1dbe1c7876e8897083c92340918896024244ac209112948f622392d6a477195c94e4c898c72322291cc14524f102be06280aea43b082c90e48e9825a23a2473c20511cd236e3c088da91a70f1c46948c984222322919c07f262123c606d88f0a40b109c97b51b18862255a8bac72322e944de21391369fbb066c7ee4fc780723f1a8b9c3a310a624228b1c21b07460d4289cc74325c9433630186010f9d2e6616c8b98a18305cc6f6507b8c120f8a83ac1530aa540169d585d69f8b154c26b8ffa9f2f187c3128f8e892b02a434883b11ff62444414887904ff09fc319849492f7084483a483d91c220f41934305828a044c18293888a770f9429d83e8823b038405140118852126c20640038086141c008897b0006201c08e4f95838e46c40e44f9383ea168c0cc81ae9e771c6c2dc4edd8d2e0b2214bc22b052e433276bc5d108113b5610485cf0eb21862769c0dd094243aa759c6a5095d172621985c89c8b19bc3664e3d821a044c00f938b037e3e0a71dc0df0b59327606d9120940732745018e3b083a39042098e3d0a260b1a71fc0e108ee48da64eca031c76107c722841d0ee2390226ac6a709a90a4e1498652869705ec1a54017828e005c0864a03940638f420c8e45082a38fc20b8e41082232747cc877122e539a67e682c6993b280c71e8415193a38fa713c0dd017922de10988b69bb7023c04686529407280c9d58c9d88e2390a1ebc0e107ad2ede81281e69407104471f84211c82108c7228a03244a0b1a5ccc2d70055280e21085131c8126c61e1907a91ff066c921487387861712432c0dd09a5217634b844510af19b4329482f8f12458a407c285101b036c7c847ff887e11723fed0050d611fe62148408854301b493842998542191c14c47f78ce24c0a3b7cfd30e421db631f87a48ed724347a691848ec315a427385888bab1e1c23c808120a64d5a032c0650901172e8048f3f07861c0416d802a8b57240c45d85aa8b63008c01384ed02b615a22d6c0811f05024604b82250121122e10e88fe80cb19ec7c1848280ab412444b8538800b00149df8e26800b0014037807319363274032850300aa04b409881331bca3b2c76c84ab0a9106164a785fa80ab0194281800500e601bc02a85431db10456203936d0815041e07e924880ab0194281800500e6009c2838ed5080e129c2058bc31b3a061473480fb01de4ebc02a8207041a08542ec86e526f64cfa02acecb00ca141c76a8027000a01cc281840709363b5c2108055007e041c0c28e6901de37940179049100e1ff407d80fd081604540738c9b193a046486082030412175474b830b1dba1c04173874f1362122c79f8ed2830b01942838ed5004e00140398503080e126c76b8421178636742468107007e045402a80e7030a280c3f788050fc604640188e97041a080c860453b8ce616e21a3c24f0ca5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2416682d5150a0d0c197936d2769308e51182c5054e3b7a499c7d90d6e2af4397894b128e1c243a587450afe52cc5888a8506860cbc16789d1020a110c270877f02a242b449988a12656308c47148db8f02086c21f93e68fb31f644e847e99e9e0d623ecc709157a1cbc57187e916b23dbc5a083a305a61adc3a587cf20ce24347a687d9029e18b41ac47d9a0ce24347a6866b07460b4c3c1814f12a21f641ac83791446085c00e90f911b6295287cc6991f464e5a3f4cae3157a1cbc38489d11ede2d042bd87810e960b1c3f48b329edf0e84169878109c2242e0aa94b50aaa18cc3178f6f12151ade35b88898e961f2a35bd1db16662af45ab86b716823e1c445872f0a5a4114476874b058e4ed418e90f88d6f526c57191db16662d5c4e884df157a468c44488eb11161f5c55e87090d6e4ed41978a84a937476c599874b058e2d5c3bd87e9957a2744169852d09be1cbc38483a1234633ac3f451db96ae1dec55e872f0e1215fc588857b1682274427090ad1142229448294b515c6526c3c693e10c42476c54254b587420b4c0aa93f6a00f1ca446848e591ca135c80354b38e420e3c8e054b18d02401aa3dc77f0f52243ca3d890ca8b71c84a2d830e8b531c842d446df86fe086c32e86dea8af137ca2b54af917222143848501287a1d42a2ac7e7110223aca2a54ada40a1202a3ec67728f91796346895086af0b4410d81ab06ae1794177514b83560e146ec4f8f874e1a3c10e8f8e9eb30ea48a58f58a957376c0ad4951829e0ea44a88ffaa10f1c2426f852d0fce421aa54c4d70aa1529e47188a10a9d13ce2f785910e521df43848911121e22ec45c84f311c543e62b88f1a8d6f439c580844921f245643c6879114462d3c32c837904463fc48cf929f0d6e2d4aa52c64704d9528e3348f60a94319bc135549f8d1a1ea2a4ec66f04d945be80f87d722de4e62a4dc70916822c44511866521c1437e86f8790a5ff07f497f549987061e42a4bc72d0a5a137c44688b90a1244fc7f0549596ae2d3c8ac88fb207242b4a49c57f162152467f191c69eaf195c31a4a97a066088c3c394750d320ae422a931104da40b47ab829d01c23e0418a90cd1c892a5654b8a94a91f467c9f981c50d8e008ca46c09d04cd522e3308860954b1c7c2dc4a97954a12d454b548981424d0c0428568a90f1d14380548585ee1c02a41c1671bf947169ac8526a0db00e401b831290c30cb41ea870910c222148e2906d034e1d3c18581010a0152063499004a097412c3d25017a02e3f42802c601200a3d82232c66107aa19ac3c1869905721d5c10f843d24ae09b40d3809308ca47129cbc2b9272d51fe3cf8ef2a8fb15ac3d2547b91c651e680f91aca89f1a5c26386cc8dc71df43715425a0a650942b453fd898e513ca3352b78f0e1a647d143518dd60b343d2837906a1213e42792b68dc718c437188e31fd24ade48792b68daf40ac9fe890c8c6318c436b547789ae471aa3ac69920754bde34c92f6a8e710c42a5547182b2055c804546f8e3e16fa92cc06d24b151b63c286a31f45438687090aca897512c1bb546b86ca194aa34c6010d99509627684ef284a194aa33c66d098e4fc2a32c4c7088a1212878d0f102354ee61c793b8a387376c8e151558e421e1400e915527c61ed43dc94639bb64e92a30c39122c9517e1c787f7051e1c841c782d50f4a18fc3b64f6b896e3dac856540981fe10e4a0451cda39a23aa959c3b3220d473639792b2a1d31a6c2eb47578cf200748e645a98e1217bc32b85a90eae0cb418690e9061d16a647988ed1176220c2d484fd034e04041894f119e221e7c797545d88620fb201dc03b007216fa874c101034e13f487485a8a7730ecc99f51178bbe4ee25decbbd222d516e19693b4a7f3137c9fc54598892121aa2bc52d28ab3f84a29d43d09f1514634c83bca89f48cc25751f5a6ae028227fc8fb20724f542708901110a240c43884ff23e93de6169870f1ef151362128054a897088c1cd46df8dbe0d5aa24cb990e013de626f8f78a88f0ddc1b9944585aa0e6aa21c22906ee0dcc16d82dd270a191422a845326fa012401552e38e364b8aa20c71b0ef14a563749294a87f045c721543d8bbe0f447b0543b8e7e175aa1cc6eb0de61de2a1bc6731e751e5633186910f293de639d8f7889e71d44279923aa86b059c27e45dd8092012c2ee54338ca209aa40fc1d9103e201a27ac72f059e13d2a18c723105d50be16a91f6a85b066c0f2542b8ce63d82a14c7232369047e034811ea84f3f5408850a9804e00a485454258456089c0155423896a1ffaa10c75d251d41ee391907aa83f1a4c722541d8b261a2431a541b89ce1c02a0cc02907c24b8a7f0c7091fc1505e3198354a76b1c249da53fd8e124ff2a0ac6a5089e194aa09c3d5247550461f48482a81f054c9ea4fe18e5a3f82a06c8ed07a2220c27c540b80e25026037861ca80f12d4356540582ce39caa01c84f2803155431788e2a7ff07149f98023098913fe0b684fea7fb164c395935ea7f71a6c3a185d8a7f314b427e53f78f02228445388e31fd218c41ac44f58e1213d293bc43107c910ce93b84330b714fd6011802702b5468639691a0a7e745d48cf843388660f925c5c65b0cae2e2a9f8c445090d470e08381649f431c8c8e146df8dbe18d265fc66d1f41314e1768cbf1065) (ReplayFast.packedGroup 6 0x3d348c28a4f256e50545858afd02da3da249ec379127a13d465790fd87262872657c4f514fd25461bc893d8c62458a3f4c37922e61a3427a872f0fd2113c585491586f21cbc1d182d30dc6213c45c883f106e3e3c27a832f255e0bb4175875506520c9c0fa80e9025a109428281990a6a226444888211002076c08d868712a122260a993d08c633fa448a906689eb13d42f2c7a7111113d627a87a70e961f3a27ac37909ea0e4c2f286310e120e8c39782d3048a14cc371884f09c2137c45c8a2116621d4410d85df22e647843438b449277054ca0046318bca113c27a83930e120de41d1872f05a61e7c371857909ba137c6578a1e8bcb13d41c9870906f20e8c39782d30dc6137427084df0bca2c3c87e8a208bcb0e4c390878306f21e7c2f28a1b127624f4586821b22e61fa4343864908aa114c3188b148bcb0b4c34685e522e6443610d899289eb1e0c384837907461cbc16982450a661b8c7c7884f09ea138445c8751150628ec2ef8699221a007497b82b9089e391453e84b10d1a3db47fd51558e121cbc1698781106e238c26f913d91ea2a02886c34d072943f610d868d22e53de63468ffa91eb1c2416991ac916b0b4c1d18f970f1e4c0489e483b9a9e05a47374257843e0a72123c24704ae194a318cb990c61122e347848a907319cc80c802b07c212022d4c245157911963849456864305d4886431784460b0a122d36d0e5e0c5c1ce87090e9609141bc9397071e2a1419782cf020a0bb441988391e7a20ec47a8327255e4ed40e885df16660c841d987b90f6a29542ec81d716a10c865ac87cf20564fbc5a84245a6da0c5c1228b4108ca3de41d987b50f8229545a983210b522a143b6c56f28bd16a658084e10efe1cbc384832f059e4f745a885a9169e1c7c33885db0bbe4abc87e88ec8b531c242c888b4864311947bc831726da27443da87b9048a2d043c4894b128e1d2c33b930302a216a45a785990e3e0c8459991a1150a0d0ca13832f020a37b46e4838506d2404c511432189c21cbc29683208b5311947bc87c116a609145a084e10efe1c242c885a9239a2a122d4c5a1048a2d0427084651ef21f045a98677062e1ed49b6894b128e0b5439091550b521db429690c716653de61228b4116b22744270872f062e0e743d6890d203e474a232c24516824db418b87090e962d5c3e587d10f721ed44e893030ae205448b7888b23122ccc9cc84651ef22c02232c94b128e19b423291a1169d4e663a58a8506860cbc1c48eeca34316643c494312342376c86244658b425252122c3170f761d2c9cb87cf0cd61d2c9b687891296251c18b8709077a08a434c93d516024e645428245169e16643fb855b0ca50916232824514454e6633582d527314f5699c8f5aa7331c8482583bd22c21a642b0905aa72f0c5c3a592f58f761f2a8e6d1cd25e94db69b687bb062d4db61dc8316a27b3e5c89e530191f618b47b989088d6f4fdc35b529f8ace416a94dc6a50ead223e0a7888e8edb1c8416a876ca477166c318521b838a45d423d8266a3b7054c4ff51b38d261d1c30085d6a35b0cbc082837d05d94626397852d2311468616a942892170b4c3bf890a8d6f500c35b519381ee04a2191c70907aa0c8a89fc83705d544e60a894770f51443638493f8a1f319643c650e78c5e40e49cc508784223f22822d01f09c21554317935e9fc716448c991589ef3439c7f193d49edf100c1e74f4585ba055c1b84edf8a96149a6f7c52d0e1251522edcf612756176a45ac8b5282518c627391b289eb0cbc1d182d30e521e04427863109e933ae8ba93f3233e07147a2802300d6084ca464cbd86fe458a657c21b0fd30e8c1698569029a1fa43d644f389e64c02652c02502b5314e21f86ad227e1242611c66b0e3e52024bfc90111f6238c81c91ac92670a6c7c08268907b0e0c7bc47d9843e4a7a36bc1530d6f25fc1ac45c7a0ce51ec487862711c50c8e2f7929b24750c5e55e8323062e2d641d789d0862f0c8c18b87d90d6e2af439787090e9627441d58a55277215ec2e38a8506860b1c599832f09be32f2191c74b0d6e1f6455e83230e961adc3ec8317157a1b5c5428343065e04146f7876fa656044416e83708daf1dbc16a855d06e10c8e1c78a8506860cbca3f4317968213843bf8abd0e5e1c243a5831716b21b5c19182c7166614b467588b1121e223445c88e323420c649da46d78e962d0418b87cf16b213843ec86b7157a1cbc4a589470e120eb452a85c70dae0de41c7879f150a0d0c197810518a51b5e3358783220e1bac37e904b28ea41ac2b745c7859a0b3c883838f15090c8e5a0831716b213843ec86b7157a252c4a38323059a0b3c542838f29660dc43a3814d16a252a481543238e960c5c3e78b5909c21dfc3ec86b7157a1cbc4a589470e121b5c5a8874729662a141a1832f195e20f49af81d111da427c2ef92ae862f1f6435b8abd0e961f045a98933058e2ccc2968edf18460c5c191838f0f3e2a141a1832f1df10c8e35b87d90a5a2d4c3bf8abd0e5e1c24959836f14aa088c51182c5054e329476c908726be0e1408088ed28b62a12190c11702a241148868550862f1f6435b8abd0e120c8c16783170642486c54285c707de0e3c9dc8fd316a24b9c323913898471f045a98f1b0f3e4acc1b78a550446308a76fcb330a5a1d2c1638abd0e5e)) (q (ReplayFast.packedGroup 6 0xcbc5478a870f821e7c19983271516335c541886f127a15ac53d432985d620fc230872f0e960b4c12282c70a6619c419485d90fa10ca62998d090c4e18bc310883f0e5e1f04390879b0f3e335c371832710de228446c88dd0fce32bc1bf8833233e0ca4953921a906728642b58a208fcf2d1c2b5837f065228a2371c5331a121e7c66b87c10c5e18842c9859116ba2d6c34d8743292e21bc45088dd127a2d0c2b58b028ce314cc684862f0c42164459e8b350f821e7c19383331672335c4378b31127a15ac57f42eb8e121cbc169878111c223b430087550ea20cbc2ef867105d622f43c0872f05a61c24470888b23461f9c44084f907a220cc37148bd951e22f454348338e4243dc4e942eb8f021cbc169870911c220fc30082eb0ce2222c8d186e30f82275a371c7810e5e0b4c38488e11116468c4ed467185a61c243c0872f0fce220441f88330c0213e41e888e111da1d442ef8461167a44f439090f7166a0bac3e08b388c0314cc2d445d98d2a1e142c885931a122d845b486690e461d0c300900521d217642dc907b1f861b8c2e9828111fd0ca63848329281a45d2199c6710f02054c19948bd8e3e19c46f7450d808600fc2864465910a22e4232446188c215ec41f46318c624562459c39f1345213e1ea87fe909b240c43887fe907f00ec122883583222772318c5e30c611ffe25987fe897f19fc2f484be8daf22b42c646b7a0c60d32230c461048a1a2e0c889ce88c31cbc38484e10d6e1b5c23082d30d161f044ed46d7848a1adc397870909c211841698153208a22b42bf89d70dae27223f4c2d3074245e23ecc7090e5e0cbc47a88350ea91d4e34184b70d591c2e33f86ac8d6f00ec35b8b4c8667138419388a10aaa1c7c31783328daf12dc86d46b780761cbc16990a10d6d1a2e0a984e10f02526448088fb21ce238a318d11f212118b68ac88b325f51796893909089e703e409043278ce21c7c2998709110a22e419344e387a2177c87743338a661384384935f066512fe45e909089170cbc51d44618742242a1a6c2d3214d0cce3f388ed11020c9ea29909085d7164425f895082df196c81e403b8076419a0b6c2b91c8900ee193890d1e9a00ec384834c807711842f282eb0e420c9c4868f4d121e05b43d3872f0e96091482583330ad600ec65e8a190c62289201dc72f121a3d341938461048a0ccc48788b90a661d5419690910bbe1d2c2f282eb0e421e9c0b6904b12261f6c338803b295e2a943e78101037a0c3c37982d90ce216643c1856b184632f41d182d3124e28645138f470d0e286c3f4850502de4522230c327121a3d341a6ccbd14390cce1d182d3197a213451042eb864e24347a68cbd05d6284a193c5e5121a3d3480f816d07461e9c3a582d30cf20c9c38186d30e0e1c2438587a5164a29fc36b8b210ad61f3c3459229291d0ca63a581c5233e45d49ff8ceb25aa177c9d58647043e1d4c972832d25450c9e1a6832705a61cbc1d1890f107e118445c8911118a05b43d3874b0f0209143e78f67212214cc2ef875506660cc42458329128616442f185f311c62d1427184df0c5a2cc2245c34d0e5e0c9c48788b9048a42442ef919f0a661d542f2872112261f6c0b6947d0916522c0c889c689172c0c7a38b13089e242452b848b029e274a1a6c3270b520c9c169872f0746243c41f846111721e0484885330bbe1d541998331065e24bc1a68a870b2213cc2f185f311c645545458a8909c6137c316d3ef03a20cac0ca819121e10d36397890f0a66179433c890d1e9a0e8c38f94af02ea059c8c2432785a61cbc1d1890d1e9a0c9c1a6862d16410c9e2f2823305d629fc390890f02da0e8c3d3874b05a62c8ca3e8afd0f9e0c9c196868b164a19844278b0b089e2424527848b029e272a345c1c5291e4fcc1858069004e0432193c8b9107e1cbc19387550ea6074429785df163e467c9f78b25222a2c9a175c90f117220fc1d1872f05a60cbc17543299686467c2ef90cd0d8e2d143ec868b14a50bae9578329064e07d4175516387860f9a88bc2b90d9943f634b84ae9ff712dc3584fc58972196c3584f978d021ab2518c65b1461213e48888711ed224347a6884f02ee0d4a318c6610c61218634994688dc71a4c3008f6108e21b32318c8b910c1141634b91ba88c3010401f832a85db1ab4a1e846085d7243c45c8755121a3d3441b837d25823e3c17586e305da18c4282880911d13d9e39787090b8d1a3e3c0868f043a18d2430c53310c21d52657c4b9222e1ab2426c153109a18b22e3c2d30f02171a35bc1530d6d171e27085c6952705dc6ae49518e0e4afa49ec4b902ee118a48ac4b9152524263c1929a8d6f1e0438484e10d6d18b61ac862d0c663f1244fc6a5239d18c60cc8630909f05a47b44557913e3d3c2ab4705843e1a6415c829a8ccf02543338f6689eb1a6414e416d82da13d41bc8b2d0e5e1c1445a47e985a63e3c50883a322e63fec48682171e9a50548c28153144105b64a884f521fa13d40b6870b14fd05b63d3874b02da1f3a318c8211032076c88a81ae82db0de439784f502da1fa4316863112111fa61d18ffb121a3d348c2834d82a62c820b6c37909ea24f419783a305a61cbc4278837122a19ac17682e10dc613743c1834d072a00740b6862d0f3e1fa20b6c2d307463e5c7c791731ff6085c488890d10e2) (q (ReplayFast.packedGroup 6 0x2f528a6c4390e5d4526036806b0e5d450e0fc81fd18e144fe37786e70d8a1de289ec1fd01a60aca893c47307cd428e1c390a2976b2ed468851258b32166c036806b0c2d447e2cc859f04a6445610581c897772eec68850ff9902168c67b50f7890e0faa87acc7b19fe168c67850e981ea4cea873c2e505ce3a9a86dd387215710d426c4ba5974a2d525d9caad020a2eca836c1d120da47025d2c5a91749429e21a854aa13f16a45aa507b94a60a9c5105067a8960dc2831c2ff0681413e34b804b008a11148274a1d8d1a28727f6c60528753f9687a80ac9fc71e7c3e84fe1850a3e427d0c09d014619bc9ab4f57863e07722fbc04b0bed3b7e0908ede9487111423983c3095d26ee4dd83af075a26924ddca43076226ea785c6790f4932fe0fe932298473c2c6ff84f71e291b56a0b86d4975b1f5c8cb4ba9a57623ea5a2c1731aa92c9638890e28e6f02e489091988be71cdc2f9495183a21e1c3248455289122e6270914c90530df40a9916a903b16447ab446781c23e6222fc4670c46117a397c59b0b321862396c3a324991cae32c878e8e43083c0e4471d85b608b41bb4703a6ae026a318c1691aa117d66d5817f1c7117ce3448fec85df1c5c08282ee8bcb0e349f182d51f422f1487f4553810200aa296d15d0aa50c661c683188a1b1e1ca0d450b848a26ca1e9c1d1061a0c14189431983a20b548368c2284ff112427841d1997e416c0e88b250e060b8440e85a909be1cb4296877b0cbe3e8c7f189031202241445d8885111a22e43ed83d3175a14342858fe1276a17d418c8ba883a3074483d857b0e3907462f98cbf164a416c2d485e51f46240445c87030c021c8439787510bbe254431890630e3a1b948558b0f168e240c43c8829139e2d141d582eb213e0fbc0e8827e8e4332fc82d90670b5117ce5928cbf20b616a42f985e59fca2c9465f905b20c616a4390872f0bc6179497d4721a156429c65f905b0c0241ec831871d0e421c0c5b4857b13b61cbc5a590ad0e5622841f788b9224a0baa855d07b0afe1c72853c721163542862f785e316c909fe34880a904fd4256560824515d1418e831907ba0b632fc2d481911399418e38e857b20c5419e0c889b2a0c7207483390628be73e8c2f98900a0c72c9482d8cbf0b523e8c480870320c6416c65f8abb048a2b82833cb2520b632fc2d48fa311f640e438e86eb20ce47dc0a691c70d15419e592905b197e16a47d189010e06418c529481d8e4242922f9c70320c5169e020881c87a70f4c2f985a6a0c714cc270888522b223ec81c9435238d1b860aa91cb0dc21542611cc2327c5416e591900f8322272a447c383111d2ec6341900e8e5702a45d890ac8c631cac3184c2398464f82822c651090140f62ef83ef05d5404e1d39012910f0f54896888722cd404e1d68ab0959b2bcc01d8acca01f17bca035007a072450a802d0ad09af135ca4f4fe58e422b1224ac69327de175c0e884949f8703bc0ad449587de125238ec71d0e421f2a7d1c65f25213de629592069d873b6c6d782791d853dde87d90ac9107220c4564f4189be3d027b3c91123b13d8e8558ea09e8314ac27c4edd8bc228326f7c7351585342632b83d508823f4425c8fe48b8f1cd42e34ceb8d021eba65fc71d13b2064438e8b5491fb12dc94888fd1ec532f6a489290964b1c743918b2516bd22d639a88b496fb1a643a14b2596fa1c8c5924cb98cb24a42657c4850aed308e1b5905b277e06e480e4bb1914621e48df4bad805e00cc2804ba98b1a04e406a8d1a974f19b441f4b7d96fa16a25c5c517058d2df6391819113a52d865d48bb10bc62eb25a1cba716f9253e4a785fc966f401c581c4b91ed92a9e215840a954b021c0ad4a8b8e821de2540c711258d29ee2598f62945312dc32c858d11fa1e3250ec7290f511d5e113875694331b3433587ca850308140d0828103c520760f78aa6900b201440e926a934701e4055497f84b238ea4a1c25325d924f606d880d1dba02fa497c12702421d0407c492781be0b2a485c445098e120247ac83516b123ce6ed815c91db007c262c069021d09be111801d072219ac3c4900f098a09bc470c6bb26ad23767a98387035644fc48048d9845245a245ec4e52179222e98d909522b121be0a9930890c300ec1228b2e909f40b413545578752155a41fc78928e920ce3c38fa28fcf19cca0c47d9845a4dda3abc78728291d0e3c38cbe8dc719a443046718e663de2330c787247518be38991fc8c4319b4a32461d8f061d5a2fcc6591715176e3c490128bb304e49ad45cb8096172a25fc0311eed1186035861c866719844274331873e266a193c43509a50c8e270897f0f1e188431188e311423d02175c74321d1091612282eb09be11843849499070623ec7b987e91399091619182450a66118417584df0fb22a02191c2450a661d2c23082c705d6137c270883f0e5e2cf459887c10e422ce4193856b0f362bfc25c865b064612fc59a8b370e86176c2ef909111e623343a9857d16190c9e3dd8f1b07422732175c7090e5e1e0416982eb1fc61e2c230874b048a0b1c29983270b2618842ca8d090f1a15dc4808459110a22e427c90910eaa107c19883d910be22a42fc83298d4e1f42193c7090f02238c480949885d720fc230872f0e960b4c17585910c4218bc1948343048a0b1c2998d091972) (ReplayFast.packedGroup 6 0x167c642921d03590fce0278c2b03ea0fcc61291ad183e05cc5ec45ab81b64b021a5c34b0b32167c90e84bda35a32121f9c04f184a4d341a5d1ad0359013e6128549069616642ce804f07e62ebc0a28c6717d90fce0278549069616642ce8c3107d611ec0b98bec809f013c2a485990b3a0fcc1f58549069623bc2c5847b02e62faa1f9c04f0b1630942a4834b11de16642ce9335175e05148c8816917d5013e2a485990b3a46fc2a4834b11de30d41a5854911de013c6128c2b1a1e12f4636813b065a16ac5e08bb507e6016443f8169113630b45e28c62913723bc44d934d028a255c8c8923f00da01cc261848f189a2fec35386ab18a20b2c96382c90466313c13985f0913712346178c1b0986123c3558bf521da30821f9cc6d02760cb45da805910fe226c46583f2978333bc2a445ab86961524477804f184a30ac68784bd18da04ec2cc859d005e016443f889b119605cc5d783f382761524477859b17d62fa4261848f0d4e1aac5e78bdb01b6084416592c705924bb45e08233003a2f6413983f30be217ec2d58bc6897b31b409d832d0a9223bc2cc859d12ae0fac038847b09822ed402c887f097a2fac0b4817323212ed60178031005a2ed45e84c6da35a323261ac0c31822130403f93c4985730d46158bf2986b1524677834a984b15241a585990b3a309461a8baf17e530d62a4834b184a1bbc373877911de16642ce83eb08f62fb45f58bdd0e9e162c5aa4c25984a30ae2a4817302d230d46158c6c984b152487b817302d230946158c54a1ef43dc37786e70ef215240b991ab1862255c0388c67a47e05a463351ab8e9e2d528c8cc2f247e319287bc549069623bc87b81732669343e6878548a1ef15241a588ef12ae01c491f8169266d0d2e2a4931f0695185e2cc859b0c2e1cba650c4cf224931860ff81f703fa320c9a68cc48c2f44fc30b4bb597ae4d345ee434b8a9216642ce86390696192487b434b8a9232841a580d51a050d2e2a4834b0b3248146308ca1176a4026634816718652ed637d86ef0aa6149c6668d030c8218e4619817519ba25fc3668bb516710d2e8d5923f2356044c1a582ff1f1b31a40b58cdc981b011c804434ba37631842a48ca10c821bf42cc86390b3e1b9c1a586cd243a3034186434ba37632ec2a48ca118c2013c634816b1a0634446608cdd1f1a0804183809b04b2320403f82c500623054139803d23220d2a606c09b003e30328ddc113235746ec2a4512782f616ba7ccc0d3019a2f6a646c04300823232666cccd19f932ee09d81391975233e0f688cf0359304606a8c10953716a454d4f8d8dde1b9c3bc8f8d176a2db267cc6cb0fa13186630854899ef16642cd929a99eb1f0c1dc4cf3842a3f224b0c30712c133c65e08b548fe720843f94ce58b32166c36490ce999b342c2838c4a99671eec2c343458e1a0d12650c5990b3a10bc8934553808e03d42a94c618b3216749e64c438f3e15ca615c0ef181b255c038810c97cf079c64949e78dde1bec023804b0a4d204602291aa8a9333dc408854926764b9461586ef0dce157463089e7183a05ac0b48ccd17ce11dc07093651f321de24f3d33b0aba3184408801f060605a45f3481199ee152499d855d18c205ac6668c0d02d22f9c67992e51856204467a842118864abc09d89e701d632849769093264d32862cd859d0a06141c9e58cf098874b9461586ef0dce46243bc4811a5ca30ac4a687710eea4d6460e920f19f21ec46598c43188a007c18382010272279c04d935510223282606ccf301aa1d2c9728c2b0b16064c67a894d0ee21dd49ac920f19f21ec46598c4505c20c1c10093551fb1152667b854925f61f2a506c4770aed27b621a936093cf4b94615817902fe318401b8c0c8a934cec2bd859b25ca30ac9778c430f7633940c089d5267615ec2be87bb19ca4b9461592ef188606044e6859b0b3a103c67889ed25ca30ac9778c430b32141c1f98cf513ce051c2a485e3087233e24f6ca0d13fa0fcc4f6533b99ee4bec2b84bc18b32166c5e0500981da4022998d3731f054c063cf87cca5f700749728c2b25f62f9c8e6930118c14c6e23b811ca5f705dc97d530182d64bee3cf8ccc806f011401b52ed8a6a180429c52e5a66233dc0ba8ccd25ab15743cf85708aa7167c2ce80350aa54b1e1028289119d4b0614591208fc71f8c3f780aa8aeb15742ba52bf8a2e049a95dc04103ea1f7a95bc02d1a354abe9ac8c429ae31bf4373911f061e35c2953c25905894a8e03f809aa537084c3638616a4d70a8c90d829ea49b0e8c5224c03818e034c6014bab8bc62eaa91dc17902f62fda90dc59b0b3e08140f352078d4e1f3201bc0370b3e167404380ef005547f62cd859f0412079a57cc38906fa2be261bcc4f186e0c7c62a51d99962322c18f8c40a3a70ef41bb4c95995a05d464a85ed184947362f6805b0b59472e03880730681470638690e29a1f1664902404f809e10942118d00809f013c68748ef8b32167447751bf88b20faa8ddc07112ad16ae32f870d0b564562831c14520c546b62cd859f25e1468e2cd859d081615e420451a184224e4a8ccc17717e5462617f85eaa2f305049c59118a2eb2bbc1cf8ac6a2e700547c1516f82e605a460d516b84261cba8b4c5990b3e44528b3c06d099a02728aecc3702fe2fea0f2c20903c945566268c510472)))) (q (q (ReplayFast.packedGroup 6 0x2b3246ec71111b935c638790e099d31a5c6744cc38c9e330a46cc6f704e920463c488d88c2f0ec4408437b886e185a1abc37b06ad23be20988ee8a6f07bc29b4d2389d23dba4d1c0c51345343e0e89176905f0744417430d83a20c32189c1d106250c3e0e8830e8e4b0744392444b83a2112a36fc7810dbd31fe0e88c7e897f07dc25f4cef9bb63eaa674c44527f9330e31f8cc2827f074409f4ce592ae3eca38ac71723fd0d5e38a83568e471ccc7ac44338e4610ca001c1330005328e019929c991f012490f4c8583a24a82633c65b2845250e1838942979716cc5d9c3c727992ab612a8e3a87e703541f9438193b626fc1c08992946f2ab45d98a3722962f2a632c38b0712284a631c38321bd314e34b84c70cda11243c3856b0af2519c24083d1009e4a2c9ab84af201a4814371809b0fed313e38b9208989b246ca389052988f064448f4c25984a247a61ac7190f4930c60bd8d868bbb1d1c2ee4c2b8dca1ba42934bad975a2432612c1911295307e1c787f697cb04ec09c875497634a2c2574a7b99723fbca5849fd90c2276249ec285127927de0a3936113ee1d042a149f7828e497247ec4ad094a194a47cc39907360d8c188c1d1062121a6434860116aa14ac4fe486993e627c429789f690af050409081270a4a03e2406c04f17ca116c67447f1a0c212b440643f5893202fc05d84d909a6022434c8856815b036c89080bb088a0a12006c7f110d202b400683f481a300b406887e0915f083418092d124711f7e20d803301aa04e43ef481d805a03143ea47fb810215740ae47c980da01ac30d472b923622dc36486148d3f1d743b4810685db106c2118f1e84eb051c3fd421d923651c4286416f939a275c34189c7087e12d432d82ed13ba1df493890d313aa244443c88cd0e561cfc612869f1336087413a881d02de274a395c9d7138e196c25a868313ba434c48888cd0d5a177c438843f13b21f245d889d3255a43ba176c9d7139a1cac17689d08e5727344e888af14f6272a176c65b11f108764cd89bf043a1e044eb89c70cb612d421f8683091a27741dd90d3074e244431a84d119cd05be32d84b5087e1c6c34188fd13ba1df493890d313aa2444486873f184a21c443c88cd0fae18dc323816f04ea0bb415282a70c6a024c4c986d104da0e441bc872b13b523f632d87bf13a2276c47e89ca91f321e460f88f913a9309634188cd10f212d46294c1f897221e44668753207a10fc3418490983709ec13c8ec4982f368c6cd82771b6908fe32e8219054e08fa483c91b0df241ac81d485183a20b6418945018266046a27dc5010da613ea2aac8511fd2229448385550c461e4a609c2290535304633486071e75301618e8c0898071c4487c4c018cde3eda5ffc1050a66382a145c28b1dde0ba46fb4bf783a23d925f9c2d11f1d0a2e171828a97d71a4c7f64be98e1e3dda5ecc70f0cc643ec7e84bd39fde43e25e7c911119a3e5a27fc65f0e1e0f5427f4bc9807e43ca50eca1d1fde462a5e3cf471eaa28725e0c6d911a12ed633485be95472a8c2444baf8b22422a573c6590f251b8682f86330dc1251e32c88fc9237246c0c8894695ab19ec1354aa3888a1362538cd2302d2372a4c6c1391be5262e2b3815c930715f405d495b884e458a463c6ab08460ac244dcfdf239e078a409ca5d10230ea452247fba41e07449c444c18f061e241cb434b8496454a145c2e71c0100d601a859f0b3a2042029c6ef0df6149c214931c8073014c02780cd018e226c1a584c1179e2ebc9638bf317b22ed45f483c10b860a2c5e98ed317aa03ac0bc80390ff60fe493293268ff72ed45f485030a0e2fb421a81470a8500e61a580cd05162f4c02984c1018e2f3c44d92c717b22ebc5f98bb517d2170c7698bd502f200e402783c1008a030c37e859b0dce2f441a7850717da10d44bd8d7117ba0c445eb82e7063e29c21a7c7fb11d10a2e066834b113613045d78bf3018e2f3c9638bd9176a2fa42e18039008a43a41454039809e16642cd8039118e262a145c34b019a226c0638bcf258e2f642608baf17e62ed45f485c30c961bf42cd8bd510262f841ba8ae7069e0a2a463c5a317ad204e1a580cd1136031c5e792c717b213045d78bf3176a2fa42e1804f0b32166c88f8bd70b462d6a145cbe5051649021a5c89b01aa231c60892a3008a4b1c66a8c8f0696204c2cf8599243a31f42f68c2f130608cc71d481381aa231c44d8c11254633540b58c6486970354463859f1136166490e8c7d18224b1c647819900fe4a8c0618813131a311c4ad834b19d1263601a8553181a30624adc05101860c9494048c79136486c063895b131a1fe4607804f11362ebc60b859f0b3248745ff85a300a6014460085c315462b542fd88c70d9620548d082331f252b56108859f0b32487437e86e70e961b2c4648c6e9547304c60b86ef0b32166c3738779180a1d3c5e4498d818e256c3fc8c0f009e226c5d78c170b3e166490e8bff0b4600d4061859b086a4d4c5fb921b1802170c4c6897b180a0c7c56a41dd8332014c0288821103222a40ee8aa3065e17ea3fcc49b0ff12ed624e87f98b3616743fc4baf886e3392477c3c107e9207e40f81189137034c7cc8c0301aa256c651454982864afa1f9c41520910d2e14580b8809f15248d885490b3216749e6804f184a0d2c1f941ad8b32) (ReplayFast.packedGroup 6 0x101a543c2e3150e178454440af903a1fac0574e21808601047104d7b808200f46bd4e9f9d3e07ec77d4da58092081403a4d7d9b4a06046be4fd7807a361a7dec63f044e087c7ca4e9583f607d474a4faf84023f5a4c6c13b1319386e70d81811d0517c609785f09af301147f44d4b8ee21f42369cfbd05d51ab635686d3030606046bc42939f5e0a4c1da4d17819a03546a549df897212dc4ef40c7819a03540638d169b7f04e40978dbe94cb170c53251f3808a036403a4da1818e03546d04f61937e0e8c4ee4d69a3e63d846b44f35841608441884d13819a031c689416f82de27226bac9d90bde274a551caa309b529861538a58816b02d407248bf9ba205ec6ba45558aaa22fa52fc4b51621291e3538a5f148e2982796c4151e593c768a58f810625395e72b81811e393cce799858b1e69482611c8a249b0700f46c145a38472168a8ffc7750fa1370e097813b1b8547ce0bf81831b8147c62cf86390dfa3e5418851a994460a9c52a4fd7884a4dc20cbc19702493d860c08d6e9ad709dc13d8d6a9d9f038426d4ebd8a4604a20c3c0eb030d3ade1ce831b053228fa758c81f14b9242e336890a8ceb19d474cc71b1ec1190e3c286430c761e0c3e587cd0ee21b322ffc7850bfd16be28185ae9bef0bec29d47f58c72192424245af891e16bc3fa88ee9b03074417d8700985307e40fe8e9894e329c461481ff03e23af2614ca711d6207d47674a7183e608040fe8eb69087066c7eb48418a3e37da40ac1430bed11d623a8ad887f7141c891926507f51b761448119840a078a007c1f9063a30a44208843100220540078118825b04b418e8c05066b4e8c19a40678dba05dc033489d8e8e149a36ecd3514e11b4e70b817f1b1d1b461d58a448d5b05f40bd81791b01002e13c800a8d2314bc44e88bc8c6b199410c877b08861a4435686351146240c85e86d323511ab636e86d12599138e17a8fa688bb196c466887108ba138c35651eb8e2e47ca8f3cf1f2001241e37e8906a3cb475447d90392015476e0e89484a37f03bc901424f849e46ee0ce81c6a36f192432084aea36b021c046829ea35b2f0c2549378a35711ec91b51a181c210bc9d45089886e42228b6c1d122d94646560832f16d945eea5891b71ef145de2958f6d29612c0e2958b032961380e7558ef305ce380a8b1cdcd02e634da8afce0302ce3a12453c021114d452e0d181e6a08f05e40bf8d92959f1cd43988733159d3fa606d80749e9f2bd48ed89c095eb053c0a88af48d3b111434e84ae97a7069411888a7803e0b7a36fc0950cba086c220940f02a61aa645188a710e2209c7f4846327da1aa436f4b45859e1cd4a3d4a699e9e33aa104c049041201d2531cb4502ea2f4a523ca69096a298a51cc1f3208d26ae2838538847b08f42d1c5a314490e9e1d38a39076226aa1d3c3ad075e26521cfc3a715ee2b4c1cf8a6a874f0e9c52383ad15650e9e1d383a3148143e613c82b0802b00549c58162a1ef01cc0378542a1e7168c20f9230a1d31c8418646af83a20b541c786aea1cb188c369854ea1c33a8477382e71bf115862b0815c968b2d146fc50df85ae0722864c4e70df1424e06080bf004201ac0f1501383a20e3c825495188a625423b5c76b0e593bbe1e981d100de08349c4830e868301a41a04be581de05725e9c1771a492b66038917a95af083c10a83108e17196c25c870a95a316dc5b14acb97a652c2561c47307c90c269ab83088a7304cc29c90930a011d563aa8a54918f29442bf8a4c8eab06444cd475181aa1d543a88be522bd189e3158627294d207e809924d147d1b662cc871b0e011b3e36786d91ddd201633a8f3a8fdf07fc463400b83e220143f780ab0012002c40f47af828e4e9a3c6c20b0619187e48987ad122633ac3c6861f23c91e36489890523cd187e48987af1586187c3c689130d1a1eb4458873315952b0e3c68913205622c456b461f8f1a187a1acc2d302a60d6230fc91323e2241430f478d922622c43e291f11585187e3d687af11621b3c30f878d15b12b2e568884b1595431e09e8d1aa18b1e0c349866b0ca5430e21b84da8b9f173c7c04685854e1a12845c447079d41b605080a3003e478a3f3c6730f12194c800822f0fce00aa835c75b04e941964a281911231417e303919ea07b02040ad503b841a0d0281bcfd52761075e1d681d686af053c1ab4fad8f66509a0c3c18702620c746d193a31f5930360f481eb00e600a4204491b923630324a8c91b12a117de48d85f68a0b246c2824839923620e280ec91b253d406e48d94b2a033246ca1250119236510a7f7c91b26713fb648d90369733246c5cc497b923625ea2e5c91b0b9522de48d88b69fa3246c9674fcb92364a627d9c91b24dd3ec648d91b49f57246c8f54fa5923643122edc91b0bb53e6648d90c69f2f246c8644f939236430a7c7c91b20213dde48d906a9e73246c79c4f6f92363f2a7b2c91b1f493d6648d901a88a3246c2284f559236407278fc91b203117ce48d8fb08057246c0154075923601d20ebc1d70be5230e34a94508df31e14a43467192361be416e82db044614122f9c5f3118619c2777d0e50aa137de37d86f10dee1ba49794df3923610d48324da3826204620e0c07308e64cf40e083ec86471dec19143f380860fca45cc77f1171366e16a906c8b4f00c42d34acd8b52)) (q (ReplayFast.packedGroup 6 0x5be04281470f76068c91f86a725de05bc81686ac8ba7092c12e85d28be3018402e8542810b1a9c5cb925521ee1efc3ba8771034604543c28577246e4e5404e80850be2166c34d82eb26ae098c40a825d1c9a1eec35645f183462e5c04e8023154e02149ca92370d4e49543ba81150f0a1eec3db84af118a17c40a18df0918b0c3c18586fd04c517c60d18b97013a02149ca86a724aa008c55387b7095e1eec3b892770cea008491b90f70ece1dd408a8785278e2454972400b863e002a0d1c115058e1dd40d186fd19120c3c164c147247e06ca0d1c2c70f0a41ac16387bf022a068c2b8855d00cd068e2f781158d4e04542cd81a30592096400e91b10c82192c2cc83790f762e5c16390f70eea20142f8938f26b2482c14d8b9b118920163dd843524da495423b84a1241630546498ced198209f475b45f184be007432486fd24de02049eb8efa83471dc40d142c9822a46c432486390f762e5c87b8805028e150c21a8485028e007437782330f0a1a9c907857726b24a6c183803924160b241398c4b192632042f88d10900b04545cb801d2362192431c86a7100a15dc98c4805a5f612222fcc5771a51142e28589d888af00fc6c1424da5ae057c1c681ca834710e493a861a82cb411c70e4115972e0b1c3ad8767049a04541288265246e1e1408387b704c2194c98b8363273904563c282c7049a1d9c3ad81070ee22e5c35387bb0f6e045410f845721d605948e782a328da499c6478f1f271a068a22bc785020e15f490091cf04b623ca0b2c785043e2e5c87b90eb239e0a8c12d8ddb0ca62a242b384570052079a08ac7b7058e1d9c3ad8785049a041c87b8771172e1a9c16481150cf6376c2fc857d205205922fcc67b21ee0b1c5cb8785215617e433a8805090917e633d878511a61c041b18260822b1a9c87b8b97058e0b243db824d0ece1d6c3b88785196e19d440285f9224204522fcc785058e41ac2fc4115972e1a9c92a90f7058e1edc3ad87710afa12bc215901525ae078c08a45f9858e09343ba925f0f7e1dc43c287b7196e19d42fc90f70f761d9c3ad857715f62ae42b2870106c642dc7f492a107420e9451f4afba26649341754ab98aee07a485b8dc51d762ae2402c1070ace31f49c68f76849b1edc163878515f61eec5cb824d04a21e14132865326ae0b1c3b8825f100a096487b87bf0eb61dd436990b5053609d48a5926ea16b2e6c35690b50afa11148e050b58b06112404e4afb8286065a126c7b7058e09343df8b970d4e42d433d8afb25f74bec2b84ab995722adc55d8d7115894c76012938ca5f711242be90ab09092bee57d8482a16b0b1c3df85772169092612d8248a16b1e14163875b04ea34a2369d1330da53dde8ed8e109a5342d46e981691a5109361638771172e1d9c3df84310f0a32dc2a1805d02860934402920505d614ec22392670cf60de43dd8f91118b1ab48528659118a1e4a126c785049a0f141f4919f072e3ddc3dd9066996f10c4a2e83e5100a0f14126428b861625749668cb705154b969ca86a7032e37c2968c55b18854b3e69981731b914b364df838313b54a864df819115c545be0399274980725748528c03118b240c46292a097ab0b9c4ae4bd1a2de2f440b38bd4a59726b41be89bea58f084c6bc52c186fa26b295fc1771a79371669781731b894abe75d8abe9837306c60b4e4d861626b472682e8a383274c4e389cd139e47044ed52ad929a46da94dc2750c721bf4325929b24e14a864ea89d313364b2c4d945e193aa17844e9529f86fa0e24576529d82e63582032c09701320192726ce4d1d9549be188926ea5370c1c1354cb792ba429417483890d5632da94cc1391fb14a06102914aa4e3042c937d067072d4976042809ca49b4fec203802903c5461e125825d0ca5426e31c864b04d9420e6b381771e2d3bee032809c9dd337ec0b38e769d973c5c0ba8e0c9d7318f48c34b858c6e52922f7d3e902ee05d469445e98bde17a45c24ea99d22059c7064a89a2662a22130c785020e52aa126c24d04c13a8e10f915695131e149fd82eb1512174a74ec1731a313a5e04580c09c9b1aac9d94df18d5a05ba6eec21326a129861d4909a8347068c3804a2b94c228aa683c51305d51b461d086d0996f3a5c76582e71bc92ad655a84b915790d1e7168ee7064a3ae2131c263068d31f631e9432950f1dc49e042e9950e0ba46fd82e71d452a1e17482e505c63772145c28b1d5128c632c865d146124562cd9083122a31f466a8cb7150e341a174ce9d1be20ba47744d998086010401e8d989c5310ac08a4d27805e00cc0168d269c234f1c0cf8efa9baf06040bf8db09b07010c6c14b8f83fa07dc6eb4b6796ce05f40bc8e2896cf39ac0c08e10952b010c01f8e4c922b1a9c54a84b712292d7e5b38b8f16bd3b760f681e914e13476926812f027238943558e369a2f034c68b4c71805e00c40168d1c97b7266c153899295f710d4551423d809e099c5ed8c9b195208f46384a0b896e12e457d4a099dba282c2f48a089d5f111425742ed882a0bb2718c1811c613a7e74f81f904023aba75dc31d064a3aea76ec5ef1db9411631f9044a49b04bc09c8e30a15316748544b678bde2d9a6bdc03f1af5487e4ef89d09b0b36140c18e469c4300fc7104fe98d4e05ba6d0c0d31b4136fe09a8dbe9df7167c3804a898792) (q (ReplayFast.packedGroup 6 0x30cc5ea8c8088f311ac32586fd049a3fa43df801d072a0ddc1ce88f5096214a428b8ceb1c02244c3ed858d13a111ae353853d049a3b3c23c926d08d6038470387cd0f0a1a845344e078d4e14f4126926d1d9e11e423580e10f06127c534d3571c0d093629f8ba50a7a1a9c5348d2921ce18e42cc86fd236220cc1888aa309a201ac2bc824d23e1439e6948a690d4e40dc29f8ba50e8214f4875838f21ce057c2bc84d0a1d734a43538a690f9a15ec93c815ea1cf05843ce838f27ea057c273844923b614ec24450b58afe1f32534c6a7098234a453484d1130a15e40af86a706c640dc7e64a699a521a9c81b84c10e8242d4083850f1f9a400c882435394d20d4a6dbc043007a36da86fc39324652ec60a3920f07264cc2326c043176118ee3b38147241e043418380270a7620cc835863b0c9a122285ad1b110652e963b880fe959b2d545668ba4981b174460650ab8d4e1f3a823c7450e821f3a81bc7990ece1f42801c7892379388e18e831b1c453fae9d6801d1f771e0c08380810b5a0e440b14e2988721d7c2a34e079c523e0a148c2911f75263e94e8e068bd317a44c74fe9a05a2e6c9ca9233088a242252fca5f1d190ad615b82b500e9374e7f48feb02d6374a7f5c1751fd337fc0b38e7a9fc304e40978e3499bf337c0b58c6a94bf39b43558e909417282c52f4f979c7617ba7c3c93318063dde3558ef79c1205cc6b14805900a306a5c4d0030d61195e32b865d1449205640a81ce931f263c5c44ee387320e5c12f8310825b439c0964ec79d8e05241874ec7861e44741894d1381a6344a690d2cf02d2059c6904eb786fe0e0c5164eb5a376194a754c1490a853a7616d802a9ca702041b1815a9ca30f1c27841a18342078a726c44922fd38a633d82510ca538362228eb28e734d5c7c143238e721c3c1914e01a4764572369c6d301222e626f8c2e7025928c67718a31019236ea52fca5f160128c65188ee29bd7083489d4de582d6059c7004d83821e03c49384d67894a3f826a3c09d04ca4d5a68ec9cb13b62f644e74c31828e49dc1f6914f004e1b6417c810e985f09649de4c1b9d1a059c7044c17a65e30ba543c9c7097227420b2c165208e30c208acc1b182e045477045f9a88e0e62057c27b015d17c60c081831afd0bde17b913a802f17c40a38d67172e34742f881470bf2005c3c2857d0f662a1c2b886a721ee0b2c6a34d1f9a2243fc67692af18951b5e41790368be317e41638767002e2e5c35390f7059634748ff8d4b0be21b5c3d987bb0afa1a843c2815f202a4b5c2b885ad1a3e10d426d85ef11f20d940e48ce52855347e96b90151776041c0ae920108a246d425781e31c511b5e2fc8017172e1a9c87b82cb1a3a352c2be85710f7614a48c090a50dae1ab49198d288daf272c4e889cf1f0e201436b428b85163b6a469c8d31a3e05dc6f24d67886a150a6a3cbbb04e934763df82c695f729d453f8a6f048a2a32518ce531dee3b1c6dd800b8262002a469c17302ea351a2fcc5f9271e28c42fc82c70f7e1d9c3ba87b70f66005c3538b97215643dc2d693d709062bec8d888d3105e09841cc867310292bee1cd8b97157316b42f74a318bf24e3c16387bf0bf2005c3ba87710f6e1ecc3dd8a31172e43ac92f86a721ee0b2c2f887850b5a15dc68e8399073623e47f98afb1572159462691da9a3b15dc2f745f9858e1efc3b387710d4e2e5c85587b70f661eec00b87850bf234740a387af20d6075608681d50fe934765cb86a721ee0b2c68e80bf0176008c010822b27360a6c17581e69a3b2e5c2f887851a3a15c42ac91811ace3e0c23f808326ae511c1cc8c189acf019c7cb9445073134765cb86a721ee0b2c3c285831ebe414c276938327361ab4175910f196f2f6c9d945f9858e1efc2bb87850bf241ac82985828bf32e5c00b80a3058e1efc2fc4c7d98fa356c0b48e7a98fb05ac95f4c039c1a05cc6b34bb1807e3942544ce9d1aed24ce6a681731bd5245631c8649090120ce31c864909112056369830e900b4ecc3558ea88da7437c18545d39e2605dc6b1428b82ee35320d1c35f073105be325926a822b09f475a4017802e0b1a042c7852749005e0d18085013204543c2874b0ee21dd487b816f028e1ebc91f920f26b2005c83585f705c21bf402787b1241606b401c8c45061a00cc12a8d1d04ff3f649b5416f834602142f890f7022a05bc3dd86a10ece1dc43c28445244202643df875b0eea19ec353857d0ae209fc9a984a10ba6201448a86ad0515174e3c2824b1fd6494c90582a285171dc43538f9b05d61d9c3c292210eea23143df8833180509fe2228065236248145d8416f822a1eec35381a3010a1dd43ad876721ee17c43db8933241a05bc04c90ab0f7e1dc43c28c1904fe0bac9fd86d3102a174c933826317361ab41454933813243ac48a864b24164a0c1518fea922b19ec3c28261020e4b9c8f3427fa05a09fa419c21f126509fe04c86a71832483485585f121ee1e1413f846f250e098c9c186ad04960a2a13fcecb268a1a9c3c2827f04963fac151921b2502079c9338833263a1c0213fc0970f0a30640c88e4d04c609fc22388f397320c3a13fc1cb033e098c014802504fe1c020b7c1a3010a1d9c3b887850cea11b43db9220810b0b1c3dd81a3010a1dc40a387af0cea48fc3df816f0afa4bbc8e093950d59) (ReplayFast.packedGroup 6 0x2a141cd8a55262e04141d8869316a240ac487890d110a1f5c27d90af07a216dc5a7479387523d2a243c8350d3613fc0c883790a52276c8ea89050fb6121c4e385791e8e2722243d1d511f63cf4294866d090e415c25889e113a913fe34d84ff0f261f14398cb2106f22cb43988b0b109626e459389e315f91e4e34d87c50d3613fc3c987fd86f2273c5a591d511f63cf48ee8aba8f271a6c27f83790d0f1e4c8f287fd13ca212c4dc8b690d0e2c1a3fed0ad114a244c8d28ac48f27276c4f487fd1372279227fcb2f06f21f145a6852916ea1e4c3878be909fe197c1e88ad093d334744e349e5963647944e4434d8a520d323c9cb75169a2c745ec89b916111e463c990e50f211cc659087fd16591a1e343873093c73ffc82b49e18d26181436649b98ee2258e336944e90df0cf403a44ff89c242e4856434d95de258c3a08379072e0e645ba905f16c642bc47d8f7309fe1e1c2738951158e4bdc1a68a5c89ff23ec81c8901110a2cbc5ba870f0ae22d3427084ff10de13e45848b1d07a2242a3fed0211eba1e4234dc0ff0caf4a4c5a9453ba00e22aa28ac6030ce9121e86c91d48653197c51242f780423292146c9e1096627aa07fc6a701fe0a3417b8329003a3e2a191c5990b362d7c68842f7851a0bdc07f853f0646121c3cf8c2f10264c6491f8c68890f013c1e886490c721e7c24043238d4e0a342cc80ff0b3614f486782f7009e0f4488f9207064630bc2bb8d111a062fbc87f90788647013c1e886490c72406424042f781fe1a9c21a93050afe1a9c07f8435260a0a3407184b1009e0f4432086490c96166431c859b054a23d43409207003a436c16286571b4a1e7c3588aa311aa25fc97592331e7a007c151839d1ffa40ac8478735056b38044dc428d85ee15fc35387cf05ee27942bc80ff056a1e0c3a0871904ea0a34617850f1c0e34a2146c9e505ee0ad414680ff0d4e19dc9f8851304b248cc70682c485ef279417b857b0a2a0ad43c180ff0d4e09d41918c2f090e3e2c1c88478890f0ad43df82f686471a9c07f82b505ee27942bd8783051a19dc3fe870324fa121c24190370f7e1eec1e28f8b191e4d7434d906885ef279428a82b50f060a3407f86a704ea0bdc12d825904a6278c2438483206e1f3c3b883c5086214ea17bc2b50f06279414680ff0d4e3e2c29e87191f9a1e743b882f71fee0c8c61780ff051a0ad43c189e50a2a09d43538f8b0a7a1e743b887191f9a0bdc7fb832313c50bde10582f693cb1e7c15a49e394163bda191c32325d61c0c011935d269123c685d82848c7742145ac432393fe121a15ac2b50d4e42d215ac6a71f0e03fc35385290ae240dc3e687d11a961e143a2853d0a7e09d428785170a261eec3db8fcd1c0e0bac16683230c7601144789061056a17e2191c571054a0de41918d290caa1c0a3fec6a3254e49a2191c9f90ffa0c8c25b89f3140d0c8e4f2832313dd26d6351822925020a8a191c9e3136a0c8c4f449f98cfe1a0c4f447fd8ffa27e43fe89ef1402498c5034f8b8c2a4e1c82e854a93ff111ca0849f393fe2fa44f9428d8d4e03fc21a930524e61114862867721b63e2c3c180e30a1e145424f85791c0e09d4534879f1a510a0e141828d0ca5436e30a890923f1431635380ff086a42d498247fd8cb21ff45734f8b8e32152a07fcf8b01fd40662bd8570869f10541a747a18f424f5a34ec4050d392de65aa85a916f13ac640f91751d613fb61e0841307f13f0e0d2802a9f771e7c2bb41a981d606a27c5c79f21ce15c27c3c57b0f992eee33993f0900b03d4901461b96aa16a4591424d89ce3d7a07fc0ff049a1a9c3e7859b0b32184c2bf90db177503fe07f824d0d4e15ec3e740ff9f0e201421c824d0d4e03fca04806f00ba1a6c30d4ef196aa16a44f9469b8d361e143a28275270e1a9c81b87d10f3a3e2c69492d71bb63bc27c5d357279e29a47c5846d0b7d3e1e12690aa900b09347e190ab0f0a1d1413a93870d4e40dc3e88f871f7620127f5c4f30d593f0e12686a721b60934353930e9f271aac6814ef19f4a381a338c6fd0ce1263609a898c86630e8419846858cba1a12729c0871f8506a609781a88ea719643a9481d807a20720f7c1ef24550a4604482909c6303ec729416f8c8205ba6e1c1351b852b0e2178ac29a47166c86248d98de22362618c44d1a45176e1b485da892b1d1c24a47ef81ae1fba5d8c78720311d260e88fec8b971e242e546439c623bc231dcfeb02c90d4e1d48352849b1dd4126863b0c861d0413a853f174a2eea31dc6a70c76134429e8741049a14fc5d28ecf09b601ac02d80dd17621f343c28503271e40dc24693592712312c634874918292ec69c7878304ea1e74618859f1f2600747ca80ed1c02264c8aa881382d22fba31dc24d0d4e14f431d80e124da2ec485a463b849a14fc5d2853d0c7509362878813049a1d0429f86a7174a40dc32190eb17764412875c53f21d5441638081071ca543ae5d28804a1cf15ec9034feb8a1e381e801815e996f49e41cd47318e62405a409c53f174a09347c3447982be34a2235c8130c2e0e94577424d8d4e40dc3a0853d049a0384936857908d63fac85a446b8a7e2e94353853d049a3b3c81b85e72856038423586fd0c96190423c831104be3e2c7e39233003e0a740908e01196d11e6235824d08f20e6c12f8bd59982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ba2fec3a9015e1fdc30d87c516662b8c5ac8b53169e2c8c26f87330bfa18ec7fe45fd8e2616443c0890f11c60b4c55e43a98b0a02bc1d48f5902ae05342fe862f0cf219dc9a185ef021a2b6449c892c8bfb1f14335916d0bf906ee0dd8b1f0a662cea433d21906fe284a41ac533178d117e1be8a7c875302bc433862f0fee20d459c8adf139a2cd459f868107522c7c6758911117621c4466845e8c5f30d43e7445f8cf219dc50f8aff07aa12e47e2862f0472117a41ac867015e1f3c3fb8c350cee20d4295900e906b220c399883512261f6c2c689398322248654389d691072dc45978b63161212e438983d51e82220c2c6483591a21eb441a8ae890cf161405787c520961ba455581d10bfb4cac2fe895c8c9b314c2c445fd832227645ff89ca837714bc2958b2a816b2b8c5ac8b5718722742057c7cd0b0a02bc05a81bb12723d640ab89d116662af4094943e837716144b280b4833b06ec60840b5815e24845ac8ae313a20ea41dc8f04815f161443385fd1eb202d43c38f150b1604ec2b385891e2613fc24684c70936128436586c506d64d0c7878db71b5e3b6c78b8f051ab6105c0ff80ae816b17f4433858512fa0b547ac87871f66159c2c48697105e26043e5819d0eba1cfc4bb902720ca3e047f080b50d86203c105901d095e4b9c8068f94816b1a5c36689630c7e4d0c7e983bd04e602d414e828b2106174c550864d0fdd26062fe85850b121a5c43389810f9521be19f886e930325f47d98f591da620bc2b386cb0d8a1b043ae901d107e25dc47f811514220e2c52d497d98ca28b41c28a8e8bfb219c35389791e2a1f2c09d858b0e963c4c36586c51db63c5c06984250bfa162476d81ff0e961a9c263849b094204746db8d5b20ca0ac491882391d8616847e38ea692f33adc50b838b15d925dea1c830c92e33c542c58f12899f133c266807492df01c4909419d8ee61acc35e8607061a194c0ce872090cf16144338965a0661622433c2330d4e259478a87cb0276162c3a58f130d961b1476d8f1701a610942fec1ff056620b443385fd0b820044832925b1e1d25a60fd90f292cf088401549658f9619bc2c287870b12113c34b8f6f1bb642942d894ab01de1a7c479838912b9221e295888692bf03bca5549578f0e41024a9c1b907a5252e8fc911092732d5c1c58a22926f1fac40e492d8ba64d0c746492b8d72494a490cae307062d5a193c0dd064d13fe35c84fe848b283c4e289bd048a27ea48fc66f205d22ae4ce8997048a2662427c64b0c72166c2cf81eb1f02213c0b746878d0e2db23d5c16917e109f685b8a8904fa1eaa422c8951089212e4d989fd137d211618a91b31f011ff647a8ae1157600ec5a447ab9a8a05cc6f1478f8f1e09dc13d8d888f1f363c13c8e648d3735ac6f082791add1a263368651045e411424484cf1f051a1e84a8b2887eb03741fa465f9f7e13fe3608652890f10e421a86cc88f311e40c0817f1b6911e672581831b0d0d361a6818102f23a121a6ce1d02fa392a160c14728e50876027841f082633fa0eacab7065e29f20b1c16301fe1f1432b416382c6013c2cc859b06f21a6c24381d5130e25bc4be89810e1e197c1ea878f12ca23ec8278f3d12d22fa434489770af6248447a8f7d126d075634d853d02c614fc3a580ff03aa11e41a681d5890e1a6c29e816312ae1904324864b0dfa18e4373853f0e8215c42bb87710eea13fc10e85170af21a1c88f892b0d960b0496d81d506211a1e2bb86410c721b3423b84cf17a2307400f80bb1c02274215ec04f006600e4625803f0579121e6238163090e1a1c34d853d0a7e1d2c07f8479989a1dc43ba84788d0f058c2438687008e01142ae87319c02247a343c57702c61a6c243857b11ea14f44ab86410c92192c37e86390b361b9c29f874106f214a43b8877509fe08742bc8377073a1a1c2c684b10d9a1fd488f892b05824b6c99883108d0f22b445587d71e7a415c7a89035172113fe1cc839713721b3423b84cf04d606fc03a44878ae20d360b190a500721a6c02780330a7a255c32485990c721d2c07f83790ee21dd43e18d111982080409c834d223e1b2c64090ff090243cc4b3897917b225c223ccd11198208041cc8397137208cc1708ca70272211489e434d91ea1a6c1bc87310d0e1ff215ec13101d643c20b1c1630f8a13fa0b1c2bd090e14fc29e84ff02c6252c160416382c615ec1a6853d0a7e121c15e84ff07320de415c8253058224b46088987127226243d5897c82c70af407f81630f8a2d4a0b1c2bd129614f429f848709fe11e427f87c509fe121c29f853d0ae226e400c801b02c6026c0868d2889ff13fc15ec84b0f8a0af2495c2c1073511e61608cb6857b0af442584870a7e14f493c839b184a0b021a6c74109ce20bc1cd42bd857a1efc15e8785090e1d0413a839904b215ec2b88478857b212c3e2884b090e14fc29e8379069a0e6415c892a85770aec15e80749257094c1608c1112be24e449587ab12a526e61608398869b0d3442542c1857e0b0403a484b81fe4a4a41ac3a3158113fe07f8b52890f121c3e1869a890f121c82d44fb93962b7461c8b2c890f1a6c3e2848709fe0de45ac8b5713a21c3c27d8b010af2198c588878f11f61e4e79e91a5157913ee24389d116ae2d6427f84e70d361d041bc852908921e4c571882f174e) (ReplayFast.packedGroup 6 0xd2c9e74a798cde29e413441e58ba207926e7c05d1f4936ee33587831b7537068288f04946337045184dc99d76388c71a4dc1a42a25dc2c58e551d92002c77c4dbda25e507c0f54dbb8d720c2607083089b6f1ae44c34db59a5e05a470e4db396aa4ca45424a51a7922942699c16b02ee34ca647c175191d369e23d866d00da01ac02d872f250e093c3a38da7238536b6023851f0a4a148c8458fc30e012ed620d816b02ea373a127c24f176a18626d3c36d1f312ffe0ba8de90b16379a494d07d005e1a6c494427784ee2ffa626cee7189a3b426d1cebf1da209e46d54d9d85321c149194d97884a10747864d5383fa354a6cac78928d5364613d82b09b13492c7024a5984a209943294a2b94562db2096cdff1dda04b4721448b947e122c52c4d87868623226bfc7291bdd23267708db51de6392c0058ec4842709644648213124d35b62f7932b18f935767428ba182d235724b6c1691ac925ae2d48ba08fcb2d542d4896b12da1f926b5cc1b1ac7162c70581671d1d356e33c8677268535667058ef91d5a37c472a4d5781024e1c7c14d4f8e9e51326a5cd4f1a963cc420f8f2089871aac2614aab955617443e44d5383e2377a593cb271dd1353e2108d4e994b00bc0188dd89633329473c4a37946e18045974ab795b62c644308ab69a9f106c2118f249a9b491c6ca4d4b883a10947914cb7996e3b626a3c6031d3134e601f803d1afd34c673a81671bf13496562888b157d3476542837d15c53436210841b1e113416020803d1b2d33fe09d81351bf9316ea418e7897c7316c0b48be2996f3bac7208dad00163b02652c1691ab12ff609d8bfc991f05ac6e44c658b1639e2626cdab1c72002c75f4c47a21627fc5ffc27b1b2d2fc6902852697d32fa40b581771a712fa66ab81691ced2eee1748bba9653081c7ef4b2782d605d46e84af196522c9a533cb550b52299a54dca9b16a92b3e5678af097b3010c01e8da68fcb10843f24bcf953e3b2a0eac1d516312f1e73781671bd92b866b681671b191a1e1be868715c62b745758ae11ed62b6a5ddcdfd05ce3a925d8d2e91b390d2e06f834b250d0d06035834097234ad410786731d692e0e1cb839b20ce1c7437e82dd23cd2e0616380ae96ff12dc8bb4b479c1605cc6b24b15a65604442778f5e8d2312dc3484a75a0ae434c58a4867a432219c53a4a8fa0f62d1a305d29f14ea0e0c54743e38e36182c1f14b7782ce35da5b8c0a111da028a5b1ce6d02d235325aecb491f062d2e03481129693007c0884b3ba80a37d255dcdf502e6354a541c16b02ee34c2528d0c11a9d222699585ee8d5334a41af90b6881700a4205421b95062aec1978b48812b197410d81531112110404a86a884870a9c52842198cba0a9c10c82428dbf0dfc36f493ba3f222da195c2d3230a420419544e585a2465c47d903912021dec272893a966b1efc30d43e18c4a43ea0cec19d0b6e0f8401548b9921e2434a3c88b8911313944444b2d8e7e1c6c958431784520c5a234c46909fd2cae33494a3176a1acc75a4b2982d605d46ea4b279bca39f2592c14726652c8674681691ac51b5e3c486d6963f46a45a94b0b9a521e7c0334b0987224832583c3911e152c168b1816902ce349257fc39707320b5c0dc831095fb4d2c4a8400b8192002a059cfdf01652be64a08ed095e3282c5a94ae995a215a256fcadf1a8e028a56fc47f14d12b463c3863d0c8a11249e74acf94162c12564c24904224d42557c1d125e52aae2168f7b04111fd602783d10fe92a8e7e88568953f2d7c5ae90a116d92a7684d8d8104cd27e610681c685d3162c17449df93f2277a26cc07100d21362109c2130ef12a664ed89cd139e271c59289ac93bf2ddc2998b808a5f14bc299852b153d14be54c852f15391cde9ec8736851b277c14648ab91562692550c61d1f212a1e37386ef0ef125067b18ea12412355249fc93f0a56250253ec42f229d29e68128314945b0fa45dd914e942f18f432286cc941f0a6497e804917611a968fc86a500de038c16591f924ce2b6209bc133026e3702503c4ad101d280614183ba93ff09dc0f8910a93fb038c36490c293f718fc32386cc93f314bc2958b7e93e71d743b489ef82824a324f5c9eb02fa05e472349eb9d02060470c49e9a84203c496c49e58d961f324f1c17b02f235fa4f0c4ad01b61b0c6b349c5863a368a4dece491c3526e64dc8e8302f636ca4dcc17d030636424cecaf1170600ec564498781c2261c08e4989827204bc719497792ee36f24c0c9811a09261e8a992529303162c68649778b1636ea4adc95b0dc640322eac5d51f05259603493ce927319dca2c492d8892113c268491395f229e41c18aae91c71d943ac870091c32f3c67548bb81c248da230c06d08c1220e20c8f268f5b04f47d74781959e1eb2389c8e125d519960ba8e0a8bfb1c9408343a98d322ec20dbc1b706190ca633283288343081c0d040b59e36162c78c40af8b0a0ea405786e70c721e9462680b489f72d3c59183d516010ea62c280af189a0ea447a44bb8976020464443a98dce18e43d284fb19ba342c852852b07062b7a057c0af075217f45998b4116b22c8c399909f186a1f1433b8b5316021a0480b45fd875202bc2fe8f590f022c8c84f8c350cee4d0c2f793590e251e0678587190c351c4e5998b011446274455e8095022e)) (q (ReplayFast.packedGroup 6 0x1f4497a87cb0d2a1ab42bd918710d2226c65b43d78312044400f811300d2483c412878701fe018c63e8b190ab60f5c7ad8797284e1ecc3e792f701720eec3568acd10d215e44b7845f8b162fa21ebc06301fe31f42ad8189241e2c6441287870fa24bd43e592f70afa15ec47682b38d5a21a20c4c0ff00c6306407f80631ba6156c5f8878704664a2c1eb81890af61f2c3e786791eb61e5c35392f70776117c59382b30c8e1a4c35d86b304d20f746d08af1084607fc23585250a46215c286898d1fea3664494446b87ba2bc40ff86a70466370c356846b013a01aca168d7b123241f2235c3dd15e207fc3538233004229e46bd89288567018c07f8bf1031215ec3e587cf1eb6117c59387871ba6156c97b83bb0d4e0f5c9458233230e098c7d083dd1b4201ac034932d131a2e3c159882d102e0b8c35689b90a4620ac2108bd912510b8e77882e31359117e7a18dba8313018c07f8bf11ba60f5c3c3928b0ab2117c2be87bb0f6e31448e781891eb61f0426883a5959e2c9a0c4c60b05da2b8462d8d31164e21a41d2818918c9117e03180ff17e2374c1eb87872516156c11987cb0f9e162433c8f5b0d4e4bdc34b89570776378413193cf04423d0c1ee8da11c8a4cb459384af171e07944c6895b0f1e2ed468e892905c624c21ebc787058e4e1c2bd87cb1eb61e5c1eb444d885221f207fc06309820e5c00e879f0f32175c07f8825284e044c088920f0f661d1c03780250b761f3c1dc845f03ce41cc35686cb1d62361a07fc5d708d60e5c3cc879f0cf2007426080631a52096412f82511fd211343dd87b70f820c2460d80ff09e6215c59d8d631b6513ce356834327662e3c6ac40ff80c634a41cb8fe9177a2e2c07f8b3b0d5a24b2226cfe90cf200743e785871be236ec42e891f1c8a4f3c226806d00d601a49c38ce50b7e18643a384f308bd175e23583970f32007426085851f5a13041cb801d0cf21edc031879f1a5209441848de9265a0a8459d8d6b1b6516ee2358587072e1e7c33c801d0982018c94588fd043e0eec7588d5c88d70e5c3cc879f003a1304031846b0f9e15ec3d987b70afa509c694887f1bd2306c04c8ace88d70e5c3cf846b0f32007426080630f8216ec4128b15284e044c37880690ad2113c63c896f08bd16ee1cb87c10f3e11ac00e80631a5209641288fe91b760ee45668495a0e23752235c063241e0b1c9c3850f1a52093492e856888bf0ee483986ad1d6202d45aa89c110c226da203c47713fd0f5e7e688a70139018e0af806307ae1f3a031c063072a057c2b390cb27ea101c33587a51ada4d0c2d693ad00da485a203c15f0f960f5e2bd932b00c60e5443390cb02be2fc42d693ad265a0a841cfc9711b663bb2031d32b02be159c8658cfb17e2018c3e787d10af615f43dd87b7058e18741cf8bbb0cca06ec68e439f8fa21fdc3e787b70f66038484485d7179d018e0af8cfb17e240f407a801b0ace159486593f502c219bc1eb801d0fee3c2c3e092f70dca0eec03180af0af217f4615839f080e19946ea93f511761b146f78ecb15b6117c299874d165e293c24a89ca880f0eec7828c2308d6272a1cfc3bb073e347478240638f820bdc5de918f00c62bea1ebc66f02be33ec5f8903d0102159c86593f502c2182c97a87cb0af615f43d987b7205a41cc1638cff17760f5c67c88bb0d8a459c611800508b23b2c20381ff0b76013c01c8ca319a116ee13185ba99f70e5c00e867919f61e643e78d058f661edc1304cfb872e00740af85672196058497b87c10f320eec67d8e3104a236ec48f85891f9a37545664cfb82c2057c2b38397003a4bdc3e083bb21963ac485b4afb9d620eec7018afa988f1aec36194aa962b15ac58a4bf180ce15742f749ff81c226bc24f93ce8f1f27d406b8d3119fe34346828c4713fe07dc749469b8f1e059c34d4bbf9c2a05fc6c64bbb9e0a25c41d2c3a51de1175e0708f9b2112175a5b6c18102fa3852574ce3902f239d2297d0e11e0614bc54d49af88ee13421d2cb550b52299c1d28af292d72db45df896a91db030447680be925b46444d7487f8f0e24b452c898690fb11dc98a48318826107467d482ba58a04822eac5d502390b8e5758bbb05d205ac1718e5e8bfb4d745f845bb8b7617f2176c0e1141a0bb2261c067141a374a176d05315d1000606a83dd056620c443f8af105da130c06a83dd056620ac3f5907d005e00cc000887d032236221eec3dd02d605d46e34bd9808600f40038bd91a9a35ca5c7c1fd171e07dc0b38e589c0b108c2108f2c931304ec4c44dff80d24402518c1fd03ee3a6a2e6c9fb0b9a43f2502d21f1409267e08a8a31133d37d6077903c9a7703fc00b4b19963205dc0b58d3a9be31a5434b85869bdf3ee420441cfa3763fe40e74c5184ba037c2ff93cf1c9a461a610cc2102ce31426f6c571201137a613285ff14b239349e74de784624a1a202c4051139356677880b518360d346ac858b1de12d7e5af8af09aff1a5c37686ef0a424a2c7578fa0976309dc5d84c8f80e218625e3cd7f11e92bae6478bc695b72a341be8aea88bf117c56d44d789ae4c226f2c22322a5376623993aa868f37641a38e39063e3afa1e4c26526ae29641e4802a9bc71ba437b86f10df6509a6f0c783003a374606f8dd09bbf08040fd8e9a9bb30d1c18e831b1c3d375675880b49ba3) (q (ReplayFast.packedGroup 6 0x23f474b421b801a00043c483e90d2a1f043dd87b320ce1c7437582dd0686122c19793d31a42101410d9101073601747db91e725a1122e006800107d21eec3e090670dd61ecc34a87890916209488086ad00d21cdc63c8c010735122e000800d07d21f0434a80671a520e6c10d8fb708d7156c2b8443d8ab615ca1f4c00d00021e241f4806722c21bac3799426880b34cc41d43e9801a1f2c3cf834327a60f5e6d98191065f26b44ec832f13650e562c2903f0b110d5e0c0817d1c250c5e69681691c2d094e3188e7084371e8c818400d8002003437e864b0316086c3e78fe30f760dba10dc00d0316157402783d104361f042c386210add086e00693d7031500360008789001a157412987970f36086c3e787b30f6e518a10dc21b04a600343cd83170aba00043c48df10f82376c0ae82dd01de0d0c8838a6314a223d44dd83a7065e122c1d889b28437094c006879b0f2e0c5c2ae92d7216205340008789073a0dac3dd87cf0b0e37c4282865301de041c21e87270686294447a852d04350c5e006879f04a50b8e42e856e857f0c744d94253a7ae0032127d0a50322266c4ec89d513a618b44d9400d801a22220e7c789062e1b0c329400d80021e2400681cf0f9e1ecc3ce87990f6e078e08380ad1b29073e00687d0815b023c4c5400d815a1f04056866b00020d7c1b28789039e42c496b8df10b0e16146ca848d11fa114424b84a30a06039c07a80ef018e263c23c8a891dee10540068807264e37120e7c001015a19ac2b38d950d2e162441f815901820d941b1878909fe1e647ce932b039d075623c899e839f0d0c5448ef7131e2aec24781d4815b00041af836306ca1e241cd866f0f961a546ca8ddb0ace42c496b815d1f1e039c07a80ef0d52073c2c190bf0a061be41278cf9057e02b412982b90d8e3bdc0638c0308460d0c6e28c711b7e2aec74f8bc903c6388a127d2d70cde24cc135844b1c8a3b4c544847920e609ec4cd41cf873619bc00087890f961a546ed8d950ace057407a835f06ca519c2bf88fd08f22a620c5d32b263104b67218daf031604b2031c49709fd00060318001072a073c0d98b5d1831073e000839510ce018c1ab923307ae1e0c12782e30cee2d746e98ae1263611ec237803d164e1e5c3e787bb0f6e34c49ab834b1f060f74035938704f6073c67f8ca50b7e1fbc2308af085c7093c1eb878306ae00041ca806316e2374c3e7879b0f6e47d2127c3d70f0600041ab9233072a018c33582e31be2261c8fa93571f064bac5ae806d00d61b346e987970f8211ec943824f0b0a1a742c342e38cd61e0c1ca88671eb62d7405180a1023a47d4036806b265a4e1c01180210d2a1a641f28c5b038e0eeca378a3705c6185c69843d78fa200041ab9233072a219c03186a716ba374c57087cb098615c42bb803d0f0a15ec34a8b270ab61d0c23d834b058e03548a989fb1a1a0f7467f932d172228c497a852f194a36421abc001072a219c0318be300ce31f41ab87d10f2e3eb43e7435780020e540318067241e209443383d70f820d5c2c285871bc6101408981110bd601bc01281e707720d1c07f89b286af0f5c0318001072a31f43cb8067241e2c644338d3517c6156c7ad8113022201c4037802707ca2cac1ab845f12de15e40dd435796aa3bc454d85a915e62e7c1ab8a3287af00041ca806318fa15c4000839500c6019c9078b19104a219c97a87cb0af6062643480ff96da2ba2000c06301fe0624000801d0c163164176cf4f254206441eb4001800220940c480ff00c60bb43c1867908d63fa426087cf0f761edc3d986ad26ae044c088920f284e3bc40388069004e1c7c3cb809d07d213cc4b8904d0d0e26b2279c001104a13043e787bb05da19e423587b70f661e0c9ab811300d20274a1387970e3e01bc03880631fd21ab426c849b092e494c352928922623f0408a88aa898311ac17686790f0600040c487c11be216142c39357022604440388069004e03c404e885d088a4a242638cc3242e3e72235c2ed0f0600040c480ff00c631f43cb856f0226509c03487b30f9e16142c38df10a42111426384af0cf21e0c63c8aa088af008400c801f044a1412176c001104a062407f80630c160bb43e5878525164bd435684078ae239ec1ffd2a107af054c4e742ed831203fc031857118f9000607f8063183203fc0318dd300ce0bb43c186791fd21e5c1eb87c10f761edc3d984071ba24d5c59383dd07fe11ec237928704c651bc000845708d61ab407c8dac88d70d0c171445788ae1ab44dc928d12d6502c3558af088af21a49658c5a80030bb433c80ff00c6374c03387831fd21e5c1eb87c10f761edc3d983ff08f611bc131946f08b237441ee8407164e08cc5de82c7231e2e2c28991df171e36fc22b8d0716be00021ffc06300ce374c2038b27279e01a4567857f251a1ab449043d785da03fc0318dd300ce3fa433c878303121f3c2c285871be237449ab83031c8a15bc23d846f0d3a4a2413190fd077651bc28983ff0a464dd435682e285db03fc0318dd30ae2062607f8063031220940898111241e17ac038806f0256009427783d70b32013c00e8c890072468c39781cb0066182c1768c4519a2338c61f8cd9195a489c2838ddf1a9d0f5e0c48111003e0094089806900de17ac90788250f0e03fc03183d715a202749458f5b0c16) (ReplayFast.packedGroup 6 0x2d8c9e98d5d069a36d409881871a7a398411c800e87931284268439f893212843b043958bfe0e52169c2d314922b02137c6510c9e09bc2b443318c8e193c31f895e865f05a46a242d3958222cc4e142619c422d9c4f589bd084204ec130835704a5098618b92fe842f00041c987cb0f0a1f4434a821704c209441978a5884c3085c00083930f961f4434a866f0f0a0984235865284c3085c00083930f961f4434a866f03a20e343d9826125ea15c410f8785071a07442ac857b0afa1c045578ea305f21ab458282bf93660cc44df421780020e4c3e587d10d2a19bc0e8838d0f6609843c292f5042e09641288a59057e0e7c9ac928b0d5a0a7c4d989cf137e276c169833123050e7e00083930f961f4434a866f03a20e343d98261042e09649d9878504a20c2452c8e4525ea4a2c14f839f05e2215c356915f079239347e6827a87934a2c9e7938704f727444cd827b12ed0e7e9458ee315fe0b6489784c10d5a011c0908f1f12c90afe3a1856315f9085e00083930f961f4434a866f03a20e343d982610f0a4bd469482ff060e085c13582b927a634a49ac87f10d5a357415f8db4842f00041c987cb0f0a07443d987d10d2a19bc1c682611a520be438084dd25ea0de410b8651073e4d641a689cf137e276c4d981530aa90e7e7b7805d27110cbe943843c863711dc24f896e84df1bc49c4424f8ab215c2096c0ef0f0a1a5433794aa801b1e1c7d4400180020034096859b0c72166437e864b0c82093c1ba836f04de38ec2d693ad00da01ac30c86cd20b109be096864b0dfa0004127836f003a4bd2127c12d0c961bf40068001049e00743cf825706ee1eec127879f025a003400e825720a6013c1e886410f9e161c4858c2f014604748a48a1884af013c1e89343275a2452127c39b025a1bf4006800104be1f2c3dd906727ae04b400680010dfa419c992834317a904b600680010f124a2c096824f0636095c1a1826f16ba374c575832f0f6e1eec3cd879706e24af41b986ad26ae0b7423d8dad2329095e18d812d001a095c5ae839e878b3ed42c34257800204b418d9285049e00343c4920d044619e494587cf077a230c1ca8dbb0c3a0ae412b8a19108a495a18dc24f001a00041c88b5d0636093c0008391025a00343c4928b0f321e743cf87b70f661eec9ab8f8300d24cb459d8feb065d0c6e000824f025a00341c887890f321e743cf87cf184a0c6c0f18ce910ba0d8479c8f9d0b090c6e3c480a123ea0c6c1178df109ce0e5218dd1f5291237c2127c00d06362d74127812d073f0d0c1eb8aea86371f2c127812d04de0002174c6b30d7a4d5a127c00d07361f2c127800105d211bc3db900085d300341cd87cb049e00043c485730ab61edc52c424f825a00340008789049e374c3e582e90fa24bd43db87b30cda419c90693570dd637fc7c142e980020034096824f0f96374c5b8826f8f764832127c12d001a00043c4928b0736088c12c825f04ca09bc04c87d125ea1f2c3db907120ce2e0c23e8de90dd6011c2ee824e84df00341cd826504be09640008223025a1e24945934b0fa24bd43e587b720e21c748338fb726ae4f3c37582dd00d20f240158121249e0f14127c5bf049d078e2c381c7849a1622096c00d00021e2409681c70ff6078c3cb821b8f66041a0f1c001001a04b40e387cf0ff6157471f8d5b0f1237c46e886cd0f821e5c2c38585020e35fc6d3856e838f00340968d5b0002071c0f187f70f9e1e94375932b20b21edca30836f06364d0c2d6904508c2481476582eb153d078e3c48391268619dc3e787990f6e1ecc0f141c7825a071c335932b0f4a1bac3fb800d0002086ca3092e70b5a4eb46ab81cd0c364cb44b8866505d22a343008a7e8437086c09687c10cd60034000878906d636ec24b88c308f9086e09681c70cd61e9437586e5001a00043c49343117648dc8b2826f01be230c22541c7825a1f040068001025a0e442d68069265a01ac3c48365268621749d6897f25160d7c838866b092e161c9c3846d02ae348c09081e903a904b69eb87d104360034000878925164bd43e592e70d2a0c6c2798e3b0b5a25f403581c7025a4cb41cf412da4be4b741a18eed1e0a30a409644f38cde3edc8b280fb01590c6e3c493ad1176088c929421b8fa200341cd821b013209944bf800106c60d94040878910ba13cc18d87cb0d2a1ecc3668d95262e37a4056844721624b5c7d286f901ea1c9429386e30c121022279c0010f12086c1b2800d12fe4a2c1af90710736497c18d87cb0d2a4c5c96b8dbd098711e4260c1151335093e12784a388f2274210dc7d1001a48dc034932d11760e6c132897f00020d7c1b280810f124a2c83893870f961a5410d8d950ace4b5c6de81d4892f413424085670b0d112e3378e4519de00942258106863724ac45d421b81ea47a42bd815c801b003410d831b06860cbc62a816917b90c6e006821b17a2209437e80010c960dd41bb86ef0df638043dd92f50f3e414c4c285870b0a12a4293421b801a086c24b8343065e4f4c7f18404862f0c5c18e831b1a5605a47074317862e0c7c6a181691cc90d265418348892f00340008789092e209425186ad09820dc439b86eb0de637fa260c4970002086c3c487d10f9e1ecc3cc94268947086c82c4497843600340338fe31a51122e5c282671d723fc40e543e98ca6)))) (q (q (ReplayFast.packedGroup 6 0x1f0497a804f07a21904324864b0dfa166431c859f064e1b348fe829b05220e341bb87210622473401b84850aea130a169c06100be1cba148c64b0c820a6c1cc829105a60ea65cd839f8c96190414d90cb07510b4e02783d10c9218e42428575073d0a461cc864b0c820a6c02783d10c921bf431c848105224d2c9ca8ee30bda0b4a193c11d0f824bd4046864b0dfa000419383d727ae0dda1ebc39921960a4c382839f17360ea670082bf196231046458c9f0016302a1cfc64b0c7209ac1838bd0864f02349908001023a1f0497a86410c961bf42cd859f064e0e341bb8ed304ae0a7c98c81eb060e013c1e885991a3d0c9e37e839905223b8c6fa82930e0a2e6c169ce0109810a4e2cd859f109e07ac250889e8523192c31c826b060e4c62122c04f07a2192431c8cae823b023408e804f07a2192431c80010f961b2c1c7879f090230bc1224281a7d648fa13dc81318d109161dc8245077242740c8880d138d09165aa863b101a267208ec08d009e0f4432086490b3218e42cd80010f9600743cf824505fe4c6408e8a1909024dd403680a2823b095c82986ef0c921bec31c859b0b3a04742638def0b02149c0a490a6848b000404687cb0f3e0e3c3208245143223d4320864b077247f414d881f19d90916000808d0f961e7c1c7801d26420912130c12f027230ea122c8f50d4e1904325859b0b3e0ee4566824500a61624250829f103e07ac0c888c8848b00e402780330c82192c2cd859f129a311410e8245053e3b7440f81eb1962327c6058c8b027243e2122c04f07a2192431c92330942122419342179582166c2cf81eb05a64762058cbc711ea1ff455b844b200a054c56e408d842e02343c19076811b085c000808d01620114919824504c21ecc3dd828116161f049ac827a850307441cc85f905aa3e62130c245042e02c4919808d00021f2c3cf838f0f3a2c2c17f82f9060e00043e792330f962c2c1dc81d11f3a3f34170935904c2161c3b081e30b6214341cf86510c8a115485d843307d241549be806d1daa1b32130d23327a6128425288fd140e0a4468b8317136624d413042458162011410b8001048a1ecc3dd82810f3e0e644178fd10ae10a0600082450f66023410b80b1246634a417c830705fe1eec170935905021f0413d4281a46634a49ac83990bf247dc31f87f107ad091610b80b12466023400081d10f961f3c3cf879d048a2c2a137c0250219091602285850b120e54227808904de0ea491640b1811a085c00081d10162091416a838f08c23f347ce92f50f961c74a2387b30af608bc7cc857108fa018402f805b00ba45cc69442458162023410b800107321e7c3ce82450f6e1ecc14086ff05ae0b6417c8d29130e47d49ab8f8300da016c03488391e3e52b476f4281842e0e6412287c10f76023400080b10f661edc3ce879f03a23f3437c851f0d5a3bc413d898726ae3e0c03493891ad509ee3cf81d105c22c2c17f8307271218541eb4245842e0e643ce879f0162023400087cf048a0a040e88c250b0e37c413d93571f3a100c5cc428189ce08c213dc5871be233a48fa4245842e0e640468b0b26b2031e1dc86ad109502c604682170002031c1c792f50f961ecc417824f058e20bc1c794470c7e0b543e591f70e3a1f4434a81d1016236dc38991f51bca1b34344806917664e243719025183604546b18a66816307441708d2905fe0c1c9ac80b1271108c67af9488818f085c1cc879d0f3e023400081d105c2031c3db87b30f761f0411882ff060e4d649c480690c2a1ce41eb4231842e0e6406387c10f761ecc3db82c70f3a1e7c046800103a234a44c391f526ae1c0c7c18c1b1c9a4ecc02d80690902194c94686ad1de202d41228583148612bc5cc870109e20094118829915563ccc35589d6848b283c15f40c7842e0e643ce879f011a000417087cf0b0a1624227869718a615a48fa84ef16160bfc1839359021a01741d483bb01634fac1eb408d800202340588045010e09141c787cb018e15ec96b8fa4848b0234058928b042e0e648658e5302be1e742b3857b0526427485b40b180020744058838f0f3a34143e7879f011a085c0af8567159a0ee413d824501de4e3c1988c4709fe125213dc3b9159a0bdc0af897f0b5a4eb4718806b270e02d433081e71b3a3ac2122c3b9216e3ac434c94ab01ea11e41229099137d02c6046821700020e640d187d10f96031c9eb836508c21a5407e850f015a11e46ca84ff1de21b0c05a92151fe609ea046c001011a4a2c1638497018e1e7c1c78e530162186a063c217000207441cc87cb0f66400a046c00103a2135c1c7879d1a0a1f3c26e800109ae0e3c3ce81d11a0a1f3c10b808d268619340af408d8002135c1c7879d0f3e085c04640b183762d1a046ca89058e00040e88d050f9e057c17b93f50b120e542b38c53091a1a5c04694ab04620b6407a810704e6370c29080c721fa4eac29186c714023cd41408c031a9611e47de88690162359474a89368a4743f42e693cb13f51486544803d0d4e1b2c362849b0992344c4998c03131e0f940ff84191a4e0ac226ec3310729089e11382c289af085c1cc80010f961ecc41784978aca47ba23ec5271b9e4e22236c9d90c02272a235c31713651186292851f105d0a361468a0488972f1c55b87fd09ae23d221ec043007e2a542c58e4e87af) (ReplayFast.packedGroup 6 0x409a058c001011a031c01d80b1030f07443e0878526b2215c6e9830f0de6406455740b1843602c2063c03b011a00040e880c70f124d6442b8d0e818f0a2c046803b030e00040e8935910ae0c2c18782d9024201a406380a304aa0aca063c08d0002074401d885726b20c3c16c812100de3af416b88410616061c14b8dd32516011c23b846f08f6422c87e86d30056161c0e294a301062df406342b3811a00ec0c382970002074442b935915d60f740fe830f05b20484034806f00e23af42a4898d0616374c94586a71f42027405186990d260c6c7ee8023046607141df86191b4236641f38d4b12510a5e07a903c830f02c49ac80668163432c9ac85ee8077023400080b100760a5c0c3818985aa1eec1b84187816200ec14b8001011a1a543c2818701be06247d08dd30cda4d5c9758255230e3144223874500362e641e9418780761e14058928b052e000404687c105c21ecc3dd86ad259a061c2bd8406830f0b1c1598f031db239e47208c5b030e0c1477542978002023410d878503a21ecc3dd8107105e15941eb421b81021e140e8821b02b50a2e3c187ca84ef46345aa40c78d660ba46f3401b80360174086403b8076023400082772422031a13bc7830f0e15c466f418981be0d2c7d040c7807602c494580c6825b038423b8fa0807702c401d87892516000416a81d1025a38fc2ae85850b0e15bc7ce846f21f904b6046800103a20c8a01dc0b10102023400081d102c2432c0af815b27ea4a2c6fa801b05b22144479820d1702198478e83b9007609547cb403b9b3a00ea058c08d01621f0434a8785031204b463e85710aee156c2bd866d101e0b1c58c87bb056502c6046812d00024844000812d011a1f2c3c1818918fa019c058856f0d8e1b2c0e885850b0e2784310844521fa3e7421383c31bed02c60c4808d025a31f436187cb0f061aec2ad80b100ce203c356828b0de609d413b428b8d5a023400081d11cd209de2368b18816302343e58c7d0f061b0c1db82830ab615bc22280b083130234096800103120b541b887bb031204b4046921100010626046812d18fa062413b87c10ae109de0c4812d011a31f4033856f159a02c4263862117d20b042c58b18831309dc046812d0af61eec3e082c716320a2c4bc8188851709dc046812d0f0e31f42ac800100ce1ecc54e4277811a04b43c380670f9619ac1dc8277183a043458c8069159a06ec2bc846d0d5a02ec05f80890d320a5c14d427780020744096808d0f0e0b647348b19159a0644236412d825a09dc3e093d684ef000404682e3025a157413b80ef07ad09de171812d011a157400081d102c20f5c86585850b0e0b646878fd3267e3e749148cc3098e15ba096c12d0002074404683230bde03bc17183d70aca1e143d9882f188d04b6046828b0002074419187c10d2a1e142f780ef05c602b409683d70aca15ec2be840308fa1ecc4178d8106620bdca55907109fe19a435e897912e22c94160916f05d625040f38277057e1b4451f447d8002023417185ef01de074419183d70afa128c201d103010e4cfc0ad43d782be48d47e9412d8d2a13cc09642e385c603bc1eb81610aba37c4677866b0cda15d21ebc08d000207443dd8323a0961f2a171c161011a00040e885ef17e2432c6f893031a1e0dac5fb832307ae44543348cef020e1ef4171858687af058415c866f19de041c3de83bc86470834865836b02c2023400081d1293a07243348cef0ca6041c3de922924460ef463c88f7053a173c50c42818b8625ca08ec1771a7d00ee08a8479132e26644d4803b13490236046811d0fa21e7c2cc859b0c262a7c688411d8646023408e83d70f3e0a021ebc08d023a0c8c3cf821c8647047404686fd00020c8c88f83d70136007c88c935906210f5e0468323223e04740009359043a011c37e8bd107ae3cd418885750282133a191c11d011a192c15183230aa6100c219844ba5ea17e2219c91b012e15cc3e5857b25dd100e08e808d0646154c00082a30c821bf431c8ded141a1b3456b87cb0e5e15ec038812687d31a6c193c19114a90c8e08e808d06464d645e84323811a04749eb82a3843a0a062a99359201108769ac9318823b04743e8879f0002087417f808d023a1f4400e931904ae402210ec11d0fa21e7c046821d0dfa486c000911f062204743e8801d058a19043259059054600dc86f827a843b04743e8879f0002023408e87d1071e00742cc859b0c2619043259059043a437c12b829f1c0234445048216843b0234000811d0fa241641c786410c964c6413d8e53053e16642cd86130646085a08ec11d0f82000414082ff023a0234325821d04220c9c67c83d704b225fc06f839905860ecc2fc43d7809e0f443248639090a15d45e84327a63225fc804421d8502023432085990c72166c10e8c910d990876046828125ea000417f864b0dfa08741c68377275a4f5c98c421d811a0a0497a800105fe0bf408e864b0c720e641358a0d0c9618e4135823326421a9c324859b0b3a402476988bb20e6131c6f788cf043a311401c804f0066057c2bd82c7194e370c83e4281823a023432586fd00021f0497a8327223e0c441eb838d06ee00dc0b7828087af000404686fd064e447c188811d0f824bd467c804f07a2192431c839904b20ae4242857704f6394c23c82bf19d90c9e0468001023a)) (q (ReplayFast.packedGroup 6 0x2d3c8518a2283ab08dc11d8bd6830f1bf40378186835b07cc0f88c968347013c2cc8be118ee168c671416f8f864aa208ac04f07a218e42cf820d1f290266418804e80cb04ec66c404d8436450c0fb8c72806b010c01e8c0e8023013c20d841d1a01001e003803500ca0b2403280350022001c026938f1f1901960038035028e004421a81630a8500d600880352682306471f8cdd02ea30ca01ac007002210d40b180351d524c6407086fd201243441888bd4806b1e7c01a93d717a100d60268011800e00440328163271e3e34003806502c600449c781b3028e044c29e8035009e0f4437e86390b3e1dd41868e3d00d63e5400e80990aed019600387750022192c9778065241e04540d98037255a162400b87bb0f863f4c0b78216822b001c0088065009e0f443248639090a4bbc7dd827b006e4ab42c487bb0f8611e408a4065800e1dd400892ef04c2166c2ce8aa7188a00e40a3804f07a200d43d8874b0066192437e85990b3e0194170938f021a43dc5cb801f26623bec00e93e30ae2068c186921d26ce318413f41a3803a4bbc320864b0c72026c36687cd002e1eec2be920b26fa085a0c5cacf0ba50046003804f07a21bf43ba818b0022058c60c830f0346245425d825683471bbc37e86e70aba432c9eb90b11f563fa49568cb28317013c1e886490c724d0498c8bd1090a01da008c007009e0f4432480110102062c008855d0b0a1efc9eb40118df63064008801d0f3e1efc1188584802330640038775006a09542c492ad173648cc00887cc83172e5c77d4115851a340a032d20f000d00d63b8800680371bf42cc859f003a1e7c8744007800e1bf401a805300ca2a1c08a801b031615d43fa913f06f64c2c0c3c20f030d062e37e85990b3e00743e287212616061e186810a803703bc37e85990b3e062c00d810d061a01c4037872119ee4a0a08ac065150e001c01a8115227e4c2c91f411580ca2a1c0038961006a014c01b80ef009e0f44324864b0c72121403b810d00e24c2c67b87c504d60e640d1821d0c823fcc8fe81d480ef1e7c2ba4065800e2f1401a4053803617b201ac065006a09ec0d9879f150e15c42bb87f5194244fc03b9088806b01945438007006a4d6402989611f19014e01c804f0b3616746858c6919023304625841d03f249440758179100e0af48918503279633f201ac065150e001c37e85990b3e00d400e879f0e420c345ae403580ca2a1c08a80070e9600d432586fd06ea177c2cc8053030e0c340d381ad029e2bb44458ae4835b4b3491389d0830f013c412860b19b230fc913841d01d605e47a78187085a468a01ac065150e00d408ac47708cd00d608a8065150e1b9c37780070c961bf49ac8571006a1f0c3dd821306ee47f41484035950e1bbc37d87cd0c1e18448d185270b1246dc01a810923e504563778065150e001c37d864b0dfa166c2ce8825072e0ddc1ce87bb260223d43078115121a22c482b87810a4e102425482b4822b1f5c4ae919721490196003864b0c7205149a6811500ca06cc17f879f073644441354115800e46247c64065800e190432586fd0b36167c032801d0f3e1efc3e2923306ea2d7447a833d25e2249c14e83bd103e31740b58cc880cb001c9a6864b0c7246240328477263615cc13486cb25522792032c64b0dfa001c3b9918906ea013c1e886410c9218e42cd859f26b217ac2bb8571067a4bc403280d925b60264700829d12f20afc1da8cc880cb0514086801f26b24d3402783d10c96166c2ce933127163d2421d80650af615f420740658c961bf41ba87cd07720ae45cd8eb11c024b3466440538c961bf41ba8c5925420e0c85240118c8218e488b4007809e166c00393191a1640242a980651da6014c0088c33189633f460a84f70a0e05fc4f840778afa1f32032c0072632402412b8553009e342c20e874b07a2192403293952492039c03b8503189630545b9817f0a7101de00393192012095c02783d10102192477d80652696037c653806d24924e5400e82330aa6370c01c8d0b083a00cc37786410dfa1bd42cd859f0dce0f2c8db8c4500ee1de46888e45097a3e4c15782730f9a4ebc3dd811480ef037c035801d0dfa1dcc89292830f863b8c0ab8580800f001c026934125aa2f42026ca0d003a4c6a003c6ef0dfa16642cf86e7000e15749eb856f0f8a00743cf87f50b5a01ac034912503923e243bc40078dde1b9c5e88c190f3e15c42bb80070af615e4816804d150e01dc363821280ef2a1c60c8bd10c82192c8fe829d0c961bf48e98ee2809b305c02680cb007a013c20d8c1917a200cc320864b0c721dcc3e686cd0136037c12c8211003e01dc16185f904e60a1c88c81ad1b8638043f1404d97f6059c5fa400798322f442cd859d009a2a1c9e5800704ab192c37e87bb06ee3b8a003c98d009e305c20d8c1917a216248db8b9b24664a8c139823304be308406b8b8f009e00cc156910b105a010c0038817196a31ec9238c2c809b30643b98bd1009e0f4437786410c961bf42cd859f0b3a1b9c02687c30afa1eec109840f205a0ddc2fc8c21053e10ec1cb8099275e0fa4437869b122d0136320864b0c7216243e686cd009a09642fc421ba286325a0e2cbed02ee33620c3d2cd19b230fc4d58cd0823b007405140c7823a39f2058cd5b0f4900ee04680010076031c058818708c2) (q (ReplayFast.packedGroup 6 0x47621f8c67096a21b443a849280974e5402541158d3205b205bc02f055d02ce0888113004e01c41f240a1830638ba04cc6690d9902564c9838b13b5012e02586ac80ef03bc9004065800e1e24417910080c3418400380db11e1016e05193bd00d6016a00dc01b1d41017e00382d525b2343a02ec243143d016e9ca80a101460a6401080b280a7276c1c489ac809f09749de404d875e28fa025c127023e04a2024c37f0129011e2998b36801f04bc0074045a32604fa01cc6c9127500d63378670803b15ac49c400f8302003a00dc03112d100663148626802b3e5c6e94011882e0fea003c01100ba0184003854b0089004600a80390022001c02783d1058e4e1c8c78503003601d421a89150031006e02780150036344420f80330b36167c09581470292050c6198cc1189603a41008bc9063e2f9a00cc007270e00649c780348037001c8a64011809e0f4400a801b10661164003859b0b32004413b8b731a1600e409d87f919fa007427b8c330bda00d600a8007011a3e3200ec015009e085c65186cb03fe329a00dc01100360054003859b0b32004413b8b731a161fe402786ef0df6007429584f70c020f5461991c5177100760278015000e166c2cc801104ee2dcc68587f919fa0f04021813b0072107c01982170d96329c0ff805910d621541ed801d0a0647b42f183f8803b004400a80070b36166413b8b730ff22e541518ccc80370054003859b0b3209dc5b98d0b0ff233f4021813b0072013c20f80330dde1bec00e801b0bd2277c36584f70c02149c6538c3312d207fc4128c8105c24d341094011802200546884011802a001c02783d100224c8448a4011800e4c84003801516e62de4008859b0b32013c2ce8d0b1a0600e409d845b17de00d402393cb085a410c281916b26ea324c0d687e4806b00d408e4047802a013c0038b550b52342c09d8cfd08b62fbc37786fb008e2e4c29a85271122154c43187eb18d2077c893848d205a3052023c00716aa16a400a8ba3009e16645cf845b17de1c1c666855320a6438c5ce404593ce001c169804b0092011c00a859b1a22324c67e8ccd05010076003859b0b3217a45c38bab1719006e00385990b362dea00cc015201248dc98c4015802a007400d805b00323e0c00d8007011a06cc2ae90b0802b001c00d805d00b60114023805f00c2192c37e823125ea0dbc398855d002900d600391488037014c00d8007006a1bf4000804d061a45a400e8cf8809b013401a801b000e1bf4373934d0435014e029801d003645a401a800700021bf410e830c80a7001c000804d006a006c37e85990b3e1b9c03b81b3243a086c186404d806a013400d403781c600da026c0070dfa16642cf80012682487418940358f3e00d201bc43512f500d600d823b0d961e7c00d8035048a001c325897f089500d600d82590489006e01a811500361e7c00e80070b32167c03289ed0ff24c6c04c803900a61a9c05b8cbb009a3f1c0e68c8d05c200e4027803307a206cc0e28037192a1eb42ec8ce2816f013c0198599269a31b411e8c61034607549a78a2280a700743cf931b000e190432586fd0b32166c2cf87cf20b20dbc05b934d03923f1c894806f24c22a7c250857f00a647a41cf40b7800e16642cd823d03462a7c8cc4065822a00d400d879f003a001c0329361028e4e3c03693310365019600e86390c821b34003864b0b32166c82c806522522a7c6549347163d019631c86410d9a001c2cc859b153e32a46719347190608dc511401b822a00d43cf80070b36166403280b70036061c647810a80cb045401a879f00ca06ca05bc007028a4a92032c01d000e16642cd8b5d003605149ba806d2661014e2cd859f03d628f4662404d8c9618e4136804f00660f442cc823d009a068c0ea8a2520fa010c87a4035822a001c3208639006a0b1c9b085710af6121c3e340358c721904032800700a602dc3e886cd0ff202643538cbb022a083402780330466426c18185ed00fe4d9c01a8c61264502de0328053022a192c31c934d04d202dc106d31b27ae06ca05bc1150c8218e436680b700ef17b403b40b7800e4c3405b8cf080ef1fd42ba4065800e4c8402981150c961bf42cc859f25ea0dbc03280770e4225e41869227041901de029800725ea16642ef81150c9618e484d82690bda10cc0d3820f241634941a3816b186d019637e864b06de00e400880070b36166430986a7009e00cc2c78639269a4dd4134842d12f231b464d8cd100ca489c63b8cd507822d545ab8b4f0b522b8c0fb85a5212e44ac3ca82b080a718e432081150476014c36680070c964bd48c4821500ee4f5c2fc4077800e4bd408a864b0c7201dc2f6826a842b013c1e886ef0df61bd42cc86e7060e38440378d8280ef001c32586fd0c720ddc1cb830704d60c0c219807f05260e7a029c115000e4c8403b80070c964bd402985f880ef013c1e886490c7201dc2f6848480a7001c10a89610c82192c37e863904d6014c219837723fa0a6c1d44215842a28d211dc0070fa1045611880070dfa04541878000822b001c11886fd0476007412a811506260d0a12ac0070b3208c437e859f047600743908313000108ee11893d7183108c6003808c842f001c2cc859b1686085a10ec6e7043708446374217800e16642cd8b608427013c0199299198108362cc8a8516ae) (ReplayFast.packedGroup 6 0x144613b83b888bb139c185852684ff1d7413f42ad8d420ab218cc3930cf2144434e82810631087e15c821f2941111627091ea83b31c642b78b0681a3076441080d088831f1401d43ff8d02110422e859e878b1e0c1c782d505650df622282f286cf0d9c2fe40998c0e02620e3c15112b1061e47a81870f060f144df89b3135a1cd41d1837d17e61dac4cd814d07fe0a342b581c6878b061c53083c50e6a3ff44868f4d0d3e1fa4950469f832234721e2ca6f15620df41a9c2d106a5061e1e28681072242ac38c947d20b6061c345c68b1681061e27081870e2e1a7c89c81910e6a2af20c3c9ad030e29ba34fcb4513650f161c8822321561c64a3e86790f062b1c54889dd165e2d348e4871709c21dfc450919d078a2daa10ec25104390226044809088c7041c81e445188a22422152c8cd10e2196c23186b101260a948e8469d8c8e1ee47e9460d8766187a22ec441097211720e1c60d03863cea34ac7bf000114460e88510832f10842128f288287050c0cb4689877a2c22343c5dd046119ce10991088ce304ec8f645a5984a16922d1cc250b4506de61281b6844b3094112408b984a022a01bcc25006d0676612819c8073309401c4669984a2a8a332cc25210d1986612886e815f309405742bb984a0aea32fcc2526dd0d1e6128346862330941884035984a00d2329cc25120d19366128df28c9730943954649984a33ca320cc2512a10c666128318855f30941574639984a406a318cc251fdd18b661287488c5730945cc4629984a25ea313cc25116d187e6128fd08c3b30946cd4619984a3f2a30bcc251f65184e6128fb08c1f30947d54609984a3e9210dcc25043517f66128f988bdb30947c745eb984a3ce22f4cc251edd085661282148bcf30947ac4451984a11422f1cc251ea917766128f1e8bb730947e4402b984a00aa03acc2500e917663e1803a8663074419885708baf09d418745cd8d2a06ca2dfc681171114ee29d858c8b7b3db43d445bb85060ef22c7c1310b1d16e633994588b63198c42692908b531a0c7fd45a581f63a740ad45a383a22e640d641b780422e6443781b6899f0e0c35b9296833f067c201413d8d1a02a42674103820604f22cfc8a312222f042a7459d9bae36121a9c14f06a50d661ac89b28113022417b459b9b3e05ec7354599959e27aa00cc71709c21cd416780188aaf2b8c2ab8b588a370e3c9084511871e4c0c33c93e127c642c410d44a384ae146c8c0426b83a209ac545449f8af6005a23ac55f02b9049621b806911ee128c26c8475093e06ca076c0ed0a2204922c7c1f3063e2f2209ec421027a1f822c0c5e70d2e4c522b6c295033644ba1cfc7a1073d155617c81ac885b0c7c2164553828a40ea216c12f1891102e21681e50ba2102a29ec19b112914e625082e28a23146c28882428a674e5411892328a5f126c89b40778aba01da22bc66f08ad0d661d187350c3e229483a86330c56214c1ac452d82a62562291c08d1e2914860b2835f2775143e1de88c3053914360b18a8a8a0b3d841d783a115dd12567c0819b1fbe50ea1a5c56d02c9013e24a834b009d13fe10992390b7113ce20a845b228e23ba278d11928710e7e2ae839f0e7a1d042c242458db21c6c2de92f9287209146f544dd81f204a226bcc1f18fe1aba267c49310f23d9a261c1c3182104fe3a082b48033006409f44c1877a0dca006d157001a030225ec4bd098205c47358e171b1e002c73244c19a9234b468a800b1a8512f66a881711ce112ee35d81b2896b1fcc4d14225844a259a257d14f0db112ae33781d481171d047d28276801b022c0d94007800e0032230c00708c1115e0038456825b001c0964063800e018a251c00724f50c260038308872b001c1ca4469800e11a20e7c007039d00ee003803a892f001c6ca434b800e0d2a24ac0071ba112260038a58890f001c4f7447d800e4402237c00715bd119e00386d68897001c4f04447800e2b2221dc00713e510ce0038aae881f001c3ab4407800e2df2201c00711c50fee003895287eb001c8c343e9800e13fa1eec00712ad0f4e003891e8797001c96c43c1800e27a21dfc00729550a0e0038282876b001c32f43a9800e29a21cfc0071c0d0e2e00390028493001c1244389800e359a1bdc00723e90216003808484c7001c1314347800e479a0cbc007032d0cc600390c88647001c777431b800e41aa188c0070fcd0c2e0038856860b001c34f4303800e24f217bc00711f90bce003881085d3001c5d34247800e091a171c00707e90b4e00386f88593001c46c42c1800e27da13ac00704e90af60038fa0856b001c28642b3800e0f4a158c007125d0abe0038504855b001c81442a3800e509a14fc007152d0a5e003883e8527001c6ed4291800e51b2146c00725110a2e0038742850f001c97b4285800e40ca140c007262d09fe003830484f7001c42e4277800e20ba135c00724f10986003828484bb001c9c04257800e4e0a083c007020d09560039388848b001c1794243800e4a3a11ec007095508ee003937e81f3001c07c4237800e4a2a118c00724cd087600392528437001c2ed4217800e3e4210ac0071ec9084e0038fd4841b001c7b841eb800e3e720efc0071f9907560038fb6838b001c67741b3800e194a0d6c0070e01068e1d58ac6830f1cd489c413f91723df208fc3a11079))))) (q (q (q (ReplayFast.packedGroup 6 0x4e1c91b818c80af002401980ed179a16542c8814700ae338420f83d908b2039c655805919a6116c06a8bdf021a483c13a906d004a007c11e82e1060208cc04e82a118ea169c035874703ce321a02cc041187a00fc07685930b2200dc64c81ff01a60164465812b8bf61d2c85340e780ae338410085910b2a002420f83d908b2051c0198041187a00fc5e68597271e043413a8c5701ce04ac669845b0fbe2f7c009939500fa301a095c4350a861d042a54057828e2f3402b8cd304ea1d7c85340578256333c2c885950012015c1ec8459028e010461e8bcd08b62f7c91f8c57272a09d40bc8c070b5e38a2095c147179a491413a405780ae106c2098cd3199e002e0208c3d001601460bc817f18ae3b4c603400b8016301c06e849d2111002e0a38627193210e40208c3d00a219241048cab0016321a028c5970b2603845ef8051190e09e425a81da80a3174402884cb0ee21f22028ced700522252004c041187a217c42c88210fd600242088057083a106c20f841319ae334c6708ccf00a232641028c27018603740708c0717be05fc4d1939f04e609e42468c0d190d030e0208c3d0b2e164c0a38649041232ac7ab8c8680a3002420f8ce10836334c20e8cd70c4e051c160400990b2200442f881910aa00cc0208c3d0012335c053813b184e051c0cd80c301a6035409580511932334c6438c57006e10b4655419b8276309c01988550012335c0208c3d007e03b402c819b193207f40f881ff03ee32ac6438ce118ea1ddc2f983012659066e0208c3d007e03b442a803300b207b40048cd70276309c0a3885b0c9a334c0cd8c071af210e467092bb03f6321c63a828911fd066e0048cd70276309c0a3885910c600cc0cd8ccf0362037c5ef8169271e315a0cdc5950b2607ba09dc03310aa029c0048cd710b220044318041187a00fc07685970b2a164c07487d311d2140c0cd8059027602ac6038c9900f22f7c06f81e5195600dc3148cd30856333c0f7c48f07ed07960208c3d03f207cc6028c75190e210c663419b81aa0b9a09dc041187a029c4748503007e03b402c80ab193204ec66385ab031904ee06d8041187a302407489c5064a32ac64382890be623fc67081fb18e902ae0fe81ff19564f0c67040a7808230f401f80ed02f205fc0c08c57180e331c2d58c9901a601640f881ff03ee321c670856d18e900260208c3d179a00246138173040a2f7c669823700f7162c603817f13a100262c98041187a216443181dd199e00cc42a807b18ae20043f5885f1152206401f80ed014e01a40a28cab02763384028805903f207cc0fe8c75190e32640cd85d103ca239c1398289198e301c0c089c5001202aa0eec5071fd901462cb859100a2034c0668c9917be16b45568233035e31d2053c03310b201ec91f8c5680f720040208c3d007e165c2ca81a901d6141c3e98ccf00fa01ec60380a717bd06c642a885f008230f401f80ed0b26164421585f703da016406580d7180e32649638da50c52082c6708c871956077463a4135990e32ac0f78c74808306c41299359184e010466580ed083a13dc09a885b112614d40b38503204e315a129d359184e094c173c20519a5094e2c581b18a92335a020c04118ae4d640adc167184d01069ac8c27005e06c464c82e719a6035c076911b24be409c6558cd70a06162c0fe842104a6226444b881911520fcc824815b0276333c0208c7519c214f464342e7a6b20b061028c2684a703b4976420582e6059c5ef8c571c7e336a0d8d359184e05cc0b38bdf18ae336c06f91aa831b059c62b417b883a04d20adc5970b220b9c0d8413b8b2616443a78201084a17ea09ac5950b2213dc1ed412b81aa034c6698c99040a1932076c12f187a04d46138139195604ec66b812b179a03b202ac9d1007a4d6402a80ef02f605fc0ad8abd022e2ccc3a0818d2402021c2b2857904ee131405d418d82b634548df856504ee4caa0adc0ef1bea056c0438d1482f727440b080ef1a5a08dc3fd847880ab00f49ac8055007e27440bd818d005a11e47698f19271e4d8c779818f0e963c6c210932b05c20c1c94c81f91d5506360498a931e0905ee9eb80ef0aba48d486580ad02c21e7c1eb836f021e1bfc3df879b0b0a161c0d984a711bd01560bb8e391c960e7c3cf824e807b0ea430d874b13a21a940c7818d00aa4d646e68b0522be1b1c01782371a62363c01e817b0a92012c9618127025226e4726847b00de01a4012801f1cfe11bc04d84f7083a3f7c7358d5320fd01564e8818d031e1d2c35286ad1c2e08dc69b8b05005a05dc73a918904a611f402a84110a720b044f58421137911f60fe81f903e62d9c72e89431cc9015601f8fdb2532045c1708055241e26f21d4c9d107522c149ac817902d234b217cc6f305f211f21d4c9d1029e274435282370d6e1ab48af86c702f6464c09381291a62012c0378069004a007c04d8e4d08fe0ea42cd86471fbe0ddc14c869b14891ade9ac86ac8d4b1e243c386a482f727442cf86af13a21adc0b3817b1add1ade4e886c71a62457c35b86ad0a2e26e46e6879f164615dc27b847b1cfd1b1e0b581751b991ade582859f0d5e2742358c6b1075e0eac53546b194820ec456946af96b20ebc55e46a595ea317a34fc2770001167e2cf861b0f862d4a2cfc59f0af62d0432c94931ae22c8a2cfcb3516ad) (ReplayFast.packedGroup 6 0x1c663582e2808334a4020811080b31284746405789523a22020c03300823a1c1388d29004e31ac02b84ad022602cc038927d19c9015e02c8d28808300cc1388e8d00823a3c2c58d291a7a03349ac8e1d00ae01665a580ba80af12342548e890a0e13ca020c03318fa31ac03d8d28806734a463e91890f5631f46948059011a029403b850318fa0234020805927a601f469487ab26b2015c59080a70a4e30ac2738051196601c40558032814f12a428e8cb30ad231e4320806904b901de63e808d0082016403e896d1a521eac9ac8057014a08ec038806918f201dc28391ad014d01de9e98077018615a48a780ab0f76078a061c7bb0b0902ae1e38a2c80ef2c84019c03300ed029629c80710475016663e80410de202343de87410b12161425285688067106c019813101d600fc63e80d50352163c403832f00b20292053c1691ac102760a39242808334a49ac8c7d008234a41a6805701d62e8403e896d0266027405393d3063a2714404884906721d2c04640a7840e418a04ec1ed00b2418c9e9407d98fa34a43d5807b84ea1d6c046405983f207f402c894316c501e67628dc91c960c7c77940419a5201e463e82ff27a60c1c02c81f905c24d641a6805700822e8203ccd29104a01e40a293d3062e20941a689b280f334a40878d2901e203cc3d5882500f20f2c1a14079869a11ac9e9407782d2357a02cc1691a81015e0b48d2e80a31bc412a404181d60c740988335138900e62468582806f07f409c80d31fb6431c018c74b00270b8400040118072192c4fe828d260d002e16c830c8013015c0288041187a002c61380e9006e335c03e85011006015c2c980110b2a165c0208c3d0016309c0748031007e004c0048ccb00ae10bc8d08bdf00f2336c603847110c900de0048ccb00ae10bc5e68037180e0b8c02b80370942301a01bc5950b2e010461e800b184e03a4018803f00b22f7c03c801310061fb43e9807b199e015c0768077013a23a460489a30a060fc4139881d03a6321c47f8c75015607e464c803719550276028805680ef010461e800b184e03a4018803f00b22f7c03c80c500ae014403b407b80ae00244d88cca80b300246658057085e2f3423980e11d9e160415e400b8012332c02b842f0b2e164402c8147013a002c5ef847301c201ec56183ed00ea31d4013933d276208cc8cf81af245e030a005c00b0012332c02c8bcd014e338420c8ccf26d209d2053c059028e2e92005c09d00b200c40048ccb00ae010461e803f01da16542c980a710c6206c0658c99019e1f8445480d919c2002c66783f90a061eba06cc09d00b2051c02b85930b2204aa065c059028e00246658057085e010461e8593006e038c3268da5041604d2053c09d0062010461e803f01da03343ea409d8012332c02c814700ae07b43268c9903fa07fc0fb8cab19c231d42d988ae80b3015c0048ccb008230f466b807d19b611c44398ccf082e0164435880b03520cdc62b407d8a06015c0048ccb008230f4283852f199d00c60048ccb00ae00bc613803118ea00b45ef807b19ae0384239859312aa10bc0208c3d1bb2070453e83ed0b92333c2ed889d19c2141c6558b2d0e9e25d203dc0e1085e051c0e0807480af00246658bcd0b26015c66b843100f600bc4aa8c27028e09d439f87470a8d01ee03d807d014e015c66b80091996164c66d938f0aba309c04e88c1058e16142c18771002e1a843e1943b16c9027602b8cd719a6010461e85030a26027466740a7808230f403e8cdb0aba0604663807b19a616542c987bb1966161424684a90a06333c20a83fd10d6029a03dc07d19a6010461e8c0702fe032c61380e900f601e45ef8cdb00ae335c66980091996010461e847b23564eac667809d0a062e5a065c057271e335a03eccd3008230f462b80eb02f2032c603807d00f5032e62b8009199605a45ef80d900fe4f1466d409d8b2a164c1a7407b819600246658041187a00fc07685970b2a004c03b8803091a123c08d8ccf0a0644da03bc5970b2a3f9202bccd30842162c02b8c27005e05cc5ef89d1008230f40bf80a7180e21ac81680590952333a02bc041187a015c0bc817f18ae301c03b8cda80af015c66940598b2a164c28383f880af162c06a8421164618045aa8bfd0a5200246658041187a2f342818507199e109c1e1900d240a3cfc912937b165a4edc2da84fe8013010461e85950b22002402b8cd7083a0f6422c805919a6116c5ef939500f5016602b8cd7008230f42c9805101be315c0758059013a333a06fc00900ae335c2c88595083a336c1ec8459066d0166004805719ae01642ca8591083a0f6422c849b12dd016602b8cd7001205ec6138041187a164c91f8c5701d6014404e8059199d0276891926503b9016602c800900ae335c0bd8c2719b648fc62b844d02d22f7a02cc00900ae335c0bd8c2700a2010461e923f18ae03ac2c98011891a004424d8cce80a301040288c3c80af015c61382e70066010461e803f01da164c2c880591956035404e874b0ee233841008184813b00242ca859108360f6422c845b17be027462b9387246d027602b815a80b3052402c8ce108721ddc2a5405981aa05242ca85910012106c1ec845b17be015c6138033008230f401f80ed0b26177c02c874b030a07b40fa81ff03f6321c64c8c7501be17dc24a405988b2)) (q (ReplayFast.packedGroup 6 0x1f0414789bf13ae01244c9403993962734295801d138e15f44e481730966275c26880171e5e1574745816b1e2100ce00087bf00021c644e589ad020a1e0c4ee8037007227343a082a3006500e600089ad020a1c5c8bd87c513ad00de00e89c71396273c3e289d707fe34244e94033803a271c2bc89c902e612cc2688e090aba1e7c593401d9396274400e8033089200e44ee80370cee15ac8b689ad0e2e041400087190f8a275c8bd8c35139a4e1409f403793a200e44ee89db13961c3c0198449003a1e2401b89c90af2273426f852b02721ccc263813b02b63d0444683d10a1218841f7823721f900de4e8803913ba276c019801d139612342c484e701260a0401b91d51f46014c2f289d2806f1a344ed870f123a2464481890111f6233441b8f3d20ae1ea44ea86db0e4e1cd4349827713ae26b40298659145216a438a8531006d024e01c89dd0d1a276c4c9809501da150201cc03313a2272c2be89c90072276c2bd89cd128e024a01cc01d006619dc2b587bf22da0002019c01d139600cc01c80d502f2272c00e8033007203544e790ad114a241408089db19721f0c4eb41019396007401980390f7e03564e7858713ba138406a89db01da450206ac9dd01aa03b639a89b281ab19dc1be87c513ae266c4ee900711a2208c46a890d203e15442a7814d0c66188c344899317b61a142ef91e10bc250dc0d3823f02e2090201cc0331396273c27089d108b2247448c89d908da1c2401c89dd22b61ca429d900713b6401444088eb09f21d4484883d10bbe43bc6ba403993b2274401c80938bb2275a01ccf6b02f100ce4e589cf13a200744e6852b0126275c01c89d9058e1a444e48585055a1f4482c87b30cee0df41628bdb1dca1e7c019869e8073275c2c28039139227444e789cd0a56138415689930cba1efc4ed870f197232f448088852869024e2ec8584803b272c4df801d13ae024c3e1850a812700744e5809313b61c3c4ee89bf259a22d44d9409393ae1f14425401d93a2272c353810113ba1a0406a89cd0e6629eca5889db1222243c33b8827110a22347ba83ef01da273c224856b0c5e0de46279177135a12c4147801d1326024c7f4821913362dfc75989c881db27344ee854d05da239206ac10113ba26fc4e5817b135a1c5c06a8153139d035608086a701aa03b44ed40d5937e04044ee86a70cee15ac317824d06f2053406a89b282f727744df81d102f6273c4d9884b0a0a1cb409f890d1e9a1f5c65c89db0cee51f42b58351072644320bdc9dd06b226fa0a9c5c7136504064e5810102a615ec4e789db197223ec81c84e1217a05e62bf89c882a7272c4df87bf0a1504064df89d1139a005c295810102f6054c4e7856b02f20a3c96041538a5626fc2a6852d02a6057c4508885189e26b43df839313b20c8473c417b820227444e6852b002e26fc4c9837f02f20bb40af8e8f0f3e39e20bcc56b0f7e148a080c9d1139a14ac00b89db0e1e32e448088fb110a40e47bc810102f20e044df83990a5a3c5462d855d139d05e64ed8947139219643c289bf051a266c26789b282e705cc3e089dc82e727244e889cb106a1f144ec415b9202243c8a2414993ba276c565803b13ad04ee44088851e7a24048a2413993ba276c56589d6826b1eec3b08cb28263516496b865e825f12bc1f6412ba5ce122a08ec20f0f1209dc0cf411b8aee02ba08ccfa7221203c41b8405982320162087c7850b9903de01f8fd681e7187c13b40ed8f161f32075c283058903a631d803c81cf1b0c14140e3817e1a5c10b40e18f0e1172044c67b0111037e01481b681b7017459c40d98d06047202fc78900bd03561d1876a81a71b1c69840d18d5217ba067c161077d033635c83b480f312b403c40518dd20142065c6eb05f103169dc869481670b2423340ab81c21752053c5eb1e6d029620b8196813b19bc14f407d84ce2be203dc3b3136901e606d838880ef122446240718bba0c4202cc479008209f44cb40578cda1202020cdc900f100ce37486ff0de2183c1b8855f23dd003e090812709d603dc1694003801e000c2ff8236801f000c11b8c6b0f121e1c007807f04e23d3c0468163130100b631585a307f61822007c0032466003c90682370f0e0bb4635400f8006423411b4003806634a49ac8e1d1a7a31f402082e1060e0bfc7308e7300ae000c0168b630472003c7428295212500b614490608007015c0198d2918fa010417f8e73060e39840fc82e118d64d6470e8d3d09423a3402c80031d1e09d40168e6d01b60a2405c80210db900b60fc80cd025e00fc01682391a36003c20a84231d0a3a2474882950a32102a02cc0330942015c6948c7d00820bfc73983071cc24d6470e812f007e0c74742829500b2008401291e3017101660198e8d1a7a00b436e912f16c63a4452f8239084632fa02bc0331a5231f402082ff1ce60c1c73082e11a7a31ac9ac8e1d025e00fc733831f00e23a3c13a805700b201dc208841508363a24743851907864dec04e407783f2033495b40578332387418f81f9019a04bc01f80771d1a015c20a841b1d123a1c28c913680ef31ac21a82e280e33874733831f03f234f4066812f007e00b400180771d1a4374139853710361f54208807080ef06640fc842100af034425f827320c239b2001cd3d019a3874246800300ad01066948b490081) (q (ReplayFast.packedGroup 6 0x5cc538807300d64dec26d843d1a96063e68b801d20ca3f640a9418d80b61e0c18d41859e860c2202dc1050afa15ac22781851212016c1dc879b05e5016e02d8bf0830f157435641858afa0ef4082856b002606147588bf1257a4f841d38a90830b04142ae80d2820b15f40098579003a0614082828f03222ccc5718b590e46288a0c2c191150904168098783071e0b5406f80ae803307449f0821b27c5004e009801d03220062018c719027e139c3a0801d0f0615e4151819b073a03b40269011071602c42f7401985c21f1438c818516b22d4c3be8681031a00641c28a23160e061c0188b230e2e04140c78b330e66137c3d4890f110a47ac1e884fb0a2a065c5a8418f96b2007455e83af0aba067a018c1850f8a2d4c1708019070a288c0c381d9031900660c287c516a62d6434089451292007401881931682054482d8717020a471c27080192272228436d8885106e111427e871505de10740fc818f1fcd064e0c287c516a606345ac82e1003a064c0a686af164604140cf8b33033233ac39984df032a243a0cfc01d0f8a1c643c18741027e15e4151819b161615ac2688fe9159e22fa0c9c1850f8a2d4c0c68b5905c2007438c878303261d0409f8abd075e2c8c08282a303361e7c6fc83691b95066e2738579160e0344a4481e306c651f20c9c193164606660c28b5916a2415c4878b330efa1c5c26f8197a33a2af20c9c1850f8a2d4c5ac868103262ccc39987a9121e2c8c26f8195832a0b3c55e4195906e2d643be82ef034e2ebc5a790cd1fed064e0c28b590e3204fc2bc82cd157a2c4439a949f121e20dc591873f030a1f145a9818d0e320b843c1810505de0a8c0d391af169e06ac51186790722088c0c393bf1b9506365ac82e1003a34741a98ae2830b0b8434a417f832200720bdc38f2606135a019d0ad006505e60a890fb12b105ce0e4826f102905c65d88da282d71a8c7f9415b82b6190c3558ef5030238da0adce2503023b320a9c35727be39c20a4c18302fa362a050cd7d02fe02820a3c28125ae0d1a09dc1d10aa904e60e882f103590406083847504ed03b61d881a2809b013452e40cf819e0dac14985610365037e3ad80d58eea175a064c95908ca2282063c06708ee2c9a055c4bd1899025622a802a81271acc35e81b280a716142ae80ae806f00dc01d40498f12126406e829701c5011e23c801c80731e24157822f005500de01c81d1006e0cfc3e180470d8a2a2a023c0390f8a011c263811a808f00dc19f8d0f02120b541868039008e06e435c834712dd011e0378789008e1afc35a860703924b9c0e29284808f01bc3c486c112de02bc2348471045a3e5201bc74b00720b540e882e1009201cc0f68037067a18440238d0f061a2a2c73181bf0f861ae49778093045e08a404a8963081a389c6cc8053015626240578d1308e248fc8328b19080a0cec3d68847018e41240b58d9680a7012419e803903a2184454582d5008e398c01b809512c6024c11487c3061a06fc26187c500a62c6c5868b1d161e0d14589405380a62cc459f8b3d0652408a029c053019229745ba86351699032653a890d0fae03540648a5722b2296a06acabf22b22b12064c3ad03ae2da45ad83290e1a2c5a04ac049067a00e430887c305aa1f148b081d1151615d405740938c2200e419e87c303a22a2c687807300d6037c3e282d50f120dd41f480ef0bba178c049404985aa07443c480490e8217f4309813f0c3a1b2c04a831303d63b4c6f88beb1f020a743e183bc812b1d043c4823a812715cc057404985aa07443c4809300ea1324024409385aa07443c484cb0093160c30b804880a7284450a8a2f1436075c5134049835a1cf42c4403985aa00e4187877505aa3b1c01cc1470072429a023c20704060c3201cc75b0f1209d201bc2110f1900ce32c84430d061d4c25b85a9117a124c248858d03fe032420c8670803b00dc01c87c3008e275401989db003a271c4e589dd175244b2023c0370072274401989db003a271c4e58beb275616dc4e983d5008e16c44e44047807200dc00e8beb275616dc4e9860513a2272c01989db138e478444389cc806f274401989db003a271c4e589d71972240c43880490a56273402389d322e20ccc01b4047808e00e44e589d1009214ac4e687410a5200cc4ed89d7197223ec81c801d0c0647843e689c90f0a0bac85693ab0802273c8378244808f272c4e880490a56273401989d7008e42d44e44049939600cc4ed89d113ae32e448287db003a271c25c858c808f274400e89c7139600cc4ed8cb9120623344ea867f1f8a1c2c2f085df10e200e4331877b0b6210fc7b4941d07a208d433a8992807327444e5803313b61c3c00e89c708da00e489a89c8807300e4023857f1399011e01c801d138e00cc4ed89d9231623ec81c90d70afa273a01cc01d138e00cc4ed89d913961c3c4ee81490e5228744e69141006f27242bc89ce8067274400e89c71396247448c803300722774024844113ae011c32d84b90d02276401b874109ce15e413b85111366272426889bf0e6a14142a2843f0b7e16f44708ce71222064c0ca81ff0a62236c347910a809300e44ee801d138e272c4e68b030882275a01cc033009215ec01c4049803a271c4e589cf0ade1db43e0828f137e275c36f8992807300cc00e89c7139a00e44e7856f0eda) (ReplayFast.packedGroup 6 0x7544be40c78eea031c3e180af0f0e1b0435c80b10366032c0648559079503261dc909d034a032416f40cb8016031c3e187690eba1e1c24386c10d7202c40d986cb065a075414b822f045a01244fc83bd034230447a28171005613b41e582cd06da03fc4ca89a1132223744d340c786821b043c386b9016206cc3e1875d0ed204fc0d280c71bca427416f83b9019303c407d80d2818f0694062836706da046403340c585be03c407d8066816302c422784490682134a058c7690eba1f0c3ba842901c2002c3ba87cd099a002c08d409b80164f5a041c00b0136096404185f8812b0f3427780948157002c4bc409780162d5a048d241093209c41e4809104561e1c1f44091a482128424c82710792161c11586c1021d021628b814280e74d640b2405f80160e6a029c52108f1004e029815f002611e4290817502ee35dc8df8d1880274d64009405382ca364c9ac8b768097000c0b24013900a2a22005c05300e6012c009800b0ade05ea029c04b00e60e3c0e8800b0f0619dc029869d00be02441498fd30f6a0212048c05f00261104039804b071e014c06282c5001608b41178c7f0122025c5f288d2812f01cc116804b071e004c02f8c7f0122014c3df861b012e06ec009844100e6012c1c78053018a0b1402f93ad0b5a49fc04b87bf058e186c5ff8ed88123017c0a6804b03a201cc02987bf018a025c33b800b20b6110400980db151e0324515405f809601cc1c7818900a7012c039867722da0e3c16a844100261e0c3e780df01620f2c201830d00a602ac114822f00be031c7c1847b0121017e03980ab045e012c1c784410f9e02c402f800b17c9014e025807305aa0e3c3c184410f9e037c04b8053250902c603980ab045a01cc055822f0452012c1c786f1078a1e0c16a832303a211043e780df0cee45b400980b1018e3e0c23d80691f2a09543b98d0e818f004c22082c5012e01cc025838f20b60d2458c80db0a562c7a058c097001647ba055c04b00e60b541c7878308821f3c06f809700a60dd204bc04b00e619dc8b6838f03a20b542208783012e09dc31c861301fa033c055869d0f9d02ae025807305aa07441c780970c26004c005867722da4c0c63f878304ee17f41e28323015611c47ca8d471f0a343c09280508157012c03982d503a20e3c04b86130026002c33b916d260631fc1f1878301aa18e422082770bda03ac0808081010e0f1424280e51796198454540978882411a048c06b1f2902266328e7680e7004c00592a10d1600740c88a2306fe2cd42ab401380e6004c0058584808b12ec136403187724274069402d818e374a009c04b0cf2002c3c181d1051e0e4c220802d00621f3c3a08013035a15bc19184eb09d2025c30485dd0c320c0c04885bb07ad00c60168393051e074433c800b0f060c643a282d302be004c27584e9012e18242b783230c3202442ee8302805b0a3c37982d905ae0b5401680890afe1efc005815f0dfe110433c87830f6e15bc00685dd012218ac02283cf08f60f7c01891f91dbd011601687b705ae0b6414782d5008a0224005815f0cf21e0c2bf800d1d7a1ab400e408980161e0c35186870add0116016857f001632ca016c00b05aa057c3798393051e1e0c02280ab005a02242b740ab8f061bfc37984410f9e002c16a815f05ae0b641478c3108a215bc23d803123f208ec585409787260a3c00587830de213ac27480130056025c2b740458016161a018c3930f062a74585401380520084016400b82fe016c3e2800b008a0074018807316b22c443468b01087e004c5428acf16a602ac5118679072640d409e8911054a2952055c00b003a00c40398b5916222c04333879310d901ce3df805b82fe186a018c05b03a251f4018808c80b70004018c0310ad619dc61a800b08921efc3b087c50e3201143c18589027e03ec718813109b2032c1dc90b6806315ac33b800b22da00043df80310b11011602d909d0f7e0234022405b808a02343df80450f3e01141ce861f0e32002c2c48741071604fc16e838f02220e447af948916150116005805b008a1efc2c4909d0a361d04316404580b60744a3e800b008a157405887a50cd613440c5404580b60e748cd909d00b60744a3e839d007615ec022800b09a201b62cc801c80b70004005805b1eb61f1426883a50e320e743c182a30ede1cf484e405b8aba000438c80b126562fc2026c0ed0099012e009895c801704143cf800b0afa009e01d87ce8017004c4ae81050aba041402d9359031a15e43e2857d0ad6113c00589090d120eec074801d0d5a012c4de83c908bd002e02d878304fe009c3e2810500b6002c086856b15b24d640c6857d190a0ee4074801d13d6162c4de4027820a1e6c3e2844f00b6002c08690db0ad601a4037906d26b215f401381c91f8e146c010840f07723ac405c86ad0155009e02d82fb020a1e6c3c180270ab2100a013c1bd031a2cb4082805b0ad641b43e2800b021a2b6422790db1a2e01bc9ac89890e321d2c2be80131f2a146c5db93ab077229c4710801d20ca054c4f581031379002e082818d00b64d644c4856b20da1f1438c874b0afa004c3c18027004a13bc16c821300160424908873f07723e04074879b080601cc0e190ef0b8a4eac1f2843d00da10441658a71031d01ce082805b26b226242b5906d0f8a1d2c00983eb222a)))) (q (q (ReplayFast.packedGroup 6 0x20a087c3b302d5014637b8050821b3dfc1aa86250da904260a891a68173137c964401f803e02e203cc6ad219611e2030c07900c104164f18bbe81871c6c03e8607004101ce03980bc81131854889800f0a1a3774356407384ee017a009c089016e000c02580730026060c8af8461018502260c88b2302121c3c0e882d5020a022413b87270f661abc2c4803d089e0ef4179865523722d62084c191012d022604687890de2187c2ac856306ba012c96182570ef21eec0444105827e0232052d01f0fae1e42021c043129224fc795403f9c0a00fc0528f30820705242cd41018ed20c2a076ce2b03023b8202ec05d01922a3c9558958806300c488183768113024c010407d800a1de2027c00300e634a2018c22922ad00be9ac8478805302ac07f401b816e00163ae87690f0e001400d8029005e15742ac93e3079604e417a80310f761edc2be8067205a013c35691cf00f900c69f18030805f00140448565005e0cfc3ae8787047634a2044c02f000a0cfc3ae8787047604e42f7402f8eba0014076801b0f0e00bc13b83cb0ad20b6481e402f81da1e1c37f84e709de13b4112802f0c6e1edc1ca8020805f122413182b280531e1c185401b8f0e00a42ac83c10eba001409c82770aba0cfc3b980a70202006c010802f080e08ac4fd85a325d648f415d402f876e3ac4069401b800a00a42ae87870ab21d7409c83c1014e09dc05581010eea00bc00d816701110406258802c81ef0ee417483bc80531dd43b4875d000a040c3e181050d4e1e1c3b9874b020209dc07984e709da15942b18617061617ac1bc82fd1b860fa460883bd026a230c17480e707d627d46a58d2924660834759829d1b423e7c2e0805313a23ccc90a80f7005104163c382ff0426090c27380ae82031da43ae8005067e1e1c11d81008207001419f87870eba1da4010823b0f7603cc080c0bd00fd03e6029801c81db158c320400b80160cc2075c00b06950396005824e81c3002c48940db801625f206bc00b0bf103560059066819f002c47c40cb8016511a064c00b16dd031e00590a4818b002c3e840bd80160e6205dc00b14b502de0058570814f002c2bb409f801619f2011c00b0ae50016002875d0ed202dc01185650715008e3b48787061602dc00e80050ee6027c05d87c30af61eec3db861f01460f2c2ad834123960d8405386ad130602fc011829b1786081c175914a8177027c3b4875d016e001405d835b056a162205dc00b013e1da43c3830b016e007400280a30ab61f341a086ad017e0a1c1cd409f801602dc002857d013e1f3205bc00b072e0012058c00b072d029e1249112814717ac38e866906ee114c22a802b85ba00aa04fc2850735025635889d0803737f42c58dfa800b00143b4875d0f0e19cc00d807f9ba6118c2f740058016001400d860b00fe05042ae87bb01fe007203fc5590016006c30580050ed21d743c3867307960d0485488a7274244443c382b10b4a1eec4c180ff053201f615f80d2805f1e1c2cf843b13a215743dd80fe800b0014010c00b0f99006e0058005068200843c3801d00364b9c7a2802b223213b41e5802f0f9a15f405d8186805f3d14973802b08a613b488c87870ad2138c5f88025846e11e200dc0050016006a010c00b25be006e3dd87cc800b02c43e187870eba1da43b98341000a00944fd8a17003600bc0838081272216b491b8021033a0ef49739312805f27ec1a08373118600ba01fc423084a220a017c9fb05163914051402983fe253a012c3410d7608440e785670ab6179a00dc01b1f4e2fc200dc00b0f860014058877313f60dcc50b80a70aee101c1de40058f0e1d7400d87690ee602c43ba87c3018e13bc1e5874b042603e40028025018900161a08787000a1aec14582bc800b002c00f80250c160d043538a17000a00841db8eb11e023c1c7818e391bf2108406b81ff026e00fc01792310b424c4c7a440218f0e101c143809e8037031c1a080b10ee6006c34c84070052008403e816d013d01f667a802900361a64063878700fa1b0c03f8567036501f6203869903c20a6c103914b00f901fe8e583410cca019a03ec00b0f861d743b48775056a046a014c00b018e006c20386990c16472c3e187870eba1dcc16f83cb025e13b404a85b7005606cc98986c3077241c403f909d00f9006e00580c70c16472c05887c30d4e1e1c3ae87690eea1dcc3a583b71d623c047838f030842032476880d703fe00a416f83cb056a13b42438e39007e04cc05b828b1c8a02641f389f900363bf205bc6a70d2e1a4c594906f1d7e3bfc2e18955129d00a67838f0123960d040148021016e032c34b8693017a45f42048dab1d7e05c477f848f14c9032e1458099013e0f9c969807c816f00847838ed103fe3c0406b8f030842472c1a086a7046619bc72283dd04d206d434980bd0aa63e048bc8d391b8637e40b880b68193002c3e183b70c161dd47588f0301623c0406383410f0e444435d86c327ca05040d983dd08aa162c05e85f513a1031e1a080b10ee627ec10880c9018e088411340c9801602c43b989fb2222050432886470c161f0c3c3875d0ed21dd408384ef079603241db8eb117a639d41fa81691aa90326328863f050603fc4e8909d1e02162c78140c784220d043c382df079613b4112802b04560b0a058c00b0d821ae405880c70c16) (ReplayFast.packedGroup 6 0x5fc68e801d02a21b3c070859f12ba4a84599871109c9038600e815101c2042480587dd114a4774482919714d90386070801d03222bda070c0e1003a045408683a114e50456070801d02a21c447bf882907c21b82088cdd31a5208741328184821f077c2c2410389ea195a004c6a70011015e02b865681ef03dc32b4101822a195a022c0450cad00de01b86568127024c32b40398072195a07ec50f0cad0126024865681c7038c32b40e781ce195a07dd4a10cad03b62ec86568133026432b40d9843e195a066c4ab0cad032622b8656818b04b432b406380c6195a060c3950cad02fe35389ae807700ec32b40bba93a195a05cc44b0cad02b64fd86568153101c32b40a587d2195a04fc3dd0cad02761e98656812f033432b4035806a195a048c8c30cad0226174865681070af432b407b8e0a195a038c09d0cad01be318865680db0a1c32b4061a622195a02ec27b0cad014e7228656809f41cc32b40438d4e0312010c6a7004100f63e1865680671b0c32b402f8d7a195a00fc6b90cad006e34c865680231a5c32b400f8cde195a005c2b90cad0026019800f0022002c3c483b30d4600241bc801b056e09246218c79003a014c00f80f50159007e1d9800900360044005800f003a310c12c804e803700441d9800b0036007c00e401b8022031400586570766002469d86a3001e1ecc3c4802f007a18f402184470035010e0058011076600241bc8615005e1bfc8fb8337024e03e201ec7890dd21ecc37f91f7020e160c05682f2805f0ecc021800880570b6c015401b80c23774a20809e801f004400587b30f12195c00783b3042a183400480c5000a127c12d809f0e361b64596807b1bba01f2007c01b0022002c00786570afa291c92c927323f20b143d9856504ee042c01787bb00b900be12c83371ded004600580110036008c0198003021d006e00587b30afa13443dd857b01e603548c9806c80231eec00487b3002201cc07e861f2402043c0194011818a002c00e8009066e0de400787890f6e006c00882370912014c2b3880480371ecc3c4838b020e187c900801a802300241c6800b066e4cac008857d02de2b3c77b401180120e34995800b0eca007419b800f0022006e08783268023007432b8091240203d472b8f7701d9002e3d9878900660ecc3518229005e0024062803d0016043c6099201046e041c07e81d10e3601cc18a8ad4801700cc01e86570766002469d8379018a00bc3d9801100de01cc02f861501fa4a5400591e92402006c07c406f806600f41d98009018a00bc3518789055a08c487687d9068e17b407a839f008d00f611486a3076647dc065867b0ca500460198789002203143b283b30012020c01786a30f660e2c083806f068e017c005803c80df0ecc3ec403d81fa026c7288482805f1ecc1d982910c1a01cc004401f8afe00241bc801f066e43b4029846100bd007e16280c5001250bc04486eb23ed002e37f800b09d6147c90080468013017401e93e1003a003c32b80090d421a8c52680bb14aa28ec5408a528013017401e801f22ca0b74004801d2402057419b802f010217ba02ec03d00120074973878902b215f42f187b7003e15ec062855d02de2b3c813859d0ba614cc060403d80664cfc06d803c80b33c140c08e42807b00cc004801d01364acc16e8f05030606046d78e43240215ec8134033801e1d52004c01d25ce003c32b93db233648341b98371018a18fc32386eb05ba29545088a3b147e02ec3bd8f53070e240c47d887100661974388800925c601c41e88a4f14961ffc05c88c680674834508919b147602ec1c392e7039a295c0d58e5b02fa3a8200fd2e722ca0b741a3400f84e6003c162801f27c6252c92c91f9018a195c3dd801d27c6483406a80331a764b1ca1c403381aa1ab416e8120803f1eec0078273058a007c12c87b3018a088c8fc878927c2097412d8c9d0f121edc24b8007015a4b5c18280f501fa0e7c02c401f801e09cc8fc80c50f121ecc16293e104ba088c1b782dd0f6e02b41fa8147066e17ba007c7bb003e003c3c480c5020200cc02e803d241a42cc0378805022100f632b82a7144209cc0648b1f003a4d6468780db02a2284c01e8a810afe286a02ecf450af604a2019c789018a04040428657003a1d2c3db8273006615f42bd861f25de048c021828102de282c02e8191162101764c682a9055602a46d88db91b520eac19c8191108e2524580887b01b1010e3d9807280670de432b801d018a1d2c153827300862c7c0648923124a288457380a511f621dc45688d7207200cc50d857f038e287a021c379003a4f840bf859f150a025c5a08b330e2219640bc403d8cae032432c805c803f007400f803c8083157423c403d8d5a026c23c401f8cae003c06282ab04e61e24920801f13d600fc16a80411a7600f2020d20d01b603fa01ec03f05ba0b5438e87b700be0d1c5058ab50afa0eac62180b5007900fe1b8801301a9007e92087b70e96440c890857d095215fc0359201002e03ec07e80ef060a370c20191d702b600fc0f490650136010c02090d4801f007400787bb16ce026c076400f8f7600741398549001e040c81390b30afe15ec2cf84d9016e4852007c01f0afe00c405f86eb00d2003a00fc127025201a400f411ba5ae072a086c155021904663ac811c82234f84095408392fe)) (q (ReplayFast.packedGroup 6 0x9c0068191003a1abc02a40138136001a006c027000e0584001835f06d2024400980ef01360714022802f001a037c13580ae8027000c048800706d60d7c1ce80270002058404d801301a2005406d8237012e03f45fb80991f8d004e003835f073a0584001809b007200640684011800e058400e80250bdd003699580068013000c01d8007003a161496b84610116021c23c40078022001c9f18003007600f400e83b90081001e001803b007a0044007800900b2007406087890e82004c0b18007077a0ddc00680350b0e028c03e855b0125001e02c878900060044007803b007a0024060801d000e006c00b85870042018c1be82f71a52040404180eb0eca014200bc7890022000c036801b000e139c22a84530ab600ac08884030201004e02c8003007600f40088009000e00dc03884c0802300440038dd3005a02da004c0070c7e193c32380090026019c1bd8017006d004e004801180260072004c6510c8e193c00180cd00da002412880ed000e0edc7588b048013000c3288647019a016402d864f000e374c033824b00ee03143b98052800f001c001801d007600f40048011077202441de8789045200842ad800501260334a1c801322c10086001858700ba008a008c007000600ec01e80e526b20074010801104ee0102008c01d0d5a000c01e86ed0e821d642c48011094202e402980ad01ae032c0144021a6b200743568007000600ec00480590f1203540788113221201a4a1c8c790e6e0d84049400d8dd6074401f805880131d9c0244007a6b2012c00e40038086013c018801d000e00840048d3b0f761edc02c80bd03a20d3439e8785003a4d6426e81110006167a003c031009e00349ac805701ca001a02bc7850119001e003803100b204ec39e8020801b013c00e8031016e1e1c2ad800500420384004873d1a761edc006857b0afa016405e8433091209240e886ad029627ac3bc80dd1d4601d2028c0690561013e02787a70041013e0108009009e15ec0af404f818e05fc5ac8009157a27445718b33023e2c8a024c75b183a02dc3c38212808b05147e780450e821d8c057404580a20192018c045006200843c2827e808b0084018874b001201149ac801d00b20b8406392a103220e0c0a7859f157a2ccc1d0873b022e047c5018e2d1c8228e419540458f0a0c6a016c0a7002f374c00b802c807300dc00e809b0bde08dc40293ba806f02dc6e94031804200dc05b855d0afa00c405f8066806f008400487850e7a01640e8807e806300342ae8b268027017c00980bc802f003401380170aba1124006878700620164907801d006e017c06d80672466021408240378042088c33d80890182058c2604031801a12c400b80210ab21e1c0e8855d0ee21d6c18d827700620074251909d0d5a08dc582403188921e1c1db80a901ce02b200bc017007600742ae8449001a1e1c0028031006e00e4020c19101d100e600e8013242100de02c808901aa1bac37994390546024c1b0804d01a500c600b8449001a03da00bc021001b15ec018857d01da00243c3800d0dd21bc42b28559006e1eec00b403781da15642b2844900121edc05e867b0bd1005e03f8c7d25de0422006c0ed002e00c40048787096201640e8805b0e7a01f40d682d9001a432c9fa903d090616e49e6400d80b61e1c076800900b21cf4219801d006215f42248037017a19ec14887b701c2003403c4037803a00243db80e101fe01e4055902d1d464b8433d824704d900c62be8a0b01d9007e30f851f0b0900660379342801738c40b081ac80030004003c009004100060008789001e00f40188363000e405496b800b003203d401c8586803300642c2400b8ece043a003c031000200f4111809f000e058c2c440078062002c1af801d0082003c1118037003e001a01bc55d000200c4002800b06be00f400e803712ee060c05a4037a6b2002c1af804f071a0254068895d04be380a018c045006203d40ae856700021e2401880f5006e088c04980cd09e202441b740378f120212018c045000200f400e82230f1200c43ad87750ece041c0598d0f02ba027c0388037220614fc15a836901620284085895c808b003c1118789011e020402240378446003c0604031800200f400782230182000401e82230f1200c402e85870e821e240ab81590892139c052855d0a4e172c02b403180021d0401e800f04464efc018800509ce18b4061811900e250e495c4031a6060066000874104461e242c380c9013a18248fd400b86be0d8c1c6800f0002088c3c48049046e00c4322800b01c63274881806b013203ec04f811a8017002c06c807b01320c52000c019000100c61118789013a01b4018401984461e249f1838d1fa6010c0078037022a02ec0309151003208dc08e80cd00a617b408685110b9e040a08ec223071a02447e941158086002c086c223071a3f4c07683bc82170b84172810b1ad1042600e902d1bea1ab2070c7bb004102c62f885f480eb10dc03a84d5041e2b52046c08d003a1bb437b87870bfe161c0b1852709522fe2001c00312ee060c8af4059803a064406380e10d1604243dd80b1003a2b8c0a78d1d00b2043473a40598212167c68e801d0aba409c02c410d87422af2084c1090e22007408682d10c76053c447862518c5043600e8af7175a47745594109803a29dc61c8aa881c3) (q (ReplayFast.packedGroup 2 0x161dc8001800e00040b0801d0006009c006801500260064008836500be074400480f300360d8c2b38005027e1cfc11b8017019e03047c080d10c6e0a6c026401b801a004c00a801900220de407c4019802600540068007000242cc813801f0a4a01a40398ab8802f001c0b08003193a00cc1304015803a) (ReplayFast.packedGroup 1 0xc076800107720004003800501de2a949ac90cb008d0016000805903a2001c0af80030076432c2b28005213a370485b80bd04a2002c00787410181)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35467 : (runProg 6 (evenMask 217) (s35467,get4 s35467 0) p35467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35467 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R Z5034 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1799,Z6050,Z1799,Z1799⟩,⟨Z2693,Z7135,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z206 65),Z3707,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1156,(R (R Z5343 u32 32) u96 96),Z1156,Z1156⟩,⟨Z1971,(R Z6386 u46 46),Z1971,Z1971⟩,⟨(R u53 Z2808 53),Z7364,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,Z3876,Z440,Z440⟩,⟨Z1328,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1328,Z1328⟩,⟨(R Z2162 u46 46),Z6654,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2945 121),Z7735,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4656 u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1509,Z5677,Z1509,Z1509⟩,⟨(R (R u111 Z2448 111) u112 112),Z6908,(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),Z6122,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z7220,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3737,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,(R Z5397 u112 112),Z1180,Z1180⟩,⟨(R u111 Z2012 111),Z6462,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2846 117),Z7522,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4096 u79 79) u112 112),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1352,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1352,Z1352⟩,⟨(R u111 Z2232 111),Z6737,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2979 121),Z7803,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4931 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1565,(R (R Z5770 u106 106) u112 112),Z1565,Z1565⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,Z3203⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3581,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1099,(R (R Z5215 u91 91) u112 112),Z1099,Z1099⟩,⟨(R u53 Z1879 53),Z6198,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z7252,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3786,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1224,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1224,Z1224⟩,⟨Z2055,(R Z6518 u46 46),Z2055,Z2055⟩,⟨(R u128 Z2899 128),Z7592,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4435 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5625 u32 32) u96 96) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6802 u46 46),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u121 Z3028 121)⟩,⟨⟨Z903,(R (R Z4972 u79 79) u112 112),Z903,Z903⟩,⟨(R u1 Z1663 1),(R Z5838 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7044,Z2613,Z2613⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3641,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1120,(R Z5251 u112 112),Z1120,Z1120⟩,⟨Z1947,Z6262,Z1947,Z1947⟩,⟨(R u53 Z2759 53),(R Z7316 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3835,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,(R (R Z5513 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u57 Z2089 57),Z6561,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),(R Z7656 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4466 u32 32) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1478,(R (R Z5641 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2330,(R Z6865 u46 46),Z2330,Z2330⟩,Z3087⟩,⟨⟨Z956,(R Z4998 u79 79),Z956,Z956⟩,⟨Z1744,Z5990,Z1744,Z1744⟩,⟨Z2667,Z7098,Z2667,Z2667⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R Z5042 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1814,Z6062,Z1814,Z1814⟩,⟨Z2704,(R Z7159 u46 46),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z213 65),Z3716,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R (R Z5347 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1975,Z6410,Z1975,Z1975⟩,⟨(R u53 Z2818 53),(R Z7379 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z469,Z3880,Z469,Z469⟩,⟨Z1334,(R (R Z5597 u32 32) u96 96),Z1334,Z1334⟩,⟨(R Z2210 u47 47),(R Z6673 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2949 57),Z7743,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z719,(R Z4672 u112 112),Z719,Z719⟩,⟨(R u14 Z1519 14),Z5695,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u112 112),Z6919,(R (R u111 (R Z2452 u79 79) 111) u112 112),(R (R u111 (R Z2452 u79 79) 111) u112 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3540,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R (R Z5123 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),Z6130,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2727 53),Z7229,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z301,Z3756,Z301,Z301⟩,⟨Z1189,(R Z5402 u112 112),Z1189,Z1189⟩,⟨(R u111 Z2021 111),Z6486,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2869,Z7529,Z2869,Z2869⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4201 u32 32) u96 96),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1364,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1364,Z1364⟩,⟨Z2242,(R Z6744 u46 46),Z2242,Z2242⟩,⟨(R u57 Z3000 57),Z7821,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z879,(R Z4936 u79 79),Z879,Z879⟩,⟨Z1569,(R Z5775 u106 106),Z1569,Z1569⟩,⟨Z2582,Z6986,Z2582,Z2582⟩,(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3586,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1104,Z5231,Z1104,Z1104⟩,⟨(R u117 Z1905 117),Z6214,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),Z7260,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3795,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1233 u96 96),(R (R Z5447 u91 91) u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2062,Z6534,Z2062,Z2062⟩,⟨Z2904,(R Z7623 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5629 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R Z2293 u112 112),Z6820,(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R Z3050 u91 91)⟩,⟨⟨Z913,(R (R (R Z4980 u32 32) u79 79) u96 96),Z913,Z913⟩,⟨(R u65 Z1698 65),Z5854,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z7057,Z2639,Z2639⟩,(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3647,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,(R Z5294 u112 112),Z1124,Z1124⟩,⟨Z1952,(R Z6278 u46 46),Z1952,Z1952⟩,⟨(R u117 Z2780 117),Z7333,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,(R (R Z5517 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z6578,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z7691,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4528 u112 112),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1485,(R (R Z5645 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2346,Z6884,Z2346,Z2346⟩,(R u128 Z3091 128)⟩,⟨⟨(R Z968 u91 91),(R Z5007 u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1762 u106 106),Z6002,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2671,Z7113,Z2671,Z2671⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1818,Z6078,Z1818,Z1818⟩,⟨Z2710,Z7176,Z2710,Z2710⟩⟩,⟨⟨Z225,Z3725,Z225,Z225⟩,⟨Z1167,(R (R Z5351 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z1998 u47 47),Z6430,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2822 53),(R Z7393 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3884,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1338,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1338,Z1338⟩,⟨Z2219,(R Z6694 u46 46),Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z7754,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z4904 u79 79),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1535,Z5745,Z1535,Z1535⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6927,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3551,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1070,Z5136,Z1070,Z1070⟩,⟨(R u68 Z1859 68),Z6150,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z7242,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z306,Z3762,Z306,Z306⟩,⟨(R Z1207 u32 32),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2030,Z6498,Z2030,Z2030⟩,⟨(R Z2883 u64 64),Z7567,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4263 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1403,(R (R Z5617 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2253,Z6767,Z2253,Z2253⟩,⟨(R u57 Z3010 57),Z7835,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z888,(R Z4949 u79 79),Z888,Z888⟩,⟨Z1573,(R Z5783 u106 106),Z1573,Z1573⟩,⟨Z2601,Z7003,Z2601,Z2601⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3595,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1110,(R (R Z5238 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u117 Z1913 117),Z6246,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2751 117),(R Z7274 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3806,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R Z5479 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2077 u112 112),Z6542,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2916 57),Z7643,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4447 u32 32) u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1469,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1469,Z1469⟩,⟨(R (R Z2318 u46 46) u47 47),Z6830,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R Z3073 u64 64)⟩,⟨⟨Z917,(R (R (R (R Z4984 u32 32) u79 79) u96 96) u112 112),Z917,Z917⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨Z2649,Z7062,Z2649,Z2649⟩,(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3675,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,(R Z5322 u91 91),Z1128,Z1128⟩,⟨Z1961,Z6354,Z1961,Z1961⟩,⟨(R u117 Z2784 117),Z7344,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3861,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1315,(R Z5525 u112 112),Z1315,Z1315⟩,⟨(R Z2131 u106 106),Z6602,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2937 121),Z7699,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4567 u106 106),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1496,(R (R Z5649 u32 32) u96 96),Z1496,Z1496⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6893,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u4 Z976 4),(R (R Z5012 u79 79) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1770,(R Z6016 u46 46),Z1770,Z1770⟩,⟨Z2678,Z7122,Z2678,Z2678⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),(R (R Z5115 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1828 4),Z6102,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2716,Z7182,Z2716,Z2716⟩⟩,⟨⟨Z270,Z3730,Z270,Z270⟩,⟨Z1176,(R Z5373 u106 106),Z1176,Z1176⟩,⟨Z2007,Z6453,Z2007,Z2007⟩,⟨(R u117 Z2836 117),(R Z7508 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z514,(R (R (R Z4069 u32 32) u79 79) u96 96),Z514,Z514⟩,⟨Z1344,(R (R Z5605 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2223,(R Z6727 u46 46),Z2223,Z2223⟩,⟨(R u121 Z2973 121),(R Z7783 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4923 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5757 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6964,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3570,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R Z5193 u91 91),Z1088,Z1088⟩,⟨(R u68 Z1864 68),Z6172,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),Z7248,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3778,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1212,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1212,Z1212⟩,⟨Z2044,Z6513,Z2044,Z2044⟩,⟨(R u128 Z2893 128),Z7578,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4372 u32 32) u96 96),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R Z1419 u32 32),(R (R Z5621 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,Z6773,Z2267,Z2267⟩,(R u57 Z3014 57)⟩,⟨⟨Z895,(R (R Z4961 u79 79) u91 91),Z895,Z895⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5804,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2608,Z7022,Z2608,Z2608⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3632,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1116,(R (R Z5244 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1924,Z6254,Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z7309,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3828,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z5506 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2081 u112 112),Z6550,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2921 57),Z7647,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z645,(R (R Z4453 u32 32) u96 96),Z645,Z645⟩,⟨Z1473,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1473,Z1473⟩,⟨(R u111 Z2322 111),Z6843,(R u111 Z2322 111),(R u111 Z2322 111)⟩,(R u128 Z3083 128)⟩,⟨⟨Z938,(R (R (R Z4988 u32 32) u79 79) u96 96),Z938,Z938⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨Z2661,Z7085,Z2661,Z2661⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3684,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,Z5339,Z1135,Z1135⟩,⟨Z1966,Z6370,Z1966,Z1966⟩,⟨(R u117 Z2788 117),Z7357,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,Z5586,Z1320,Z1320⟩,⟨(R Z2157 u46 46),Z6622,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2941 121),(R Z7723 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z706 16),Z4627,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1500,(R (R Z5665 u106 106) u112 112),Z1500,Z1500⟩,⟨(R u111 Z2438 111),Z6901,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3102⟩,⟨⟨(R u4 Z984 4),(R (R Z5019 u79 79) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,Z6036,Z1789,Z1789⟩,⟨Z2689,Z7128,Z2689,Z2689⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),(R (R Z5036 u79 79) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1802,Z6054,Z1802,Z1802⟩,⟨Z2694,(R Z7141 u46 46),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z207 65),Z3708,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1157,(R (R Z5344 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1972,Z6394,Z1972,Z1972⟩,⟨(R u53 Z2809 53),Z7365,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3877,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1329,(R (R Z5592 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2189,(R Z6658 u46 46),Z2189,Z2189⟩,⟨Z2946,Z7736,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z713 16),(R Z4657 u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u14 Z1510 14),(R Z5692 u112 112),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R u111 (R Z2449 u79 79) 111) u112 112),Z6910,(R (R u111 (R Z2449 u79 79) 111) u112 112),(R (R u111 (R Z2449 u79 79) 111) u112 112)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),Z6125,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),(R Z7223 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3738,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,(R Z5398 u112 112),Z1181,Z1181⟩,⟨(R u111 Z2014 111),Z6470,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2847 117),Z7525,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4137 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1353,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1353,Z1353⟩,⟨(R u111 Z2233 111),Z6738,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2981 121),Z7806,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4933 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1566,(R (R Z5772 u106 106) u112 112),Z1566,Z1566⟩,⟨Z2576,(R Z6978 u46 46),Z2576,Z2576⟩,Z3204⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3582,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R Z5219 u91 91),Z1100,Z1100⟩,⟨(R u53 Z1885 53),Z6202,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),(R Z7253 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,Z3787,Z334,Z334⟩,⟨(R Z1229 u96 96),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2056,(R Z6519 u46 46),Z2056,Z2056⟩,⟨(R u128 Z2900 128),(R Z7593 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4437 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5626 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6809,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u121 Z3036 121)⟩,⟨⟨Z905,(R Z4975 u79 79),Z905,Z905⟩,⟨(R u65 Z1689 65),(R Z5839 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z7048,Z2623,Z2623⟩,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3642,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1121,(R Z5261 u112 112),Z1121,Z1121⟩,⟨(R Z1948 u46 46),Z6266,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2761 53),Z7321,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3837,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1299,Z1299⟩,⟨(R u57 Z2093 57),Z6562,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2929 57),(R Z7674 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4468 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1479,(R (R Z5642 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 Z2332 111),(R Z6870 u46 46),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3088⟩,⟨⟨(R Z964 u91 91),(R (R Z5002 u79 79) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1750,Z5992,Z1750,Z1750⟩,⟨Z2668,(R Z7103 u46 46),Z2668,Z2668⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3430,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R Z5044 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,Z6066,Z1815,Z1815⟩,⟨Z2706,(R Z7163 u46 46),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z214 65),Z3718,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,(R (R Z5348 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1976,Z6414,Z1976,Z1976⟩,⟨(R u53 Z2819 53),Z7383,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3881,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1335,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1335,Z1335⟩,⟨(R Z2212 u47 47),(R Z6674 u46 46),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2950 57),(R Z7744 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z722,Z4674,Z722,Z722⟩,⟨(R u14 Z1520 14),Z5696,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u16 Z2472 16),Z6920,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R (R Z5124 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),Z6138,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R Z7234 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z302,Z3758,Z302,Z302⟩,⟨Z1192,Z5405,Z1192,Z1192⟩,⟨Z2022,Z6493,Z2022,Z2022⟩,⟨Z2878,(R Z7535 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z546,(R (R Z4204 u32 32) u96 96),Z546,Z546⟩,⟨Z1367,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1367,Z1367⟩,⟨Z2243,Z6751,Z2243,Z2243⟩,⟨(R u57 Z3001 57),(R Z7823 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z882,(R (R Z4937 u79 79) u91 91),Z882,Z882⟩,⟨Z1570,(R Z5776 u106 106),Z1570,Z1570⟩,⟨Z2585,Z6992,Z2585,Z2585⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3589,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R (R Z5235 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u117 Z1907 117),(R Z6218 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),(R Z7261 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3799,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1234 u96 96),(R Z5462 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2066,Z6537,Z2066,Z2066⟩,⟨(R u128 Z2905 128),Z7633,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z595 u80 80),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1446 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6823,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3052⟩,⟨⟨Z914,(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),Z914,Z914⟩,⟨(R u65 Z1700 65),Z5861,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z7058,Z2645,Z2645⟩,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3651,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,(R Z5297 u112 112),Z1125,Z1125⟩,⟨Z1954,(R Z6280 u46 46),Z1954,Z1954⟩,⟨(R u117 Z2781 117),Z7334,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3858,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1310,(R (R Z5518 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u121 Z2125 121),Z6581,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z7692,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R (R Z4561 u106 106) u112 112),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨Z1487,(R (R Z5646 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2382,Z6888,Z2382,Z2382⟩,Z3092⟩,⟨⟨(R Z969 u91 91),(R Z5008 u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1763 u106 106),Z6006,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2672,(R Z7114 u46 46),Z2672,Z2672⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R (R Z5075 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1822 4),Z6082,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2713,Z7177,Z2713,Z2713⟩⟩,⟨⟨Z228,Z3726,Z228,Z228⟩,⟨Z1169,Z5352,Z1169,Z1169⟩,⟨(R Z2001 u47 47),(R Z6434 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2833 117),Z7491,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3885,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1339,(R (R Z5602 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u111 Z2220 111),Z6719,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2954 57),(R Z7755 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1544,(R (R Z5754 u106 106) u112 112),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6928 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3563,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R (R Z5150 u106 106) u112 112),Z1076,Z1076⟩,⟨(R u68 Z1860 68),(R Z6154 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),Z7243,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z310,Z3763,Z310,Z310⟩,⟨(R Z1208 u32 32),(R (R Z5424 u91 91) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2032,Z6502,Z2032,Z2032⟩,⟨(R u128 Z2890 128),Z7568,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4291,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1404,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1404,Z1404⟩,⟨Z2254,Z6768,Z2254,Z2254⟩,⟨(R u57 Z3011 57),(R Z7838 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z890,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),Z890,Z890⟩,⟨Z1594,(R Z5787 u106 106),Z1594,Z1594⟩,⟨Z2602,Z7004,Z2602,Z2602⟩,(R u128 (R u111 Z3243 111) 128)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1113,(R (R Z5239 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u117 Z1914 117),Z6249,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),(R Z7279 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3823,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u57 Z1248 57),(R (R Z5493 u91 91) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2078 u112 112),Z6545,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2917 57),Z7644,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4448 u32 32) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1470,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1470,Z1470⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6835 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R Z3074 u64 64)⟩,⟨⟨Z922,(R (R (R Z4985 u32 32) u79 79) u96 96),Z922,Z922⟩,⟨Z1726,Z5962,Z1726,Z1726⟩,⟨Z2658,(R Z7064 u46 46),Z2658,Z2658⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3677,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,(R Z5326 u91 91),Z1129,Z1129⟩,⟨Z1963,Z6358,Z1963,Z1963⟩,⟨(R u117 Z2785 117),(R Z7349 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3862,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,(R (R Z5544 u106 106) u112 112),Z1316,Z1316⟩,⟨Z2138,Z6606,Z2138,Z2138⟩,⟨(R u121 Z2938 121),(R Z7701 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4604,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1497,(R (R Z5651 u32 32) u96 96),Z1497,Z1497⟩,⟨(R (R Z2398 u78 78) u112 112),Z6894,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5014 u79 79) u106 106) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,Z6022,Z1782,Z1782⟩,⟨Z2680,Z7123,Z2680,Z2680⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R (R Z5116 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),Z6106,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2717,Z7183,Z2717,Z2717⟩⟩,⟨⟨(R Z275 u78 78),Z3732,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1177,(R (R Z5375 u106 106) u112 112),Z1177,Z1177⟩,⟨(R u111 Z2008 111),Z6454,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2843 117),Z7512,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z515,(R (R (R Z4070 u32 32) u79 79) u96 96),Z515,Z515⟩,⟨Z1346,(R (R Z5606 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2225,Z6732,Z2225,Z2225⟩,⟨(R u121 Z2974 121),(R Z7787 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5758 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6967 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3572,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R Z5195 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1865,Z6190,Z1865,Z1865⟩,⟨(R u117 Z2739 117),Z7249,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3780,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1215,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1215,Z1215⟩,⟨Z2050,Z6514,Z2050,Z2050⟩,⟨(R u128 Z2894 128),(R Z7584 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4426 u32 32) u96 96),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R Z1420 u32 32),(R (R Z5622 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2268,Z6774,Z2268,Z2268⟩,(R u57 Z3015 57)⟩,⟨⟨Z897,(R (R Z4963 u79 79) u91 91),Z897,Z897⟩,⟨(R (R Z1603 u79 79) u96 96),Z5807,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2609,(R Z7023 u46 46),Z2609,Z2609⟩,(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3633,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1117,(R (R Z5245 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1937,Z6256,Z1937,Z1937⟩,⟨(R u53 Z2756 53),Z7310,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3829,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R (R Z5510 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2082 u112 112),(R Z6553 u46 46),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2922 57),(R Z7648 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4454 u32 32) u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1474,(R (R Z5638 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u111 Z2323 111),(R Z6844 u46 46),(R u111 Z2323 111),(R u111 Z2323 111)⟩,(R u128 Z3084 128)⟩,⟨⟨Z940,(R (R (R Z4989 u32 32) u79 79) u96 96),Z940,Z940⟩,⟨Z1736,Z5982,Z1736,Z1736⟩,⟨Z2663,Z7087,Z2663,Z2663⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3691,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,(R (R Z5340 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1968,Z6374,Z1968,Z1968⟩,⟨(R u117 Z2789 117),(R Z7358 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3873,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R (R Z5587 u32 32) u96 96),Z1322,Z1322⟩,⟨(R Z2158 u46 46),Z6634,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2942 121),(R Z7728 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z707 16),(R Z4651 u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1505,(R Z5666 u106 106),Z1505,Z1505⟩,⟨(R u111 Z2439 111),Z6904,(R u111 Z2439 111),(R u111 Z2439 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z986 4),(R (R Z5020 u79 79) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1790,Z6038,Z1790,Z1790⟩,⟨Z2690,Z7131,Z2690,Z2690⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R (R Z5038 u79 79) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1808,Z6058,Z1808,Z1808⟩,⟨Z2697,Z7145,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z208 65),Z3710,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1158,Z1158⟩,⟨Z1973,Z6402,Z1973,Z1973⟩,⟨(R u53 Z2810 53),(R Z7366 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3878,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1330,(R (R Z5594 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2193,(R Z6660 u46 46),Z2193,Z2193⟩,⟨(R u57 Z2947 57),(R Z7737 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z716,(R Z4659 u112 112),Z716,Z716⟩,⟨(R u14 Z1517 14),Z5693,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R u111 (R Z2450 u79 79) 111) u112 112),Z6911,(R (R u111 (R Z2450 u79 79) 111) u112 112),(R (R u111 (R Z2450 u79 79) 111) u112 112)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),Z6126,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),Z7227,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z289,Z3739,Z289,Z289⟩,⟨Z1182,(R Z5399 u112 112),Z1182,Z1182⟩,⟨(R u111 Z2018 111),Z6473,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2848 117),Z7526,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4139 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1358,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1358,Z1358⟩,⟨(R u111 Z2234 111),Z6739,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z2998 u106 106),Z7810,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4934 u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1567,(R (R Z5773 u106 106) u112 112),Z1567,Z1567⟩,⟨Z2580,Z6983,Z2580,Z2580⟩,Z3209⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3583,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,(R (R Z5222 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u117 Z1900 117),Z6206,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),Z7255,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3789,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1230 u96 96),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2057,Z6526,Z2057,Z2057⟩,⟨(R u128 Z2902 128),(R Z7601 u46 46),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5627 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6814 u46 46),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R u121 Z3037 121)⟩,⟨⟨Z908,(R Z4978 u79 79),Z908,Z908⟩,⟨(R u65 Z1692 65),(R Z5843 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z7049 u46 46),Z2634,Z2634⟩,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3644,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1122,Z5263,Z1122,Z1122⟩,⟨(R Z1949 u46 46),Z6270,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2762 53),Z7323,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3840,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1300,(R (R Z5515 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u57 Z2095 57),Z6570,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),(R Z7678 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4488 u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1481,(R (R Z5643 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 Z2334 111),(R Z6874 u46 46),(R u111 Z2334 111),(R u111 Z2334 111)⟩,(R u128 Z3089 128)⟩,⟨⟨Z966,(R Z5004 u79 79),Z966,Z966⟩,⟨(R Z1760 u106 106),Z5994,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2669,Z7108,Z2669,Z2669⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3469,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R Z5048 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1816,Z6070,Z1816,Z1816⟩,⟨Z2707,(R Z7168 u46 46),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z218 65),Z3719,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1164,(R (R Z5349 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1977,Z6422,Z1977,Z1977⟩,⟨(R u53 Z2820 53),(R Z7384 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3882,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1336,(R (R Z5599 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2213,(R Z6676 u46 46),Z2213,Z2213⟩,⟨(R u57 Z2951 57),Z7746,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4676,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1531,Z5698,Z1531,Z1531⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6922,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3547,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5125 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),Z6142,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z7238,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z303,Z3759,Z303,Z303⟩,⟨(R Z1203 u32 32),Z5416,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2023 111),Z6494,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2880 u64 64),(R Z7557 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4228 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1394,Z1394⟩,⟨Z2245,Z6755,Z2245,Z2245⟩,⟨(R u57 Z3002 57),Z7825,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z885,(R (R (R Z4939 u32 32) u79 79) u96 96),Z885,Z885⟩,⟨Z1571,(R Z5779 u106 106),Z1571,Z1571⟩,⟨Z2599,Z6996,Z2599,Z2599⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3591,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1107,(R (R Z5236 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u117 Z1909 117),Z6238,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),Z7272,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3800,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1235,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1235,Z1235⟩,⟨Z2068,Z6538,Z2068,Z2068⟩,⟨Z2908,Z7634,Z2908,Z2908⟩⟩,⟨⟨Z599,(R (R Z4445 u32 32) u96 96),Z599,Z599⟩,⟨Z1447,(R (R Z5631 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2295,(R Z6825 u46 46),Z2295,Z2295⟩,Z3060⟩,⟨⟨Z915,(R (R (R Z4982 u32 32) u79 79) u96 96),Z915,Z915⟩,⟨(R u65 Z1703 65),Z5914,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,Z7059,Z2647,Z2647⟩,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3671,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,(R Z5313 u91 91),Z1126,Z1126⟩,⟨Z1957,Z6286,Z1957,Z1957⟩,⟨(R u117 Z2782 117),(R Z7339 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3859,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1311,(R (R Z5519 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u121 Z2126 121),(R Z6586 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2935 121),(R Z7693 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4563 u106 106) u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1490,(R (R Z5647 u32 32) u96 96),Z1490,Z1490⟩,⟨(R (R Z2395 u106 106) u112 112),Z6891,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3093⟩,⟨⟨Z970,(R Z5009 u79 79),Z970,Z970⟩,⟨(R Z1764 u106 106),Z6010,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2673,Z7118,Z2673,Z2673⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1825 4),(R Z6086 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2714,Z7178,Z2714,Z2714⟩⟩,⟨⟨(R u14 Z248 14),Z3727,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1172,(R Z5356 u112 112),Z1172,Z1172⟩,⟨(R Z2003 u47 47),Z6442,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2834 117),Z7496,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z493,Z3886,Z493,Z493⟩,⟨Z1340,(R (R Z5603 u32 32) u96 96),Z1340,Z1340⟩,⟨(R u111 Z2221 111),Z6722,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2955 57),(R Z7759 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z4921 u79 79),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5755 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6952,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,(R Z3183 u46 46)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3564,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1079,Z5159,Z1079,Z1079⟩,⟨(R u68 Z1862 68),Z6162,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),(R Z7244 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z317,Z3775,Z317,Z317⟩,⟨Z1209,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1209,Z1209⟩,⟨Z2033,Z6506,Z2033,Z2033⟩,⟨Z2891,(R Z7574 u46 46),Z2891,Z2891⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R Z1415 u32 32),(R (R Z5619 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2264,Z6769,Z2264,Z2264⟩,⟨(R u57 Z3012 57),(R Z7844 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z891,(R (R Z4955 u79 79) u91 91),Z891,Z891⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5802,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2605,(R Z7005 u46 46),Z2605,Z2605⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1114,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1114,Z1114⟩,⟨(R u117 Z1917 117),Z6250,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2753,(R Z7283 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3826,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u121 Z1268 121),(R Z5494 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2079,Z6546,Z2079,Z2079⟩,⟨(R u57 Z2918 57),Z7645,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z615,(R (R Z4449 u32 32) u96 96),Z615,Z615⟩,⟨Z1471,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z6839,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3075 u64 64)⟩,⟨⟨Z926,(R (R (R Z4986 u32 32) u79 79) u96 96),Z926,Z926⟩,⟨Z1729,Z5966,Z1729,Z1729⟩,⟨Z2659,Z7066,Z2659,Z2659⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3680,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1132,(R (R Z5327 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1964,Z6361,Z1964,Z1964⟩,⟨(R u117 Z2786 117),Z7353,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3864,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R Z5559 u112 112),Z1317,Z1317⟩,⟨Z2140,Z6610,Z2140,Z2140⟩,⟨(R u121 Z2939 121),Z7703,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 (R u14 Z664 14) 16),Z4609,(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨Z1498,(R (R Z5652 u32 32) u96 96),Z1498,Z1498⟩,⟨(R (R Z2399 u78 78) u106 106),Z6895,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u4 Z980 4),(R (R Z5015 u79 79) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,Z6030,Z1787,Z1787⟩,⟨Z2681,(R Z7124 u46 46),Z2681,Z2681⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),Z6114,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2718,(R Z7184 u46 46),Z2718,Z2718⟩⟩,⟨⟨(R Z276 u78 78),Z3733,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,(R Z5379 u106 106),Z1178,Z1178⟩,⟨Z2010,Z6456,Z2010,Z2010⟩,⟨(R u117 Z2844 117),Z7516,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z517,(R (R (R Z4071 u32 32) u79 79) u96 96),Z517,Z517⟩,⟨Z1347,(R (R Z5607 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2226 111),Z6734,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2976 121),(R Z7792 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4927 u79 79) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,(R (R Z5761 u106 106) u112 112),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6972,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3574,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R Z5208 u91 91),Z1093,Z1093⟩,⟨Z1871,Z6193,Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z7250,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z330,Z3782,Z330,Z330⟩,⟨Z1218,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1218,Z1218⟩,⟨Z2052,Z6515,Z2052,Z2052⟩,⟨(R u128 Z2896 128),Z7586,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4428 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1435,(R (R Z5623 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2276,(R Z6775 u46 46),Z2276,Z2276⟩,(R u121 Z3026 121)⟩,⟨⟨Z899,(R (R Z4965 u79 79) u91 91),Z899,Z899⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5808,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2610,(R Z7027 u46 46),Z2610,Z2610⟩,(R u111 Z3256 111)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3637,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,(R (R Z5246 u32 32) u96 96),Z1118,Z1118⟩,⟨(R Z1945 u46 46),Z6258,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2757 53),Z7311,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3830,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R Z6554 u46 46),Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z7650,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4455 u32 32) u96 96),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1475,(R (R Z5639 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u111 Z2325 111),(R Z6852 u46 46),(R u111 Z2325 111),(R u111 Z2325 111)⟩,(R u128 Z3085 128)⟩,⟨⟨Z941,(R (R (R Z4990 u32 32) u79 79) u96 96),Z941,Z941⟩,⟨Z1738,Z5986,Z1738,Z1738⟩,⟨Z2665,Z7089,Z2665,Z2665⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3694,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,(R (R Z5341 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1969,Z6378,Z1969,Z1969⟩,⟨Z2805,Z7360,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z431 65),Z3874,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1325,Z1325⟩,⟨(R Z2159 u46 46),(R Z6638 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2943 121),Z7733,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z708 16),(R Z4652 u112 112),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u14 Z1506 14),(R Z5667 u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 Z2441 111),Z6906,(R u111 Z2441 111),(R u111 Z2441 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z987 4),(R Z5026 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1791,Z6040,Z1791,Z1791⟩,⟨Z2691,Z7132,Z2691,Z2691⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3427,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1004 68),(R (R Z5040 u79 79) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1813,Z6061,Z1813,Z1813⟩,⟨Z2703,(R Z7154 u46 46),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z212 65),Z3713,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,(R (R Z5346 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1974,Z6409,Z1974,Z1974⟩,⟨(R u53 Z2817 53),(R Z7373 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z464,Z3879,Z464,Z464⟩,⟨Z1331,(R (R Z5596 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2198,Z6666,Z2198,Z2198⟩,⟨(R u57 Z2948 57),Z7739,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z717,(R Z4668 u112 112),Z717,Z717⟩,⟨Z1518,Z5694,Z1518,Z1518⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u112 112),(R Z6913 u46 46),(R (R u111 (R Z2451 u79 79) 111) u112 112),(R (R u111 (R Z2451 u79 79) 111) u112 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),Z6129,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z7228,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z290,Z3741,Z290,Z290⟩,⟨Z1186,(R Z5400 u112 112),Z1186,Z1186⟩,⟨(R u111 Z2020 111),(R Z6478 u46 46),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2859,(R Z7527 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4140 u32 32) u96 96),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1363,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1363,Z1363⟩,⟨Z2239,Z6740,Z2239,Z2239⟩,⟨Z2999,Z7818,Z2999,Z2999⟩⟩,⟨⟨Z864,(R Z4935 u79 79),Z864,Z864⟩,⟨Z1568,(R Z5774 u106 106),Z1568,Z1568⟩,⟨Z2581,Z6985,Z2581,Z2581⟩,Z3211⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3585,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,(R Z5228 u112 112),Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z6210,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z7259,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3794,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R Z1232 u96 96),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2059,Z6533,Z2059,Z2059⟩,⟨(R u128 Z2903 128),(R Z7619 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1444 u91 91),(R (R Z5628 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2292 u106 106),Z6819,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 Z3039 121)⟩,⟨⟨Z911,(R (R (R Z4979 u32 32) u79 79) u96 96),Z911,Z911⟩,⟨(R u65 Z1694 65),(R Z5845 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z7056,Z2635,Z2635⟩,(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3645,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1123,(R (R Z5270 u106 106) u112 112),Z1123,Z1123⟩,⟨(R Z1950 u46 46),Z6274,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2763 53),(R Z7328 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z3841,Z387,Z387⟩,⟨Z1302,(R (R Z5516 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u121 Z2121 121),Z6577,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),Z7688,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4491,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1484,(R (R Z5644 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u111 Z2336 111),(R Z6879 u46 46),(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R u128 Z3090 128)⟩,⟨⟨(R Z967 u91 91),(R Z5006 u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1761,Z5998,Z1761,Z1761⟩,⟨Z2670,Z7112,Z2670,Z2670⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R Z5055 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1817,Z6074,Z1817,Z1817⟩,⟨Z2709,Z7175,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z219 65),Z3722,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1165,(R (R Z5350 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1984,Z6426,Z1984,Z1984⟩,⟨(R u53 Z2821 53),(R Z7388 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3883,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,(R (R Z5600 u32 32) u96 96),Z1337,Z1337⟩,⟨(R u111 Z2216 111),Z6682,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2952 57),(R Z7750 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 (R u14 Z760 14) 16),Z4693,(R u16 (R u14 Z760 14) 16),(R u16 (R u14 Z760 14) 16)⟩,⟨Z1533,Z5699,Z1533,Z1533⟩,⟨Z2507,Z6923,Z2507,Z2507⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3550,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5126 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),Z6146,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z7239,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,Z3761,Z304,Z304⟩,⟨Z1205,Z5417,Z1205,Z1205⟩,⟨Z2026,Z6497,Z2026,Z2026⟩,⟨(R Z2881 u64 64),(R Z7562 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4261 u32 32) u96 96),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1398,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1398,Z1398⟩,⟨Z2248,(R Z6760 u46 46),Z2248,Z2248⟩,⟨(R u57 Z3003 57),(R Z7833 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z887,(R Z4948 u79 79),Z887,Z887⟩,⟨Z1572,(R Z5780 u106 106),Z1572,Z1572⟩,⟨Z2600,(R Z6997 u46 46),Z2600,Z2600⟩,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3593,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1108,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1108,Z1108⟩,⟨(R u117 Z1911 117),Z6242,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2750 117),Z7273,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3801,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R Z5476 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2072,Z6541,Z2072,Z2072⟩,⟨(R u57 Z2914 57),Z7641,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4446 u32 32) u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1450,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1450,Z1450⟩,⟨(R (R Z2316 u46 46) u47 47),Z6829,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3072⟩,⟨⟨Z916,(R (R (R Z4983 u32 32) u79 79) u96 96),Z916,Z916⟩,⟨Z1706,Z5954,Z1706,Z1706⟩,⟨Z2648,Z7060,Z2648,Z2648⟩,(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3674,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1127,Z1127⟩,⟨Z1959,Z6350,Z1959,Z1959⟩,⟨(R u117 Z2783 117),Z7343,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3860,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1313,(R (R Z5520 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u121 Z2128 121),Z6594,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2936 121),Z7695,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4564 u106 106) u112 112),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1495,(R (R Z5648 u32 32) u96 96),Z1495,Z1495⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6892,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3094⟩,⟨⟨(R u4 Z973 4),(R Z5010 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,(R Z6014 u46 46),Z1765,Z1765⟩,⟨Z2677,Z7119,Z2677,Z2677⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5102 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1827 4),Z6094,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,Z7179,Z2715,Z2715⟩⟩,⟨⟨Z264,Z3729,Z264,Z264⟩,⟨Z1174,(R Z5366 u112 112),Z1174,Z1174⟩,⟨(R u111 Z2005 111),Z6450,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2835 117),Z7502,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z512,(R Z4056 u79 79),Z512,Z512⟩,⟨Z1342,(R (R Z5604 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u111 Z2222 111),Z6725,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2956 57),(R Z7764 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u16 Z783 16) u32 32),(R (R Z4922 u79 79) u91 91),(R (R u16 Z783 16) u32 32),(R (R u16 Z783 16) u32 32)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5756 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6961,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3566,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,Z5191,Z1087,Z1087⟩,⟨(R u68 Z1863 68),Z6170,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z7246,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z323,Z3776,Z323,Z323⟩,⟨Z1211,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1211,Z1211⟩,⟨Z2038,Z6510,Z2038,Z2038⟩,⟨Z2892,Z7576,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4344 u91 91) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1418,(R (R Z5620 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2266,Z6770,Z2266,Z2266⟩,(R u57 Z3013 57)⟩,⟨⟨Z892,(R (R (R Z4959 u79 79) u91 91) u112 112),Z892,Z892⟩,⟨(R (R Z1601 u91 91) u96 96),Z5803,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2607,(R Z7018 u46 46),Z2607,Z2607⟩,(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3620,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1115,(R (R Z5241 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1919,Z6253,Z1919,Z1919⟩,⟨(R u53 Z2754 53),(R Z7288 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3827,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R Z5501 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2080 u112 112),Z6549,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2920 57),Z7646,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z644,(R (R Z4450 u32 32) u96 96),Z644,Z644⟩,⟨Z1472,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1472,Z1472⟩,⟨(R Z2321 u47 47),Z6842,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R Z3078 u64 64)⟩,⟨⟨Z935,(R (R (R Z4987 u32 32) u79 79) u96 96),Z935,Z935⟩,⟨Z1734,Z5974,Z1734,Z1734⟩,⟨Z2660,Z7084,Z2660,Z2660⟩,Z3331⟩⟩,⟨⟨⟨Z175,Z3682,Z175,Z175⟩,⟨Z1134,(R Z5333 u112 112),Z1134,Z1134⟩,⟨Z1965,Z6362,Z1965,Z1965⟩,⟨(R u117 Z2787 117),Z7356,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,(R Z5571 u112 112),Z1319,Z1319⟩,⟨Z2151,(R Z6614 u46 46),Z2151,Z2151⟩,⟨(R u121 Z2940 121),(R Z7719 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R Z4624 u112 112),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨Z1499,(R Z5663 u106 106),Z1499,Z1499⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6897 u46 46),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3098⟩,⟨⟨(R u4 Z982 4),(R (R Z5018 u79 79) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,Z6034,Z1788,Z1788⟩,⟨Z2684,Z7126,Z2684,Z2684⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),Z6118,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),Z7217,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z277,Z3735,Z277,Z277⟩,⟨Z1179,Z5387,Z1179,Z1179⟩,⟨(R u111 Z2011 111),Z6458,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2845 117),(R Z7518 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z518,(R (R (R Z4072 u32 32) u79 79) u96 96),Z518,Z518⟩,⟨Z1349,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1349,Z1349⟩,⟨(R u111 Z2228 111),Z6736,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2977 121),Z7801,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4930 u79 79) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1564,(R (R Z5768 u106 106) u112 112),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6973,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3575,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1098,Z1098⟩,⟨(R u53 Z1874 53),Z6194,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z7251,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3784,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1221,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1221,Z1221⟩,⟨Z2053,(R Z6517 u46 46),Z2053,Z2053⟩,⟨Z2897,Z7588,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1436,(R (R Z5624 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2278,Z6777,Z2278,Z2278⟩,(R u121 Z3027 121)⟩,⟨⟨Z901,(R (R (R Z4966 u32 32) u79 79) u96 96),Z901,Z901⟩,⟨(R (R Z1605 u79 79) u91 91),Z5811,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2611,Z7042,Z2611,Z2611⟩,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3639,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,Z5247,Z1119,Z1119⟩,⟨(R Z1946 u46 46),Z6260,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2758 53),Z7315,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3833,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),(R (R Z5512 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2086 57),(R Z6556 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),Z7655,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4464 u32 32) u96 96),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1476,(R (R Z5640 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2328,(R Z6859 u46 46),Z2328,Z2328⟩,Z3086⟩,⟨⟨Z942,(R Z4991 u79 79),Z942,Z942⟩,⟨Z1739,Z5989,Z1739,Z1739⟩,⟨Z2666,Z7096,Z2666,Z2666⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3696,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1155,Z1155⟩,⟨Z1970,Z6382,Z1970,Z1970⟩,⟨(R u53 Z2807 53),Z7362,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,Z3875,Z436,Z436⟩,⟨Z1326,(R (R Z5589 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2161 u46 46),Z6646,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2944 121),Z7734,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4655 u112 112),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u14 Z1508 14),(R Z5669 u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 Z2444 111),Z6907,(R u111 Z2444 111),(R u111 Z2444 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z989 4),(R (R Z5029 u79 79) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1796,Z6046,Z1796,Z1796⟩,⟨Z2692,(R Z7133 u46 46),Z2692,Z2692⟩,Z3420⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35467 ok35467)
