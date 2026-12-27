import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s36981 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244321) (lf 1153025968278323222) (lf 90117)) (node (lf 125906229502117) (lf 15436128358) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 126450683035702) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 1022424879901212728) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1253521) (lf 3539277) (lf 1153025968949411872) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 918828887084204060) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386436) (lf 17046683738) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941709) (lf 792710503452540940) (lf 1941709) (lf 1941709))) (node (node (lf 9731956877) (lf 3441021) (lf 1153035866164822072) (lf 9731956877)) (node (lf 3691421747) (lf 1026943867054456860) (lf 3691421747) (lf 3691421747)) (node (lf 1761491) (lf 1022435872064864268) (lf 1761491) (lf 1761491)) (node (lf 1126035161941164210) (lf 828740400520003598) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 102264984453258) (lf 11678048302) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550600218) (lf 8486430111093989425198) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843407) (lf 1022424877887946778) (lf 1843407) (lf 1843407)) (node (lf 2089087) (lf 828750296124751892) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1138823) (lf 3457325) (lf 1153012774407028762) (lf 1138823)) (node (lf 783718705347707014) (lf 1026932874152804428) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217785703672605851654) (lf 125356808634426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757367775272) (lf 1022435875286089788) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10403045515) (lf 3391835) (lf 1153018272636338212) (lf 10403045515)) (node (lf 130304007577741) (lf 1026919677798285340) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480269) (lf 9371873843126332932172) (lf 15906480269) (lf 15906480269)) (node (lf 1958095) (lf 6936669403027247153164) (lf 1958095) (lf 1958095))) (node (node (lf 10403111059) (lf 95666571690012) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 9297969755648862617644) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384979) (lf 1022425976594284558) (lf 14564384979) (lf 14564384979)) (node (lf 7986798647) (lf 7969687072256372719630) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319067) (lf 1035926879268028468) (lf 1319067) (lf 1319067)) (node (lf 1548349) (lf 1135006070465806388) (lf 1548349) (lf 1548349)) (node (lf 1843361) (lf 1022425977802244128) (lf 1843361) (lf 1843361)) (node (lf 17249050873) (lf 140748628738068) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1155205) (lf 3473719) (lf 1153035864151556122) (lf 1155205)) (node (lf 11342766245) (lf 1008923973201428566) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 9298185936127558189114) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 1022435875822960708) (lf 893003) (lf 893003))) (node (node (lf 112711552868493) (lf 3506533) (lf 7231979452087373643814) (lf 112711552868493)) (node (lf 25841409253391) (lf 102260621656092) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 1035951066443415642) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906513073) (lf 1153011673955860492) (lf 15906513073) (lf 15906513073))) (node (node (lf 84023517546404981246148614) (lf 125351036682245) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 126455380754476) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348809) (lf 124807723646996) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496542763149099064) (lf 6936768483318561112078) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1564815) (lf 136348368306230) (lf 1564815) (lf 1564815)) (node (lf 139100905971885) (lf 9150548929844295155764) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345375905) (lf 1044959919126413348) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227913) (lf 882809985133166612) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335877) (lf 3309887) (lf 6936804522011184791584) (lf 335877)) (node (lf 3959808043) (lf 1144037459110920197) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 126457662455886) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 140753059471464) (lf 1958091) (lf 1958091))) (node (node (lf 113811198713999) (lf 3359091) (lf 8560136023695180660784) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 1035940071326973980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 124803965157388) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 7010609501709550452748) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 11543830572) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 8264979110216524578862) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16711884953) (lf 1022424877619511318) (lf 16711884953) (lf 16711884953)) (node (lf 1024123) (lf 1153049057485979662) (lf 1024123) (lf 1024123))) (node (node (lf 12013887651) (lf 1135009369739460666) (lf 12013887651) (lf 12013887651)) (node (lf 17114325179) (lf 16643981366) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132901) (lf 140754334040102) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227925) (lf 6936696430122569564182) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 1153040261929697302) (lf 155655)) (node (lf 8412526040113556504708) (lf 16643981319) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931139) (lf 1144037459110920246) (lf 13758931139) (lf 13758931139)) (node (lf 9076843046387410583718) (lf 972878681226281016) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1646745) (lf 3244369) (lf 7674737335355692335136) (lf 1646745)) (node (lf 90673421238059478307602444) (lf 1008900880973791260) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432139) (lf 138553498501216) (lf 14027432139) (lf 14027432139)) (node (lf 15906676909) (lf 882782497342128140) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 3359103) (lf 1153025970828460092) (lf 10805715085)) (node (lf 3959873587) (lf 1035953265466703900) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 124804099375118) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 140747017977870) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944730714125) (lf 1026916381478387758) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559979) (lf 1008901980485795886) (lf 105016045559979) (lf 105016045559979)) (node (lf 2089167) (lf 1044959918455324698) (lf 2089167) (lf 2089167)) (node (lf 1720444884832075838) (lf 972865486348091412) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1204363) (lf 3457327) (lf 1153018271965249562) (lf 1204363)) (node (lf 1035923583015338118) (lf 1144026464464650316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 139650460008506) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659625) (lf 140754334220348) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624369291) (lf 3539291) (lf 7969885242734605287460) (lf 13624369291)) (node (lf 130304812884109) (lf 102258474139676) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 8412679181188222074958) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 1153006176397639692) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 8925921308) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 1008900880973873196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 140752723230734) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 6789122473134578204686) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819112079) (lf 102263641554998) (lf 12819112079) (lf 12819112079)) (node (lf 33539064438813) (lf 112162266251316) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821457) (lf 140752723378208) (lf 17248821457) (lf 17248821457)) (node (lf 3162371) (lf 972874282441244692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122887) (lf 3277113) (lf 6936714450018637217824) (lf 122887)) (node (lf 11879653541) (lf 1135024762768031830) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 113263388508236) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 1022431477910601798) (lf 909355) (lf 909355))) (node (node (lf 918828891447050372) (lf 3457383) (lf 1153035864956862502) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 13825064988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781587041621250719886) (lf 1144040757645852762) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17248690353) (lf 7010510422517748121612) (lf 17248690353) (lf 17248690353))) (node (node (lf 14429642899) (lf 126452897726492) (lf 14429642899) (lf 14429642899)) (node (lf 34638307680279) (lf 9150503889449974857772) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769369) (lf 124809065988116) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775456441) (lf 7010591488410552565774) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1297054836503805968) (lf 12483338298) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 138551150198956) (lf 9150620987438333214772) (lf 138551150198956) (lf 138551150198956)) (node (lf 811075) (lf 1022418281623388198) (lf 811075) (lf 811075)) (node (lf 3178765) (lf 140750239547412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335897) (lf 3227973) (lf 1153022670414479392) (lf 335897)) (node (lf 11611234443) (lf 1144039658604183652) (lf 11611234443) (lf 11611234443)) (node (lf 5167996939) (lf 14362034262) (lf 5167996939) (lf 5167996939)) (node (lf 2056395) (lf 5682236762817187397644) (lf 2056395) (lf 2056395))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 1153029268558086192) (lf 7600842263877932630150)) (node (lf 11215841098488869093392) (lf 1026933971449659420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448465) (lf 1022407284762116108) (lf 14027448465) (lf 14027448465)) (node (lf 679987) (lf 1153024868095590412) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 94566926204972) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280873) (lf 112161863598126) (lf 136901614280873) (lf 136901614280873)) (node (lf 1558312547387064394) (lf 1022435872735952918) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2072827) (lf 972859988789870612) (lf 2072827) (lf 2072827))) (node (node (lf 55528894275619) (lf 14362001413) (lf 55528894275619) (lf 55528894275619)) (node (lf 4765294659) (lf 1035940071326974006) (lf 4765294659) (lf 4765294659)) (node (lf 1062975421309026468) (lf 1130507971886301232) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162391) (lf 6936723451720333836310) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 7010483408616565243930) (lf 548875)) (node (lf 30239724199971) (lf 17046741118) (lf 30239724199971) (lf 30239724199971)) (node (lf 15369576645) (lf 1135043453861691446) (lf 15369576645) (lf 15369576645)) (node (lf 57731273498697) (lf 140752723574840) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1006739467) (lf 3473751) (lf 8560226086891635212320) (lf 1006739467)) (node (lf 103915460059301) (lf 1144008871808172060) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980237) (lf 138553766936676) (lf 13758980237) (lf 13758980237)) (node (lf 8523735143) (lf 140746883760140) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 3473791) (lf 1153040264479834172) (lf 14027071633)) (node (lf 12148170915) (lf 1117019159478976540) (lf 12148170915) (lf 12148170915)) (node (lf 14497235140) (lf 1130491476929937422) (lf 14497235140) (lf 14497235140)) (node (lf 8523817079) (lf 6936651389728249266190) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537319477269) (lf 98964972421172) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399583387) (lf 9371954891426951331886) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556769360) (lf 1022408385615937568) (lf 193520556769360) (lf 193520556769360)) (node (lf 17249067199) (lf 846766893925957652) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1597587) (lf 3244337) (lf 7010609509406131847194) (lf 1597587)) (node (lf 3825541159) (lf 1008919575154917454) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 7896134307331279798330) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915945) (lf 1130517868430622782) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42333143965709) (lf 3440993) (lf 6936804525309719674918) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 117653515976732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300615) (lf 1144027563506221134) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248936169) (lf 6936696424625011425292) (lf 17248936169) (lf 17248936169))) (node (node (lf 83417800140907063963435012) (lf 1089564) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447603) (lf 7896044227642150830124) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134423) (lf 124805307432980) (lf 14430134423) (lf 14430134423)) (node (lf 1144050661371723990) (lf 1153009475066789902) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12819062935) (lf 113258623778870) (lf 12819062935) (lf 12819062935)) (node (lf 68723570810925) (lf 123157382692916) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821465) (lf 1022418281489170468) (lf 17248821465) (lf 17248821465)) (node (lf 3326211) (lf 972878680487821332) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1171591) (lf 3440955) (lf 6936723457217891975200) (lf 1171591)) (node (lf 15637815465) (lf 125353251864666) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 125358016593996) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 140754334302278) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 43433863536651) (lf 3309929) (lf 7674674293757002055728) (lf 43433863536651)) (node (lf 97318524477583) (lf 15301640220) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523155985) (lf 8486529217773582450784) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153052362329948336) (lf 6936768482219049484300) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 2214797335) (lf 138547391594524) (lf 2214797335) (lf 2214797335)) (node (lf 93696104703966975552176150) (lf 11677384750) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691900407449987383320) (lf 1022405086409916438) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956054201) (lf 8560136005003482988558) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 123156108083344) (lf 927843786745823290) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576148527) (lf 1135009369000722486) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 1130507971215212582) (lf 1859779) (lf 1859779)) (node (lf 3162383) (lf 140751447654420) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187975) (lf 3162439) (lf 7674692299359418548256) (lf 1187975)) (node (lf 12550758563) (lf 1144040758250029158) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 136353804124246) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 7010402336126691033100) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473615) (lf 3449251) (lf 1153049059767681072) (lf 3288473615)) (node (lf 97318524526737) (lf 1144027563506122780) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206729) (lf 1022418279878557708) (lf 15101206729) (lf 15101206729)) (node (lf 2023635) (lf 1153025967607234572) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 1135001673023848492) (lf 1269787) (lf 1269787)) (node (lf 136351858458776) (lf 123156980039726) (lf 136351858458776) (lf 136351858458776)) (node (lf 12765696388194831515674) (lf 1022405086678351898) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 828746997589819412) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88255274378863047984037892) (lf 737285) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 1144027563506122806) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1022435874480783408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293463) (lf 6936804516513626652694) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 6494001596149522546714) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 963882479369502796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 113262180548666) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738601) (lf 1022424880169648188) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9597722763) (lf 3227993) (lf 8560036937906308562980) (lf 9597722763)) (node (lf 97318390243469) (lf 12080021532) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906513101) (lf 139653412798566) (lf 15906513101) (lf 15906513101)) (node (lf 8523735087) (lf 1153003977374351372) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 125353386082309) (lf 7969885260326791331908) (lf 1543675923)) (node (lf 837768498751226002) (lf 1144052852273938460) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 47834326425623) (lf 1022420479036063758) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800679) (lf 6125012664882062114830) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478020865789331144716) (lf 927840488210939956) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224227824150620029082) (lf 12080037940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401054597152) (lf 1130506871300915232) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304359002361) (lf 828753594659684372) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 106501) (lf 3424565) (lf 1153024869035114522) (lf 106501)) (node (lf 7046766629) (lf 1135020364721520718) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 9150548933142830039098) (lf 4899528773) (lf 4899528773)) (node (lf 16712016073) (lf 140752723623998) (lf 16712016073) (lf 16712016073))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 1153022670817132582) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 138546787041308) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967751) (lf 1135024762163773526) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040730801) (lf 8560009903114404757516) (lf 16040730801) (lf 16040730801))) (node (node (lf 10182836931263069331460) (lf 113258757996572) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 103366442524850) (lf 117659287601196) (lf 103366442524850) (lf 103366442524850)) (node (lf 16577650839) (lf 124807186710548) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466164280) (lf 7674593210272011567118) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1564827) (lf 9060433974) (lf 1564827) (lf 1564827)) (node (lf 11658900734476825231388) (lf 138550545711156) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 17248821409) (lf 1022425978070679588) (lf 17248821409) (lf 17248821409)) (node (lf 3547567) (lf 936852081955274772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 139271) (lf 3195197) (lf 6936768493214165762080) (lf 139271)) (node (lf 3020251171) (lf 1026943867054456837) (lf 3020251171) (lf 3020251171)) (node (lf 15638012101) (lf 117661569302606) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 140754334384208) (lf 1941707) (lf 1941707))) (node (node (lf 9961593105863934074886) (lf 3457387) (lf 7010609521500759752752) (lf 9961593105863934074886)) (node (lf 7010555477762724118670) (lf 17046683676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553310987325458780586000) (lf 9372081021903331885156) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958563) (lf 6936804511016068513804) (lf 958563) (lf 958563))) (node (node (lf 3825410069) (lf 810742499852582956) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136309) (lf 1135002771930923054) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384921) (lf 828744801452490774) (lf 14564384921) (lf 14564384921)) (node (lf 1153058410315055288) (lf 1153029266276384782) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11476967587) (lf 1008908580038639674) (lf 11476967587) (lf 11476967587)) (node (lf 1432179320012849198) (lf 737334) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 107598678076773038304280644) (lf 1130517866820010022) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293455) (lf 7010456384819777716246) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187973) (lf 3375437) (lf 7231979448788838760480) (lf 1187973)) (node (lf 33538393350181) (lf 810742494416699420) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 15301640282) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 693631310173995020) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957261) (lf 3219847) (lf 7674701319752812838968) (lf 5435957261)) (node (lf 11879686313) (lf 1135024762163740700) (lf 11879686313) (lf 11879686313)) (node (lf 6107619411) (lf 1130507969470382092) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 1153035863212032012) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707979) (lf 95666571755566) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 138550143057966) (lf 1531963) (lf 1531963)) (node (lf 2072781) (lf 1022418280818081818) (lf 2072781) (lf 2072781)) (node (lf 14020088513050675347516) (lf 1044919782924828692) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413499043) (lf 15033475168) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 1117010363385823286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 846777891659677752) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375389) (lf 7969840199041750106134) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 1153029266813255702) (lf 155653)) (node (lf 6641602578041397330052) (lf 15436144742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 136347495645238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 1022425979412856888) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1384593) (lf 3359055) (lf 7305793446681575456800) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 927836086473162780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12248998395249496195084) (lf 125359358771296) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941677) (lf 828739301008375820) (lf 1941677) (lf 1941677))) (node (node (lf 10805715087) (lf 3473789) (lf 1153040264211398712) (lf 10805715087)) (node (lf 3959857203) (lf 1035951066443415580) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 1044959917515800588) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 846754799297921038) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888236565) (lf 918829990421299246) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178115550791936065562) (lf 9150512897748741242926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2089185) (lf 1022425977399590938) (lf 2089185) (lf 2089185)) (node (lf 1720444884832141422) (lf 846764694902669332) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1204359) (lf 3506477) (lf 6789194537325686030362) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1035940073407561804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 126456320278586) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757233557544) (lf 1044959920737026108) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11476787339) (lf 3440987) (lf 1153022670682914852) (lf 11476787339)) (node (lf 103915460010125) (lf 1035926877187244060) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 963882476483821644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958063) (lf 7010456379322219577356) (lf 1958063) (lf 1958063))) (node (node (lf 12013723795) (lf 98964972404764) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 837764092583657516) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384967) (lf 1022431474152505358) (lf 14564384967) (lf 14564384967)) (node (lf 7986667575) (lf 1153006176531857422) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805764239) (lf 1116991671687872519) (lf 10805764239) (lf 10805764239)) (node (lf 33539064504365) (lf 102266661453876) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272273) (lf 1022431475360464928) (lf 15101272273) (lf 15101272273)) (node (lf 17249050849) (lf 828759092217905172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1351813) (lf 3522871) (lf 1153040262198132762) (lf 1351813)) (node (lf 11879653543) (lf 1026938371710943318) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 9371972912422530613306) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1044959921273897028) (lf 892971) (lf 892971))) (node (node (lf 774698310208405636) (lf 3359079) (lf 7674701309857208188966) (lf 774698310208405636)) (node (lf 34637770743823) (lf 1116994970222805020) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893198023) (lf 1135030259721961562) (lf 13893198023) (lf 13893198023)) (node (lf 17248886993) (lf 6494001588452941152268) (lf 17248886993) (lf 17248886993))) (node (node (lf 10256777044238889312262) (lf 125351036682247) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638441930791) (lf 136350985551916) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 124807857881108) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956300009) (lf 7674638246268285353998) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 855771900466610318) (lf 138547391594550) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 103916332548268) (lf 1008905279020679220) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859683) (lf 140752723410980) (lf 1859683) (lf 1859683)) (node (lf 3260681) (lf 891817184522125332) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204817) (lf 3350935) (lf 7305739403486046912544) (lf 204817)) (node (lf 11745468587) (lf 1035953267547095140) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 136353267253326) (lf 5302231115) (lf 5302231115)) (node (lf 1958059) (lf 140754334580840) (lf 1958059) (lf 1958059))) (node (node (lf 11745222795) (lf 3424627) (lf 1153024870511509552) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 1117004865827602460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858316945) (lf 1022399588180606988) (lf 114912858316945) (lf 114912858316945)) (node (lf 974899) (lf 7674692288364302270476) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 918828890909671468) (lf 10805780631) (lf 10805780631)) (node (lf 94300641405253634983526424) (lf 9150422825756193669166) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930329) (lf 1022425977131155478) (lf 136904298930329) (lf 136904298930329)) (node (lf 1040507) (lf 720658405899026452) (lf 1040507) (lf 1040507))) (node (node (lf 8338730055520019054755) (lf 1144016568994218042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325167) (lf 16912449590) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 1022418282294476848) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 7010483406417541988374) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3195173) (lf 6493974574551758274586) (lf 548871)) (node (lf 8412526040113757855876) (lf 16912523388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 1135032458745249846) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 1022435875017654328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646761) (lf 3293521) (lf 7969885240535582031904) (lf 1646761)) (node (lf 97318390292645) (lf 1035922479140667420) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 139653010145376) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 936825693675880460) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456909) (lf 3383707) (lf 1153029269363392572) (lf 11879456909)) (node (lf 3959840803) (lf 1117018059967332380) (lf 3959840803) (lf 3959840803)) (node (lf 1777875) (lf 1022399588314824718) (lf 1777875) (lf 1777875)) (node (lf 8389566517) (lf 5682272792713718054926) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025429) (lf 1035923580867362862) (lf 33537051025429) (lf 33537051025429)) (node (lf 105016045559963) (lf 1135002771931217966) (lf 105016045559963) (lf 105016045559963)) (node (lf 139653010866382) (lf 140752723329050) (lf 139653010866382) (lf 139653010866382)) (node (lf 14093884496544902529086) (lf 1044923081459761172) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335435) (lf 3522863) (lf 6936804518712649908250) (lf 1335435)) (node (lf 1384489) (lf 963883578881130574) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 7896125300132025040954) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016103) (lf 1022424880303865918) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 6789194543922755797030) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 442396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920481182758551622) (lf 8486466157483194499150) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718415) (lf 6125039685380314759180) (lf 17114718415) (lf 17114718415))) (node (node (lf 945853788618670227) (lf 9060139036) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93091568025198314593337364) (lf 1116987273641377836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 140754333843470) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 6936696425724523053070) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319055) (lf 1089590) (lf 1319055) (lf 1319055)) (node (lf 68723570860077) (lf 113261777895476) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101206689) (lf 140754333990944) (lf 15101206689) (lf 15101206689)) (node (lf 3195139) (lf 140749299908628) (lf 3195139) (lf 3195139)))) (node (node (node (lf 188423) (lf 3309881) (lf 7969732118148251156512) (lf 188423)) (node (lf 12416524453) (lf 1135024762902249558) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 117661435084876) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 1022435875957178438) (lf 811083) (lf 811083))) (node (node (lf 918828891648401540) (lf 3211625) (lf 6936804530807277813808) (lf 918828891648401540)) (node (lf 97318524510375) (lf 14362001436) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 1135043453861691482) (lf 1712209) (lf 1712209)) (node (lf 1153052362330144976) (lf 7969741114352389636108) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 963853893275631750) (lf 136347495137287) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 1116987273641672748) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438467608) (lf 127558583386132) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905775325369) (lf 1153022669206519822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10625756950164750401552) (lf 12483354682) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1135011022429913260) (lf 12482723894) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 811043) (lf 1022420480646676518) (lf 811043) (lf 811043)) (node (lf 3195149) (lf 140750642249748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598057) (lf 3260741) (lf 7010609512704666730528) (lf 598057)) (node (lf 11745452195) (lf 1144039658738401380) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 123159664394326) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 5903597691702104670220) (lf 2056363) (lf 2056363))) (node (node (lf 1187857) (lf 3375481) (lf 1153030368069730352) (lf 1187857)) (node (lf 1369121227842846736) (lf 1035941170838618140) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14027432137) (lf 1022408384273760268) (lf 14027432137) (lf 14027432137)) (node (lf 111830139851395718072385586) (lf 7231979437793722482700) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 1008900883457245228) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 113261375242286) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558312547387064346) (lf 1044959918186889238) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2089211) (lf 140747554865172) (lf 2089211) (lf 2089211))) (node (node (lf 55528357437477) (lf 14362386518) (lf 55528357437477) (lf 55528357437477)) (node (lf 5033746499) (lf 1117004865827602486) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1022424879364341808) (lf 1892455) (lf 1892455)) (node (lf 3211543) (lf 7674593214670058078230) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 7674566195271317061658) (lf 286739)) (node (lf 56628003266595) (lf 17046683655) (lf 56628003266595) (lf 56628003266595)) (node (lf 15369609413) (lf 1144050653250650166) (lf 15369609413) (lf 15369609413)) (node (lf 57731273498665) (lf 140754334187576) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812045835) (lf 3490135) (lf 1153035864554209312) (lf 1812045835)) (node (lf 95119232770189) (lf 810743593928343580) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432133) (lf 139653278580836) (lf 14027432133) (lf 14027432133)) (node (lf 7449927759) (lf 5682272791614206427148) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 3506559) (lf 1153049060572987452) (lf 14027202705)) (node (lf 12148170899) (lf 1135033558256893980) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1022408384407977998) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 7305586271203111387150) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477261) (lf 12080685108) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911276715) (lf 9372062977818008420398) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401054597152) (lf 1022413883174158368) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17114783983) (lf 882795691481792532) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1597603) (lf 3260721) (lf 7674692296060883664922) (lf 1597603)) (node (lf 7046766631) (lf 1026933973664432206) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 9150512904345811009594) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712016101) (lf 1130522266477199422) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217805837) (lf 3473761) (lf 7010591501604692099110) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 6040240156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 9371972923417646891086) (lf 14027448523) (lf 14027448523)) (node (lf 16040927409) (lf 7010483400919983849484) (lf 16040927409) (lf 16040927409))) (node (node (lf 10182728842672787832836) (lf 1105948) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103915996995749) (lf 9371783753541599313964) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 124805575901204) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7010501416418004992014) (lf 2039929) (lf 2039929))) (node (node (lf 1269911) (lf 113258757996598) (lf 1269911) (lf 1269911)) (node (lf 68723570810909) (lf 125356405981236) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272225) (lf 1022420480512458788) (lf 15101272225) (lf 15101272225)) (node (lf 3416479) (lf 140749836845076) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3473723) (lf 7969741125347505913888) (lf 1237127)) (node (lf 15637881001) (lf 136348368306266) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 126457528238156) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 1022435876628267088) (lf 1958125) (lf 1958125))) (node (node (lf 9961448974183116652550) (lf 3342697) (lf 7969822198936891752496) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 15435874332) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412361) (lf 9371972933313251541088) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153052362061512880) (lf 7010555458514021908492) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 3825410071) (lf 138546786828295) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 1008901980485500974) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272279) (lf 1022407285433204758) (lf 15101272279) (lf 15101272279)) (node (lf 136904835801273) (lf 1153024868229808142) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2617548835) (lf 963872583764852794) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 13690830902) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 1022424878693253158) (lf 1859747) (lf 1859747)) (node (lf 3211535) (lf 140751984590868) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253511) (lf 3227975) (lf 7969840204539308245024) (lf 1253511)) (node (lf 12550758539) (lf 1135043454465704056) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 138552827412566) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 7674485122781442850828) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957263) (lf 3473785) (lf 7010609525898806263864) (lf 5435957263)) (node (lf 11879702701) (lf 117653784674332) (lf 11879702701) (lf 11879702701)) (node (lf 15101206673) (lf 1022420478901846028) (lf 15101206673) (lf 15101206673)) (node (lf 2023603) (lf 7969885229540465754124) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442067) (lf 1144008872278605868) (lf 50029725442067) (lf 50029725442067)) (node (lf 1116994424494424216) (lf 125356003328046) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1843405) (lf 1022407285701640218) (lf 1843405) (lf 1843405)) (node (lf 14020088513050675347516) (lf 846761396367736852) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414891845003001860) (lf 1089626) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 117653784674358) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1044959919931719728) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326231) (lf 7674674279463350894614) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 6789149501329412243482) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 112159112249420) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151012419) (lf 117660227125306) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282196222757368004680) (lf 1130512370738184252) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10403029131) (lf 3277145) (lf 1153012775078117412) (lf 10403029131)) (node (lf 130304007577765) (lf 918833285130780700) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432077) (lf 138555109113976) (lf 14027432077) (lf 14027432077)) (node (lf 7449731119) (lf 5903651734897633214476) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 126452897726469) (lf 8560181070686570725444) (lf 1812111379)) (node (lf 1482805) (lf 95669054717996) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788998) (lf 1022421578547707918) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800663) (lf 6493947546356924235790) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478020867438799912972) (lf 98964972716084) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 9224227824150619963546) (lf 98962086740020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843417) (lf 1022421579755667488) (lf 1843417) (lf 1843417)) (node (lf 17249067261) (lf 846767993437601812) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 172037) (lf 3473717) (lf 7674701303260138422298) (lf 172037)) (node (lf 3825606697) (lf 1135020364855738446) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 9371909862027747311674) (lf 5436416071) (lf 5436416071)) (node (lf 16712016041) (lf 140754334236734) (lf 16712016041) (lf 16712016041))) (node (node (lf 81000834017453136398098436) (lf 3391845) (lf 7010609516003201613862) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 139646432886812) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 9298167937122211463254) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248919785) (lf 1153009474932572172) (lf 17248919785) (lf 17248919785))) (node (node (lf 1237015) (lf 117656670355484) (lf 1237015) (lf 1237015)) (node (lf 101167217918116) (lf 11543461932) (lf 101167217918116) (lf 101167217918116)) (node (lf 135804116066455) (lf 138001326243860) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466033208) (lf 7969741115451901263886) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819030159) (lf 123154228576310) (lf 12819030159) (lf 12819030159)) (node (lf 103916399665325) (lf 139650057355316) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345441489) (lf 1022431475628900388) (lf 141302345441489) (lf 141302345441489)) (node (lf 3383707) (lf 972880879511109652) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204807) (lf 3244349) (lf 7674638256163890004000) (lf 204807)) (node (lf 3959791659) (lf 1026943869269082208) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 13825163342) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 1044959922616074328) (lf 1941675) (lf 1941675))) (node (node (lf 9961593105863866925062) (lf 3506539) (lf 7305757426680649449520) (lf 9961593105863866925062)) (node (lf 8781505959783715651750) (lf 927853678659469340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396576851988690042896) (lf 9372081023002843512934) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958547) (lf 7010591487311040937996) (lf 958547) (lf 958547))) (node (node (lf 5972893717) (lf 94566925910060) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136297) (lf 102266258800686) (lf 66524279136297) (lf 66524279136297)) (node (lf 136903762043033) (lf 1022418280549646358) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531562716496056) (lf 1153030365788028942) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013838499) (lf 1026922978548154426) (lf 12013838499) (lf 12013838499)) (node (lf 1432213954964701230) (lf 15033172022) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 107598678076773038304280612) (lf 1022435873809694758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326223) (lf 1153006177068728342) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253509) (lf 3440973) (lf 7305766425083811184672) (lf 1253509)) (node (lf 26941055082509) (lf 94561624227868) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 15435874394) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 720652908340871180) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 3375485) (lf 7969849224932702535736) (lf 3288604689)) (node (lf 11879686289) (lf 126450683035676) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 1022424876948422668) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 1153040261258608652) (lf 1859795) (lf 1859795))) (node (node (lf 10404224881745549475850) (lf 837765197128482862) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 34638710399003) (lf 139649654702126) (lf 34638710399003) (lf 34638710399003)) (node (lf 16913268940) (lf 1022420479841370138) (lf 16913268940) (lf 16913268940)) (node (lf 17249050813) (lf 140747823333396) (lf 17249050813) (lf 17249050813))) (node (node (lf 125906229436579) (lf 15033491552) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 1135024762163740726) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 1022420481854636088) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490077) (lf 1153024868766679062) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3326241) (lf 1153030366324899862) (lf 548869)) (node (lf 8412490009117514285188) (lf 16643981317) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 138546787336246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 1022431476971077688) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1646737) (lf 3408207) (lf 7674728328156437577760) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 963864884028997660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531386380) (lf 126458870415456) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484325) (lf 846753699786293260) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456911) (lf 3506557) (lf 7969849227131725791292) (lf 11879456911)) (node (lf 3557187619) (lf 1117015860944044060) (lf 3557187619) (lf 3557187619)) (node (lf 1728659) (lf 140752723214348) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 855761998686879758) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236557) (lf 927837189676056622) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124557991190806554) (lf 9371873826633658515502) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1761487) (lf 1022431474957811738) (lf 1761487) (lf 1761487)) (node (lf 14093884496544902529086) (lf 855771894291628052) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335431) (lf 3522861) (lf 6936768489915630878746) (lf 1335431)) (node (lf 1035920284480454790) (lf 1117004866700378188) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821735768226848774) (lf 136351925076026) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257893) (lf 1130531062436134972) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624270987) (lf 3473755) (lf 1153024869706203172) (lf 13624270987)) (node (lf 130304812884133) (lf 1116991671687872540) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 9298167931624653324364) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 7969687071156861091852) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 98959536390151) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 11543167020) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577667287) (lf 1022435872199081998) (lf 16577667287) (lf 16577667287)) (node (lf 17114800375) (lf 6125039686479826386958) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819112087) (lf 1144013270325116980) (lf 12819112087) (lf 12819112087)) (node (lf 33539064504349) (lf 7896044232040197341236) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821465) (lf 1022435873407041568) (lf 17248821465) (lf 17248821465)) (node (lf 17249018081) (lf 846773490995822612) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1613957) (lf 3178809) (lf 6493992592248802672672) (lf 1613957)) (node (lf 12416524455) (lf 1035945570965700694) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 9372062984415078187066) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 140752723673156) (lf 909411) (lf 909411))) (node (node (lf 918813498284261508) (lf 3408231) (lf 7969849215037097885734) (lf 918813498284261508)) (node (lf 34637770711055) (lf 1144016568389681180) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040714439) (lf 1144037459110920282) (lf 16040714439) (lf 16040714439)) (node (lf 17248886961) (lf 6789149493632830849036) (lf 17248886961) (lf 17248886961))) (node (node (lf 10268893331) (lf 125353386082332) (lf 10268893331) (lf 10268893331)) (node (lf 34638441930775) (lf 138550008840236) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348761) (lf 124808529051668) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956299961) (lf 1153018271159943182) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1318945) (lf 138547525812278) (lf 1318945) (lf 1318945)) (node (lf 1135011022429913260) (lf 1116991671688183860) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 140754334023716) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 936853181466918932) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335889) (lf 3547567) (lf 7674674284960909033504) (lf 335889)) (node (lf 11611234467) (lf 1035953267681312868) (lf 11611234467) (lf 11611234467)) (node (lf 5167996995) (lf 138552290541646) (lf 5167996995) (lf 5167996995)) (node (lf 1859787) (lf 639588114242846732) (lf 1859787) (lf 1859787))) (node (node (lf 113811198697611) (lf 3506547) (lf 7969849220534656024624) (lf 113811198697611)) (node (lf 1450033) (lf 1144026463994478620) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1022401787203895308) (lf 14027448521) (lf 14027448521)) (node (lf 811091) (lf 7969840193544191967244) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 927836090164428844) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289750265880) (lf 9297996778346138517550) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187843141784) (lf 1022431474689376278) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007707) (lf 828744798566531092) (lf 1007707) (lf 1007707))) (node (node (lf 1351717) (lf 13691297868) (lf 1351717) (lf 1351717)) (node (lf 139650796044462) (lf 17046683702) (lf 139650796044462) (lf 139650796044462)) (node (lf 1062977070778040516) (lf 1022420481317765168) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3293461) (lf 7969714098252183502870) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 6789122479731647971354) (lf 155659)) (node (lf 1368103) (lf 16912539772) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 1117019159478976566) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 1044959920468590648) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767374980) (lf 3342673) (lf 1153030366995988512) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 1116987273641295900) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980293) (lf 126459138850916) (lf 13758980293) (lf 13758980293)) (node (lf 15906480301) (lf 972854491231715340) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 3408255) (lf 1153030368875036732) (lf 14026940557)) (node (lf 3959840787) (lf 1135032458745249820) (lf 3959840787) (lf 3959840787)) (node (lf 1728709) (lf 1022401787338113038) (lf 1728709) (lf 1728709)) (node (lf 7852564533) (lf 5903633721598635327502) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 1135002772535476270) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399648939) (lf 1144009971320176686) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 140754333941786) (lf 1843297) (lf 1843297)) (node (lf 17249067255) (lf 140748226035732) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 1597579) (lf 3178801) (lf 7010591495007622332442) (lf 1597579)) (node (lf 2751782949) (lf 963883579015348302) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 9150503897146556252218) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 1022425979815510078) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 3375457) (lf 8560081975002093977638) (lf 1155085)) (node (lf 8707709976289488486564) (lf 112155286749212) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920481182758551566) (lf 9150548944137946316878) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718383) (lf 6493974566855176880140) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004465171) (lf 102263507337244) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568007182266614972436) (lf 1135001672419295276) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 135804250415255) (lf 124804636262420) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 7674566188674247294990) (lf 17114783959) (lf 17114783959))) (node (node (lf 1564833) (lf 1105974) (lf 1564833) (lf 1564833)) (node (lf 68723570860061) (lf 117659824472116) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248821409) (lf 1022408385884373028) (lf 17248821409) (lf 17248821409)) (node (lf 3227907) (lf 846777889042399252) (lf 3227907) (lf 3227907)))) (node (node (node (lf 319495) (lf 3359035) (lf 1153011675298037792) (lf 319495)) (node (lf 15637749925) (lf 1144031962157006934) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 13690945612) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 1044959921408114758) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 3228009) (lf 7231952435987167510576) (lf 1171471)) (node (lf 97318524510351) (lf 737308) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523156041) (lf 1144050653250650202) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153052362330144944) (lf 1153012773467504652) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1253401) (lf 136348502523932) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 9372080991117006307372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495359512) (lf 17181728788) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185305) (lf 7010609502809062080526) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1297089471455625232) (lf 918836587491065914) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 138551150149804) (lf 1008908577555300406) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876195) (lf 1130506871703568422) (lf 1876195) (lf 1876195)) (node (lf 3244301) (lf 140750776483860) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014184452) (lf 3293509) (lf 7231970441589584003104) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1135033558861054054) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 125358687682646) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 6124958620587021942796) (lf 1663147) (lf 1663147))) (node (node (lf 1140973581) (lf 3408249) (lf 1153035865627951152) (lf 1140973581)) (node (lf 1369121227708629008) (lf 1117005965339246620) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101206733) (lf 1022413881831981068) (lf 15101206733) (lf 15101206733)) (node (lf 2056439) (lf 7674701295563557027852) (lf 2056439) (lf 2056439))) (node (node (lf 14564139161) (lf 1026915281966759980) (lf 14564139161) (lf 14564139161)) (node (lf 101716906541208) (lf 117659421818926) (lf 101716906541208) (lf 101716906541208)) (node (lf 1558312547386998810) (lf 140752723296278) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2056379) (lf 720660604922314772) (lf 2056379) (lf 2056379))) (node (node (lf 55528894341157) (lf 14362001415) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570617411) (lf 1117005965339246646) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 1022425978875985968) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227927) (lf 1153012774138593302) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 1153009475872096282) (lf 548883)) (node (lf 56628540203047) (lf 17046757502) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 1144052852273938486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 1022421581634715708) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2885787659) (lf 3178841) (lf 1153040262600785952) (lf 2885787659)) (node (lf 103915460059277) (lf 11677319196) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323589) (lf 136354877866086) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 7010438364923710062604) (lf 7449927727) (lf 7449927727))) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 1153035866567475262) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 1135043453861691420) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 1022413881966198798) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 7969669057857863204878) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537050976269) (lf 12080701492) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911211163) (lf 9372080992216517935150) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556769312) (lf 1022418281220735008) (lf 193520556769312) (lf 193520556769312)) (node (lf 17114783935) (lf 140748494503956) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 7969840201240773361690) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1035941172919189582) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 9371873833230728282170) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 1044959920871243838) (lf 15638241481) (lf 15638241481))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 7674674288259443916838) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 126450682740764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300559) (lf 9372081009808703979598) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248936145) (lf 7674566187574735667212) (lf 17248936145) (lf 17248936145))) (node (node (lf 10182836929063844724740) (lf 112159112134684) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 112161729380396) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577650887) (lf 124805710135316) (lf 16577650887) (lf 16577650887)) (node (lf 66527500640313) (lf 1153011674090078222) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819062927) (lf 117656670355510) (lf 12819062927) (lf 12819062927)) (node (lf 68723570745373) (lf 126455917625396) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821457) (lf 1022421580024102948) (lf 17248821457) (lf 17248821457)) (node (lf 3482023) (lf 855787287454646292) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 3506491) (lf 1153012774809681952) (lf 1368199)) (node (lf 1400875) (lf 138547391594586) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 136353133035596) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 1044959922079203408) (lf 1941731) (lf 1941731))) (node (node (lf 9961593089371192508422) (lf 3359083) (lf 8560118009296671146032) (lf 9961593089371192508422)) (node (lf 105015240155279) (lf 16643981340) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412305) (lf 9371981940512506298464) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153051262549885104) (lf 7969786150348663422988) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 5972893719) (lf 138547525812252) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 1026916379263418414) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1022408384944848918) (lf 14564384969) (lf 14564384969)) (node (lf 1153058410315186392) (lf 7969849201842958352398) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 87650737709102135901454371) (lf 963872583899070522) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823216705583) (lf 13825065014) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 1022425978204897318) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 6789095455934860443670) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3260743) (lf 8560136014899087638560) (lf 1384583)) (node (lf 6862972516324592599178) (lf 1144052852743716988) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197963) (lf 139652339056726) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 7969633027961332547596) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 3539321) (lf 7969840217733447778360) (lf 2214731789)) (node (lf 11879702697) (lf 1026938369496236060) (lf 11879702697) (lf 11879702697)) (node (lf 8265082710607389065360) (lf 1130506869958737932) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056419) (lf 1153030365653811212) (lf 2056419) (lf 2056419))) (node (node (lf 50029725442059) (lf 810743599364210734) (lf 50029725442059) (lf 50029725442059)) (node (lf 136351858360472) (lf 126455514972206) (lf 136351858360472) (lf 136351858360472)) (node (lf 2072801) (lf 1022408385213284378) (lf 2072801) (lf 2072801)) (node (lf 1711436586065756220) (lf 855768595756695572) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88255274414894044227608580) (lf 737287) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14161600707) (lf 1008923970718318646) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 140752723509296) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162395) (lf 1153022669743390742) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 6936723453919357091866) (lf 1335429)) (node (lf 127005338443943) (lf 1008918475643289676) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 12482986042) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282128667113555558440) (lf 1022431477239513148) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476770955) (lf 3342681) (lf 6789194542823244169252) (lf 11476770955)) (node (lf 103915728511117) (lf 927840484519739420) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 139654620758136) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958119) (lf 6493947545257412608012) (lf 1958119) (lf 1958119))) (node (node (lf 1812127763) (lf 94566925828124) (lf 8560262136579375169606) (lf 1812127763)) (node (lf 33538930286643) (lf 98967589650476) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104419557713788950) (lf 1130507969604599822) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800631) (lf 6936669404126758780942) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797007) (lf 1008905281503756340) (lf 10805797007) (lf 10805797007)) (node (lf 9224218816401005428890) (lf 1008905279020384308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843409) (lf 1130507970812559392) (lf 1843409) (lf 1843409)) (node (lf 17249067257) (lf 855775192826560532) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 303109) (lf 3522869) (lf 7969849208440028119066) (lf 303109)) (node (lf 7046832169) (lf 1144027564110495822) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 1144016568389943354) (lf 5973286983) (lf 5973286983)) (node (lf 9150634525732254580904) (lf 1022425980218163268) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112709673787531) (lf 3424613) (lf 7969840207837843128358) (lf 112709673787531)) (node (lf 61026184060967) (lf 12482723868) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040730831) (lf 9372081014206750490710) (lf 16040730831) (lf 16040730831)) (node (lf 17248919761) (lf 6789140486433576091660) (lf 17248919761) (lf 17248919761))) (node (node (lf 10256632912558071889926) (lf 117656804573212) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103366241173668) (lf 123156845821996) (lf 103366241173668) (lf 103366241173668)) (node (lf 9076770979996205891734) (lf 124807320944660) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 113643491687329514818043960) (lf 1153012773601722382) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1237135) (lf 125353251864630) (lf 1237135) (lf 1237135)) (node (lf 139100906021045) (lf 918833286070501428) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622460577) (lf 1130517866685792292) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 1044938474622779412) (lf 3178761) (lf 3178761)))) (node (node (node (lf 335879) (lf 3277117) (lf 7969786161343779700768) (lf 335879)) (node (lf 3020251147) (lf 1035951068523839584) (lf 3020251147) (lf 3020251147)) (node (lf 15638077641) (lf 123159127523406) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 140752723837016) (lf 1958115) (lf 1958115))) (node (node (lf 11745239183) (lf 3285391) (lf 7674692308155511570480) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 963882476215304220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396644407632502259728) (lf 124805710831654) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958515) (lf 7969822179145682452492) (lf 958515) (lf 958515))) (node (node (lf 3825475609) (lf 837764097616855084) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136281) (lf 7600896323561772761134) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711950553) (lf 1022420479572934678) (lf 16711950553) (lf 16711950553)) (node (lf 1153058409375531192) (lf 1153035863346249742) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 11476983971) (lf 1035930177802911802) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 15301640246) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 1044959919260631078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178773) (lf 6125039690877872898070) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384581) (lf 3457357) (lf 7674701306558673305632) (lf 1384581)) (node (lf 33538393350157) (lf 837764092583575580) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 16643981402) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941733) (lf 738667307118788620) (lf 1941733) (lf 1941733))) (node (node (lf 5436088337) (lf 3391869) (lf 1153025970560024632) (lf 5436088337)) (node (lf 797232803100295312) (lf 136347495645212) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586627) (lf 1022425976460066828) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 747675606019375118) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 11677319173) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 7896134300734210031662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101255887) (lf 1022421579353014298) (lf 15101255887) (lf 15101255887)) (node (lf 16980484285) (lf 747685501624123412) (lf 16980484285) (lf 16980484285))) (node (node (lf 99517413531813) (lf 15301910628) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505150531) (lf 123151745499190) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 1022421581366280248) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178785) (lf 7674701301061115166742) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 90119) (lf 3522851) (lf 1153035863883120662) (lf 90119)) (node (lf 8412526037914533249156) (lf 16644087928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755716) (lf 139646433181750) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8781695141208057757862) (lf 1130517868027969592) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1384601) (lf 3457359) (lf 7969876233336327274528) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 94564040146972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124496039062568972) (lf 136354475212896) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 855760899175251980) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940559) (lf 3539325) (lf 8560145037491505184828) (lf 14026940559)) (node (lf 3557187603) (lf 1135030259721961500) (lf 3557187603) (lf 3557187603)) (node (lf 14430134467) (lf 140754333827084) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 972855590743343118) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477275) (lf 95666437832750) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559987) (lf 963865983809404974) (lf 105016045559987) (lf 105016045559987)) (node (lf 2089175) (lf 1022435873004388378) (lf 2089175) (lf 2089175)) (node (lf 1720444884832141374) (lf 936836688792256532) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1597575) (lf 3408175) (lf 7010555466210603302938) (lf 1597575)) (node (lf 1035923583082487942) (lf 1135019265209892940) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393151171) (lf 138550948364346) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 140752723607612) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476885643) (lf 3490139) (lf 1153025969217847332) (lf 11476885643)) (node (lf 130303739076749) (lf 1135006070465789980) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 9372062994310682837068) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 8559982881516640485388) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 98965106622492) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 918828887084285996) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384919) (lf 1044959917650018318) (lf 14564384919) (lf 14564384919)) (node (lf 16712130791) (lf 6493974567954688507918) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319063) (lf 102263507337270) (lf 1319063) (lf 1319063)) (node (lf 68723570860085) (lf 8264979113515059462196) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272225) (lf 1044959918857977888) (lf 15101272225) (lf 15101272225)) (node (lf 1157564759124410592) (lf 855780690384781332) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1105927) (lf 3227961) (lf 6789140497428692369440) (lf 1105927)) (node (lf 15637749927) (lf 1117010364258517078) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 9372080998813587701818) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 140754334285892) (lf 909387) (lf 909387))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 1153025969352065062) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 13690830876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893165199) (lf 1135032458745249882) (lf 13893165199) (lf 13893165199)) (node (lf 15638077617) (lf 6936723446222775697420) (lf 15638077617) (lf 15638077617))) (node (node (lf 14429659287) (lf 126450682527751) (lf 14429659287) (lf 14429659287)) (node (lf 31339772698647) (lf 139649520484396) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769417) (lf 138002668584980) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456473) (lf 6936804512115580141582) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 53328528777241) (lf 139647037456438) (lf 53328528777241) (lf 53328528777241)) (node (lf 138551150198964) (lf 9371954894725486215220) (lf 138551150198964) (lf 138551150198964)) (node (lf 843875) (lf 1022413883576811558) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 972881979022753812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3195205) (lf 7969822190140798730272) (lf 598033)) (node (lf 12550774955) (lf 1117018060839911524) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 139651802185806) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 5534662810227242549260) (lf 1859755) (lf 1859755))) (node (node (lf 13892968591) (lf 3539315) (lf 1153025970023153712) (lf 13892968591)) (node (lf 11215841098488869093392) (lf 963883575726948380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206735) (lf 1022405085738827788) (lf 15101206735) (lf 15101206735)) (node (lf 811059) (lf 8560136003903971360780) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 963864887183458348) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 9371783754641110941742) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 50033349713947) (lf 1130517865746268182) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007675) (lf 846759197344448532) (lf 1007675) (lf 1007675))) (node (node (lf 29140078338083) (lf 13825515598) (lf 29140078338083) (lf 29140078338083)) (node (lf 1597507) (lf 112156226453558) (lf 1597507) (lf 1597507)) (node (lf 1062977070778040484) (lf 1022421580829409328) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326229) (lf 1153009475603660822) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286731) (lf 3260709) (lf 6936696432321592819738) (lf 286731)) (node (lf 56628003282983) (lf 17046683653) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758963909) (lf 1135033558256894006) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755045) (lf 140749837197368) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 3424599) (lf 7969930276531855818784) (lf 1138699)) (node (lf 97318390292621) (lf 1135001672419213340) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 136354743648356) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1044912086343385100) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 3441023) (lf 1153035866433257532) (lf 11879587985)) (node (lf 12550840499) (lf 1144039658134208540) (lf 12550840499) (lf 12550840499)) (node (lf 1777861) (lf 1022405085873045518) (lf 1777861) (lf 1777861)) (node (lf 2023543) (lf 6051207674188580175886) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 1135002772669693998) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648923) (lf 9298167915131978907694) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287299617) (lf 1022407286104293408) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249067247) (lf 792723697592205332) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1335443) (lf 3211569) (lf 1153022670011826202) (lf 1335443)) (node (lf 3288670247) (lf 113258623877198) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 1022431477373730878) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957888523) (lf 3408225) (lf 1153018272770555942) (lf 24740957888523)) (node (lf 8707655931444491223180) (lf 113254932594716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920480632667160590) (lf 1008919572671840334) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040714415) (lf 6789122472035066576908) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004497941) (lf 102263641554972) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025196665124454420) (lf 102266124582956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134471) (lf 124804904730644) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 7969714093854136991758) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111055) (lf 112159112134710) (lf 10403111055) (lf 10403111055)) (node (lf 33538661785629) (lf 12080332852) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101272273) (lf 1022413883442593828) (lf 15101272273) (lf 15101272273)) (node (lf 3260675) (lf 855785088431357972) (lf 3260675) (lf 3260675)))) (node (node (node (lf 581639) (lf 3391803) (lf 6789149504627947126816) (lf 581639)) (node (lf 12416589993) (lf 123154228576346) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 123158993305676) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 140752723689542) (lf 614443) (lf 614443))) (node (node (lf 43433863553039) (lf 3260777) (lf 7305739412282139934768) (lf 43433863553039)) (node (lf 105015240155303) (lf 15033171996) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 1144052852273938522) (lf 53331750412365) (lf 53331750412365)) (node (lf 1071986469257216176) (lf 6789194529629104635916) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1677910037) (lf 138546786828293) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 98967723868206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297584074776) (lf 17181925396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141303956185273) (lf 7969840194643703595022) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10625756950164750401552) (lf 918836587625283642) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564735) (lf 1116994970222805046) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1022421580158320678) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 972891874627551252) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1106053) (lf 3342661) (lf 7305757417884556427296) (lf 1106053)) (node (lf 11745452171) (lf 1135033558995271782) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 126458199326806) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 6493893502061884063756) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731791) (lf 3424633) (lf 1153040263674527792) (lf 2214731791)) (node (lf 97318524526761) (lf 1135020364117164060) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432081) (lf 828739303894351884) (lf 14027432081) (lf 14027432081)) (node (lf 2023651) (lf 7969849200743446724620) (lf 2023651) (lf 2023651))) (node (node (lf 972878685320454294) (lf 1035922481221517356) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 136351858458792) (lf 11677679662) (lf 136351858458792) (lf 136351858458792)) (node (lf 12765696388194831515674) (lf 140754333909014) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072701) (lf 792718200033984532) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 14362402902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 1135020364117164086) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1022431476434206768) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277079) (lf 1153018271696814102) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 1153011674895384602) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 927853682350473292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 112162668904506) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 1130507972691607612) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812062219) (lf 3211609) (lf 7010510435711887654948) (lf 1812062219)) (node (lf 103915728511141) (lf 98959670804508) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 138553901154406) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 7969669056758351577100) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 98964972404743) (lf 1153040264614051902) (lf 1204243)) (node (lf 12550824083) (lf 1144050653250650140) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1022418280012775438) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 1153003977508569102) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478020867438799962124) (lf 918833288956182580) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 9224227824150620029098) (lf 837768490630168628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193520556703776) (lf 1022420480244023328) (lf 193520556703776) (lf 193520556703776)) (node (lf 9445881521099734106302) (lf 792724797103849492) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1089541) (lf 3375413) (lf 8560136011600552755226) (lf 1089541)) (node (lf 3825541157) (lf 1117005966212005966) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 8412679170193105797178) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 1130531062570352702) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 8560118003799113007142) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 136347495350300) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 1008923970718351446) (lf 14027448519) (lf 14027448519)) (node (lf 17248936113) (lf 7969714092754625363980) (lf 17248936113) (lf 17248936113))) (node (node (lf 10182836931262867980292) (lf 113258623778844) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 846777897163571364) (lf 113261241024556) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430036119) (lf 124806918242324) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164312) (lf 6789149494732342476814) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269903) (lf 8926216246) (lf 1269903) (lf 1269903)) (node (lf 11658900734477227950124) (lf 136351522422836) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15101206689) (lf 1022424878559035428) (lf 15101206689) (lf 15101206689)) (node (lf 3514795) (lf 882808885621522452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3522875) (lf 6789194540624220913696) (lf 1630343)) (node (lf 3154485291) (lf 139647037456474) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 139651667968076) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 140752723771472) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723237347941498886) (lf 3391851) (lf 1153022671488221232) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 16912449564) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395921) (lf 9372063005305799114848) (lf 53331750395921) (lf 53331750395921)) (node (lf 974965) (lf 1153018271025725452) (lf 974965) (lf 974965))) (node (node (lf 2214797333) (lf 783720902088310828) (lf 2214797333) (lf 2214797333)) (node (lf 31339772813337) (lf 1116988373153005614) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885015) (lf 1022413882503069718) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315186360) (lf 1153025967741452302) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11208532131) (lf 102263507599418) (lf 11208532131) (lf 11208532131)) (node (lf 69823216672815) (lf 14362001462) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 1022431475763118118) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260687) (lf 6936669408524805292054) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646727) (lf 3342663) (lf 1153024869437767712) (lf 1646727)) (node (lf 1417261) (lf 1144052852877934716) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 15033172058) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389501005) (lf 1152999579327774732) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473613) (lf 3187075) (lf 1153024871048380472) (lf 3288473613)) (node (lf 11879702673) (lf 1035945568885194780) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 1022421578413490188) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7969930265536739541004) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 95666437537838) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116994424494424216) (lf 136351119769646) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980385997) (lf 1022413882771505178) (lf 16980385997) (lf 16980385997)) (node (lf 1711436586065690684) (lf 936833390257324052) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 95119098552483) (lf 1106010) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161633475) (lf 1035945568885194806) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 140754334122032) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195163) (lf 7010609507207108591638) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 7010510430214329516058) (lf 1597573)) (node (lf 127005338427555) (lf 1026932871938015237) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 123157785346106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 1130517868296405052) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624254603) (lf 3359067) (lf 6936768495413189017636) (lf 13624254603)) (node (lf 130304812916909) (lf 98962086723612) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758931085) (lf 139654889193596) (lf 13758931085) (lf 13758931085)) (node (lf 2089199) (lf 6789095450437302304780) (lf 2089199) (lf 2089199))) (node (node (lf 3422740499) (lf 95666437472284) (lf 3422740499) (lf 3422740499)) (node (lf 31339638579221) (lf 8412526040109193527340) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511405016791359471638) (lf 1022424877082640398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798679) (lf 7010456380421731205134) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819112091) (lf 1026919680013271092) (lf 12819112091) (lf 12819112091)) (node (lf 9224227823600260169882) (lf 1035926877187260468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2105569) (lf 1022424878290599968) (lf 2105569) (lf 2105569)) (node (lf 17249067233) (lf 972868784883023892) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 565253) (lf 3424567) (lf 1153025968546758682) (lf 565253)) (node (lf 7046897705) (lf 117656670388310) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 9371954898024021098554) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 1022431477776384068) (lf 909421) (lf 909421))) (node (node (lf 112711552835723) (lf 3457381) (lf 1153024869840420902) (lf 112711552835723)) (node (lf 34637904994319) (lf 927843783054671900) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448463) (lf 1026943867054456922) (lf 14027448463) (lf 14027448463)) (node (lf 17248919729) (lf 6936714439023520940044) (lf 17248919729) (lf 17248919729))) (node (node (lf 10256777027746147745798) (lf 123151744991239) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103366442524836) (lf 125355869110316) (lf 103366442524836) (lf 103366442524836)) (node (lf 1777753) (lf 138001460477972) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 6789194530728616263694) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1564823) (lf 126452763508790) (lf 1564823) (lf 1564823)) (node (lf 139100906021037) (lf 8265060178308352278580) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345441441) (lf 1022435873675477028) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211529) (lf 140750105313300) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598023) (lf 3277119) (lf 1153018272367902752) (lf 598023)) (node (lf 3154468899) (lf 1135030260326170720) (lf 3154468899) (lf 3154468899)) (node (lf 15638143177) (lf 125358150811726) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 140754334449752) (lf 2056431) (lf 2056431))) (node (node (lf 13892722831) (lf 3482023) (lf 7969840213335401267248) (lf 13892722831)) (node (lf 8781505959783715651726) (lf 1026932871938015260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396644407632368042000) (lf 1022395190134030348) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974947) (lf 1153022669072302092) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 11543814188) (lf 5972959257) (lf 5972959257)) (node (lf 66524279119913) (lf 7896044228741662457902) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885001) (lf 1130507970141470742) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 1153040261392826382) (lf 2056315) (lf 2056315))) (node (node (lf 12013854883) (lf 1135009369605242938) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866543) (lf 15435874358) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132933) (lf 140752723427366) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195157) (lf 6789122477532624715798) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646725) (lf 3490125) (lf 7969849211738563002400) (lf 1646725)) (node (lf 33538124849165) (lf 11543085084) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 16912449626) (lf 44535388872717) (lf 44535388872717)) (node (lf 2072813) (lf 747674506507747340) (lf 2072813) (lf 2072813))) (node (node (lf 5436219409) (lf 3416479) (lf 1153029269094957112) (lf 5436219409)) (node (lf 1466419) (lf 138546787336220) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 1022431474018287628) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 792711602964168718) (lf 1728691) (lf 1728691))) (node (node (lf 12550627467) (lf 11678031918) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 8265069182209072152622) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843415) (lf 1130507970409906202) (lf 1843415) (lf 1843415)) (node (lf 1153060609606910140) (lf 792721498568917012) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 125906229469349) (lf 15301927012) (lf 125906229469349) (lf 125906229469349)) (node (lf 55530505183301) (lf 125351037190198) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 1130507972423172152) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 7969849206241004863510) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p36981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ea927c0451cbe493c20a83ef1ca2013c21e92518aa21f0e03687c31135493e37b924d892614424ffd23b10161b1c9228c0b074227fa91ed23d0f81492e223815f0b1e154426f9249913248f6474888893ff18ac31c82530ebe27fc6469249121623ec3ba87770e1648f48b882fb011949263b58c9312124872922ce590cd2011402084a31c8e341c23f8a2090171bb432f87330d9a1b2c3aa824f0226116c0b68e63248609dc14e82971a0e371401c8239248a188c46588f9101607d4923c31b06d9491621f84451ca2391c02b80450119490e3b683c8a48319ac32f9185011a48fe02882e2901b23a44064a6994d229ac046523b8dea197c3b6863324761b342f3829707893366083808c998f2444913921a988305b40464c0b998e1db46208b0d02ee36340dc8c0a914f1c6c27c856b114e22dc42a8913070219243c54c0b9c761db4620876b19b20f4c605523d992219e459f523b8dea1bb43198757066a179a91cc2f3246f1a8c16f4571870248cc2b85235862e0c548ea523390ae219445452318ed61cac3528796a45f1d9c1e99204911f23c4447522d82da093c915c113011948a64328856a44f237c46451b78ece0f4c8db52258856180a911c909109a1e163b187850dc60df2910d15d11f5487e27c85689107242c44151bd8b8e46f290ec7190d221e0a90dc41d0bdd474645a91d0a43319ec0599152a3d3093c1bb48d789c21322450c8a111ae47a290bc4cb0c1a1b2a3fac8f70fe9485640192138f8601b2423c8e9108d212e455884aa42313e428e520f8d021b2a3ddc7bb0f05483635186d0a373236432848fd8d460b6a3d9c7b311f91eee3b28909121a1eec3d988fb114246e43208776a3931d9423386772391482e136866ea413242c44f51d18eca15b42b5864723a11e263b18788a40f1a5c3c452058e3a1e1a45ac761121224343dd87b311f6228490247b78f6e22d2902c56d0ad6190436d8770a3e319e48f88782a407140c2828034a403094417e51ff8d321d8c38e83d70f0947f6350866e88e711d42398034a3f7209c8fcc7630e321a443c251f784a218f28fac5c70be547ce23691caa3e3209c3bb51ef8f361e5a8f6c2470482179a8f5c5cf0ba6088a8f4c5690dca19428f3c485236621e437288d58f76235432851e58ef2478e32888fb121623528f0c683231a0ab41798222a3bf1edc45351dd8cee476e3b191d90ee2450e47d87bb113e24248a151d988d61a5c3b186d70db61e0c8aa8568a3af23fc45051d588e211bc01a5155a2aa22821fbc0a907ee04a401a51d3877e1a2c15648c7918e243a8e8c6e10f05473e2e885d30069473638d878290fb237c43e51cb8d1a462a8e4c90d0f66228448487bb11f61dc436d8568a38f1d8c3c251c58b9a1a142f351c3a1023f240c78ef0a383039c13683dd05bd20ae13682de904f46bc48447b58b8e213c42987b30f6a209c46288d9059217cc25486508f731ee441548c791e2231a8dfc261058d46f620e85f2a377232446f8890a35b1e2c8d682c6a29b45343c551b98eca15a436d8774a36f0c241be51b584c20c241c247838ec61e0a8d9c569090a227c4858878a363227c8d7c90b11f520a646f8828a35b20a446f8910a35708843548224a353015411086a922dd469e1b2806d10921f0e46e87c28bef0fbc21742d380aa17dc1698222a34b010c12081d7040d468e08781d08187010414e80c2a3431f7c47c87fea33f03d40e4406180ca018404980b4a33b0c3c1cb519b8d46032c0618681013e09bc33751998b5a16ac36845218a4214943805089a112422c21d908ea123112c2239090a11310f42239088a32f17f42299180a32b173c2ff866ea327075c102519180ae0fcc236842ca31f17342e88414a31b090c12082aca107420c21d84392109420e84484412105130e26183f3085944862619120a08f08f411c90570532411a8c5c76d04ce19ba8c4c16d08be46128c3c041054e1274063518180aa4602822c23d047241128c2c055048a02328c1c23b06c146061128033086114be29a852f0e0145fe02b8453011945f619e836ca2f70cd41b65179a2ee031434682aca2ef0104061517591fe23128b9c8f9101545b602a916ca2df09048b7517186d618cc5d9516f80aa075c112516d844a0074046516b80aa090c11351698022001c000806d083e1ef4438c8f710e1459e3dd88fb0ef145963b0884d10aa1eec3db88fb114e15ac2b686db0c821de28b1c10b018945863b486850efd457e22e808c91b721fc32887b711b54576485884ca2b71d8c184871d070a456689a8784a2af44fc2c851558f6624328a9c4cf08c612128a8c4cf0b2d453e3b1884f10aa1ecc3db890d114e1e0c323856ca26319ec898514da26a0e02896c5c50e1a19d4896514b861e0cf28a4c5cd0bc9451e3f688e90fa945160f282e50505450e3b1869708d61e0c3708568a283115c3aa513fa24622b289ec2012277173420985e8a2731c2c33c83b10ee544de3b187870f121b5c31f8772a26b2434899c8ff109d44c60598286a25f0c0c1be512d83da1772895c4cf0b2144a63b1889f11421eec3d988fb121a1dc431f8782a24f1d8c3c3890d0f662284233867b06e21b942b443718ec61a6412b87850ca2243447f88d686df0dc4043836ea24b0c241c1512392162422890c3f30869447e231841d0955) (ReplayFast.packedGroup 6 0x234082852322b1158e252876b08664564082808d0ac6162a167c2cf044545ee7128a2d0eb1378608c85170a9e04fc6e6c8950fd323dc3f44a2d82d237324d9c65f0ce219a40288057099226cc3a98de1145a456672c8e51094e34aa516c6f700a6015c376853d145a397c28b8e509bc3014c6b749b38cd2014432f80570992014c3b589b31ade37841a38e129bc301546f049b3937226cc8ed89c69cc7129c28b8a2c89e7202c4c089610c1a491427987090ce217143af86f70a220fec2ec88bd11e224043b84e1f9c3e2cbc1d38b1c9c3f0eac1d88ba29c3701b43e088e910620baa5d0cba10fd937661a582b916a132de44b87df91f21f7a53bc7cb0f7d28ee40081ce89e71b1c315863b0ea628ec03880eb021a13cc08384e924b629dc2918e5094ef013c7098df71a0e34ac11d809114960adc15d82271bc1292e17580d30fb320d445587d894771d4c363863b0ac2023432f80510cd6015416e80531c2637dc6b78d2b1bc20d1c15d897893ff046409f498f998232bc20e8cb693032584315863b0c1a202c922876b0ebe1bb4335865f13021b444ff87591476263c5258a771a8f15840464a778dda1d643b584e9249d29be42388309497158c4e2c4f30119263e2e2805100aa29dc53782dd0d221c644c789c5042a351c2f849ff93fe28ee3b5876d1496327a4f0cbd113c2305241fc8f1107d27fe4b087530cbe2604368862b0c76202c9228dd91cc6387c039836b02ca27fc51d82250066386c2ea86f709c210542884e1b93fe28ec1128033192e1bdc376842f0a7a31cc3b683c5184e2d146328bb9083a0e8c70d4e638cbe260436884e9020e13cc03889610ea618ac31d92451c7619ac32f89ff05ba0894019842f0ed61bdc37681bf0a7a162a6ecc9610cbe2604368862b0c7649143358dd91c3e0434158917b055d387e506808c9c0f1c34471c8f111c61baa6ecc66b0eda01cc1b589ff147608940eb83c7055936f647488989acf1ff4668c8f70fa132fe44c8ba191d2200251dc66b0cbe0b740e082da93ff1dac3b68cbe93032584315863b0c1a202c922876b0dda1db436389810eb22e844ff808102ca292c51d82f3197f0f9471d4a3b8eda292c17e8a3b192d292e6688c26947738ec16a85c50ebe1bdc37686690cbe292c65f8a3b18e5292e38c8691149614f26a3c8c70f1532fe38c86910992292e20b878b118e17ba51dc7190d221e2c48888df1192486c63249ff8c7618ac376875917421b1c30685c50ebe1bdc334865f13fe0bdc920808d22fe0f3c16a805314de14f426486910e3228ec52549ff8c7618ac5d0876d184e283465f8c9717c60f544ff4cdba44e214a5d0c76b193d26064b086c70c5618ec306880b0b8a49143b586690cbe14fc4c08ccf14ee336c2ae85570ac232f42c5808d09f2041417b84c9172a105c34a8ba0998f0f4460a4ba18e3e146c8dd85ee930315744c04a3b8f16331c51d47cb91f21f2a4c0c9610d8e18ac306880b0b8a1d7c334865f0eda26046138ba119a238ea65fc08d05ee2de25d0d245101617544b086c70c762e84315876b0cd2197c16782230066155c2c58431038213225d0c63b0ea61b1c315876b0df21db43998cd11c7645642c58cbf098e06fc218803307de398c0a683e505e6081419d83c51742384c6f08dc51c8e35bc6958231009a00f4220834701e6469a5d0c6f90672387c7038d671bb236f46a38327068e2e828acc55b1cc7495c0464e2582d63736087808c99a30f4c5f14cbf8cd2197c26481c101ce38ec605c3d313c30f545ac498180a2015c4f08a6f09921a4438c89c514760f4c3c5891111be232490d85571495258640592450dea1bb432f86cd0d961d5c65f824f02262584605808d230a015c302898114dd25864b08c0b808601147318dc50bae391a4b0c1130dda1d5c65f89609303398c6f085ed1ca1258632f86f50dda4614302824f011a1dac3af876d142a272c50186910e322604179924112c20f3c12d83ab135a45648db49818ed628543b689cb13020f541f289ad042a3742405d2450dea1bb432f876d1016302c66886330d9a1b2c2f287570bce093c0898045011a461402b8605141a272c5018dcd07560e9c4b08201132937367128dcd0bda386a92cc63b0d994916376865f0c721b2c91dc45b0ea945c6088808c99a3202c7148cd10eda3082668cc91075a2b42605c80b0df21db465f86331c52302c70983391a9e0c8c5d94c0b8c6632443198c0a997f1bb43aa816d0ead302e8b883a71841202e376880b0eb248ec605865f24b2497c93086d1248a498c37687590eae18ac1d0855d19a232fc34887190f75498e37687570c5618e431d87590ed619a432f858d0aae162c931808d22fe014426452638df219a432f876d00e2041417d84c9078a10c419d8033040949862d785570ed6162c270857aa4bf1bb4405925d8ac21d6292dc76b0b15496691d876b1925495e17b83e4a49f155c2c549ff842a1dac3b683e513fd45ae8b987be93ff089c6e8480b901618ac31c923b0eda27fc9278df70d8e491492b83c505e60a5c6e2822d22d6378292bc36b066a37141168de1230a0bdc8b5524f845e08d46f08dc5066a46924ffc80b0ea618e491d865f0e6627fc368924f1b5649560b481110b6e0742927cdf701f6397c0af865f0da2353c01d86f70a22493c24992538b1a)) (q (ReplayFast.packedGroup 6 0x179c3ab824b2181488e3198754a3f71ca435085cf0c5648928f2c5d30cce081c15751af88c6133c256514185f629d22f2d1410bc9469e81481851dad45d67d98183205d45ae39485570eb1459e2808510a2c705ac0e8455b8ab614f2860c7550eae05b41b650b38a1a1c02853c075004a081a7e1cf051f8a129c7e14e478d4213843684a758d4213a4368498d8d4218e427286ca909b1d84426497392b6255c1e8895c9143171c34a8721114125be4b7895b12ae25742e386950e420854130897291931c24130889f87aa227a450c2150be1227e34c87b58ec2391a3bcc7090ce21dce3b08772878b173c8b1406f94161d84022875f09e601bc45e83c513fa264c4af86710e1226ac3bc89c904b60eac3da884f142221348db484f8e4a202a3dac309117a257c1d5825b008a1d7c4fe87090ce21d841e78a748ef301143af89fd0e1219c4351876100f601e403e807f04da0c3c45083a10ef223ec485889f07ba0e7c0b889f31ca227ac39487b50b9e45b40db82e28f6b05c44f9866f0e02118427b856e878b01bc45e8a0b008a1d7c021831b13fa257c1d881ed0f6a0f12420c2e50d991ed6037826d117a0c6c27988410f6a210403d831b00fa01bc022875f13fa22f44af81ed06da26ac03c804300fe429c8518343213645b4315875690830f74037482191be20823dac6f3131917ce8528fbf064a43da037ca0b0ec201143af80430be6173c37e806f0f6a27f44bf89c91402264c3388709067a0cec4d583a106aa0f4418482150e421de41a6883f120101be037807d0be647ac2e780790082010c4bf8a010f6a264c45083bb13560bf44af82151b8e33ac13d8dac8f6b17cc2e78a0112fe01bc03e91eb00f6010c18d89ab06da08546e48d35064a36b23c5c1891ae117ce50580450ebe01bc00e804300fa13cc3da85f30f021e2c4fe897f1392264c2e2869904c20f5411089ab07ca458c38e83091402085486090970bae17c446288c911fe237c4278841236e0d341d08355067d1e2e2f98761008a1d7c4fe897f132619c43848699114226ac1d0871d07ae1e2a484c6a10d992286021914a8be71d84022875f00de007403e822122c624244fe897f142227244d58a010b8a19c413086950e4208542c3858913d6279c4f9841d08d622848ba85f2921301bc03e801d0442458c3b080450ebe010c4fe897f142228044c985c50ce21c24392869f10161a54187833d07420eec1c4895f0cde095c23091e48f6b282c022875f00de007403e822122c61ed4484878100f60c6c03e836d00de0074110804307ca25fc4e489ab14020f5410a90b2921324244fe50b3a1663e741929096921326ac4bf8a01042a19c4037807d003a088438580431212257c0f6909a92130f5c38e86990ec20104021826705660e843c5c77911f6242c484878a8f6b01bc03e801d0442458c50580450ebe13cc8b38a110ec21c9440583cf0b1227f44bf89c9135628044f38671074e098489786950e4208543da47758ec21dd2897c261225d459e2798a110e4a0f8440551638c561c9c4025159851a19ba83cce5f1f83083417282c69dd73e3475d81892029397e315869d0d99394627c856a9c8f1dcc8d79222910f237c4434e139f8241e40c78eea9b8b29dc7588189201d29de0c1818f1d4129d61be884da2ce213246cc76123f61dca328cd3d19ee063c6cd447b8ce61c342e2876704c20c0c1be884d10a6242c46f88b911b21764328847d08f633fa514c3190e0126ce3b3826107a20df245fc329117e237c41d43c5878a42924c6c3cd072d22f6020804305e6098c157481f850622f4478881e92e717c466d837c92e3198c36849679052214a4b0c22d1bb9221653b806c817701b453b80ba90171a7c3cb48058d3a18123afc5cd0c661792279c4f30082010c4b0862b0c1a202c922876b0ebe19ac32f876d100a132c36382af12ce13844428971145225ca4b8c671145225a64b291db12d122162e28a5514ea277c53689711472096c38c86910cea11ac45088ff110a231448684ad0be21e2c06682c5041a0b744c649678d8e011431585c50ed61d7c37b876d136619cc4b38a5514ea277c536897108ce096c348865111b2237c452898108ce01e427a921f0b0a29224b3c0450ed61d7c37b87090a22155c514897312d225bc4b384670e3244a490f4a298082010c5144d0791be22fa514cdf71b8a09ec68349b39452288c4e68a2712c61c6434883ab23e120162798041008a19a42518041008a20144f249818aba1442402ce591c8e11fc68347c191d21f0403647d1911a072c43188048ac713742a7d23d00d913ce2a786ed248a258431d865f09e61b444058981136645ec2ea8dab0ac61d4c3e88d469bc301b48b581ee9adf1c2433885c506760ce40f283a10bb61dcc44cc8bd11e224023e8ce1302ba396407e8081021604146838d2b0122012406a87d111ee1ff40e692631c52064c8cf45639cb21bb48bd8dab01fa1ccc72f844702be163c26e888911d222642a8454f8dda49144b0863b0cbe13cc368880b130226cc8bd862b0e66129472c8dab01fa158c3ac8e5f088e057c2c7854f086645647288105009e02340b28d4f1bc235ba2a7ce591cbe111c25286f70dda144c2a7889911d2222426f916322b214f408281650119458e23c842f0bee00b4723847f22c6341a2b1c5630ab6) (q (ReplayFast.packedGroup 6 0xe6a978c3b30e161dd2977c85b0fc204c2976c7c511f5485690a81c8a5d70a2c19f52e98e0649ca973c66d05614b96184837ea5c745941bf52e18212128a96fc245044d4b760428414a5b705a41ba52d9861e0ce2152c2a50cdd4b5e10086890bd14b561818382a5a71abc33752d184ce0e5a967c30f0e01153e2a784daa59b477c4898786a5971c4438192b8a59324343d98770a58f19c43848770a58b099c8ce52c384e24b061399202a57f02748bb52bd83f20ab295dc62724e14ae689485690c82191c3b888270f054ade89a8786a56b22bc45687b322461dc431f8782a56723b447591d72563448c2b486470f054abe68385d8a55b105c28d52ab80560c62951d1df0ad5182630186090ca61aa48f692a304414aa63df88670c394a9e4138772a54b1aa430152a383ae179a950c3ef085947c693984cf23e2241294fc77324420dfa3e3c8930f8d4a7611a8e1aa537424c84684a71e614a661238220a52f475c2b4529587661dca949c40110c601b231bd095211a145c7f345e58c6e1792948c26d05c54a3e1aa8336a51b477c3e3528b8d0a4522944c75708be1d62943c7b311d94a16382860f0e714a0e39d928190de228a93fc24f06d949f616f82e104d6089293dc51b111e228a93cc26d072d49de41a82eaa4eb46c43b952738cee1dc2938c68708264522930d1b10ee9497e26788fea4b71c0c33b91ef249746c43b8521fa4420e0290dc887114948162918564a3e31edc2c851ef89f2479e2338568a3cb11ac2b451e188ce15b28dcc7bf106a0bb28dac5430e6d46ce1308384a35b095c468497387de10c24b7c97312dd466e3b291e6949703c452540bb807202ea6b7c7611add15c63b38570a2f31d8c8d6515b8eca46ca178c2f124b544be2e691e4a24b1d848f848a78ece229a88fc05523c1411e020919a9ca301048bc45e58b9a179253bc0fd249528b638f921a93ff08fc823490b87a6456a47fc693223d23e6244926091ef171c92f48f1832229da477c767225d23a602589fe859f015416748e7849e28b2472c7631ca1156e394855a91c31d9490f48df82ca0db246ec76b23dd234e1e891b4919f1d8c90243818ece0e022ecc5c50bb104c601d81308bdf171c2f741f1807a07c20f9c03d03e507be01e81ee880700fc2014401807e1002202c03f080902e601c80b8816b00e405a40b7807202da0a0c04b028104fe025813e8287012c0a1413d809604f209ac03b0269034e02480d281af012406b40d58092035206dc04901b5036602480d88433013410c4217809a085a09cc03b0271101e01f840683eb00f40fa421b809a086a09bc03b026d04ce01d8132919b1d9c8924421809e1082211c04f0845107e027841e884b013c21247878ec61e1a2f8c5c70be122ee47f88ba8f8b242c3e248c39216230a3d7c8dd0f5d21ae46e886a9033237440c480f91ba203a3e7c8dd0f9d22de46e88ce9067237441947d791ba1f5a43ac8dd10e91eb647487ac90e723a4466486991d221a240bc8e9102d1fb647487ec8fc323a43f0486591d221ca0eac86503a9210e4328842907b219441e482590ca2092449c8b7112521fe45b887e8ff722dc3fd48d191be46e2437c8f111dd20e6478883890c7218c43748ab90c6234a44ec86311392236431888c90ef218c43b486791562342430c8ab10c120d64558834903722ac40d4811915620423d5c8f90f55216647c8866902723e442c47f791f21fda3d4c8f70f51201e47b88128dd7239c37547c791ca1baa3e2c8e10dd5075640381d480db1f1c03647bf8f8a01b23dec7bf00d91ec63de806c802f1ec400b47af8f5e005a3d6c7ad002d1eae3d58016a29b0f5434c876302ee09848a6485790ae219448a91c6a40f1d8c903437d8ece0df21c2c76707090dfe3b3837e87071d9c1c147718ec21dc23bbc7610eed15b63b2856c8ad31d942b4456b8eca15aa2b7c7650add176e2e285da8bbb17142ee524580ae491292bc05724ad45063419140909f1dac427480b8ed6202a402c5cf1009391e3408e4689e71da4279523984c648e2169c24305a546a612091a8a35701548d540c38216030a8f6c5cd23d917de02b85f6a3a7099c8e951c18d5e4702937c697239946763b6919ca243015c89044c380ae130a8c9c2412325465e1239196a30f04348c3422180aa0882111c0550445089602a822484530154114443180ae10c221ac057086910be02b842e885b015c216443380ae10ca3cbc76b0f2d089e02a8226840b010c102439f8eda0e7a064c0410191031602080c483c7174c0f143f98ba20fe2074c05101d1182e2e7860a8297014c0a540c78082031a065c0410195179e2e685e68c13173c30446078b9e181a302c5cf0c09180e2e786028407010c101420b8086082a103c043040d08260218208882b011420a43978eda0e5a1ccc76d07310e6e3b6839a873b1db41ce51398ec244e22f4c5cd0bd11dfe3b4877ea14f010c853475f8cfa1d7a45ec683117947ae02a91eaa31f01148c747a98f52005a936c0a50cdd0fd621885d107ea1c02935c70102564992934c66704e609c438085078a0e142401a5267a0ee443c2c79110a4cb199c33280ab239d498e018802908ed4986259859d09e9497e34885f0a4b7098c083810d05ba45bc1575257896249161f9842ea4831bbc3aa523d80a2015416e52258b9a) (ReplayFast.packedGroup 6 0x3d842f5805f00ba1cd430f88b7113651842ff814a8a77016c0268f3d27d23d2c0278f5b0a6617f47b091a51e6a46047af87350a7546060268f3d1a5234ac0278f5b0a66180409189a2912f1a248a44533809a3cf40278f5b1a5634a444b8225005e077c29991810295268e0b393a4912f013479e916f1e6a013c7ad808b010e225c7af852b086200c40a54897809a3cf41228f4b048e3d8402d853f0e6a1d7429dc9a3064a3c2202dc04f1eb614dc0268f3d009e3d6c02d853b02ca059c8c08f4b1ebe17f439a8f6080b70c6c004805b0a7617fc78488970fbe04d229dd45f009a3cf40278f5b1a5634a429d45ff80b6017c0b181671e623d7c2ff8550a8c3013c7ad805b00be144c295854d1ebd517e0278f5b08a2113404485110a0214140a5453b829600c40918601086114ce299853b0e01517639a8a08a30302240439180a743091411245ff809a3cf40278f5b1a5634a42c6858f1eba113c25b93a10a6e130c2198031006617f42ff814b010e020411084f50d021b3416586c0a8b7075c1015459821645da9bec4f926f9515e10391a5049a1812304c6f322920fbc3045455862a09c41cb52998c164a6430154538bd209348a454518216044c251544f8e8a1c02970c11125c11b0636086b90cdd51360879162a89713e42b7540ba81623aaa12c3c51cbe51241219424a8931a7431586caa44b19f43199224a88f06e41ce54458b9e1cbca1e5443893e1442a20c67f287f0ef43bf543d8a021c02a1dc71b09f24ae2a1cd1df122649ba93ad27523dd50de95387828dab13e48d846d38daa194c36954358d0213b43654a2d8b8e28b28d8c77123624792a19c7150a861dc4a18d2870e6d50be943873aa85b230c47d4a3b8f8228eaa15c689056150a604d839aa84f243c4378736a84b044c17e5423a38e19241be54218c4a1a74365541f849a082a3e2c3010f89507622c8414a83747948ef89050eed5066209875ea82f183493852c18dfe4fd4960839ca27b1a3489e528f9222243c683886f0bb61ce40f2928ea82b1bcc19b541384021a2415654118a021592a07c8bb11d94abe95788f2a81b0eb454a540ba2461e0aa04c70b074e1dcaa03c1870b294bee34492faa80b18ec037808ca8070b1410b540181de07229a4c32503dd4646218842d23224d229ffc1650e9604960a58123824a048c38053c988da1abc9e453fd90ee1f6a9fdd3e70f614fe608c8134a7ef194c33084a289431284248866ea7eb0c54138839ca7e704c41b093f190961f929f7c43907d204cc9e38400a7db204443653eb81ea00e40ab81390fc61f3c9098007016d4fa60b2824506e54f9e3f4813c8bbf00e407c87b0892b177c24a84148a5317e42948430a7cb03d401c804b02321ef43ef93e3831e04ca9f0c11b030604ca9efc67d0c791fce43b87f2a7bb0fa420053db8f7e20d417453d9810e15929ebc45d08b6022c044875506e94f560408564a7a704f40098216a7a305a40e853cf88a610ca9e6c16b278a4f2e04281d0a7931a3498b53c790c61f9a9e2c16b0ac94f0e04481d0a78304248b153bf887e1f029dec6590cda0ab224ec48b093a19ba9ddc237007a012c0a99212a77312ec07453b7824e026c1c78180a76b1f843ea53b3824e1c029d8c11902654ebe38093ad83b6081a9d5c50b0e014ea61208220a74f04c400680b4a74b14ac0a553a38236062409953a1896e14dc216539f813603129cec8110fc94e6e04880d5016e4e663e587d2a72f077404385e704424e56039807b010e098c1378203062600d206bc09101ad4e4e091814aa723148c2164785a24645743c2538f8ece4e34468885312221e129c6c6df0dce4e2e8e39135a26a0df29c4c09d021a03129c3c249040d4e162399348a707092c1024d1181fa03cc688538181ce0f929bfc86f0e714df638a85430a354dee9018510a6f31b8c1be505b81e203bc82d5377812e03529bac0fd01e63c9a445c4471ca9219e433888aa6e715e43d353719c96376c2f68e5a99af0224045837499a7335c3078cd2a6d3020c9b4536f82ca0dd29b6d2870ee94dae0958034a6d302041ba536781120dd24b9c44d12e54d9638c91f9250a21bc487536383a607ba9b0c29904094d7e1d48a98a6bb4d741d183a514fd4d7659783af15790fd602b83f4a6b70b5408282fca6b30ecc53f53578e3a4c229aac789227e165a9a9c3b526a319e43bb534f84ce0e6a9a6c10901954d2e3ef87eaa6931a9c3375347847a46e29a2c10101954d0e34c91c691ff0ef4187877f0cb60e72441c4cf243223fc4418878a68308e4909533f8e061dd299ec39907361bcc3318796a677119c24353398e221e1a99bd269072d4cd634583bf0efd4cce38d8786a66319dc3bb532f8dc2191c2b4532d84020cea995c913120a1e243c3863f26531b5c3b853278d161dfa8bcc69922f14c960b8825507394c8e353872f0856180a990c1ed0e1a176a98fc30111c54c761d388eea637098c158531984c60b7a98bc2630cdd4c560f68328a62711ac34d84aea6230e3c380530fa2aa15b2986c4730cdd4c2e418884706cd4c263b888270f0d4c1e3258568a60b026401a53038cf21dc2453c177114d4a563859294a4eb19dc93a53018e164bfe89491d0a5fb0c3c1ce52fb8402179a97cc72f0c094bde2e3872111c54bd61878398a35b1a6c8d652f384e6)))) (q (q (ReplayFast.packedGroup 6 0x397223dc25f05de1ccc1df83c107421bbc32e86650b9a173c345860d0b8618f422e84590ef61b4414e82f3094611ec3cb83cf19062ec46428c1f189e517c5b848db9c0a380423f8cf088f717342e78c831762321460f8c8b189e2dc434883d508f5170e2e1808b2301187e1ac8bda8b871a2c33383c128e6173c2e682ef0e66117c31e8251055e094c041825f077e15e40628c77159e2ec460f809b02ee35e46b983251a5d097e1778733077e0f0432e86670b8617342e7868b0c3e132ca31825f249e116c9d286c328e618f4129824704a20abc11580ad09360314047809b01320b74a3e8d7715a22b4c55e8ac7159a2a543b3867308ce1a5413088db090935de6a681831aee35d46868a4b809a0aec525547d998a35c454c8ba302ee2ebaa3dc4bb085d51e6551860f154151de2eb8d9ea8eb054409f546f87ca070a9d2d24f04be1a2c1e082ef0e6619743bd86cd052e0be46d493a528d705b41bb53a58cba1734366829d1c2235346e193a51a0a0c940c78aa0a8cf013c0258d62a49f187c8c0845528d9460637d92890a2139763bd8e6084bf1a2c1e0861f28c60bbc39985cd0b9e097c72e512f8dde1bec2e785d10a7a33de25b842e8c3f0bbc39983c10b9a173c3458cf704be330430f8e5da2c6074404480870c7a1dec7308e5d0e6a384267bc2ef0e661a2c67b877b0cba17342e786cb0da20be47afc45f0c79351e569860f15a133de3bd93fe85df0f0434582ef0ef633dc927918128ce3d7c1e0868b19ee1dec9279181077e351c020946b1261351e3bd928928ce33dc92786ef28de1d64897863b1a8d4976327856e9a8f24cc6a3512f87821dec67b86ef0d16493c8c09467251251bca398d4d28ea49748978cc4a4bb265492e808ca8eb33dc31d9466a8e717342e9824d040d44be0c78183225e19742e685d30c761b44103829d1b860c94678512f8b9a174c31d86c7040e44bc24d80c5013635e41928d72a8e30934157546f8ea651b637d8510a8cf1a2c67b877b0dde19743ab8d7d28cd51ae4e4801b003206044f981771ae234bc0c78ce4a8d313e42b5546799ee1dec1e086ef2181493e3bd83c10d1601e430f924f1b51519617d86d0a49f1dec0429289249e3912944c579231d493e177877b078217342e98083040e1a2ca318dc300f2187c67b93ff1a9a493c54c8ad1064a175c70887531cc1493e04282ef0ef61a2c1e080790c3e518c9ff94611a9a33dc32e86650306362c94481b70992493aa31c07901060434089912e9ebf3d7c22f93fea8c3173c2e8852308614f6e15d93daa30333048c049278f9602d2491c923124e0232490c91f1242023267bccf715a9517e34a847aa7ff397472b858f1b514e9632e85cd0ba21b2c3668e61052e370c2eb8e4524b3124c79ec455082933de34583c1077e1dec67b4d7d85f2094c3664cf787421bbc32e85cd0b9e32546478bb7184a1c343b383031e7a33dc64e87971afa21442c38c7117c231f427c92f69afb0f3c47783e316ed33de5db85cf192a0e8438c869119ee0f3c8e3890d226623bc5bb82f30b9e325438c865d0cce173436686d108ba18f40418247049a0abc24d80c501320b749d24cf78b9e325432e86670b9a4ffc67b86cd0da2117431e824705b62f8492c8b7699ef0a741798b7707aa366c6be818519ed4ffe503865d0b9a173c30f81d10112021c31e86cd17c20a741e98cf71afa062469e4f3da5123cf464e53a598fa45345bb52898dde19747b0c1b90f2d3cf661285cf192a1c6463e914d16ee06e40db9238998301e403d81d093f701b44318406931f44cc1bf42ef990e263c3bd82ee84bf097c0b4807903a10bbe4fd829d05de3304345865d0b9e174c368810d0936031404c931904524a224fdc3c10dde3d841e0868b274a27ec79e53a593f2020c17d912e9e7b3cf466082ef13f2199c2e785d30d16517c9d293ff0dde1d5c1778cc1048e4a229d2c16d011a093c9d2545f8dde173c2e992410eb2094c9ffc2232513173c6428b7117b649661ea82151b9d4606377825f22c61d6279ec2ef07821a2c179865d0cce173415791a505b50bbe1e086670b9a174c3458f3d25120bbc10382f3055d3cf63c083bf07ca0a7479e868b0cba199c2e785d301ce0b7492c82249e7b46043c086ef0df6173c2e8842f0b1606fc2ab853c85df0f3c333868b1e7a0bbc9d2c24b055d4a263c083bf07c948ee08684f4a3030f043778f618112022c1b692889ebf1bbc22e923a9eb7092c1034f3d8dde1d643ab8cc107820e84041824d22c62b3c5d88cc51a9a0c0c0c1837f22d6215463b8c6b23be2392662cd951b1e0c946984cc1877e307a182c2f307c9097e30f93d084270bcc36641d584be084c0f4830503a90c1e09683070655263e1df8c1f159e3cf40bb877b0dde19742e785d30ba2263c662879707c616242c38bfd04522e246608435042a37524c7ccc50b9e16242c3898e9e7b321c377865d19161e643cb81b91b153cd6129836c8c3f020c0878109225d17fe04181d08a7722a4914837e8a6711ac2b6405b8096016c78b41238f86152a02fc6530cb60b7a02ec8751135016e6958d29009e01347ad8f3d0a6617f4300805b0eaa1d5c29593fe80b734a4695804d1e7a013c7ad85330c02048c02d89a31ebd016e29d85d500b6013479e93e91e9634a4695804f1eb614cc30081230bfa) (ReplayFast.packedGroup 6 0x516aa6bc4a701a9535615d80d2880700ec20154d38076056c2238402a9a30fa42f68420a8cb1a0ca3244c1820245da25ac0410212023216bc4b5098219ba166c2cd05ae19baa67c517027d27fe08d832502610a2611889fe85030a043218288997f072c65f854aa99b1efc4258360a99700f40aa804b08964d02a64c5b9298f1dec3d354c5846e0d141b054c3845a074c0f954c184a6092c2f354bf8a02155c28854bda69604caa5dc8752426001420f40a381460b3407454b98396468409954b7889a131c950515f8226457aa5ac03f0886484a73cc09701a523c64788e79030e3a12a3cd4790326061c67254b3855a0acc08580c4a963199c2e685d329420314041810b040e0ab2a57c4550a2152b628b8d6aa95702848e754a98ea21442a53cd870b1e3612a52cd391531528633394a0a947307c1e98bda9a7334e46d88dfb064e34da1dcc0ef1a45097e345825f0efe1e841dc54a18566463c15854958df60fec288545f8dfa0ce26a3c32302b204c25e4c14f15c3046409e49ff86860d824b0d45f1c86110472a485da92a25846e0485b864e4d8a406c15f02ae3522201d2130fc604ca1dcc25f04ee1dbc406840313fe216c42e94a115c205745e48d471be603eca5183b910261ffc0e454a38646352aa50c25f223d217612f885b0806447c406885b13fe2b8417c885ca8fb0ce48c754799af60614679485b84be199c345947910b60acc12482b090b751e4041885aa8f31734345825f101a199c37e85d328f25284085947ca943216c345825f101a173433386fd0ba651f2a4fc04300820acaa3ed47d056551e633386fd0b9a174ca4f485d84be27fc201880d04ee1dbc6a385cd0ba6388c6c4885d040e37041908a9890bb388c37e85cd0ba60c6c19b83b926c2217468187cf270f03d48fbc09301692f266a38e2295c3351c70649ff901a1a2c12f877f0cce1bf436282ad067251ca201c5cd0b9e100c57091f7101a1a2c12f877f179216c457086670dfa0ce48c782b30216458c6d3857913fd463e2e685d3270d2b862e6868b04be2f243bf85b10dfa203419c86670ba60ac41569473040e020c0438579273e074437e83391b2a365c6d38d711a62062c1919478880717442e6868b04be2f248c7880d0efe199c37e85d30116100c570949fa8fa0ab2570c45b08be022c04285b10b9a174c9e58da713fe4d8457049ff9b2e365433386fd05660cdc6c7939f064235c4698818b28f1100e5e4845b08a2117c21b808b0ba21734345825f231e1dfc2d8880d0cca1bf42e9847909460ce410393cb1b3e36846628d8f07d2369c13b89ff0bae07d49f68402a79702249e5549b81fe03c4691518f88ae52725e4c80d0d16097c2e685cf0ba61744a36949b293a022c8c782cf0ba21734a4e844d08b2022c04480850dfa173c2e9857503a20ce46ca8da51b4e36446d082071a721cd42f68bc8a93b15e420a518f8d16097c406946d2936199c37e85cd0ba6463c159824928fb0ce4103518f8dfa199c12f83970d162034a36949b0532042c24f8337273e463c044857503a251f2a4dc6670dfa17342e982b1055a127c8c783390116081aa4cc1771849523e0d582e29a73523c69c83211a65523e19183251b65203640693678b9e1734977c25326ce18f2406c68b0cce097c2e785d3231a20324a3c49b01892036345866704be1dfca47880d1b2e251c32e8d9125de1b2424d810d1b264e7c0628d71013234c468782dd0316525e15d8a94a5df1a2c12f89470cba1bf4a4b480d928e1a2c12f865d0dfa203497794978d9e0a64a3154798b9a173ca3c8aa4a92b08e41198daca8bf11242228e3e9bc3074c6f052ef893604349cf8d47223f447c0c881871a5d447e69c81831af5351e2e685cf1a8e2b52406c9470d16199c12f877f04ee1dbc711880d0d92126c08682ad273e11ec6c4831b1a96062c08d815725de517a406c25f1c46251c345877f0cce1e8c32e85cf0ba609dc3b786cf049e0a6417d911f1b82377411681d3101a061c6c4885b8af24e7a406cacf290a05b41bb831b03de203442d83b8928f1a2c12f86670df60acc125894729230dd40b68510928f174c345825f0cce0acc12585cf0efe523c15882f3044611ec18d86c90f4615e48c7843708ae251c6cb8da719ce34c46d18d911b4a00e40ca80f9009a08cc0ad8ae395c61ef24a3d47f29222c149d2803b02ae04e43f187df128e524e07a80fd19fd251e2e685cf128e2c2c4a18b090c2a484a4a3c9471622252c3099212928f183c30c89470f792c161778b04a923521456753a78fbe4e9a571c7df02712b862e685cf1b2e369c6738d311b46367c0ca847f15c62b843078adea91f05a42dc81d1021e0424158548d807600fc6a0547fa8fe33cc0c78d38a8ff0644a3f548b804201c406254898fc604d2a43c24f06e9521672a858f1cb5520e02680491a25520604c80e8a31b4634112547f83263382a31c33d06dd371e6e38df3045e37726e3c23d0466371aa2fd45f1c4551862289460a8bf06441dc53a59a92163c6a2524f9b3e060c6c051819b46060c6c24d2d9a86145c6964f5b8112022c1bb4dcd827e37342a54e5d99a2034a6bbd3e70ff935ce1ac8aaa84bf15d412f45c38b9a173c129863d01120dda23dc5cd0ba63d6a177c5cd0b9e2c0c3078b0084bf11ec12f82ef0b9a173c6418c850c1e)) (q (ReplayFast.packedGroup 6 0x580623188d0abff1a6c46855fd80aa015c30555fb8cda0aba40cc21710321fba3fbc7f702f528a60188033145157e633a85d88f5f1ebc3f755f7a6d20312afac09b030157ce9d9818090c321843f855c584c65714ae191a9055957c630692faab570c4413295aaabdf196433682b2abdb010c02082aaa63f1c5c98f55eb8e5e2012af4c0b30cf60a12af3c08701020bf2af2cfa7204e062476955e38cf62342af0c24f05f90fc61f88476a01b062c80655df84ce0c3c1dd839ca58b0eec96255dd88d615baaedc19103263a3aaecc4670add575ea6f80c4abab06440c98e82aba752cc04d82b2aba3042c06555cf8e4e1812ae6c3dd2b61572e30681e50bcd572602b84290069571e086953cab8b0ac4a7a82d8ab870ac4a7a9318ab830dd419d55bf8bd2514c10155bd85e64702addc26d07ba0e7aadcd1cd252f13e494b890cab6f026c06455b58d061b427e0c69d0d9e3f0440252bd84ca4af2ad9c60d06aa1ce2ad8c26d233956be33887090bb556b6a318336ab5707e40f155a98d06569e13382acab4b19fc3bf55a38ce617140f68257075e235440e9130ab43183c4505079a0f20f12acfc2630d0619baacec4530859566e0158265296550a605983af1d7d4a9e064809d2851271695391c689e313c44e25599a812488498e559786b21c5c39c54dd82ae5372a02c63928094e162e79384a66f1db499b519b88ce466aa5cc157297132de0ad8cb6a9cb10e4a7254bb809e52ea9f5c18f27d54fce0ac93f2a4d31db4934515b88ce456aac9c71d2b2555c62259570a98b0544a62553b8e2254eaa6ac09729a952c632a94b0a7cb05449f2540182ba50029cbc65b272d4e36322938cab230c24ac8558f8d4a563aab5c44b2ad5559e0ac9566a2e3014c8b849ff82b227faa92c0f32a49535e07994d6a9a31114a6846a7889a1a9aa67c155299d216e116885a83ab17140ea4d7d8d0635f29f1c15727c54e6e076939aa7bb10f49ee539582aa4fe29a4c2372691076e0ed9394a6bf0e8c9af535987624d62942c7132509545e1269516aae70934ab9449588ba125225cc453097154e62389538a9e70404a7954db88b2536aa89c2472a254d8e1169362a9431954a505387830a4e1a516c693145914a622f8528a84319f4a1040d781da035a9b0c24926c1416e079905aa6eb03fc9ba48f78e3223da474c14f11d10b3e12182ce91bb1a7c46e48d38ece234a72ec0f105d6397441644c18132130202dc04900b552060809480a54311349505257889e495a279c65709e546a60eb91a88bef11342fb51938086464aacac6af01ce0b8aac9c3d310ae46daac8c25b07a60df2ac7c72b2531555e1899556ab1b063c7d6531b85e64c6aac5d229120e1dd2ac4c1770ad9561e1e0877eab0b13dc2b455838f424cd2ac0d233070555fe2b6957da2aa471aabdc63f0c864e2a620c24f18814fb61248202a4db04340654407888a175c062917708f209dc20393ed24d922de45b889aaaf3113c25b8432aa2f1164a8b405d80ba152aabbc04b02aa1f02abad149040949b611985d703a607c2051c10501d2028c93655738bc6081aab8c23f2adf05843e0556d8d061b3aab5c1610e6a1542434c03f10d21f040058400aad3042ca9e5567864a04e2ab2c11103a1558e086849b273d558632986630559557e0889162a2bf09448af40a78152029c337555da9c21c02aadc0a908ed12e62fa84b9085d55668f68224aaaf0c4401a539187de4e42aaac03304094ea60eb93a8897f12fcaa9c10709e95546350846d0d0219ba240c67708ce12028b8c16322e1553e396880aa59f1db4967554d8d5a0f8c3cb554b86220c4c239554988c61202aa3d29506024bb2aa2c6f10eb1550e227842ea28f4ddc08e9146a7ab003409e42e1810a4f5216cc2e10cc60b62aa0d1cf07de1c0418a80348bbb240c68385dcaa7f0e941bf553d813645daa9dc703286d54e605f82690155242e130890aaa6f1a7430155358d3a1b3a570c11915c14ec60a793b0856b1f0415a4bc18e6a0c945e0553384ee08229d9c129276554be048952eaa6317040e8513b8d0e44ea2ffc0870bfd54be07680b6aa5b0a4c337552b893a0312a94c03f0882484aa93c4510119549604b94d6aa47061401c80fd29d70544a755521889e12ec2164cb7826632dc2a64947821a251a15ac7d501a90aae155865b0569547e0278402a6f700a4011801b005e4dea91dc49b247554763f98422aa370c6c09a5147a28e04f225ac16b096954661898338aa2f178c31e55158bd60892a89c5fd044954460b68374aa1f114c21848978406225c103550d893e03126bbcd770391542e08480c4aa1304c48d0d1a10391541e0849176aa0b125c27a5503812602daa80c253011953fe0a9823f027a0d961b294bd90961fc2570c14f297a2b82a7ec09101da0352a7dc63329f319f4366484f8f3a213aa7bc7ff039d53d604c8101018953ce1ee94809ca3026c72853bf809e4efaa78c01b00460232a77c1db063153b600c802101194e9e3e593a6a7e34fc409c541181020214a0854eb80964852a74c3f108294e4622d84b72721539e39487270861539602783e92525538e129863c8d4f0fbc4b9842d0d4e18129f0c15727c153860948180a9bf027404f866ea9bb00ec0e787ff10021f7c3e080090265536e2f18414a9b30b14069545b8482) (q (ReplayFast.packedGroup 6 0x14549478c7b085631a42a1890b0e6e5b149c582f316dd10ae35087690e5e5114991842b0c160c44aa5862f2d260882485c30907a6243c40886eb0e2e21bc13b85790aea05e4ad98c790ece17144718c4d159a31dc33996af18b61a8428a89130f6e150c39b85952d8a061c179890b16dd4a3e4fb89f31222489c38b95a10c1e2dbc947954b2b3d1456437883f0e2e0d3c1a6873b0e724a1428a820d0c1a31ec97c8c6882f30f4c38b830902f21c1c54c96b9175d05e61e9871706124e340bc890f10de2b345d78c7918ee565c30c96b6a71b20441e9871706124e340bcd6b9158e243489991d7121e21bc41f883907a61c5c18491ef2d72479cabf8a9909fa13fc0bc538d959a4e345d74811ada62044b6083ad14fe5b4c40883a7075a24343d983d30e2e2a64b6196d7a58e2b42b61c703227a5b0c56356d584ca0882ad9d2fb2b665aeab69cad718fe0c2438b83d32d7149761f7841483e344cc8eb925c82f305e40f856d18fc24ec2b67c3591771523e0d6948e84271a0c3518212ad9b1a8c36656cb8d421322b63c0e703855abe488887d22a6133c48987b7121a44ccb57859703260dfab62c60d0e6a5b1cab64211a9ea1a8c36782dd021a45bc06285cf29bd07c638b96c506b2565c1a7834d0e76055409f82330fe21fac3ef8133065a00f410881f0ac4f1a74b1356c98d3a18948a484930d9d5b1e2658590a61b1a849864dcd82aa3732b62c04d00960d4aa9fc1772a7d55ce0eb9572ac0319dcb0056c38cee4c22b60c3ab10215afe3b3869904c22342b5ec7072b2d5ade48691332d06243c437883f10720f4c38b830906b21c1c1d296b706560d341a7938b0652150c47481f10fe15aee100833e84231c5c1a6834f0e7608440aa87aead7305dc8a7957ea71b1a141e9871706120d6438383a5271a20e443783292b96565ab5bc3d30e2e0c241ac8707074a1cec437938cad271da4b49562f8d2e5a54b1796b7122158beb179694aaff0e14324864f2afd5ade37295e2ad6b1834ac3c7050ce6176a972c68b2b0d1bae1d083d310221bac917890d22664b94b58d6b115ad5abe26796ae83e3074c0f856afad5e454ab59c44b0f815ac60bb8c7ead5b098c35182f305b55aae914891510aa477c27c91c70c8e15ba4c7c5f70a21204638b8703236d1bae37586db07421c5cb56881107820f4c53f898f0c92191c2b88b3a931f0f4c8e3890d22664b940bb8b3a90231bac383898e8dd70e841e983090e2e4e34437883f10724e2c1bc96ab06360d64acb832b06521bac39d834f069a08cc08c814f03a6150c1e18277102204fab55c3a107a61c5c18496ad131e0f0453f8b3b02ee5aaa4c7c3a107a60c245d7922f153224340bb898ead5f06142cb48118fe207c640d881104324a140f856ad87425a9eb539590ad57453c1bf46eb87421c5c1e983090dd64e34437883f10720d64acb832b0e760d3c08c814f089614546e656a982ee5762b53d229122a48bab52c649238d5a5634b91c6a36f0c241e9957b0ee646dcb4a56a384c60b72b50d4f505b95a7e145829b0cdd5a7634e8606ad37489c450490b8d32242aa15c26728555a6613382fcad2f1e443d35695aaf627128dbc8fb0c9245748db56938d5e4c5ab48c69d0e5e1894301568f86120e12b46c76d073a1bf4aa8568b8d061b32b2ec69d2cb95a2641c8328ad0f05f401a52ed8b8a4bb4963568580a601440e1568387525642b40c25b2b2559fe12595611af959f604180dd81ba49f2983c90111f6238c9049306acf7215c1c2567985b2091c93e567782ca052ab2ec67d2cb959d622e84f4ace7098ca09567182ee497692e8384ac6748bcb19890f0c8a238ab37c3bd233a196ca1f55e38ece096c23195e2acdb091c113566b91ca45548e65669814e0602b19c7650f06243cb19890c9df7590c77d566783063f4a9c5c3d50d3209849c556658d321e0ab31c6992b71598647188a30ad1597e06682e2acbb189436648d58d36118c46a55ff88d657fab2dcba10285596633182b0acaf132c25656558d3254eab29c67d2291594634182ae8817102c1fc564f8d2e1e0ab26c6830561227e1d5825b0cf2227ab25c6490705592633c9308ac8f2414978521fa43e1dd2b22c2610705562e1d3958aab8b0bccae25643a4da574436856418e5a1c02b1ec77b1df50cce19987009c433884b1e563f80860cf2b1ed6111dc958ee4829272ac731a2c8e986c50bcd0c3607382d886170c3418587a9101207bab1bc60d0e7958d608493d0ab87098c34182f32b8558ce47191d7260d335635084e10d9d1bae3b186ea99a7334c66a4b7f8d322dfab18cb07258e2c02b17d15523c94e36428962e8dd74e3437588e3245258be4879422a71b19349c6562da46615ba5bfc69716fd562eac588eeac571a8c905559f8d46567a2b8c1770ae1583eb07839eac530e4433756278c4a1b3ab12c4e12c4711b425156218d92128ab0fc791038558769b481d0abe7029caf9561b832a3a6ab0cd36927a15726ae49298ac2f0f7c93c47c58e2e1f12b0ac6a50c054c5e345825f262d1ebe3d7813ea0ff011402185e89f8f01c401a4eef9dde41fc0c78fc6a28b19f436791450bcd584e37b86fb2aa15846a6f80c8ac1f099c1e6560d8c9a1b9c1be560b873e0e6c18783ccac1309b41ee839aac0f0c3cadd56058e4e180ab01c6f30eb5) (ReplayFast.packedGroup 6 0x66e27086a1241d065e13692d281631c0c0528c290eda02c418788cd18ae065c64c819b168e0ed4a228c7524ea32020cdcc57061e1db4aef81711902511463a84f92bb2477cb1d4197919a02c40528c290bd6065c5a383bb2bbe1a0c13395d303ca08048b78c932d42183cad78b7b1172230cad04197919a315c33b85670b1a029461480b1061e1c0c50a8a111426283c38b83b501661dcc4818901120a341c43e8821244e21bc3fd841b18ce139c35088c116f60974649860f2b5e07acafc83ff1902119c242819b0ac603f441a819683371c5c1ae873d02be056c0cd425d84da02cc3b685cd0cfa58ac2308487090a0fec22085e9229207940fd860d050244c498680ff0c92097412c811709ba17bc44483e90f59106e38188cd18ae19dc1da87731206489c43e80b30ace118c24383fb10da324c33e88cd18ae1c0c33b83b50ee6240c43e80b308c6121426884cd090e0fec3b085c7235a489c41085670e2e106c649886d8c1e28b463a85538aa6459a41ac1712b75106e1fd86930baa17a48a481e50c1a0a042f785f1083608bc20282eb106a21b26fcc4f923c923362b985669183095cad088a1192618348a24899ab5e2264963456781620294614856706a22d1a2b3c0a5185202c42b38c570e661dbc3d387030e2e4c0c481922711822334351869d16f6326445095a10c1a49c464948cd99161c0c98189050f6e23ec904890110de240c33c86810e661dbc3d387611bf231d44668c669bf3150c2c892170e6d2336187876d288a32642e38c8108d615b48d681712b762dea460c90110de240c913868119160294614830f0eda1c5c3998e4709c21a8423686cb0c1a094439b853f0a8631d4a228c9911422decb1582f70b9a4ffc9e1863c8acf322c974890311f621f49048351168e48646338c8123de159a1a8d2c50372577a058c7030ede0294614876d0e2e1ccc1b7967117760c041d988c1079a099c05887a70eea240447d883910de482419583290e7215ec0f28e112aa244ec6338c81192611ac2eb856d21fe062424f8ede81632eec1d987030ae6315c33b8773120621f46408467119a31d41a880b1090a13442be8c66919b1c0c93a43518e2e59c43818bbb0ae6315c1d986770ee6240c43e890110de0c0441c832b065204bc64088cd060e20fc2c68a13141e37e4091822d1b9a0d426fcc7172ce21c0c5dd857318ae0ecc33b942f0ee5233638188cd0e7a11242228480919b110c223848091832eec1d983012ce21ccc1b78703014a30a446688c1168e37e42b98c569bf3099c34183b31bf237ec3b0876d142a284423c86770ee6240c480883906520794ad494b30566566c64082f305f200a404c94df23562dec9868f4721620b04aff8c66919b1dbc39987a721ed230633c83b3060244e4481890110fa20e419481e503da15cc6498c57190219f42f480b307f64cea43fcc93227a315a2b3c58518e902960bc8ad9014a327c1d687030eea23ec8ae89b316f6482418496c5119a0dfc12d83cf168e48e40738c6708563202052c17915b202945a383a904b615e46408c5702ee233442a91df0acd10ae0bb8532814b05e456c80a510aa477c2bc8c810ace315a052c42b0d16097c0bc876915b20c241bc873313662dec2bc8c8102ee0dfc1e7887f06de59c4acf95c524721dec05280e7205e498c0c0487f8d160f04ae2442b8d16097c0bc857519161da450a8a1115b20c243b387170e660e841d285791776315c640851502ee324c2e287050ce621fc5bd826111a6214c42892272bfe238cad08c6709f232642158c7490ff315c3398a1514221a8c13182f32b3e5a8415682b1257a45bc0f280ad0422537c30685fb2406176c38088c12a9621fc8a98c66ad8b05dc6404885910a4e1ab50c6a304c60bccb5082b0ac5f1a04b1756c38232100ab60c46711a15afe8e2945b0c0959fe17c967eac571db4b1554d581e25352a00c1872801589e33e9626ad2b1c6cb4a56258d02589298bc769262d4c8633a9320ad771e6cad256b98b7e51329fdc04d27f5551e3859546aa83015caa051e18c1e478494248bf8cea4c840f688bead6f1a0436656b58c4a49c2b57c83910de0ca4ae5873cad0717a431e567186b22eeab19c45b09e958563959614ac5f13b4368464d914622a447192290c9a0e0aad9c9b3169d565e1d38a98a55b1cac9569614ab0f475c470451f809e012c28f507f8d0a41faabfc07d008601ec1ba833ea85b03e42a7540f810213d29c6d2c7285a568297cc359169d26ce18489b2a51f09841be51e1a81e561a0bcc179245d204644c87708dd70bccab64179902205e438b83d3121a44cc8eb85790dd629fc5638acd23de58bc565890b8b0a2b22375c3d306125a0cb5c8b3a8a2b1a2c3bf820125f64b5cb5d86c526d2504c15582692a1905e613b86eb102215e434585750efe05e4486913323ae244491383d30612145436d8705121659c48f38ac6921731e497d860d0c4a1b1463d967311422dba2b3c17723c1145628a87170dd6243c437881104ee15e4345857502f256cc3b4890d2266244468383d306121d9cb5c96332afe2b1c56886e50ace19ccb5f8a9504c60bcc15682b103ca5ad410845158e2e1bac487886f102209dc2bc857502f256cc12f876912261edc1e983090ece2b344f989f7189a31dc63c85c50ce6238cb578c5b0d42))))) (q (q (q (ReplayFast.packedGroup 6 0x1e47e35715848e088a3c5c78b1a615c4e03e807905f95c4611b823b1b5d34f66da8dfd064a34f2b87c6ef0eb61b0c3ac570d847603ec17641fd8086199c32a82b103fa0434046570b892e1052b84c5cf0ba214ac21857079b5a175c6e957058a7e14428f4c6fb0b9a17448f48f5b02da1444b81c573082951dea3b8d8e9023199c32a82af05e60be48f545d990221762b80c303074e0ca2b7fc1ed168d5bf66e18df504f63412b7dcdc31c220c946a656f9848e47aab7bc6ef0df61bf437a81a5033e49aab7ac5cd0ba60a5cb79c249040922166cf8cfb1b0203d40ab8884ade300349f154ab824252aab2bc6a32cad5bbe22e9134ad9b0bdcb6656ed8cb6198c36656eb81ea055c0c781c8add3119c2358c48adcf043caf04cd988b63362b07d60f07315b9602080431f2a3b040c7904cadc70ec41da8922adc3155c3aa44278aae1ca42808165297e14f4a4e84270bed4b2e27c92caadbf18e431d808cadbb2cbc0598abc91af1a8402b805108da235ab6dc50f2b7d5b6677c904103123f42b69c69710d95b1623595b8ad5718acb0256578d060bcc91c86d1019a595ab50c3591db15a6e06280cb0d06537aa93c0572a4d54fe181953eacbf0834b2f42c78d2a0b1ab44c3ab04b65a1e1ea96718d321ed2b1dc36f21f958e620683f8abff19e41da8772abf3063c77041f189f25aac0f88385121a5a92aeec4f92bb9576631285e6ab83113c21855af8dba1dca8dec71f23794b560bb92d4a3c7171433891e30ef1567647d8776909b21341c151358b9e173431e47b58f6a567436e9134ab3b471c36b87b4a8471c74a114967875619e412d8855120a05dc3b986dd07051816305860507e65672163c3d1136608544b382c6ab5b093410255a9862a09c41cf559ba9be030aabec33d0672092c96d51bd8d2646f2a84c6772529540604d8034a59b4b342b654cd83da44c28d9c6e90dc20f5442b91b2a85f010c19d53d380fa010c03d95c08683146c908842106821fcc09e53c38f3e202a9d7d2210ef146d638a91b4a6ff1a7494c51ad8b8a46b298dc68326354de60ec8274a68f1e9c368533b851e5162995c3ad15b14ba636586cd022613d2969d0e90bae4282058c0b117c94ac620b9614a55f0f541eb8bcaa50b0a1c07b8282a50748249585155a2aa593a8d6c67523592d7634b869916b92cb61d48b2ca36f05dc8e84b63875646da5abcb5707a62d8a925c7890f0e19249bc522d84c257fa90bc6832ac21b42907c71d17c1478633891b0a2b7055ca8451458e3a46da87fc5950b22057407e94cc9e6f1a04b154ec5aafa239245fc46b117d3a6e34f87250bc9382622884309bc31ca43ad48f58cee1b8436b924b23cd23368e4932b0f0e477c37091e6918722bc45691d72246479c37087868bcb19f431994fb24461794365922d0ead230622e9500917f1a5cadc487b8cf602cc8ad486d8e221e0a41ec4cb05ca1b4241dc50f27ed20de015802f030120d636786d30cfe1e9a3fdc24303ba0b2c11045ef845a37822b3c7ed102e4f4a28ac09101a5120e14e956887ff115c0228051020a310215ed2850c1e4aba108c6810d9e1b3427687a6816332040588c9f014a30a41088bbb077a0af41aa92d8857b0ffc649821117761ccc0588c9f014a30a41de92d9077a0c3c34285752b5a07fc1ba816d0af2145415e81fb065a315c56c8b4701662854508848302fe480c288840d2d0d120e8a581ff11e2120c96d92d889073a6c0c58e7a857b0c3c1968c57168e19ec56c80b3191657345bd825705790cb606495b704e60e7215eced926d253049e883752bc2518c758816d1da24ea47728ec70b1e0af48cd42118162327c2bc80b1193e08442ba8c8a8423315c399831b06de1c1c1ac830107fe324c0588c9f0e2e084463a854309a2171c7048c990a1e1894945421198ae119c56c873306360dbc1ac83010162327c1ff8c930d0a0294614876d1426283c38b8567168e4cd41df82672c7207942f7832d0ff60ac4a7a88350422120c5bd93a910f657ac41f8c99042a0d3485582bf1e6d20d638383590e2e183431286b10e7232648b782dd11e65a6c5bd4483a2920fec24184cb099e1b3c3508c668ff70bcc14c86c516f64ea4af58ec50c5f085464c432d88ce1c1c0c68195065a20dc904856c8bdf0794233870706b20c0438b8329107620dc41e887d241223d439d96bd0a92151c306914907f63eb42f781890ad917be76c84830532135c9a390ca8acf315c383835906022b640528c29075e02cc2b381e5065220ec43e8821243244c41408c6704ae0b948e08b7a8acf315c33d8ad901661c1c1ac80b1193e0ffc64986850e2e47142f4860d07f64cec9bf887a87ff1d9456c80b1193e029461487170b8a1c141ff967117760c042ba8c8b0ace2d1c1d781ed08360ca4306860f107620dc64c887d0f8a13e463a932318ce48642bc8c568acf1c142ea85c50eda4cd412f857918ae13340f291a523c232642688c750a0257ac397862f275d13463b291ef09f24a32266c26704be0efc33f876d23a652cc15984858d6e537a20dc3af117d0ffe0588c9f014a30a41de914b0162327c2ba8c8b014a30a41de857918ae0c3c382876d0e2e079496c835523c23264a228c7523de150c941435d84964b6212ec6812b761bf491a962a816302c456c41eba2720ec40f696891201) (ReplayFast.packedGroup 6 0x2d3632e866705b6177471a4a718c1a02ec37780b10f4a1d5a51ec1d516f51f663ec82e88c231a54308825f01761bbc37e85cd0ba622ee05887570e4356b419d46958f4202c2317c1bb025518462e9825f0b9a082430885bb1b6918460ea861107ba2dea308c1b104be0f0a2eec5cf0ba60fb61238224836307541f681b11c2916ee5dd96ff192506c605d86fd067206c228cc7fd039106c60d88bba86af184470d41b18176173c0d88dcb22de34e20d8c0bb1bf60d5c1a38d5d036206940dd8d7b1b2e34640778e7919a21ff488f81c887db0fb4254825f17762d1c1d78ad889532eec64f83b315b10fb605d945e83ab173c2e982b7045207541f293671b9d075615b86670dfa12a41cf83ed0b9e174c11480bb0dde285450880b10c5e35d456c85191b22043c0d48d13012e0754af396df03a21d5c2df875a8a33060c69a44a9942a2844b9943ed856e173c9b384a883ab173c64c87210d2a283c50985cd1926174c15b82291aea337405d8dc904be577c2ee8c9f1776240c48089070e120c040ea8357244e20fc1a992f723ea047428c83ed0f5d12a62e78c990e421a5405885cd1926174c15b82291b9e16ec1c583a119ba02ec37788bb0952097caef85dd193e2eec48189010e120c04913883f06a64bdc45091f50a32183463a88c58aae1d6a254c5cf19321c8434a80b10b9a324c15b85d30452337432e8655168e095c3d08c9f0ef2478c4818829244e0b2445091f50c1a12a43678c6709c232042338c56917702c42e78c990b9a324c2e980bb0dde1bf43ab860d1142231445d87b30bba2d1cad6932106762eea2eec5cd1926097caef8c9f15b22eec33892948b77199c37e85d30ba20e740bf817d142a284401a40bb969a19742e685d10b7602ec51e94352e8a17740448414947b167c05dc0bb0b7628f49444a6182d20db404193d0947b02ec2dd8b4d0dde0224045845706ea1e843aa48e7ae8239223e1d7071b4102ee05d8c9e8bbb197432a9241290e1b32108c7510f4d02ee2dd850f0b762d3405d8e612482334c10896e706e902ee51e8a69169a177442e85bb008a19742e686550b9e17443d387330f8611342fb8415094a11e427086cf11ce222c530849f14e236ec6eb8cff1b46351402680f5031e057c9f58b0f03da02ea538ca771b1e364401e804d1a62339c0ad942c94c317342e8841508f236fc6ed8e531b4a00f402680fd101a153a445c88b08961124729488b9116396a3e1c7c30b9e32623e1ca69169a4dc4538843d009e1e9c3998a3d14d22d342ee885d0b76197432a92590d9e5d04ba3808923465c1c0af858f01fa154453087c2ae8f01142e685d1082a239c23c8a772e0d49662e685d124b15d0672a85ed1bad5cf60b491a2ae0f36442f68da694e32d343d38733147a16ec02285cd0ba229c420a84790926197432a86cf1c92239c53b8da094e316ec535c40f0af528f62dd8a69169a1bbc37d85cd0b9e174403b807500a6015c5358a71082a19c43848e4f27ae14f446b8a4d147a1b5452b4e4f9c9e39822eec24b0ba61734102825f03ca16ec1fd9747193e19c438485dd258d51b6222844b1c814f5e0b6875106e929a62e785d3274116ee53486fb169a5d0428887510b76531a534d7412e7a2d34377865d0b9a19542e785d30d961b349eb824f02265bd4112946d02da29a4b838c990bda5d245089526ae9338f42eb8db8ae8f173464957438f4a02c2ba0d74128d916ee0b6865d0caa1d442dd94870d9d5d065a6865d0caa5d04ba1845b0d955d160b6865d0caa1574a4386cd0b761b3aba1c16d2e7a2d3432e86550b9e174c2e897410d961b343bf824f0226521c11294f129da01bc01a952714e2393e6ef85ed1c9d5d060b686fd0ea20dbcb9fc37504960cf2b9ecb4d0cba1bf432a8e6128da1d440b6836f06ea521c12586cf0b761e9c3bd833cae775cccadd57398052251a0fec6550cce527c32e808d05f655b40fe82acae6f1bbc860836eae6b398472285d71b8551dea3b8da6ae6705f40bf91ce816302c464e53678c5e2dea995cc292656327a71cc6fb13012d369b386391c722d32b8cc6670dfa511c1f24e398df617342e89703130118be3178be48b3b16743684b4d99162d349b3874f0ea6173c2e98253044a5c6432e866705b61b1c71c5719969a173c2e98253044a197433397190d8e070416e5719a6ce1d3c3a981ad27fd38e6a4793fe969b322c9b3874f0ea6173c2e98253044a5b9c1b68e3916f62d349ff8ddf05721b1c6fa540598520f445f24e39a6ce1d3c71c93670e9e1d4c12983e519165b9c1b69405033e4f44aef9718a80b4d9c3a986fb0a224d9c3a785cd0ea64ffc22e85d128095b9e37d85cd0ba202240b493ff0a2250162498414969b4d9c3a7865d0caa2d34368917b82224f425a6d36706d61d3c32a96e7021e097c50a940496671d3c12986ef22f65c7a562cac5169a2a441d68b32958b5ccc62383b515895cce1d58c9eae63042cb97d4ed22ed5cb622f97268f171e2cb95c18f030a34bab94c2532ddd5c9e128913499a717342e78cd2ae4b17342e996f2ae4736ec674847f1b6d084632e85cd0ba2022c127821108295c6e2e685cf04a65c6ab90d44308295c7e32e86550d9e1d3c368571d99e6386423f8e1cae37116431e57198cba1954b7381110da15c5e6738d9304f6363a7e3c5d30ba2)) (q (ReplayFast.packedGroup 6 0x38ac6da82bb1a3e01446f38885008202643178034910b379c51e8a691ba608b46f5822f009a188401d8cfb11be22126f3c22d1bd629a46e9803b009a0fd48b988cb045e28f46cf81570c4233747158db5057606d468f4db58c42386a66ec22f009a0ae470d4a3d947a05a42d681d0947b08b46f58a691ba60fd48b988cb0f9604240818cfb1a3e237c04880b5031206846c048df8b9a174c13b827b270636da116c22d1b3e043c0b485778b420742116ccdd1a3e15dc67d809107ea45cc5348dd3119601343108e3f0f9600ec0ab8a3d031e36dca97822d0f8220043ea80d5099e072a2bbccdd1a3e093c1fa917314d2374c465804d0c4200ec32e86670b9a174c9b0810b1b6e08b446f829d09060bf46c082b705c6025c2bb8d9f02ae1f043ea80d28aef05a40e8934d07ba15dc1e448df8ba617349b08db7049e29a46e983f522e61f7c37e8e19067a0c9c42d827728b2026c6c0811b031604c40a788df1ac133761fa917314d2374c46587df00a236d46db8cdd1b3e055c6f380410132473c08b8b4d1c320c9c0c881309bcf00ec5348dd307ea45cc4658db51b6e08b4310804d19ba367c0ab87c1100233ec0c7919e9b6b014412783f50f9617342e9804308f608149b08335063609dc67d8e19032a4e9c8fb814f1b0252ac6b04cdd849e0fd48b98a691ba6232c3108db7045a33749ad8e2b007606740d18d811ac2046c0a7834b27f533766e98db7045a074c0b4824f04ee491c0f748cb9c7e17342e980ff01e603e46f58d1f19f62d349b08cdd1c3236dc13b885a8c4310dc6fe43f594d200ec6e9804d1b6a35840a78de719ee1ef41fa8e3f01f2188467d43f59b6a358408c83f50fd6116c22788cb1c81188637e85cd0ba603fc07980fd1bd6347c6cf824f26c22d340b4917c87eb36d46b087eb02321bbc37e86f50b9e1884720912f07ea232ea678e3c8c43374c6da8d611bce1fac67b88cb0dde1bf437a85cf02da45ec72188e90a260fd471e85a30bda1594399862099ef173c2e884371bfa28548bd8e43087e33dc71e517b84a61d4cb774a15886e1bbc37e86f50b9e390421e912f142937f62e685cf1bfa38fa71ac0ed0a2937f622389611c821d4ca714db59b6a06fc7154db582ca374c1e78db50b760ae468f8deb020a37f405d824f056e0f3caf0836d258a4aba6fec84f290d36d66e9882f1b6a37ac1178dfd1c7e03fc1754dfd9c8a374c6da8deb045e013401d86c31c8636b471a87bd01f603c46fe4e3582ae367c2e0917a9b6b39141278dd3009a00ec3628db51c864f5c1198e4102b61ef470a86c91c7d385607e80f31bfb367c0d18d1e9bcf08bc1198deb1aba390a2d6c5ad1c89373e02682330f791a5668f86950a2a4ed409842179a82283c6e986fd0b9e0d5410b8807042a36dc19d8325154535d610b8d75068e379c6b04d759b9e35747218e450e6a35d26f3c1a5034638ac2dd8d1e9b9f39146ae83550dde2f84b5c875a9aeb5ae4720421786aa1bbc4038217068e35846ba84371b5a36d472197270eb21b1cb848e3f087638f26bace451aea367c1aa8807042e0d0c7158d411b6e0c9437e833b02b25234118804d0b9a173c5a78bb3176a0b5468f80ef242621241b386c51b97183c7214db59b5a1b147214dad886e51b421f8d7bae1238f26bac355100e085c422c3431c560d1c0d28d60900f1bf4b7a947c842f35040ac82311b6e074c1928217100e21141b04d5d8d8a391269ec2a30981337604c9458969b02640614a7188f6350418d818f02ae04c251ed6f52e4a386413b8193016928561fa8e3c91770b8c50782de8d2b1a546b081191a811a560d98d8102363502308c3d316b516ee2e785d3056e0b141148dd2895331e40f68b3a86af03bc07d8d1483ab091cb7741b18cba199c25440bb8c220d5c0d883cf16f6075405d44a980a2015417141d58cba199c2e7916f231e0b6a05dc1d506ae12a45f281b10cce173432a85cf0ba602ec1a186951b66372c8c685ba8d2b0d5c34a81d5078d02ee0ea835709521a5405d83c71bf51a563088b7b14221662308cbe503620f3c33386fd07a230a450a8a110c210d5e5f281b1079e02ec33386fd285e0d5c1e88c29142a1846b99839e86af2dec0d883cf0cba199c2e7835722de0b6c179972486af02ec37e833a83ab02ec37786fd0b9a174c12f86951176174c12f85cd041206c45f2869501761bbc05885bb0eae18346d88dc1068617746d641b197ca07545bd83570c2206c4b7a80bb0dfa0bcc509c33b0799283e2e785d3134b090c11245998b32015432e866707ba48fc2cc4357947a0d5c4d28d5d03620e840ea865d0cce17342e785d3192630a433887090612283c16e82250bba08ac6f98d27253e025c72e4a0f947a0d5c0e08b4c934b337451e86670cba48f437e80bb134a166637e973a86af283c3068d5d147a06c41d081d501761bbc32e85cd0caa324c0588a710ef21d6c64589050a7e1b3c3db84cb0b320f741ab4a0f8c221bf405d8cdd134a28f40d88a0f078d2696a1789a4941f02ec37e8d3d06750d5e05d85cd0b9e37f46f3823f02ba03ec64c8c93141e284c1ab4d5d8c22327a69ec6670cba48f437d86fd0b9e174c2e8916f05ba0b6c07181bb036a4daa68cc65d0caa1b3266ec31b0cce197451e8611036202ec2e78cdd05b645bc69e4cdd87ba0f1a669c38b078d) (q (ReplayFast.packedGroup 6 0x17342e884592e41153e2e780130bee36846d28d310b9a174467381951b2e200c20a84791b52368c25384471a62056c079803b009217342e788330d8a153c6c9822b047618f43a78d949067368c253844701e601246d38da30cba1954367854f2dea08e46c74803881e36a43f2c59f0c431dec2bd45d99b463694066865d0cca014c02b85b71aa213247318da08b774e6405a45b78dde1bec02980570a7916b61a5897886c7014498242db855e0f3215ec2bf1cb9085e22d85648027004c6a041f58ce217620f9c7050ce20af20f7c37b06962aa20ddc1bd0a7904de2e785d12b81004e0dd801305b6493c10b8cfb1b3e558c0f98deb01f604dc70081f502b206cc6b0811903de04d216dc5ad03e637ac0d68e2b042e33ec084865d0cce173c2e981d1010e058c1128d611ba60b6c6ec42178376004c0c4818f1b02367c0cf81370376004c0f981891b02063c6cf82171ba637ac700865d0cce38ac16d82b9045b0d0c5a842178cba199c2e785d3033e067416f822883e706ec00981371c02173c2e981f319f6063c10b8d9e83e704dc70085cf0ba607cc10bcd75134a374a0f9c1bb0026367c9278191090638620ddc1371c0208ec11b8deb100e36da009c1bb1c7e04dc70081590026358408c81f319f607d409887e303de203c2db41f5826e38042e685d306360c941918db71c320a8c10441f38026358408c81bb1c7e04dc70081590cba195407c81ef02620c6c1928db7100e51cc36741ef8232012c71f81371c02056401d85cf0ba21f743f187e9242610dc4b0843b1c7a10c42898141068e17746e94013837638fc09b8e0102b200ec37e85cf00a607d411688490fc638542dd8d1f00921ef48b986211b6e0cec19289ff0262360408b801303de07cc3178cfb04f637ac551821706c635746e5462f8ba6174402095008c4306ec71f8e15007607d409b8e0102b216ec68f80490f7a1f2c11687e300a619742e686550ba6174402188070c420c6c0988117001a046c01a8d81013633ec05a82772b5a1b3a310c137100e37ac0248e0102b200ec2e685d3234a08246e9827727b516ee0dd8e3f1c2a08b43f181f500a604dc7008159007617342e986211bd618bc6db80432956360408d813106360c8c8d29473041238646e98e4304ee0a8c6e78cfb0f9616ea317c22d0fc618846f581bb1c7e38540fa8053026e38040ac803b064a27fc0988d810012004ca5587bd008245cc67d827b03dd188609b8e01100e36dc4ff81af1b0108b60dd8e3f101e08b42dbc0ff01e6232c6f58d1f1ba60fd6121828985a247aa116c03b037638fc0fa81371c020564909804d1ba604dc70085cd045a46946db8325124908b637e85cf22de0cea0fac437088e10ec6bd8e40837704dc70081590dfa173c1168d81023607d418d833b0262201c3ee8deb19a206ec68f916f29aa374a0ddc22d1b02046c09b8e0102b207d418d81310fca212c37e833b07ea173c9f9916f1ba60a241a38e2b037635820fac22d1b02046c09b8e0102b216dc09887df0ffe07d46cf86211bd603ec0e441f5826e38040fa8d75141e374a0fac62f1b6e08b46c0811b026e38040ac85b702621f8c3e78deb03ea33ec13d85ba83eb07d434ac49b24d907d63178db7045a360408d81371c0205642db81310fca212c3f1880f07ea173c13b81f526c6374c55186950bba390a34ac1371c02056430783668c5f08b46c0811b026e38040ac85b702621f9442585cd100e46946f58dd3108a460a2ddc09301ee02d22dbc22d1b0204dc70083f502b200ec37786fb0dfa1bd42e685cf0ba6174419283231b6e38640218807040e51cc8538209234a0a8c6f5808b1c8609dc6e98cfb01ee01348fb87cd0f824efc6d68e3d28f649aa116c1371c0217342e9822d1b3e04442db831b064a36dc403820728e6021ca988d188b6f08b46cf956319f616dc09b8e0102b206dc68f819f1c5616ec34a45b781da2212116c22d01de18ba116c1371c02056411681c887eb08fc11d8a14845b04dc7008801100620cc1168db70b6e0c6c1fa45b7826e38044038deb0476056401d85cd0b9e174c2e89473041246941038e4304ee374c04593bf05ce38f415d842f0976347a1fac1371c021ffc3ef8159027108b63ff87df2acd04de2db8deb19ba367c07d8a3d02ae04dc11683f50fbe1f2c33386552ac633ec46f80b5274e003418d8a711b6e0abc1938e19079a1dec7224cdd845a04440b481d10b82391251ec137045a063cab18cfa910b067468f462f836e347a2dbc621045904de31783f51b0216dc67d818902361f7c09b462f87ea1f2c6c085b719f60624442862f1bd5221607b88df23ed18be3178d9f063605a493f462f9b0216dc67d822d07ea1f2c9c388df1bd618863648e448b6f360408d862f045a0fd43ef85b71b3e493c0ab8131063611ec6db88850c4208d411c8a159bd61b1c7214885845a22148bd8e431b5a33da442c10d00823904a368a15087a390c0b28e3d04a645fa317c04d0c5d16de116810d0b6e4f42310c22d1b02046c1fa87df1b3e493c0ab8131063618846f5824f0d8e1b24b9b46219b3e055c6c0803b01f61f043ea86211a3e39e415d862f94d2374a310c0410df61bf42e985d100a2026401a81bd025508b61fa917300761bec37e85d30ba218845348dd3009a232c1168deb045e28f46cf815719ba) (ReplayFast.packedGroup 6 0x5bd48c640b58456173c2e98e0d046208946ee40ad815a028407a801324b2222c05a854f29ba352a2a7c0a1031e352a05ac0a1016a153c0c78d368a9f004c92c80b5015a028407a80390dde1d6c1dc888b108a380c0278a3a816b02b405086ef0eb60ee40099259111602d46a480a101ea00e400985cd0ba21cd4643854f24a2013c6a140b5815a028407a80390dde1d6c1dc801324b2222c0c78845016a1cd44a58a3a816b02d472548458b9a174422684150ae62c12056c0a10772004c92c888b0b9e52149d280ad1c1608fc05a8e4b12e614dc9f28d68816b08fc050818f01ea00e42e685d3009e4efc3de87cd0fbe4f8c09c9567001a0c6c6df9533016902b6050801324b252149d2818f01ea00e41dc888b0b1e381411f80ad1066392402787bd0fbe4ec40d98d649067028400985cf12e614dc9f28d64815b02840c7801324b203d405685cf294e20cc72485f7098e237a419c11b2a3d1856b879134808f011c2e688330c1e185448c806c9067011c2e685cf14ca246c30c806c9007111c26c92490a951f3e89a873314ed17be07d80f519d9158e027804d1ba90ee60af815d1c150a2611591eb10b906c607e83b8834b00ec01e8d3282c7396ca568e4c814302840d580130362158c050828902c616e42e685d10f9e06c40508d0919be06240d08d0c82c716e492c850f1a12011437d85cd0ba24f2c20a9443034a346c2f7816302d2342c68b834515c117be32e865503a2043c36743ff823a3732144c0130362158c05082890a1e11643628d1507fe345c2e685d10c1a011432e8667100652740d28d1b05be5be468982b906862d640fa8b54834b16e40d2819f2dee20cc4bc4289835602862b181b10026343c05086c507fe496414443ff8e9e5c6a144c0130ac606c46878d311b2a05646d1803b0b9a17440508459082a11e43068d9301fe08ec14491350e9a1e846d28803088e339c42283ff1b1e51cc18d85dd1b2201343de87cb0fbe02e4006813487ff199c37e85cd0caa0794192833b055e2c840fa8b1e851336546d18d3102b2091c1268d911b1e3314144850f1b490a260268d9301fe34c401d853f088e200c42285ee814349646d38da3089234c44428ce701f229c4050815902b636541ff8da481430a246c783f51b2201346d38239007a01143de87df01424e8c6b840a187ea364402885d30ba20284a5580351aa2045c9fd834b036a366a490cd9b1b1e0fd46c881171a621bec33386fd1aa204ac1a5848327ce365c19e83970fba2024193885b02620ea45cb4289851249644038a708513369c92c8da30b9a174c125847b040a0c6c19a8d310a1e36940ad8289110b127ca7a42898076365c13b84490cce195467382b101f206549d38dcf051236422b1c1b10ac636a2422c5cd0ba609dcad697168ac706ac69441a38b9a174422c9702833b174c2e88051013200d437d86fd03460674095454f889a5c0a167c65d0caa5c9c36841b18026153c16785630026033402286ef0df61bf437a81a7034220cc42281b100e649aa419c6ef0df61bf437a8071021249aa0d8c6670dfa173c25285f7034206b41cf850f0df61bbc0d3853d019a011437a884524d601dc03a8949125e06c449e8921125610741e88e2c8f9f127c9e584148c2739542538e4c8ac7173c25285f71b42129c50a42cf8a9e004c16785631b4217342e8844d082a173c4b985371aa2127c23c8ce72a5e1f34b688d308ac7004c92c80cd0026011437786fb0dfa1bd42e785630c26015c4b994610a6e200c4194613819a197433285cd09922ba4332865d019a132400985630026116430692891349158e42280cd110a350c01d8e4d0cca197426487cf01e601242e685d11702105422b8e4b02b611242e685cf15d62ba430993cb0b1a158a5c0ccfd00761f3c22486650cba033426480f3009217342e784792a5e143c5758ae90f9a392c309815b0f81221602286ef0df61bf437a85cd0b9e174402b844d12e61054a308537288620ce0d0926a8f9f1bec2e685cf0ba239242268973082a518429b84791aca3514a2193b119fe1f8c3e7952e859f153c0098885142a20cc92c8e55087e199420b865d019a132433385cf059e38bc5388a0f11ce375c17182c5170129c632e86550d9d0b3e6a286650cba033426485cf0ba629c416788e715d529c672a8049019a37bca4d823d14e206946b24a71829e5b0a419c5cd0ba2116420a8479273629c441986c31a0929c624f8cfe947b10f4ab74a15a4b2368a4d2c1f515dd22162a78665082e197406684cb09922b222a7c0130a9e22146b88a1513492366338870911b128564198da301e601242e685d10a1e127c6d288031a621054848815b1b4e00ec0c580851b2e032c13b82a3053a364c82291b8934b1e2c67348858a9e221400980cd0cca199c05580450dde1bec37e86f50b42069c095926b1f8e25e603981d091bf011437d86fd0b9e015c4b992650a6e04aa465c709287522160098845893e17342e88415011204242bb48338b9a174422a970a8b7b16f4aaf41f58e1207d2317c5cd0ba2026c24f92dd2a19176602981210c5d153e00992590342004c28780cd0026197433285cf0a9e13242c289728a9f368c6d285d900261bbc37d85cd0b9e17dc6d084a70a9e18bc090853d1aa2145c6548cab1006369c3e1860f195a29a43ad48038df6)))) (q (q (ReplayFast.packedGroup 6 0x11e04c89468027173c2e9822b044a371a002c0130a1e028400985cd0ba249640028459082a11e424f804704a201a405687cf1a92063c68040698026496400284590b9a011c36280a1038a4ffc2e8949d0346183409140478026001492c80472e3e5c6a023c0470142004c92c85cd0ba2001422c8415093e524c23c949d0346183432e86670b9e01a47298d491a02382c6ed8df10076063c11d804d0246069421d8e4b0bee131c69282dd292d048e58081f5160d01a60099259000a116405085cd0ba2105424f8479293a199c37e865500d251fc05687cf049a0cec16d40ad99fe063c6a240698026496400281a30c1a02842e680ad03ea2c040348122815b17442e68013000a1164a4e81a324b2028458380ad0247163c6f740698142004c92c85cd0ba2001422c8415093e524c23c81a30b9e250c58089410b1e381467f823b034a10f42a08e4900d22bd2056c0a1002649642e685d1000a116420a849f292611e4a4e81a30b9e254c4a78b070b1e381467f823b034a10f42a08e4915f201a62c285f6808f1774002c0ad000a011c72d823314d2376a023c005015a048c0028047046602b40099259014204e46eb858f00d104e653480ac80d301a4032822b0b9a174c5348d3519d6217423d8205063609dc0c781ca808f00140348065045602b40099259014217342e994851a96011c23d820506360cd413b8e23032204e468181cba74e53da09cc0ad000a048e02385cd0ba64d845348dc6808f29a442e4005800a3524050880d015a04e4023801324b2394c07e888b1066361c091862f1a01048e00280a1002649644068d491ca603f409c803b1cb6392c9df88010246073a09cc1230142004c92c80051ca603f444585cd0b9e17442fb844d094a10542b98479093e20346a484d91a020ee40c78889127e1f02091c0050026496444580a10b9e048c680813912e614dc6b493e5274904e60568123000a340400992591116011c09c41a580264964050880d274a1ef40c787cb016e003420141398142004c92c8e5301fa20349d293e5106635a40d994a6824702840099259000a394c07e80ad111617342e8849f101a4e9420a8085089a011c419939f294d001600992590142153c05080050b1e02b4009925911160694023815f0b9a1744091803b0f7a01b43e587df10ee22740e58415010a2114419854d294e1ccc09c939f19fd04e6724818f27c64f9409c80151aca0c6c21193e911cd072e00992590142163c23c849f19fe063cb7880b682470284002801324b24e9205ac7bd0f96200a002c0ad0026496444581a5008e02d4050815f000a11e444287db07721f04091880105de338469681b32e56072a177c04702be0ee492887bd0fbe048c419815f111a0bbc0c78cfd0a2e06cc67142ef8e66197432a82ee911b1ccc32e865519ca5cac177c2ef02721b3c18d91e88fb7004c92c888b015a06942e885cd000a11e4442889b082a021402380a102be18bca7a80c5011e1f6c01d88330f82360c68687d529ad1f6e6a18d2f1a12129ca9287db111a137244dc0470142057c0099259108a351401d8122910b004c92c80a1036253d4a49400580264964050854f0026496444580ad016a069400280470142057c44d8919077222143de87cb1006350c92c8d451a5e129c0db8d08910b011c050815f077201b444688849233004c92c849f1a8a350c25394f51a11226e0099259111602b40d280470142057c01d806d111a048c26f8844910b004c92c84df19fd073e0c781ce90070614a8143b9807600e4670404794d2158a002c0a102be004c92c80450b9a0ee4401884509b2222444687e11b7a154402380051a8600ec9f0806d1b060124a3394ab1a41001643293bf000a10843078a590ae6287a422c0a102be004c92c8e49009e145c6b281b31b0a3514419c1830235200e00992590142153e07581b129260264a8643b982be152c44a8871077203f407d81b11c9237bc21283f52e810ee62a5889b100652ec72441a58026496405085cd0b9e17442fb844d12e6129420a851308f2127c2b983b9292606921dcc0130b9a17442268415093e4964050858f274a20cc67f41a582be152c401889d19fe351401c818f127e01b205ac0a102be004c92c85cd0b9e174472a948501fa02d42fb844d12e6129420a851308f2200a05ac0a102be004c92c9485016a340c2a78e5501fa222c726804f007228ea05ace4d009e028400992591caa03f4a42815f1116352c01d8844815b004c92c888b014217342e883b9016a02b40d28e5b1caa340ca4280fd093e352c20a803b089a3934027884582461ef40b187df0bb24f846c441a5802602d405680a10772496444585cd0ba206947058e0519e234dc2c780fd093e00ec20a844d1c06013c09187bd0a2e1f7c6ad93e10bb235e20d2c01324b2069405a80ad0dde1d6c05083b9111622140099259014224647298d491a0203f431788450f7a529c3ef93e09233004c92c80a1038a1cd448c858f274a33fc24f862f29ea4604a5381b10237046c2014919802649640508845190e03f40d8857329ea33fa0d2c65d0caa069446fc8070d9d221600980b5015a1bbc3ad804928ba34044428d24908b028400987bd00da1f7c44e956b1a9234049f0862f1b0d02d633385cd0caa173c2e9822b016a08f411f82390466378c6d88dc9040a) (q (ReplayFast.packedGroup 6 0x23448eb87b722a6552425584ad012a479c2b69151030a03d41fe804f1cf213fc3ea87d30f5a1f043e5825900c110d602284348bb300641a0801f0bde11dc08f85a3140e1764020801b0c5e28e42ee89370c2e060405989d102ee0ea4750877b1d51185e33f8043008a01f403f86172c561bf489a97350ef649e2317d12b227e5b4a30bc11f079e230c89589e68bdf047c2d18a070e2201ec022807f0bde0f3c3c3890f121a21bc8eb91e709ee1f3c306860f0a22185c2b245ef8b46281c382811f0e2201142f787c30c1a1f6c40487370a7e144408f85010c5d202608f8a070e2201ec022807f11d64a0c27b85110b0a15923edd1ef250246d23e1c7db023e168c50387050e2217143b180371012479c94188a323be22b4475888f11c6244c90e8a010f86150c908937d236a1cec2c8851f069210ec30c89a7060643fa404c11f140e1c442d184f709f21f0c404880d243a2802406c90f10de1f3a404ca070b46183c50047db823e168c50387110f0e243c486886f23ae479c8f784f70f9e183430787c314011f3e38280452e0a1cda3e1c11f264618be4e98179136917be2f7811f0b46281c382871100f6011403f890f121a21bc8eb91e709ee144429f85650e6e18343078617a64628022f7c5ef023e168c50387050e2201ec022807f243a1e0c3248a010c2a1bfc18785110a7e1594991860d0e6e23cc683932113251856136846724f20e7c1d081710ada229441091c105ca57a449845ef917a257a2eec8bd12c917663b783410af516ee2118a668b47108c4fe43418af2282c021913b0b4627cc08f83410ce2476c4f34341823e28cc1a091da8b47010402296248a9f589428ec57914e6010c89d8a67146e19c48ed8a52886b459c51544238086011429d43eb8b8a381a08fca110b12160c2118043086a282c28e8501023e291c51b8a531bf2477c48292c714ce44ec2bd411f886a282c381851d0a02010c08f8a41149e0fac92d913b1439047e21a8a0b008a1c0c021811f0a7719f42f4451d884601ec022807f09b214421f5ca41149e28c452d84f923c1047e2c3811f14a228cc52186d5068322f416a411f8ec21714963890111f62414447886f24121edc29d8a2b145e150c38a84f9236a4df4470851d0b2a1cec47186170c1e0fac0a8811f068114ee338851593d61b544f944d98b0e159221ac42300f6011403f858707c6159428886f111b9108e1f1884e880f13e4a0d43b98dfe14421b1c56b0ada13e42338a1886af14ec2b542ef8d1a0aba16dce851f0606147b942d58ce219e44b641f58e0650ca0f8c09101da16ec28a41ef80aa0144336866105c5073e226925c839705f418b95ba836b4d249ce89fe836346ac98c8220833b05446bb405d9742072202cc28f257d005e0da81b1008e005c6a8805d008203ac37793d103a2458c0448087226a18540ce87590d8a01620dac01700ba03ac00285cd0ba635ac0da8d6501e603fc6858d5701320fd49b08d55080e354a0dac1b1008e005c6a8805d09364d3412f857a8363011c00b8d510b7235b20d1c34729fd04de24d857a802f005c075800507f61bec288816b026316cc0e84063853a0f3202cd49b1a2a03cc6f7401780ba011c37d86fd00c6005c6d180f31a1e04ac0984017808e018c6b8811d002e5ce402e4017808e35c402e85cd0ba604c468780f1012e364c9b086c71b1e283c0d28005008e36841f48da700b2019401f8d910f86074c00b87ab10ee2054a6880cf0431018e02380631b46558c02e406380ba011c03185cd0ba603cc07f8d0f1b2604c49b081b5124104c602085d30ba20d8a034c6ef0df604c429e405d80ba019ea4a800480bb01a407c805d1cae03e40238da301ee5ae46f7405d81d601748b1806901ee011c6c986c91b510176034805d0b4603e40238da30b7e395a02ec06901f2011c37786fb00ba14f42be8123034501760348047026e06c4033805d0b563542033c5ab1b4901762c680f701da011c0318067000a16ac6878d931b421b1c1fa83e90a2e1f0c02e8422836301a407c8047034716846d1413780d203b407c85cf0ba204dc21a84c71a4501a60348cfd008e339ca3081ab19be03cc67f81370263113c8974069808e339c03481ab19bd01a6671804719ce03ac07980f119fe33b42d5806903a21b1c6818ce10dde1bf4044816902d644bc4038cf106761d6c6808bc119d101a60798cff01e233b40238ce70b56145ca268d00808f011c07a81b119c6019ca4980ef19be01a41fa8ceb0d8e340c0d18cfd0bda04c400283e900a203ac37e85cf19c2072c28b8d0108b631044038cf1067633a41928347173d072ea8e88e8826300142e685cf008604c453141b1808e03d407781bd19bd04c62eb8ce8808f01a407e804703622d341fa8e1d1bae04c40e781bd0395073e2e985cd26c236ec6a2885b04ee55a20e5c0fd008e359403481b107ea375c5a68e1d0cce1bf46c2839d030e07040f78e2e826303f402385d300d217349b08dbb03620fd46eb8051008202648e78117169a018c07586670dfa202440787e3026235940e58e2f05aa06d40748589073a4e02098ce1d0bb2447c6a283270261072e031834b27cd011e077804700d21b2469441a5896e048a0d1c4bb024504e638e830903e1048e2e785d12a8502b61f4841e8143206409e406981f603f41ab85ef1bde) (ReplayFast.packedGroup 6 0x1e84258825f20fe0e8434c8041008a0a342a786a12c4a19bc1118461271d153e3e1826107aa41fc34c857904464e3c2a7938b0606265c23189988a9f1c645004223803a01f403082230f86153c181938b0e32185c3398a228a9f265c339899e89631a743158e5f0e4e0f14b559449051a1d548ca85af09621224974451d87421f0c34c83c1077a2574130959312b511f633f957f08471e843bf42d587aa203a08fc423023e147416a806108fa25d44ab898903da01844ab89750ede0104021891f079a50a223ec51d023e11f44b689590aa61de447d912323fe256a23ec11f08fa202489c88fb224647fc4de447d80f601e403e807f2dc6095c34c82d50ec601ec03c807d00fe1de48f189031a0e153c059847d225a248a2a7c77911f6448c8ff890310420b5412b8677050e07b44c8411f8a3a0184211854f0f5a047c4ab47ad8a3a0b54211854f0cee1a643d6896d13b6095c1d587b48f5b1474211854f12be1c2444f87ad076a24b23d6c709113e1de447d912323fe269a2a7c04322960e8403089fd12fe1de447d912323fe26aa28ec0430a3a153c1dd914a8a9f1474341854f1392011496b82d50cee01844fe88c912fd153e3b78043008a0e84b1f833f2afe1bfca54806e8a3b0b5433b851d0f86153cacc89928a9f1a0c2a783a10bd3527c13389c88a9f153c3e186990a3a0b5433b89c50e221c6c38e89b513820114a5f454f8e121c2c404451d80c217a44bf42d585aa279402080452c4a147421189fd0ce2153c2f4c3d71355153e03088188a3b147433885a28a3b010402296250a3a26648ed899a8a3b1c2c28e92c90fb5147602080452c4a1c4438d87190a9e52fc00f807f085a29141a0c69d2d550b561a089e5008601143d685e90ede010416a851d2afe57b4af7962100dd14761d083bb0a3a190c31f867113b6564c4de451d80820114b1280610a3a2034130881885ab0104022962505aa25a2407c2612ce10d061a086790086203c8a583a113ca018402080452c4a205440cc98523b6261a40ac0450d3254ec2a794bf0eee23ec89191ff239a26d2407c6790082011440789cd2c4a1472407c6790756096c406d6870f851ed61ea87b4823f26244bd89770e12047a2ddc3ab0f6914764e891db13ad0d064c9806112fe279402080452c4a44e447d912323fe1474a5f83408a9f0104022854f144914761d8867900c2147451296551305147689c88fb2246010402296250b761472404c423133d1f6e0308041008a4d0c8e389830d2e58944c247cf87aa4c723e1c06112fd1eb6340868312c5185e022875f078a298a30ac30107d51776340806e823f1c745b14061823e01844fe436385ca4702030c061008a1d7a08fc5dd023e0d8a2ecc7270c561d5208fc061023e0114a5f89810ae615d437892c714aa292451384672b721a44536862b0bb10d8e2ee83628bdf475c8f3436386c6047c0228061297e26d496389c30af226bc4db892908ce13e4adc8691137e22f433f87a112b65124265887a86c727e403d801b008a0184a5f814b0bde243448991d70f6e4b1c30a80610af20114a5f89f306c624d48f7893a86c7011403094bf06c605c402081770c2e144429f8595030a060c478877b1d21185e27b86ff23ce56ec4e6461594aa011403094bf1492475c03d84f91bf215ac4a88a3902e205dc4ef83dd2382039c8d181c28bdf185408f871d00c248bc3c186970e4e0104022807d1392279c315962513ca17bc505867f0f4250fc86045ef8e1249ca2eec061008a17742f7898109ee047c38e88fb250627ca2f7c5dd11f6448c2f7861580f601e403e807f22da047c38e8783243a185434b8a348c2b047c38e922f0f0e48741e789dd04da56522f7c6a30bba01ec00d804500c252fc0a58041003e01fc39396ab0c5610b4b1285ef0a7e1d543d0857a8bdf0104022807f003e0184a5f86a32d5610b4b1285ef00c20114a5f8a41147e047c38e89050f6e23ec89192090f0e16541b183cf038a05c4b6345ef80c21a8cb558417023e1c74480888f0a3613e44f945dd80c20114a5f88fb2246482408f8041136a49bc4d89625135e47bc4db45d98aba1e943aa45bbada626c22bec07b00fa0dd22a9c3b3123913fe1de89c88683279c93789ea80c301842a989f30afa13fc1a089eb24b6282a2a9c0450aa515f62ba806089ff0d04030811f0aea294c53991dd146e13fc2be8a4689ff1c6c27c92b90e1216ea21ac4672b710d0603083410ae628921a0c061068215cc2118a20868301842b9811f0aea286c51392cb0ce228648ed857d142d0186030834113c9018603089f287fb0d641808328812b07b444c40618b4619cc5038705023e1c442e283410ec6006400f846700c2025429f83fd08ee28c434b96d323ba24444878a5f0d4619fc468886f0ed2095439b866f0c1e173c52e43fd80f601fc2d18a0700c202542b285010a7e19cc382811f0e220ff439b88f311d6341c89185db086a29742e7872f137622f40bc896b13b207b4967899c886b487408f43fd8c1a183c9918a5c812b047c04a8a31008a119c388851109ee1bfc2808a412b7215a432491df122622f43c3896b079e26ec0bc861513b1025602284670d2e56e48b38a4080c3119c2d18673140e171408f8763056e00dc2f785d90a7e150c2a38549086a1a5c26796d312222434489887d110e))) (q (ReplayFast.packedGroup 6 0x227ca5e918282f704740bd495f844e08a40458033085d006600c8cd88b3300642cc495d80325cca4adc0192ded256600c8b3292af0064b6f49538032549a2f2c0190bc9254600c8e9a84bb006412e494f80324c324a5c0192b9113c600c84f0928700648b849418032552a49fc0192aad24ee00c8c40926f0064aa0493580324b0a498c019258124be00c9384925b006499b45078032141a495c01924d124a600c926a87ef00641fb4473803211ca491c01923a9248600c9202923f00648e7491d8032461248dc019231100d600c8034811b0064046488d8d322232460c2151181246613e91b8922f054c98582ec91e708c400d48e7a1ba436c2538f4091932d5c1eb83d5179d230e3b59640918346f44639694917b49842b548b98032116c915489f82a604f23dac7b52751067608e819c9137013c51e488d8e363b12445c765245907ae38581ea90ef1c2443b41978eda065a302c6610c0913fe34c91b2815b10e40564475861e13fa055c475015500de22880369013140440448858ec2551a43bc76125d921d63b2930690d31d84b0048618d025b2242ec70b2b151f1638387c490b71c1c98f401b807e5392008c01908be0944712400788fe21a43e680b7000e004400d4299853255a2422c47f0b451e163c283b507662c7240cc3ad243d20563d9913306065024321837c901f1ca4a1e480d8ca61964264480980ae014c2ab87290a79200e22c84130c791f6e8f7921b24bd1f0e17984c08f6b0064351916f0e4e18ac10985e5232506d60e981b48f5b006446040b5807202d23c2d35915311abe3eb887501aa004420f46a582b20c941b0440587d210e42024673888200fc07e815d0f79185e01c80ed0f610f6609e886107b117c693680c50542537a2f4c41d26f9177607386af07ba4a422edc7452765168e07a88028afb1104224911a865f00ec01c8e7a85071ca4b70411b8746096c18181ed0e1a19d4481890111f6341c410883922ba44b41419285050e5c041978383088a08ec0c48159023515c600c86f9246a482a2a9cfbf031e3ba228ac02d0062060227fc3bb066d11f608393b888d3110c20043778d1a09a405f82ae86e706446a3430b807a4d02163c313067903960aa813e815709bc07280aa81b30ef48a5407f8d160aac15881d9040d01f600c808d188209443ab407b8032044c8af8c410ead01e68328f29094e418a030c67d0c66179a021c0f3094e036201bc52b134600c4218401f831227fa00ec3451791006e01f847f08824a4a00cc079003e01844bf89c9003600642be401b935600742d18043067e0e849d789b2803301ec00e85a30e1200dc508801900361a0c2c3895f13d627cc1d5927480f7272403cc0371422007c187854f27a501be77f8f97058a3e9a00cc0190f3a01ba020c66d0945007e4c98037142200742d186710e16161c2c4851513cd007600c8a0a8037006401b8a1113ca1e742ee40198032083c00d80190086007419f8992803b006403d807d2afe0dda00dc01b003201ec021807d0636007400f8041214a0c941b990f68083007418d801b00f601f4234401f803a0c6c00d801900f601f42348fbe803b0064107401b8f3611f200cc01b0ef6006200dc4ff0035006623e8061003a007c03f82c7061618343b380790036018400e8019077a0f0413a9713074211f43b48041008601fc33f869f0da223e433796fd12b60c244b7430b803601841e09713061611f220dc18f03063a7200dc47d00c2007400f807f00360b1e352872b253216242c3842c8037106c03e801b074211f483f807f0c7a19fc3cd869f0d9a0b94030897f140227244d58261058d106e23e879b077e006c83f8553140e27f45008931132626ac4af87070c1e0c041ac841a8aa701841df971308fa1da403c807f0b9e1a9491883890ae1006e2a9801a8ae319fc36888f90cdd154e23e854f87c2213a28ec70d2629006e23e87990e4a01f403d836d0eb2007400d83190ed2142c1e1825f0e0112c638a84d088fb00dc5084465842a46f2185c67f0d3e1b32111c3d5023f09842b84045831240a201bc11f1416011401b807b0082010c03e8223074209e413e847d041e39f44c9837706463af2111d07f13fa00dc11187a30616264c0f6877b0086010475f8f9100f601e449881d1031e4122185c2230ef611f2111c0370f861a64185822313250c2e83f89fd006e07b449896e50aea3302022c03706160e84022907f08fa083c232827700c201ec021807d2e2627f41bb81ed213a0c8c7c7446989620dcc23444b180860c841918f9488d3010c85183271f65119618583a1008a11f44c9442386064e2a185c11f14160c2c01b907f04ee01840219713132627f40f6909f0ef64282185c7c3006e1a64022822388fa0ef44e49681135500de08f8037141619fc11185e912bd088e3e18037023e088c505847d1326281c181871127160e944984223806e047c505820f8cfe108a01bc11f006e282a022c11f141500de28e895f006e0efc1d089c913261f0c181938b0e22281a01bc95f077e272403f87690cfe257c3d084b10a3a41fc1d080410086153c15796ed0c1a15e40228223006e1c6c38c94bf148900de3e183d50d3209849c78785117200dc9a1938b12221b741819227132e245c4cf89a108d211942ed85f1041e0c2a2a7c7c304c20f5403f87690cfe) (q (ReplayFast.packedGroup 6 0x74258bcd711b2a34c419c8d970646062c54c4b078caa19942514b05894e54949fe80ac8f9b03e43d887c119a21f34a7e84cf016d2c0602680491e492bd657a8b01047a08bc85b4b0195ea42ac11990d495eb08c411f823b21591fce85c822f21ad034e0e48d6701a510169e38404884b145ca6787f308492ba60a78345003a52f41b04a8ba5e600d2478c2db032623c2544c72f0a7929de987886c94e70d6410a89d894db4d7454c4a678316063473d42db9b8a0b6a007c2bb001d29960c281831d21298e15f834b001d297e7378eff03123c6a52ec1ad0f2d296e7a284a721d5295639281ad11b9292673b84a71de927f678484a71f99262611b823b2141001e220800691a33ecc7848f7b1ed63e840a989fc808b011476b47179556291438b92e50f421e6c46847178aea26245248a450e2e0bfc53f820f04b60e84198837d10aa477c2bc916b158e294e56591ef159926265228a4914a6293c38b89890cfe1dfc1d082ff0af229542c48a8294ab096c1be885523be2b3456391ef14a9262633f8a490efe0e84522871705fe15e44c48a591599262645288a924520df494786430c92096c5448989150129666fc8a558b0e2b2a529c67f0efe0e8452287170f02294c05296a71519294e3bf83a105fe29ec55b825b0e224adc1be4a498f421e6c5248aaa949f2aec0528b1694932914468c0a515a91b9620480348db719e412b876108d61a6c37288d1114a240c8f286db26051b9637286d923611c5e1878717157921de41393028e2f0f3c17f8a49149e161c52a8ad7109e2aac56a8acb159a1c5c27c925b10ee294c5634a558de629241e788dc94a749c45684a5195560f4454a4a4f8de62924527860d079e16249e188dd0b0e2b2456a8acf15ae2b34565870308d613e48da92810ad1293e1e7884e94932aac1e98ad8948f052c0e14a45861e2af2521c4f924f637e2520c72b11b928fe1d5825b0cf256bc1be4a3d8b32065a4a8c79d12a1260e39389829473248c8e547ad82d204443d645718dfa15c22ddc25b0b7528de8ae912306120f4ca11411b9206341c08d9320946b19e4b444a3384b60eacac945558a0215542884a318f364b9200cc051003128be1498a2b83b2080a1ffc44707fd289e32f866909912896332865d09911086253952527fa1082511c5e32aaa536a510c10d08aa5412168c15f197d028e16880a285a7075c169805508b2178c8c9969f124653a2412c8252261287e0bb83832466239250ecf752022063c75149f9805627e250dc1df044928661e88aba941705dc1ab4a0382b205747b146e784b6119c27c8569114a280c2e386e714162c0a50bd5450a21285638e87190e362fda508c1c301ce162a505c1772b025aa2503c189030a3e12501c25b0cf6578c4ba8cae9403041404649fd868e451a4fcc029063127ce130959293d74ecc38092ab0301271612d968e937726ec759906b032a3e124ddc9c5032226ea4f3c3d71529279639184d084ff09fc4efc5d7167d2776073805e93b7276c61f8c0907a22e424edc9db16c20f5c5e649db87aa0f4c5a949d98e3a0d324ebc5af2c65274e0bb882293a353b4a788180939b228454549c98e160e9c8a24423874a108a4e2d5f91f69270e18882049383078433747a38f4651024dfc08106d926f618b817d073126ee7c281931d0d26de7be81931cfd26d61ac87170e7526c60ca8eae935f47b411049aba326267c8b749a7849a094c19d480d89d20bdc070880d0da1269694188fa93430c0c1f5499f8c4a594a4cec27906422c724cdc2632da9266619b83110441265e08682931327537ca954991873a4fd437e8317129d2626443887d22a607c48d74815874e20524c2d321169d233e32386452cc11846957861116a122f632c86610922537ca854823a5460dfa2b3c6d70dc222f2050c37f0f0e1e248ef932e801f08bc2b387d501a6003400780a082870d140a147f787aa4d0a3b8c249066d12ee22784bb2aa50e16291858a87030c240bb838486ff1dc446783810ef61df41bf87270d3a260a1bfc77107021dec1d088cf122647e441187630af2314c569837f2b0651045a08bb50fee1c3c39491c718de2f7c324868f09f247bc18095e911460fac17294fb19191fde48991f91406208c4c291c70c921a3c2f294cd19190dfe48991f918461fdc1bf49858e3a2f7a4c1c62b1cbe5124afe87570eaa116c0b6807a8703233c107877086ff244c42a837f0dd20e02467c9132672233c5f0477192264ce44c189050f0e1e2446786d70c7e1dc46084983922624144c289891322481c3c387890dae18fc3b889829323244c99949899226233a4c3c727068218ac20b87550a7e146a4c2c913119e244c3c48913120a18fc4c293290f0d261648991f9181d260e5fd91fb17dd25fe393862b1cbe25fc86047f7984605dc56946e3877e1db4350846d09c2066c723825105fa0214082945112ee13249449551071a14ba1c0c35707021b8cb5247d38fee1f4a40cc177103126063b4869d0cfe19ba4bfc251048620124bdd1ef02ee56024bbc46d28a204144b984c892eb1d94b60496f92420fe24b6c039007a00fc01d8e7d093e3e4a4b5c6330d9525a631992fa92cb1c94aa648c7945a231c93748c187ae2302140c82105011a2634482670776577c100913d2ba50ad6006800301e60ad24b1c153068a) (ReplayFast.packedGroup 6 0x4082357c8e90d5e1fba056c05b0f8245a43d887d510e203540568f589c7f3f340c78ef481f30474a3a400781f2001a4adc1a912b5382e96f8e0a9bcf05f46f340a9815206024c1c67f13052036351880c828705440a147b580aa1ed2352c2370d4938f60a793f89177197445d4b6382ae2d8a717c67f2bb1288e1268a22917b19a445e49818b9e2602205c46f08151a1634296ae80f7116c03d44278112109a05ac0f50169252e397894a926f1db449b4e2b9d5209ec80b4e25811a24fc4d34a7d951a29f40bc8a7a9a530fe46944e1f8a4e070a70ed0e71fde0d1486b495f8bfa257a70cd1a5055d08b6162822c9c2b1db4988438f8eda0e3c4ae87008007000ca3a4ca791d21fa43fe8b9e985b417c79880f11bb1304e15d8ec897270b1476148c991922e4c62283d118252e4e4648b92969330b45a48ca72d022faa314c1cf0c5225ca705d3a904520c4419b4319a9de0c640f082ac83bf01540ef86e49a5324fc1e595a91a51082e4e1820a9b4b369482f4dbb87920f1c151833a81ff03cc07f8f449a5b34b46dd4e078b664f020fbc6e503ee32a2702c0f701f243b22a9c55320ed37166e2816d06713716b9f833894cb3bac5328dc51ef5380674c818f1ed530fe11b823121352e465c88c3e9bfb064c0c88e909beb093ca354df387520eb45a24d2da00e43241a3910086430c846964df1945619ba6f7d473294934be70f8d2f177137ae0c78ed69bb3417c7988dd91fce003c82a4de782fe0c5401a4d9f9b3e41f26f2c7db182d376e8498ef9031e3f426ecd0691fce0d1c82a46ada4621ab26ebc1dd044117b60c1819120710c9e2f690f086430c9c7d183211f1d375637e86fb12512e4607d8b909ba71a346e7c50f0945372e0c4818b1dd137267bc81951d4d37160c78ea88bdb42bc2f690ea99531a3413282ae93f732a44fd4dbfaa721b926ddd0ed219244048038dbb1eb936f684d8fa1218e42e47f6832515d136ee0788153001d36de14e95d09b6b4b4c87841058e021d5c19890c080fb041403e4dafa1263f440c19040906720cc7d5441b8836417a6d6d60b079136967d581832051368e251857a9b3f3bb40c78fc49af7367c6bd8e8103263e926cfd0591d5a06547bf4d8182a6360a6bdc18f03223b42063c09b018d010632d8040943745bc50d833a99bf35ec66f441b9b02106c0c28e809b3740dc7de81891dcd364e13980e89387270c19c46e592461b944b74a8ba8aa26f45454d9184e600d24e1c9c3067d36261c583c89177199c45d491f8dfa1bec48f4b178dfa447c58b4d87927e0ce2193cd2d064e0c8c84e4d8586720cfc37e82a69b070d1c0074b9780962e5a693c3110675299e14f91588c27184c6934849802e519c0029213003635cc4248e2d1b72380c6b18325298923c67c381951d690b6e47882db14ce586c7b64d8188363dba6bdd5db1dce063c7de4d798322064c7454d7781164f626b9c0051a8634dc0ae801a8f171e2c6b98ce69aeb1c041528377127d35ceb958ce103063392500c251140135a656a8d731531359e0b68f5b0ac93596a308a249ac30e941d98c269abb195433382b29aaf4ecc1c596689aab0a3c150866e9aa7195433382b09a933ee40c190329a8f19649734d458ca6596266fd0751f16065475c4cbf997e337a3a0c76b2be50a9614882a48e7f026ca7046d78e7e1b5c3a04d4196862c940528b2e9a6b0b6416f80550cda09ac137896e9a6711cc2644d2f9c3e0e8c5a24d2da13e432c1928fa49a530c5c01a4d259fe243cc1a590b0854f0a9ca964d238cb257ea4b7c96f0069347e0ac84029067055c4194d1b807600fc01c8e888c2f225c9d68616972f013c5cb4cdf99be3d8c0a98f8095eb08ac1138af49a2f00ec01e80391cf933b600282ab19da37946f9827f1b5d345622892048afb10ec2be4d139a2643e47fe83472185344e6898ff306863faa689c345069642d2687c3450696413a686c5892901247e095891e945317445144ca981f632a2356c6ad24f927ee4fd8ca8997f055c65f4bf782a2596c0e449fb81fe2fda30bc5d30e01068e08e81a28baf00f42eb844513f5035e30b8cd101ad33ee0258cfa84870154121808c9a1706cc29e4d09806a340649f812a99ff196c13582632ae933ee0248f0c95c700ec5714cf78b1e3a3266fc15902ae053c7ef4cdd9bee37d43804a0180a22802422d0291dae21148744cd980aa0232662c249049e0cfa61fcc3f1e4e03b47564cc19982331407c80f31cd5331675a80ed1e59330607a80fd01de39ca468c9fd11a132fe0ae81511ec932be102833a99570144080808c9953416c9ba8f4298830924127833a987f03d40778e6e9407117c2b2462788b20fbc0e78627085d0b9e11d82e702a6280a1b3c23b06cd2fee0ec892082b7055c0ad436782b24fc41b342e7a6160b9a5fbc0f11e592f3e21d911c9783286c8b7833c9743112c9f24b9f82ae07225c0c05517012e5e0248f1293bf09ec4ef4b9181e203dc7354b81927e00d40eb833c82b7056c0a78fe48a330354668851896c705440af8f6896c3174c32a86fd2aea0cea493c08f124d2d6615c82bf1df919ce3ef867292c704744b14b578c222dea005c15727c220cc3f1800b10d610025aac157030646849f04b538aca144c5a6c8e926964ec2295c4510a562cce0b38564964300fc9494b1f8206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dce3b988fb241205dc2b6856b0c9e1ba442644fb8b9213ec4714bc38de61d625c7c64d0add04e609c8ace910b1c8c442481fa3be591a09cc139191507be2cc83dd1e6e07bc12e43638cea07b40cd8e470c1a0b9440f932082732e3c2bc8b8f0d020d8c5fa8139061e1db465287d11976166413695bb2aa22f0a65dcb710d324472652cbf5258a1a241e7911b0f0d2e3e1b181390af60ef4ae68b8e978705c46358c5d287244aa5c4c67f0f42083ca1286e286c72e242bc813917862e3c5d88c6b167a3acc63b8c4f0e3613e41d786490d2e4a0c62e881d06c52f0e5c4867f02720efc5c783dd2b892e3e5b886991d652e2609c8b8f079a15ec5c48bbf8b32072c1ee8f3728aa07bc4914b8999123dcc5c44b8f971e04e47b98bbf171232225dfc68304ce0f7435182f3247a15c4b078171213d2e26635871b171223ec3bb92f10c7e2f0a5c7c1391ee6450c5df8cbb171e330c38d869919492efe5df913f11f5450eade858aa27f2e246354bbfa6624bc45df512f882656fa5c4c71b22461e0c34c8b8909f24a0a896c46d14790d8e1b195e8a25731dc27c856f08c211ac51e8c5ca23b31dc3dd8c88a23724343d98c83258e3222652c7bb194904e609c8c1e99b7336c8de4a1f82ee287c324966aa2030c0c383864d8ece1932524c1772bb91ed63da8d228273322c5248c6b17b604e463b50ff83825a8a4eec0e713ba3ab244bc3bf04ce4b14345857928aa52cc28788968dcf31ac63b8c1f18ba2cf46278c850d261b9a87cc4a101954376019867d03f619bc89d8476a1b715e46db50c98af2032a863c26d2d31430e351948090cf49dc3f8411f98ba31dc6358c1f16e211ac27c811e89bf1124311886709bd430688f8d96a16f1a8c17995b4a16b3efc83b8183207137663bd82da90e321c46ec50ad8de60492855c3bf269d3ace63b8c6b086a313a5e1c7bb1785287664483ad183d281e50e8a071d66060c74350a7878e0f2418881f90675427e6358c8b18ee32245d8871b260142766c1905e820b1d5c1b481049de31bfc8224dcf8d02373a07bcef121ce03dc7ab4d8181e2360284dc23b1fe5198632c86610d95426619c90018de61d5a770d0311f6a06247704f57a1ce40047ab90fd1b02431a849c05f24194246239896ea0ff3d1c7f990ca834740c48798ff7220e068c85d507d9db23eb40c4902aa0eb3f1c91b4d659aca162a832c2b92bc9416e5b1815b1f11413e118823b215d41262a3854118e12c1e00283fb160d411649a839e9d0b00ec01c8e84a0831bf4b92833c941328242a189eca07f31cc60d83a717593be675d858f1df14086126820aa02f1bbc3ad4919847624627fec1d92de50e4e9fa839304e604ac01a4ff3812e0af27f6cfed01e203b474e4fed9e3603dc7344f158096012478a4feb8cb219843674fdba7ea0e6c13986e49fa3138435094f91e793f3607b80f11ce13f266a2956c9f8f196c33186ce913f0d1444f4ca5886a329209cc17702710c8e191915a8be3044c2f842a7854e3f160868fc524d92a165468543150917c62f88d551f8b4afc24e419d81fa06727ded45b145656527d3c3190e012ac638d871d15613e763a187009f2f04349cf451981de146250aca150f0d1216242945899cb19e46724f95848a375a7c9c65b05b91ce6388940b0e713e46a58809b29412fd638d871d17e926863b389a09f1f4d749af8b1c9f170e945d54f83975e47bc5d44f7d87a62aaa7bcc671286d3dce6448acf07662ec2678c36b19e137ce3c28ad7168a0ebc5dc4b2f9ee637cc59783b5184d3dce55e8a7f07562b5a7b6c36b06d23d727b5c9570ea93d7627784eb01193d6e044940e9eb30924aba4f4396b650345bc4f4184ca00d23e8cc89167a0ed456744dd8fa21372796d1d928753c9e38494369e4b1c745eb4f239e26321a78cc1072c653ad635a8eb49b731a0c8fe4cc78cb2198436845d7800a175c00d8db8988f2e546638c469e272f6c0528c1e9e1b301c0528c3c9e1319a49fb95f29dff13bc08a4d019a021b9277ec57b0a1e589277ac0bf0dc93bae8d2969122dd3b9e55e8ad502f22aaa762c0b1183a2f640bc8c7c9d8712743684ebf8d1a197c33594712d6d39b6397937e85733afc15c4c13847a08d411790988573304c15c82bf1cd9304e6098e709d7f2d640c482bb85760ae415f8f1885773c7c15d901e96b32d647ce82bb1e093af678482bb1f41364609595a91b220e7a167c65d0caa0b3c3654eb98d3e56d275ac6bd0cdd3abe0e796270bed3ab635196790d9907dea9c81f69d4f4a1c4da4ea188be116c3674e9b88b612fa745c005088a10e472648998c1e2262744cbd506b22eaa735c6811cd502b621c84a7015939fe18b838d129d39f617a82f7011939ee33c941a9cef12243684e739c8e1d3466ac68119a939ae9fb86d091171de4338888b120533c61b4808c99d747648a1877497370c241818b9a99cb19c459f4ce18c864a520daccf119ca338467481b519d5398e7008fe69bd737ac7d94a49a946322a03ec05100f903a623880e893fb27f40c78a489cb70c948504e538fda23a2574d0d71fde3eac57490e6884310ec2104e4b9f923bc40c4903e808b01147d546698cae19a42514e4584a654425abc611280a2d5a721c43b2429390611d87f29bd7063c76f4d839bd63eaa438c8d103063f6c8178f231b06) (ReplayFast.packedGroup 6 0x231c1e780e72471137e60d842316d9134626880bb177631d45a38c810d42137c33f87a1041e260c1e1855d18ae11b479b86e28abb13e443d91ef099622943658d070c1a18cc9908c9289bf13e43b28b4717760ebc64f870b227249d44808c5711ca175445a44d184ee2e145c38c29177631d41d283030d421e844c18c9909be171c2bc8c8118ae25ec26882610e1a15745bd4b87970a2e1a326c64d28d12e2e72d90d6970f4cac64f8c29177631d41818c8102ee51a48b291df070624146704b85ab062e14516ca2d193d2e16133876d0176327c5dd8c7519021c2c93a955118ad17162e28b249707229c5234b7da4021b2a5b3ced92b1a41822e2c71d0eca2c7459c8b35167e0c0427c85c50e1a4a348f34b5f98ae0f5c5e94b4b968e2ce421a8b3496632ebc5ec835918f921fe38d887e947f1c2c978943b147d2926a1d92cb103d291e31882c0947f23ec8918bd723fe2db245acbe50e4622d2516c3b3177522d65dd861519250b0609c85830581207e3858bb68583207c64f881f18e60b0440f8a2c911b2de41eb8be2903f0b04067881f111a22d40674a1da2aa14ca472d4191925207e160881f0582239462c8ceb134b0ecc5d648e5917e50ec3858baa85ab107416a42c198fe0b0464044af8d2610744439227095e597c8de42c1819e0b0462d835111ca4d4c59d42c1990231a44d28c5b143a49bc48687b30ef20b024d2ca1d18b631a4937890d0f6626949988bbc934b49bc48687b32a12313245acc6718ea37e48ef8905258e324c3449353168d223644688b5166e31641da89a4916b11ac6758697076a56e459c488da58a577c1e783dd02e2223445a9206911b31644468b6a946f4d4499f8b4a934b4d4427c871b134928b645f8c64903f319c5dd881f18e928761d98bae858331e463496b5058127ce99f92f11789239647d912324de31a2471c0c9019613040148081148d234e35482de918f2ebc2118b6e914f15d409c4869874a21a2067c1390aea033a43fc7110e3a2fe2434c7150fa120666058c468c63160409c421d843a18c4ae7475f87aa05dc44640cf8272160406747378e061cda321ccf10eb1137e38d871f1931033e09c8583019d12065b78bd918f6085466d89b2819f04e40678481193e309c63f8c7318ca50e452444818d46137c3218c3d187630d46fc88a523be21f4482932b0ef22fd46218c450cfa18cc3af87a5286a1b2c1fd8c2f09961202321cc1d183622fc60c44df89be190c63a974301620eb46338df923be24144b387790abb2d1c2ae8c928c87320426fc3ad09be05dc3218cbb17ad190e1d68177114e4b2c47283cf07a622948ef888712ce2f545f08b250d2e11ac3d296568abb18cc10944df98b631a42ae8ec509be5a5448687b322660eb451f8779167625a463c455d89be5a5448687b322660eb45cd837d0c861dda26fc3d317b10b064638c7a819f033c61380cf05822e5465e8cb5199e29240bb88a92452234c60a42c1858231cc38d8c651492477c48987f716f10b0665c8b8b0e3628743fb40cf8272033c16084df187a30ec61a8c4526562fd226fcc1d09be30c45af8c39104e476c8ee86db076619c46158b31174a44f461b44df96ba4b2cb628c3285ab46f4162931285830b0416a8c75075a319c6fc91df120a259c3bc8c9d0e2a1c0c3e89275177621fc5a342d5946e0b061d682c119d60b546568b7d0e0609841ea881885ab0eb438d92cb229a2e0a160c3ad18b60b045c382d50cee15cc65142c196de0eb434b871b0fee244413083d5121a44ccb0688690f6628d43bc871b18f2329462e913d1675033e09c87330aba238c5b38c3d187630d434d846b1bf222948ef8887244e2414995877918861d7c95083411846171c20e8a2d237a4c4c25582330582033c43484de91c7157460d855d16ba238a2aec9f318ea0eb45c2855d02ee29248b291df120a259c3bc8b7b02ee59145a38c93060625a45dd455d875a1e946038b8d1366157442985d9244e11946644b8599622e1427c817717ce234c5f84be7875a215491491df120e5aa43bc8ca1283232ca4f9c3ad17ce316434b89f31e4a0eb48a68b6c93e72e1c4f98bf297cf2ffc66187a50aba17645f38b6e99870eb4600c611114d2f9e34b871b075a09841ea914d0fee2444486913313665834600886911b22f9a65dc30907a64b8a652c423229a2eba5ffc3ad17fd3176626914d16d12ffe38d8c5b229a2daa413d6d3104e4cfa5facdf923be241499f4be798022ffc5f388c7a82e231a51bcf0d1999287648691d718ca292463f48e3a39a24348eb8c191bf2307236ed43b0dba287a445cc4d257631e242dca372af656723e8c4f902ee4404524456f8b8a222a09ccacf023f04e408f856f07c21e6c4278a412882321c2c48c6b190a31dc5d88bdb11c6171c3b284f910b6228a2b7c1390b1215bc60f46e785e648e4b56959f29ea45bc691456f8272047c50e879b0cfe31ac62e8c77190a1f44349846b09f205dc1f185790efe15bc1d088a5110e595c3734a1d94820f8c3e8cc6b183e31dc62e8bdb16e205dc27c846b2c5a234a08fcc890272047c1f087d10272047c1f0884f190e1c0c2c48bf4823f04e42c48139143a047c3818bf598ee4984471411f990e213c2c483cf07c6047a471cc6b1bf2317240fc4f9103e4792426c687225d1f467b992c50fa1)) (q (ReplayFast.packedGroup 6 0x46d464b84170c1a58520cdc3b302360b041b1831f25e223ec9048df90706079c42783cf07c6066a1c1c36302360b0497888fb241237e41d9831f07c2213c0f3cc7d0a86079a1b1c11b18ca046c97888fb2412316c27c88e10c82192c4428bd486bf11ac53b41e982e214ca036c06d0f7a22ac3d581e90c390d2690e926f18c10c7e08d82c10b1a162a18ec88d193d0a1e611819718f50a165ec8bcb074a065a140c54304b31c1c4da41e78e0e31fc5ec8ea713e5046e2c4811a8337307463f885d16dd06663888280832f13e418181770c9904b682196672129046e0cb811b0c62066c2bc86310236065c0cd867f0ed21a842c680b1025a312c6348c7113d227b45d68b3901661c441d78281183606640f383631ace0b84065877b1dbe0d645eb41e78e2215240f34199975a31c41b78bd703320d646fd961083cf1a843b4867f0a7e0ebc059877b2c86341414284f709fa079c0d083911df212cc33741e781663aa41d7867b08ce299428881a707f63a642438287110209640f38824850b02cc33d928310f617bc40e84cb121a1b443c182e50c920a12143c17302ea1eba140c3af04b60c0c0bb914f070506665d68c7106de5a845eb412d8c62046c0cb80b10e3604b458e8baf176e2ea47c1854308ce19ec21a80b3114a228c8ef86450d2221f4447837f176a121c90883fb1732267c1a48bb30e0a12c2096c6310236065c0cd86a10cfe02c438d87630b1a0a1c14084f9250622b447585910b2a132c0e2831d0846359c6bb82e1019604b43bf86d10d960f0c287850b2e5a0bf422f8a651c2a17741ee8fbd0bf65a0a096c0cb094a1c6c27c9283115a16540e381c50b221fe43bd850f16ce37640b881b728d259ac41188a30d32223c28f92110a3610ec09681991f6e3c0c23f80d706be3152096c345025a0c7c50f83d8863b0ebc5a18b4b0e0e1cec18e88ce88471c6c27c9283115a16543508363031e3eec3bd8fd2850318c408d8197033602c414386a10b1a2cec14083af06c6359c17080cb08462cc476f44238ef62cc476c43638cfe1da4710877b1df50a1e82485450a8628245028c5518fa2d0c8f7867b086a13e41d780b3114a192434c887b104257a414384d725390a0659d80b31899066e2c683cd1be61e9c7138e290af6391c0cd955104a2183412a8a2b214a44ec2118281175a2ce41b18c6c85031c6c14084d10e0e12a48da84f92565108e5a38bbb06c6324a111d35d1f1e2e8a0cbc2230af2088c0cb811b0c62137c2118c4b183631a46388bad08ce0c0c1d281770e22453cb258a7688471c6c21180e72d2648e423083cf0f0e4a5c762442388462ebc5d1875f169d108e2118b6f16b60e9437144238e361a642118c17086a307226fc25f0ed21a0c35082672b7a0efc8c5887f08c2137c6348c7113de2db44c8869902e229da26fc4df0aba2ebcb318b4e8abb150c383855d0c8a1a645b78b6916a20c04258455d8e0e1e0cadc890f17b221bc4da44df98fa598c5bb4223832e046c318858d0f4e238c72382f309be157463882231759137e27088d70d42099c8f9895d160e0a74b4644d1975e29245dc42819936292463e42238e22137a0cbc0b1023713440cb82810446046c1e18c1b18d22eb41078d2f02ee159c639411b88f20f0c107811b163a2ebc5d18bb912ce477c8db411b9be61c34978870b11f650ec8918b3b13ea307490e811b111631ea111c68108da28f45c4822318d22eb451f8c7284471c6c340846d147a2e246f9856d163a2ee41118b4e8adb1c6c3b1856d16f231fc34c84f9239a243c5f18615283232422b6c71b25e21c2c47d943b224659945b74281832e13442b682810aba31a45d68c1b18e640fc0bb85678ace4c022b6c6a108da1da43d0820f04be299c723455d8aba2ebc5d18bb9075a1b722aecd610ab90a0634084e111ae1a843b6826723e625745838991053a39cc03342238d3244920cbc4d10ec618c435085c50446494c33f87a1041e31a45d68c4b167227bc4bf83a10786119c0598c6f0d221dcc5b6859907ba072c8e085dd032e11cc172945b2b5201840b88c6d0ada07b414088a48ee702cc33d846704ae568c8cd8c6d099613fe33e896a84471dcc10795830f6a31a462583a118362db4233817709fe088a3b9cc7318d22eb462589a50e1619dc47a87bb0ee61a6460d95bd16d9171626886a10ec61c6c471867f0f42083c1d088e5078625ec27c883d108216648e085dd032e0b94a2d846100c2238445288a30b8a20844508c5117a618545d448a1abd2192421a484189f22c6c5b4887b23de132c45286cb1a0e1834319898516e520f63d089830cfe20f459a8c5304ae2d7c34c871b238e24449138bd311420854306884122f120f627c820f07421e8433f91ef114a477c410837f07ae2c9433d80b310f6095c41e828492f7083c47283c30cfe1e8435096430742260c5d78c4d167631ec059897b170a2dbc2ee945b1d812e1612b9131103a448c8fc83d717b125ee0f280610951239610783a10e36560c3da88e51802305c8f791df0c220dfa371c97b0dc62d6a4bdc71b0d32453421a8c1691cb30746528b6e8f6b097c35087690f424504b4d80e72d260bcc3da96a291c7494c31848c7ab6e4d3447148b59ac22e8c1d68bb88abb1574386cc7f184e1b8e1818a1e8abb1c6c978870b11f650ec8918c1d0f0e) (q (ReplayFast.packedGroup 6 0x276c1ec85968b8b08ec70d456da1e615b486c43d9915a208c46491230e0620620d1c5c507b21b740d18735206e21a4870415982b22002434cff31ea121767e7818f1ded21567638f9b031e414240ec0491039214e2c7844108764462420c76d2c5120f60028d730036063c67e482b8d023fac251415b96c6056a412cde71259208e45788ad0f66448c3ba881993c2206462391ff16c9207615f8e1a800300ec01c80011d0e399415e8e809003054c7b347f99f52063c76a47d1852a0aa433745098a120c5c09547bb96a24be45bb47198e3230323dac7ab0f5f1c4490747ab966202c450e846289531bfc28484a88333051c1b64179990e05e41ac8b2917fa30240cc8bcc8ee715fc036400380961ff440087e900061f023afc20b0412020c01591768bdf071c0adc15b20b605547b145678ace402a27dc4fb0bdd1cf639e908f0886421239ec4470882421a074c5f701d2128c04292448e1b3da40c78e968dcf33d46cc818f1a75068e46481a281d3588c07484a28dc740ec0c68eec8dbb068c88290f30e6a441a34dcc1918c602945ea46499cea19247974693a75246a441545c58b8a437a27ec4fd20e51a1602580491e211936835903103063ed2324c18f1e0d19165f18bd917aa33ac5f243a597320e945e54631a06a3b940c48fba8bdf352483841938bde06440c98cf689af05f426b4179990e2f1c5ce8179174d07d60fa8d7911e11876a3c8d968bf726c47c045ef8b1e13f22e2d0f51ff23d3c6c090bc8b333f5c78e8d81203915be7b881871f0115b67a68ff71b0242ea268d0331f72062477141f59f7213440fa456783163dfa2aed00f1e5641b4582906e8767097c1d94549849a080a2a3c24523550ffe2c783fe8a8b2d5c770451f8a2a10bc22785f71e12146e0918b0689fb3eec0c78ee489f713ec0c381911eed13ee809818b1f0d137e2ab85010e52342c26bc17f126d135685592a71bb113460c78ee28963161c03644ad9ece3c0c6c08f9a8957020c11344a981360e5c0c040a98b9e029c9d9955d129602a44e04487984a0d645e54481a0ce3ec40c78edc88c73a246314423a0563eb40c1906088333c0c0c18f1c87d7515441b43d9a05641fc87940b3861202ca1d9c2670d1635146a3866e875f1184ac2838280b3042c02c84a08707123428843579f6640bc0c48ede86573d1c7f8800f21610c7e04189be860f3e94768818920490b06a0f824d0d0e37c2143c3c7079a583cad486fd062e28e2142cbeb099e2fb20fac77b20e107a67ad956483cf1a8cae14197834206b4855417380e225e208dd5e7234502ce27c8a0a80db05cc0368575023d01b608d806d18b205cc160879b032e0f8499a8c691482237459c8c6f0de61a4c2bc8c4b099e19ec0599219233621e412a920903d20e7a0cbc11b00da31645d6817305821e6c33f87690af21dfc63483c3032e097c5b6954d0e560eba0cdc17714ed065e99a932718360e84181819a825f0fc428840d181a236bc9a696d881a30684adb8dda80db07d40cb8173063e01b45d78df9114a228c4549227111e48a406887250f3255345a78363176a11945cc40d1976e17a45da872b11ba0f845d1867f0f361dfcaa68b99074256ca036c31f03ea065c0b9806d0af2153c39287992a9a213c1078363079e0e840688df9115248a4a9f8383184503462408c1c80db0c7c0fa819702e601b41f080d10f36290499a81e709f237e4451888f025e17a43ed8c54825f314c5a084cf10f503462bc817280db0c7c0fa819702e615e43b4867f0f361dfc1d083c304be0ecc1ab85430e2a1c1c14382850e5648c41ac83012a9a0f3c036876509f237e443488a30d0a0fac610406d8e0e1c542a189f1183a27d46268b6f0ece118c267869b11de214c4288855110e20e443784fb0f6e12ac256832906560c1c39e8593083203bc0688239025e01b21abcc2518fa325418184f902ee48c41e78356876717ac1c183af09021f6c4348c54875f0f8c37343839bca30721b1c7a10d3a260a18fc1f50583163408d858a83cf313459d888318f5065e08d8bab03ce318c38a870718b60b0460c8f8b032d0b060b9811b18b62eac0f38c630e0e0b041f0879b246215e46308c490b8e12c41808bd483cf0b0408d8bab02e61c943cc954d16d6316c2bc8c4923de22a4914854f18323e2c0f342c182362eac0fa8c670e36316c27c82c118c61c1c2a1928311d63a2439d42c18236316c27c8c670e3605cc3d08579189247bc45191df111e244c4c3834883eb229c0b9c173175a05cc5dc811b058207d40b9831f132a0d8c5da871f083a2ebc6fc8a4323be150c4828bb7258e25445d9436383ea05cc18f8baf1bf2477c48292c717660d8c5db925b2d6a2ea21b1c99512a107d608d8173175507ce8da81f511da1904ac3419b82ee10ac919964482e7046c0cd8c590582163463989e913da1c2c1d9836318e24cfc48088fb120a20e443792090f6e31a429991e502e605d427b86e909fa2f5c4da83592d7a14fc2a3854906560ca40c182390a22165c2bd83fb0826135463681f300d90d8e0cd8c730766046c4f7831f18b231a4427895107c20f8c6368c1b0ade2db20f3c26125a9066e0cd811b05820d8c18f81e7078e3584613838319361c543e88c7e8707213c3ce81b92d6240e20f3cc7f1bf2228c447886f0a9e326c38385e926fa) (ReplayFast.packedGroup 6 0xe921f8c063037206b416d43a58afe5a5c39483f080c712c4036806306de1e842bf86dd0af5018e00783a50ef6018a1d2c00f021606e40d686bf0d6e01b41d28b17090e1da424744878afe155cb4b43a580da003c1d2810b03721afc36286b709620fc43b484872c125c64247c0592bad121e08583e505e643221f8c57f0eb65a5a1d2c10b0d7e1adc37686ef090a355424895d6865717f4b8a41e18cfe1da40f041a381621ebc0d14319891e0fc2183c8b51be6099cb2641e18d6a0566086899281d348e495f923681530d1439a94fe80d3321c30f8bb0801f01b4074857f0af61e843f28069034216140b884b106de003c05887b500f32d9caea85fa801f01b4074857f0af619fc3b487e500d206e4ab195b703ce0c1c358800f0e5e02a4b13945528ae1332007c30700d206e403680e90fca56dc0f381b70342558c4fd81b30afe15ec3d0836f197e16140b884b10a2659b403f832b02b20e14287807903223c047b28fa30632003c7cc4079a0c63e047ef8f2900f2420c357415986de140428881e10bee099c0ac430781d201a49cf808300da1f94adb8f91036e0684ab189fb013606cc2bf857b0f420dbc65f867f0ed214040dc858502e212c43678fc70d3a55848b7807f06560784292889713d507861b785010a2207dc2fb86f3072e05660ac83a503220c620acc0790d3501fe05887ab0e221c7438c4069895a03a4258806d0afe16143f2857b0ed21e8424381730bfe4f2c0d691350d1e143c1c2852100d24fd41cd83170cda09cc4b7406980da03a42bf857b0ed2121c9e584ad0f4217fc89a868f0a4214940d381ad03560dbc28087e50b0a1aec3588069096228a44fc84770cde078403f907d04464c6c0d8855c80ff01b4074857f0af61da424393cb095a1e842ff91350d1e148435d86b10b0a14942808a2913f211dc33781e122c603ac0d581a709620e145cb80690a1e346c29f81ad038a1f94361846309aa1894736807f056e088c0bc84d1060e056426985c489ab02c41b79679044e135430887110ada0e1c643468f80da121c25680e9034e1614361868f0a6a07da347c487034e06b40d5806d0afe17fc0e280e90af61e841b785010fca161425686b100d212c4544853d2cf21bcc38782270732135483e855d874a1a3c0c6855c8d1f2d5c76d44d5966202c423187ab02ee18445ae8c1f26aa133c60b44ad81d201b42bf87e50b0a01a42588487035606b40f48fc91f8e48dc1cd883a890f03a43f2806905b5068e59887ab02ee121c5d1406981d201b4034877b0afe15ea034c06d0afe01a435880e90af61da43d081a30bfe4f2c08491352d35068e074857b0f420dbc03685010ed201a435d86b103462c5cb08806d02921da40df853909aa3e9a0d1c0e90af61e841b7806d0a021da403486bb0d861ac430694f50962144c0e18585079e13ec58b94df2c22068c33693bd08ee0fc41f985111dd614fc16e84ad0b330dbc2b78387166202c42318c8716fe1e248ec8711284d068e98b918b07c901a603680e90af61e841b785010cfe53d4258858500d217fc0f493c12a164d340d381ad032e3fac7e386cf0a2207dc01581e713023abc38791ab15ea068c0a3c36f074a051c18c818b0abb3f5480d834b20590c667b28f9906963eba0a3c0b108c61eac308818b1f8501a603680e90af61e841b785010cfe1da40348149037e14e426a8b170e0227e418c80c880d301b42c280e90af619fc3b481470d6a04344eb80692bad051e07494f503860f3c03685850af61e841b7867f0962144c7f58fc70d9e260434786a3028e0f941ce86f309f607dc29f850f070a45243b984ad8846157423188e70b32060c256477386de15bc05883870f12321c4889227190a2f6c5b895a1190515be2b7819120190e1e59880b108c60dfc8ef87b7280e14ca0fbc5010a223abc29e40e98ee603a441181f7096201b42bc83868bf717ec83043878d861a043d387290c561d3431c85850a020e1c685432ba196349419546dd8f4e16d624f94be83ef1dcc07481f700da12c42bc81a70a021e9c3a6862b0e5214f42c285f70db912ae5ab856c83ef03a436186b103ee2c1c207c681096201b46ec82db0dba0f341e3848d23150e1e2fb9245094503a61c385b90bfe03a420784931001103e34086cf0d461a74113438780da15fc03684b101d216d42558819070e124ca5f43879056103c1c344ab8d02126c24f8fc70d9e1a8c34e86dd093e1dec94591a5095639422dac82301d21a046ec82db079a0f1c93882671c31103e66a8681092654d42fb41f7893e20020a3c22927ea0f92074c0e9034e03a40d9806d0afe03a403681470292014c40c87a10a02155ca5f9443037a14dc2078eff05b602340fb83cc81d31a0407486a30d9e124c2da880180da12c4400483b84461512074c0e9092601b4a5f80e90b6a2066258937281d303a42dc86810d9e01b4af58cd50962206441585f70af21e9c41d872910d3140429e481981d201b42dc881881d301b4af58cd5096215fc0748823105617dc1c3c5010af2143c3d387291a1506ee8dc803b16b225f2074c06d0afe1a0436795eb19aa12c41c381c3290203a46ec87a710761ca428081ba870f01b42bf86810d9e197432f84b1104620ac6ec82db0f4e0f1c39483872165208e036857f103312c424f88018af21b76a5f87a687b3)))) (q (q (ReplayFast.packedGroup 6 0x510c532440fa9323b1212ec6a9085d088e3d780b0834715bc211419796ae470a0a4c03b007e3f2a03fc06d0afe003c0a4916b00fe06b40d381ab034216140d18197044656a40b993cb0bfe043ca2682fd218e19fc35195bb04ba0b8c97486f30dfe544c29e4223ab524f2c2ff916b0af207a433f86d30da21a7420796db0c79068e036800f029215fc8b5807f038a16142c3814381621a6c76287af2c9e243448991d70f6e3c8c21591510af2305a03fc07f00da16142c38149001e02c43d7822302e2050c99a95690a65050e0d18142844701b42c3807f0b0a05240078223266a29941c3c5792ba1088e1c38223053a4c9a111c3c3044642d203fc00f00da01fc2c2858701621ebc25881710a671eac37344b180fe003c53243879d8a02c43d7869b2c9e24348eb81a30a6641a40c28ede860f0f740bac26d246d01fe0a4800f070e4cd403f85792b6d01fe0078149070e4cd426083071b4a16643be869500da2cc42c28587001e1b4c368869d0d4659b403f81750476003c3dd84b103063af21c3c06d0b0a161c2e2800f0b3201b42c2858703450c1e0a4800f22c201b42c285870bf60e1c99a80b10ebe1ebc18381710f561a4c87b430781621ebc6d28599060e42d21c3c06d0b0a161c1c385c582e20e6e76280b10d361ebc50e4387801e052414390b4860f26743d5818720990a1e9938222829301a4007806d0b0e06cc0d385270a7205243ac861e829301b40348537037e06cc2bf85870292014c007857b22d63f6c3b940f9a88e0e5a034c06d0afe003c036916b00d206b40d0817301f251342ff810f00da161418390c7081e0e6c143857a860f01b400785870b0a1912034c06d001e161c07c877300d2050e34985990dce120c87b406980da15ec280800f0b0e16140a18069074217145df849f0f120c1c1e79705070d1e262c28171037205fc0be807f28aa1a744a5477380da16140078645878e191207cc06d0afe03e238cc23521451bb613392be8dcf37ac83446dd85b22d5a07cc00f00da45ac07c4693a0d206447d94645916a050c87b40f98c8a17fc07c83cd04ee01b41e383a1001e161c2c281a1035606b40a192392b5240bc86b90fd1e96088407882bf1c821f6473c468fa9ea391c8618ec28c8b01b407c800f0b0e191466980b1079a0e842c281b7028648e47a590d721fa0afc4468b77104e2daa322c0f900da161c30fc06d0742003c2c281430b3345d483441438162118c5988ceb19365b3c32240f981f2003c0d081ab035a050c183c8b5269e37ca0a1d0f721c640e47a9909b221103e6007806d0a2603e46f9907721ee438c183823b01f606e40d981b722123fec7a98143057e219a183c00f1be642d20e3d5630bf503e63418277001e01b42c3858501f222d47b98a2d2b4e1ebc183934f02e206cc0db87ab0d2641a487e8f4b1fea435c85c80fb038e298a183c06d001e22d418385850a02161c1e783dd037215ec09b86d30c1a510c29f859881f3003c036851320ee43dc871970d10621fb407c910902863fec0d990b481f306fc0dc8ffb01f240e2243c4871a4a3fdc1a390ba8bdb17b40c590148bf7154c2e2cdfd1d7606547c6455d8b1e58f40c78fd28aab061c7bd44d788261442056c05b242602b43f788e8885310a487644d59ff63d4c87b8d81217d134e2c79667208512c67988a4b20a912b66a78d8d030636aa176ca6b0aa902e67ff8f5521f643146c090e4815b40148018f17015a401a006ccbf172230b484e8e011c820bb4418882f0fda1f2ca3a88e9001a02e47484179857a05e2254c67f0da61b34350848fac6652bc27a4429a1d63d148748b0520510af632d897084f7434486790231e7e2c1486640af885202bc13d82bd1e1d10a67338ff31d25103e28086630d3a0e7c379898f0a790fc67388ec91d2a360476d421195d22e2c7d5419b8da21b4c34e966c82f31b4c3418e6b2a2e0aba0a3c9fb197e36944388dae80f31d446fa40638216123a007c07909a6018c007806d0afe01e4b9e840f0d7e1adc25882110f4e019c2808729297e342c26b88b5078e1b9caf94063801e01b42bf80792e7a103c03186b72d0a0b6c6ec82870fc901e6207806300da16142bf800f0d7e1b1435b84b107e21da43d0877b028e05c40d0807900fe173c39795fd2a6e57cc2148824828f01b4258800f0d8a15fc1f8877b0f42103c2c286c91bb2043c2ff814705fa5824111907d09a215e41118179166202c4231846b0d2e133c5a4819b182d051e03684b1001e1b142bf83f10ef6103c98d8dd9032e1e8403181471dc21844058414780da12c400786c50afe0fc42078dd9289a1404288877b0af2065c0d381ab27961e8403185850d7e1b2435b814685670acc0c681951ee10ace741818b1d3d073e6e4818b031a3a3a0a3d4a126361da425482b3238a1feca4e81cf028e28a2254d69f2752498caf594ef248a1c040a3c70f028d121e692834506863fa2207c06300da16142bf800f0962042c243840f049e06649e881c32ad2120c14784a90959134e3d0836e895b1adc2bf956902164e7c256876904be0162256c2112885121e3e19480881f01b42bf800f0d6e12c420785790ed2042cae8825f2d35103e36283f18f4e0e9639488c480c706e400781ad00da15fc35b8063074a0dbc3d0878b081e15ea1d2c00f0d8a01b41f8877b090e) (ReplayFast.packedGroup 6 0x237434f86f1014e19bc13a8ead05ee1fec24780d12386398c1bb834b06310dde82a8fa1031e3b3218ccbd5099e2f4a0efc13f001a003c1e48d890af606dc9188391061e0c6434f880b0d023104378884107b20e0a09fc00d001e06e40db81b3027e0ef441b8377090656dca9e855b010603ac238872f26d2089416c81de88e320642c54377801e04fc1de817106ee11662c2839a86ef04fc2bc813f0efa003c1de858b0d4259a401195f30de2029c093811f106e14540d981b7037200341bb851108e233043658459283a189421884b10aba0342238c3bd0a2a13942748f3d08e20cd4717873088e30cec0b781ff29e10dde350800f0a1e35dc17083770d961b44501845f0a52579c49d96cb067619b4102959528420fb220fd34b1c790dde6bb86a1001e12cc10b866f02da09d419d8cff040a1b1c3128eac827f003400783c90af60c3c1c8813f093e0ddcaa8858a827f00341e48391001e0c3c2bd81b3036e11e4aa8858b0a2614bc290916702b6124c66084b11bb638fc70089fd0876136c44488650fda107c00a813e87b30b84a8882fd14360b8a1b0c04d00922c0479c858f1e750c663b5869f05d50bb6209945085d71a0473b866e855319f48c9429faaf210cc2298fc6852319ac19d8bfb0e01099600692bf010201c404286630cb619aca6f866d0aca504468a8d290a41065e11d82eb14de0d82060c5270f85003600783c107760034b4b87a70d3e1a0c3b5878d0e8203040b993cb0bfe069c0d585870b1248e49e681970cde130c148857b091a12249bd826512465cf485342918d061dac34f866f0bfe4f2c1dd83c1053a0564b1a83191fd64b5c31e90a72b1d09966918feb03f20804ac7863c832f4f340b983c104ca0a3414a829104d215ec490924d07b1030600783c1001a1e9c3b5869f01820a5441540c1801e0f0400687a70d3e1a0c1dd878d0e821dacb4b80c10cde15ec236847108de161cb42893f0e02248428281f92b56429c65480a32cee587a060c00f078200343d3869f0d060eec3c687410ed65a5c3368265051a098c134857b0b0e5a1449087011aea0c4c20486e50946144423e87c32c3d003600682a9053a0a54060876b104e1d7a060c00d052a0aa414e800f07760f0406081092c6a17fc45e81a7035606b40e88dbb214e1be40d8866f05b2065c69680ff03bf2d5c7ab4197893612f47ad40c18182003c1e0800d053a15ec24f8491017e126c256819722ce149c290852306220c4c19881df12de01440a34197801e0f04006829d0ade162a060c00f07820034151829d0776026c2bd9563030206e40db93b70a2a127c060873f13f6008c4b68dbb0a2205b468a81790a420bb46a78df71b5634ac71d8e591c4a247460981570afa20720bcc16d1aee0dd2006c00f07760f040068197052e05e40d0817327965cf40d581ad0b0e1624853833b246215ec18984331b7d05e60cb828d053e0a5c006800f07760f04532800f0af61dac34f82fb10a6049c36581790675065e006800f032e4f2c2ff81ad10cd065e006876b001e0eec1e0869f1d7215ec2448493054a065c5324867a4621a7c341880b0d9a4b6c379932d0c790f663468d231952128c49084091a110dde2909166832f003c1bb818126f60c4c9d98525042e05b419d400d801e0eec00682f3032e0f62429c6c1091215ea1ecca65035a08a65ab8e4a832f0034179800f077606840dc819682f319bcb34848d00464dec22f893a824f1be40939668801b003c1e0800d045206ac0d692391c9615ec1ec81790d3a56d21ecc1c507820eec1d084cb07b120f6a8b851084532994006c683001e0f041dd8277034206e40db81b3247215ec41b84791dfe391c2c58513107a198c34e82af04520cd4006483d8a020eecada84930a2256d427586830a4a1564af98ebf13a120ee32e8655026e1b42415c4a10af51fce82787f2904f1a7c76148258d3e1a047e2959b0da1208e29196ca90331a04350959b1c8d200636895b50d0256da24ec76d2b8e3e5c133849c8ff319f4adf47d98b1e343c7ef45c58b8a1cc23e1cea116651eee350866f09661b423dad47f19ce365c0ca8d308f5f20f43d5c01b1b411e3e002808d23d60534a41801b0bae393224cc499091221023c4c4b31d691dce0158021005209a44a741e1a71207823afc6830d3e575c08694648c6f1e9c2aa43198fa2537c18c44b18c6e12c22f6c78d0f1e1d022aad0b50bda15547c6441988323caa349c6d327be1b422b3c6930ace061c0c88f6e8dcf214c39e4693a0b23e940c190248d0b11242238bce8c8b2e443428e1a8c3f1b0c25b969c8b8b3f1c2fc96ca8b6b3bd42bd45999242135a2b7ce470af50ace159907c8a673354401962489bf37a468e8dff1ba236046af442b951605fc01a407f8ff24172036c9b7032a3aaa007c07f00da10ac00784df06dd12c68448f8d1e623f9c94d86af2119003e25883c30856068403f800f0bf60c7ca9e44a98a0215e4b3a84a88963003c215806d0a664cd4258825f0ed21ca428089ea8a6714cc03684b10856068400785fb078e137e0be84df297d156e9d995f48a6710ac258807f00da0c7c2da939e89630dbc03f442b80da15fc03f8a6100da161403f800f08560dbc39485570eaa094c79a81990a0215e4a5f86270ab510ae036807f001e0dbc2bf8a650a02155ca21857a8847)) (q (ReplayFast.packedGroup 6 0x19c04fc65d0caa030202fc00d0dde017c04f80af04be1e6c46e81b90f161a5466b82ce815f027c02f800d0cce02bc1278123015a0a74241810b07920bf41ef8dac8247003437786c9101606e43c580c9853a1a52057c09f001a19742e686550b9e02bc97786ce815f003404f805f00ce05b42c38216813f017c006800507f6199433386fd0caa027c3cd9697015e1b24064839f0906368a064c00d015e017c04f879b0d9200141fd86650caa0f2414e84a30fc902be006800f00be027c3cd865d0dfa173432a85d3015e1b3c06483bb0e4103de03b80752269032637e8dbb015902be02f809f0f365a5c006807f002e001401f865d0cce1bf42e7800f06361b0c05783bb073e1a540db857b05be11e4270851b15ea519c74587bf0036212c7168e031bda358c1a29182815f01fc00b80050cce19542e783c90b12048c2bd847909360abc8b78dc70f5d02b600283fb0cca19546d1409f801e003437e809f2dea0cea04fc00d0cba1bf432a800f0d9a1b444d396ee80bf003402f94c71b5235340c1818f1b16120c682405f801a003ca63805e80ff01fc6ca81531aa101fe0a8815d1ab5017e32e865507421b3436881d52e525bbc126805f04be0ef46a086952df9017e11180bb0b9a173c6b68e111bbe0d1c5f08bdf17c62f7438186911ef10036006813f00fe017c2c394c9013d02ae351927c813f01fc2ff92db00be161428981ad0356069c9e581a1001a003c18d80ab278204249a695072e5e411c95f802d013e053413282fd1b5a26042178695093e05243f98d2d028e03fc22380ad11a102ae007800d00fe068402f85870b0a17fc0e280ab021e0bf4b038143079102ae03f805f0b0a161c0d681ab0342003400780ab21260af46d683bd045102ae0b981110b7a12a412280c880bf01fc2ff81a1001a003c02f810f05fa581c1e4877b001a003c03f81a100be043c2ff82fd2c0e0f2433f86a325b606b40d581a7279605cc05585892462202c50d84330de61bc4171833b025619b4135826f1ffa00d420583f92a2e4ba2055c58b001a003c03f81a100be043c2ff82fd2c0e0f2482392db279a06b40d58173015602bc2bc867f0d461b2c07b833b144626ac28882e304d6248207bc6ff06220c4c49f851107de34ca057c07f0342003402f810f0bfe0bf482380ab001e581c35182e525b6047c0d681a702e607141d084cb09c21b1c25984b70d82095413582cb1242181c398833306ae392c2cb88b3115a20848918c3f016235046de921d2bd20d0c5f4405f80fe17fc96d81ad02e60684006800f00be1624057878d0f360f246d6830f04e60a42057c69f0bfe4b6c9e693cb2462202c11686f30de207a419d883d2d6d017e03f94c900fe003402f84712699017e03f85ff25b606b40d581a703420034007831b01ee05d416c805f2cba464c7258d41015e011207bc58b001e01fc2ff92db04ca069c0d681ab1c8e15ec1de8b5701ed09969d48d270441017e02f8eac848b1bc428884930af508b634f8692815f02bc4c48718815f38ac0578ff312c63d2a0a3d0432012445c881896321dd01fe006807f027f1da492140c9879236b4187892a80ff01fc064800f027e0c3c1de96970f4e1e349679685208904fe064800d0ef60f2203fc07f0192140409f407f836e01fa09fc77b001a0f243d3878d1c2904b63c4858a80ff01fc3bd80c880ff03243d3869f001a0f241c8807f094256da03fc00d0792003c06487a70f1a4b3c2818589023e06cc27b87810d3e0e446c483a1063604b409f83350af6126428686811082051c03f414ba76a38f20a3c1470a8631a462c8c731cf62ce20a3cc9b18c631f473d8b4280ff33041aa85ef06f23c543248eef00fe412c39e8fe50b2a3e2445888af1c7a21bc8eb87b30fc60ebc51b830b0dae332a03fc5ef10ba052c1bb824506ea02248c886e700fe0adc1ed885f0fae010c71a8ef280ff345caf3807f057e207411a8b6b094e42a209fc00d0792003c3d3878d259e13dc34f8391061e36241d0831b067615ec24c850d08f21a044d5884105c61814890813f0296330468981470fb212020a3c5ef028e0d0c1a2858f1fb9052e5f18bd917aa39ec59241478c92051c845908711e6414a0a3c22d063104fe7778d9f1c26163c83d8f85095a3f8a096c00d0792003c06487a70f1a142c96740c9801a0324260848881a30f246d6830f2b76364a064c13f001a003c06881bf0192387c1ec85870b0a0f2453286951e4604b46d7858f02850326068813f001a051c2bc8a650192032c01480810295051e0df8053027e00341e48dad028e24d453284230a1e099212ec1670a56085c2644147801a06fc09f88c714c90346244814701a2003400785790a020f2496785252885051e068813f038600340a3848908e203420a3c3e10af20f22068c13f038600340a3858707c203441e44147827e070c006800f096216142bd83bd14ca1df40648db7019649b4b08802d00560214041936923560f9412e8146896315ec068c11f027e0034532877d019236dc065926d2c2200b44fd808505c2034426984b1098a10b2256d395278e4f72244c13f14c90f6629c8531259d077e88a858f222d04fe006813f0b0e077c41295b686ef0c641a5870c86333b2c0c78f9e83bf04fc006800f03be0ef43be85890a2a06e491885792ab6047c0d981b7106e) (q (ReplayFast.packedGroup 6 0x302122c5cf0ba2019c2ab8e090ea61d440fa8029000a0fec2e68a691c9e5cd4584423380ce08b63a98751030505d60ba83f50ac5051e6ae80050b9a051a114cdf303d907d600283fb0dde1bec37a85cd04960cd430b41ed800a17346798db313be388a0ecc3e10b15075600283fb0caa174c12595748377199c37e8655067a0ab453641a3867237ba0c9cd390dfa0ce454c418f9aba00141fd86650caa128c2e6971d1b662b7c54d81ed150104b60969711046a36c20bac04f00923482014c067005216f40ba410b8b7a019a014c0290f6a05d4ab1810a805300a43c586ef0cba06dc0dc8651031e1dec3cb80bb001e0ef445d8610831f00a43c581b900ce06cc00b81b70b9e174409185571c12001437e857b031e11e43a8874d00fe22ec007833b100e2bd43d7418f8372019c09185570dde19743cb8efd0b1500a62e785d100ce048c2ab8e0902ea174c4a38695004200a412f85b482eb019c00781750cba1bf432a818f0ea2237c19d418f82ea060e32e86550d9505d6033874d0ea6197437e8655001e0cec0adc8070da105261268336828f363c6cb8ce704fe369a0a1c0f913a102be37786fb0dfa1bd40d380ae825b5c446f141298dfa17342e995ad1425049e00283fb1c71048e2cd80668217430488f8d71031634c2074d4790c3a339c0c68d7081af16342bf80ce8047003c00680232d761a7c3b5800103660b6c2c38053021615ec34084a129be1f0ca2186ff1242076419e40238002003400781bf03664bd400081b3001a048c01180010366003406b810b0ca61adc3bf863681af00040d9800d01ae15e431b40d7801a00040d980230c6e19fc3bf80d709f603a42c28ec50d363c8c267839b02ee305a074c00d000206cc31b867f001e1dfc0de81bf023e03a40b290ad2e7d03a606b89fb09f6159c19c833f034642b411d8089010205340b3969b01d2032c350869d23521ac413b843306c21a140dd4023800206cc00682da80030004011869f0ed6042c0008023001a5aec2bd876b024e343426084912b3d049e011876b00021a7c00696bb024e15ec340961f00da1b42093c00f001a1a7c093849d02521e343c892cf258a4674a9e8071126904a6187869f100255a414c946308e9049e04d869f0ed657d42ad82c70f1a0a6440095c7230e265a011c001001a003c01181270eda0c3caef839d065a198c04e8fc528b24dcc15e4127804600340918023024e000408586a10d465204a3741278046000409386810af2126c3d386d1057a1a8c347946e824f008c000800d001e0c6ca7a81c3024e16142bd876f0cfe1dfc1f280d7056e1a8c4fd969b2c224da413b8567034632fc11d82e9106220b4417884719a2204c09483b723060294173412993f6106473c839a824f0004093858b0d424da4b4d412780460004a7a81c3291600340078637067219fc188831307ca162c23986a32d265842085c10b00b25a6a091c7690c6d045e016950e81af1ad4036c10d09365a6a011c001001a003c04d8023061e06e40be80f906a24a9c32d86630dda571cab486cf00e20034a2a800f061e1db449086e5259e14bc2fc873080470004006800f2bea0b1c14c80010136003400785152bea008c6c381290626558c03687690cae197c9a3406d813601b42bc95f680db15ec3d38e47288614842c54001801a000416d405f896e13d2000c00d001e06e4000869f2d7615ec340805f07d6331403692c5233a452c86396f30cda0bb2036ccc50ed6029c0c0812729c20b1c19c951109ae0e0cb4f96f280bf00040dc876b0d3e0034b5d857b0d02029c1f5800f00be4b1496c919d229619b42c3824b040a21842098533053e05f44b7807306e9017e3b5869f0af61a04053800d001e0604af985ed024e0b1c17582bd0672092ca888244800306e4006800f0002331402f92d9233a4da4863405f801e00340dc81b7000217ec3d386c903ea1b1466f8449198a1adc33f876913760fac0b88f23024e57ccb34833d0672045c9b494872a2205340c980d7040a57842ea82b708b233ec1978f230bf61b1466f86c919821e9c3b4858b0e6212942f5812300be01b411992a882471cc42f584a50ff61804aa881231a820ea460b96dd183630942a18eb6824713f47f0842520dd035e1798b568003003c00685fb0f4e1da40dc81b707d6035c000830f25b246740be8307229605fc3368f95049608141ba8073006a04b42978122825b19b4007858b126a4b3c398861f0b8900060b884590286035c0dc81b7172200346bd800f0bf61e9c33f876907d6162c35080a7024e57cc19e83390e62092ca88820502b6589c312812d096e337c9bc8b97047a0adc0a38d410002386c13e9049087e3bca0a3cd7b047a056c74284fd089619120a1c0d7001a003c2fd87a70ed206e41f5811f1e460c3c96c919d02fa452c0bf852f04960dd4336820500e600d4091c5072c71035e00681b91376003c1a8931b16ad017e42a8f2b1d6208cc06b400d80be069c00640c1ae6a5bf459f400d801a173402f86fd0ba6003c09196350181048e37786fb0dfa1bd40d080ae81830cec15185ff040902be0b981ab1251017e02f800d018202bc86d8122827f29a4171412383661e2a060c05f001a199c05780c1053a120c0df8dac8183003405796f500be003c02986fd015a310419d857b02ca3d72057c00d00be) (ReplayFast.packedGroup 6 0x1400986c9000a004c00b807d00d21bf400380790672201ca50825480f3004c0028067008f044c047400782261bf42e685d326c20cf4033845b12765292002c013002e01f40348029000a0fec2e685cf008e097cb92904100f22c1c0a380c11a72056c5528aa115462a6c30788db2e4608dc003407984be0e1a023c013002e01f403480bb000a0fec4b0807d00521bf42e685cf067a01e469c8925154a2a8455194770c1e011c0ad8d4b1b8208cc7064079830601e4033407d8dfa17342e9800f0f6a4d8419e4017802601f400b807f037206dc377825f2dea1bec37e809f06760e3c1e1409f8026044c32e8667027e5782047c45b127501fe00b801300fa0324089812300521bbc32e86650df61bf437a80670af23a6cb1989290a4e097200bc01300fa032408996f5024601a437786fb0dfa005c03f857b09d6019c49d838f032501fe00283fb0cce1bf41e68dad1882049c5b0401780fa004c091806902260694b7a82f305f20a2403f857b036606dc23c84eb002e1e3a03fc06900265bd40918029001a0bcc144807d0192204417c8277034a3a2c0ba8005007e019c45c814d02ce05b400b891f036a249c3de407d80d2197432a807d0ef61b2a03ec12300d2004c03e80ad00521974333865509061b2cb4b8dac80fb004c091829d015901a600980292e5a019a00ac00f159d004e091806700264f040574013802601a432a825f0cba173403e86cf002a1a543da8ced03da09e453f407d84be1bf42e685d3031e56b40fa406980261dec091802900ce197432a8ea10d9a0b3c89a80831aee1614254401380fe019c00981230052197432a8ea1013e4f1403486cf0b0a068491d807c80d300a432e86670dfa173432a85cf226a538c4d3824d048e34e403482ad291e16145538a7915262a7436d8a9e80ff004c0339461024600a432e86fb0cce1bf432a81ad1d42027c0d0812b073e01fc2de86ce80ff00a437e9135134e093413f83ca802b1bf42e685d302160822009c0150026048c32e86fd0b9a19542e9808f06721b3c03f8209026e354a047c0670026005432e865502da3a8403f81d508f6092c0fe407f8caa197436786670dfa173419e82ad0d2a08a467640158026019c01486fd0b9a173c22f913529c6269c12681ba8027019ca3081291d16048c014800d000a00fc2e78d19045a004c31081b3037211e400b807f28ce023c8b78dc72526006c00a8e031a3e350a047d46700fe005c7458005007e04b42eb88491b4d004e0918067025208b4a308e8b00520034002803f0dde197437d86fd0dea195412286cf013e09ac00b807f28ce247c494808f1d36004c23c87bd0f9602dc67394eb19c50916091865d0cce1bf432a833b079a0abc09b86ce845b00a468c865d0caa05b43d38ea109b104a6091802900ce117c89a85cd0b9e538c04f807f002e09341159461000a08b43618245025218840dc826508f21eaa094c6fd02461bec33386550ba604ac13e8128845b00a4033845f226a093409185cf0b9a538c116427f8246199c32a85d304fb16d4157422d8cce1954094883b055d063e12f818e815f068405741f5867a06ee69c81a3801e2a620c9c33b0795063e01486fd0b9a174cad6833d0b85049e12780290dde1bec37e86f526de4d6c494410b83aa0ce2003c0051caa001c68140c1ae4a00a437e94628177079401485cd0b9e2b4c56b8ad111322b5203dc3471bb900a603d85a1005205cc03d402980f602ec2de80288177049c03d92550053030403d86ef045a00a4b5c80110ead00a605d80c100f616cc11680290cce1bf42e686550ba64f042ff82b1040a0cdc085818e81830304093d017017600a437e81a28183030403d85b90e9e02ec33385cd0caa4f44b9e81090562075467681ed021702ec03d80290cce1bf44ad83970375030609386ef0eaa01ec9e58958817701ec085806700f61bbc05d80c10eae16fc9e08b07032501f637786f500f9064e2df8620818302ec033875103ea01ec2cd93c1289a030205dc06700f6197432a874d00221b4203ec1ab034e375203dc07b017601f40148807032508ce11b8ae280f702ec2e985cf2742093c033875302da1d4401486ef0466044c03d89530b9e393c4a44255800a17347138e611a0a09fc6e140bb80fa083c0338255000a0feca5f827d0996169405d427d80ce09543a68a7084ab095468c427984f209f4674425580fa019c37e8753067251cc12a4245800a10e42208e4880fb09143bd806700fa16bc2ab84cb017714fc01482910f3a02ea148c5cd0522173c90e8b0916062bdc58985910e361c2495a4291921a244c3d987b70b2258c2135c2a30d2909960ad8005007e18840d984791091091637782450eae183401486fd0b9a174c13294732b5a2b4412f8d6f15ad099612286fd067600a4b7d8a9880fb091403386ef0dfa01f43ab85b10ef60994403833b000a0fec3328655079a0a746d1415b82ae056a132c6550cba01f4367415b82ba34da03ec24500ce1bbc32e874d02b609947b0806708be1d3413581230aae1bbc2b0807d1ac909ae03382450e9a09540adc65d0caa056a132c029048a019c3a682650b9e17442ab8e0902ea00146d48e571b8635346c58e11046e19cc4ff4265848a019c3a6825580521ccc37786fb0dfa33746a68e112df60d9a060c6670caa0abc00283fb0b9a))))) (q (q (q (ReplayFast.packedGroup 6 0xec428e41cf8a0208ca0cfc587027106767de945b04920c320cbc19f2bbd065600680b8831b1a7431296be82c3477c8f740d7a3be1edc44994690b2a16440ce92108173003c05b80d7035a06840d581a706c202e40b096bb0af505860b08683032a4af42ff93cb03ce4bd496d8b570442137c0c68109278208a40628663005a504c20a83b9067106361c38397031a409c7ec8f1f1b02407a0cad3cb03ce4bd4a26973d067e0ce410081f926c21be437f8b571c961adc11a94e90a2105860f392f502c25cf419f820103f24d842a241618bfe079c34192f5257a4b6c11084aa829b035c05b81728173035c05b817301ae02dc05c816906c2587205cc0b9016e15ea05cc0b701ae17fc9e5837706c2069c0d581a1035a003cb5d867f0efe02e408f81cf02c2468c08782fd0d8a1adc36489c3067e0ce494581fb062605344b98d330b15058605b80b9023e003c33f877f06c25aec3b480d70bfe4d340d681a125ea069c0d581c502c2132c08881e90d861ad42cb81d105d612dc4e1833f06720acc456928b0de6448c206860303b64e5c5ab83972bca28540ca8b5916f505862ff934d25ea0c6c0fb8161031a065c7388e6712c639ba0cbc097032e0e5c769823b1cba0adc1b34197812e0dec1428c1b184a150c76a41619fda0e3c7518e691d4a3a4c74e8161068a0afc0cb438f9fda00e41c78f211e163c6c0b09049009624621c7c03900920e3c37190271fb240f4223815312310e3e04881951ede0a1615f823b1cb907de9a682b2839f4d3415985ff039e07448d1811103ee589c4e141f7a34619fc3bf96bb0bfe4bd40fb86b124fa382c25541f783a204448d196bb106a1a842c541cf8cfe1dfcb5d85ff27964d3497a89c3067e0ce4770863103f61bcc1898b570d46053450d927d05c6121c36286c919fe366c35384d11a661cd4142414d8de619fc3128805254a18249cb84c3130102e600783612d7602dc06b85ff269a06b40d092f5034e06ac289858503d2140405c814d13860cfc19c82b322ce17543798a230a7a17dc2f581cf0c6213440fb8d9a839f073c1cd818b081e063439a8e8c83ef112439a861b116e153205cc1e92d764d3497a81d1234603ac0fb872f0a6a50545cb916f05b212ac5ab86e301720e1c2238161072e00e41c743979da63a547388d811d910e3e0c68919204d0e1e76d818d20590dde06b934d06c2003c0d681a1035602dc0b58d150bfe4f34a2685870b0a54442bd83770a1e4a2c4e143778a7e4bd42bd87690cfe051c3bf850f06220c4c35889c31a6a26bc5ab95e505722da45b88b6b016218bc5bb4361816e0d821b3d3a91331035e1b380b7801e035c3d180b686cf008c1b0c20f0af50d5e0df9230819f003c1de80ce8687003c54a433784d23d02199c2bd05b90cbe20e8a4282871a0c0a1432d8d32001a18ccbc306710c2e39485070349034e2ba80d285af1a7c16b9642838f071c2aa4145828a00d2002c0050931078600281e085db00143b9406d800a01b2175c0050f110566002815885cf001417542d7800a1d7a000c0050001008e002802285a700143dd42c1800a0b02167c00510810166002805880c7001403142cd800a1f42163c00521b90ad600290f8856300149d54105800a0412156c0050be10a9e0028484854b00147ce42a1800a3f1214fc0051b710a660028f08852300141534289800a513a13fc0051cfd09f600295d6824b00140924279800a355a135c0050549099600295f284bf001451c425d800a0cca051c0050145095600282d2848f0014b344245800a176a11ac0052d3d08ce00288c2845b00144074229800a5a6a10ec0052b3507f6002894e83eb00148f941ed800a58aa053c005014d075600293c883770014acf41b5800a55420d2c005259d064e00282d6831f00141664183800a4eca0bac0050d81058e002943c82b700148594147800a14820a1c005231504fe002866e826f0014380413193ce2aaa096c3d31571034e2b980d2825307ec29d40d38b06034a056c6990159034e05b85810afe2b5c56c8acd01a62b7445f8ada824f1c4438e8ab682471a8c375410b881a081207bca23067503a656a80a5957a029455540d3959a477456440c9a8aa10aa060c67d0d9d02ee1178235212d004e3418267002502de2c6857f148d02be5c095aa815b2b3456384351595027e2c68a46811f091c50d407f8542574203eca9507aa2af203dcfd10da50146180805080f31aa410e406985163ff2033c0490f9901461eb8a72805303bc069400980120ad200bc4e312ed004e3b68990800f19e42dd4005800a01cc00380710262019a003c00500e601c401080770052048c009825f002e15942bc917700a21614b198006802f004c12f800500e200848bb8051002d004e03480050042004c4a3805080d3001401485cd0b9e25544a689451292005c38192c70e26183c29f943080a3048c002807300e201d403b80290cce1bf4006814301d1005e2db802901ee015c02985cd0b9e24f44a689451292183c0b14013824600a400280f70cba1954003800d00fa1b3a003c05100ae289401480f70b9a173c4a68945129224e43078612800b004c00281a702465cf4507801700d200a42e685cf000e003c8c78079154a2a845518a970c1e383403d8d6a80f3048cb9e8d38800f004c37e801702460014b9e8338800b) (ReplayFast.packedGroup 6 0x12d476b8e350faa1f843f6889f21ae0db418d8e3d1f5500de0d38fef000605540d681ab00160adc7a281a1205208940d888d304de541c76b8e350faa1f849d18faa8037002c15b8009034e3fbc0d0902903563d140d6804b000610dc00d90ef0a2e43ac2278453089a43b487890e901fe00fc73c87d52ae255dc86b82390a8e428467f82de803706ac00181a120523d1422d845708a243b487490eb07d25454210400b800608840d081ad2b5206b48738003044e48c45ab4009834240a40d58f45012e069c7f7811d035a439c00590ef01ca1fbc3eb800921da03fca9294d91cf2035487590af056e12944af81a12052069c7f7811d001643bc07287ef0fae06ac7a2800921da03fc0d690e7012e53648578e79056e43c4a6593a9214100260d0902900160024877400b834e3fbc0d081ad21ce06ac7a2800302d6006c01b8111001500de0d081ab003640a40d681a71fde000c876803700ae148c25a84c31dae0114874847f1896374c02085792c1636b459790e2808b148c1bb87d51ca63eaa01bc1ab21da03fc0d38fef1e8a43ac03d843b0d5e3eaa00dc45b08ae1144214400b99b2023485782d9058a16b2004c1a71fde047407287eb0fbe05c406993cb008a0d82001c01b21ce3eac00490ef000640a401b8355045606cc7f782110232093405490f08013021c04580d31f5600247f7800b0aca2d4c289800f0636079a005c0371f5600247f7811904561ccc005801b800606e48144009800640a400481211345000e001801a80173fbc0a9835521ce38741b2889e80070124001849b009a3d140778049000643b423c822b093e43a4220800b1f5501360248003001237dc260804d216e131ca40404d8132122c0dd847c8093000c23c8171006e3b5c1c7905f083605742d187cb0ffe467a001c009006e020c04580d3009a016c7a2838f00be417c077815d02e208ac041808b21da013c0248003094a4ddc3ea87c100763eaa024d05f1dae106c0244003a0be032c062802d085a144c00185371fdd000e077815d023a51d400187ef28024eec87182a32141013e2248441088e43c487490ef0a4618a2026c0870106034c02681d120bd013600480d3097643b4a7a8ed7045606f47f782eb2a450026004801b871e417a004c04d21d6013c01b822b02ba002476b91a7007203d400d8e4321d9006e0458083045600dc875801b009a40a40048ed7234e02d47a280d3097d02d607a803902ba031c05a90ec818f10ec02440b5809e034c27a84a526ee1f543e0889b087243bc28790e8801300dc0ae81c5003643ac115808b01a637dc14294f50af643b47a280b50876296c00440b5803643ac02780370456020c04580d31bee032c14294f525ca43b44fd800f0876347c7d5404d8366006c041939f009a068482f404d9fde00dc1aa81b91c3a3eac6c18ae0807b06f47a2401ba1d6013c01b822b009a3b5c01c801b20be069c7f78153007a43b4702843b24261ec40d087ef19a240a4a92811d1e8a227c0d490e6807b00dc00d905f034e3fbc0a9804d1dae11e4875849321d200f407681ab1e89006e0268ed708f243ac01b822b02ba03d405a90ed0926006c87440b5a1d6013c21d80b50bbe40a466880c729fa074e0db8f44818f06dc52d404d88f243ac01b849b093e43b487480c7009a417a063d0eb006e069c7f78153007a06ac07f407b8356296a026c15d01fa00f6115801a806f435c1c7905f018e43b407e8253006e01ec041808b010e2474857804d045600f49cf8833205100f686b824b04a600dc878803d093e4b4a01ed0d704a600dc03d824b214200f4041808b010e2474857804d071e417c06390ed01fa08ac15f87bd22e6530c18d800f2429031e01b808b01a648ec86b803703a60e3c82f84a50496094c6da90e900f6428401e80830116021c48e90af009a43c411580d31c8e1a846be80c707024d148148f4526ee1f5443288730f825344311815102be43ac3998fef0a5643ba0e9c0d314421a84159407ba1e2034c2248445087e43b487490eb14420fbc03d4037a1ae0e3c82f824b214200f4041808b010e2474857804d04a643c476b803703a606fc0dc81c11fde40a47a282190892112c222843f21da43bc874939121d5086607a822b0106022c06987b12a4602d466890ed08f253f425284f483a7417c0a881bf1fdd00de1c7905f1dae092c850803d0106022c043891d215e074c129822b21ce00dc7a28219037a3fba10cc38f0432417a192c1b7205108660a88ed701ea3eac6c18325039100de07a90af009a43c404882c529b21f5440b940304320d2c2f583271fde00dc877815f2d650e3e06985fe808b034c6fb828500890e1e18d800e870303d40778ed7268a3d121bdc08b045610b41f38b2086ef52dc9508f4501fe12949bb4367830657d21b0d3b11f550d1625b92a0864b1ffc3ef93b0861b0e9c55e42ed83663fba175c4470876110487790eb21d2131c29192a0857f055c7d542b39bee043424b8228850b251c34a923b04931a0c176423382324eec192948883db19fc0f6417782ee274c1bf86e10dd2477cac4864f0c8e59ea100c3d30e3a0dfc8ef95890c9e191c42b838083ef003c56c41e9ab2e2b5a03fc3d51431019e8b781d723565812031c11d069604f2024c091009203d401c806714750166031805900fd079e20f88e883b7)) (q (ReplayFast.packedGroup 6 0x1d45668ac90e2a512c451888f10de17a49be8071082e585430691b50e6e016a03acafd16162c5403a8a8c80ef2a142a18afd16162c5403acaed0cea101a012caf315f20094573407196262bec012cce52835001603884e109da00143ca81a50a020762002c00100ea01c427584ef09c213b401294410d3e0c3c340884f2a9e202c002808d134e3104b5b4005810e48c4abc86f1077600140b2817900ee0e0c167407781a2070a002c6f1061e0cec002800107760c3c1cf95a901a209cc10281c30816051203ac00100e213ac27784ed004a0eec187869f0bfe250c9e8858707c2297419d92310de20684abc8d912b52102c1024071861e1dac03a814700ea00942cd807100021a7c34086cb08be1b4412880250ed608741dd884f2462280c31e88032bce04a425181cb124501d61f086810d3e1b443658251109e202c91886f110061442039c84f001901c63b5838900a706d40ec4025804a161c000869f2c5e391c34086cd0da2117427780530ed60f844059231267a515437893cf014e4b64a71840b02fa00d2029c001061e1dac392884f0c86009e0a381d8804b0f84427830f2c2e4b1418795e7290e0ce2010c59f11fd000601081730001008605b8932800324cc05b80210ede15ec4998053016e000446b8933016e02440128583126601cc038805303a20002012c84f079e008449983e10b0e272c4f789ad13ee0eb40594021941a01c40398075015201dc4e880c72d0a15e449980a9016e02d40068809001e0f041d08021004a0f3c013827507c6033406a89f704020dfc4e7816113a9009e49980b5016e0034404867f0ed2008401380db08ee162c34f813e81b724cc05480b7016a003440483a10b12033406a89cb040227da06ac93313c6295c0598a4c819b24cc4d489c702ee26e2063c07300e215da05ac14d126502a64998053001e0ef43d1820f02e6000204cd1570f050246404858a80f70d2c9ea94d880cf1a8c02440658d2e0d7a031c71f0a860cba02fcad506b22a62018c027005a00c40198275005101765e583ad1555016e3828b0c80af003c55e405595462ad41408af6809b2b5c45a830d0099013e33b86970ec249cc48188fb10fa221c8919153235e481c3c181f105861b7c46a404d916a2a62024c683216e084c0dd82f31cbe0bc422e88f8808b323c5d9835917b901060ef9080807b29e454f9127153500de23184cf158d00a63b4867f03f9007601a840d0ff10066148865904f9002e2028132801317d426293ce8007002c7a2832500163d1400e90ed0012417c01b8ed701ea00643e5800321de00a47f7815101a604740c285a308f212ec875805d299d007601b80190f96000c87780291fde002c7a2800920be0074814884507fe144c28b94b721d500de00190ef0012417c01b90ed0b1e00f201bc00b1e8a00dc289800321de00a47f7851721d652dc874801910b2034c25d9521007f11e41f38468807b034c020803780163d14a7a800321de002482f80291fde007481483ff093643b200ec00b03a500660058f45003202643ff800321de002482f80291fde05444a390ed01fa163c0e640198ffe002482f800b1e8a3b5c07a8019036e106a00cc00920be00a47f781510391000e004905f00523fbc0a8800b1e8a06dc00e87ff00063b5c20d919e8007002c7a2800920be006487681c100523fbc0db9029023a054400e87eb027a38740b690e700c642bc17580fd0096000c0808cab12a6246c22b90f121d200fc3de82392142019ca88401d8fbe002c7a2800920be06dc81493e11f550066004905f00523fbc0058f45000600640b68fab21ae046401b90e71c3a00743f887eb0fd2212c3ef87fd0d4a0dccb7590a121c634f476b4037801607047a24029807a002e024800b205200a4004905f1f5600dc077800303663fbc08c804522b605b49234049801640a4004905f1f5600dc07780490a2606cc6538fee8093002c81482ed001640a4004905f1f5600dc0dc8049009a3b5c9db80291f5604ec01b80031bee142c57081371c3a1d2ca88404d82ae024428c4045a1c600dc004905f01de0c8c86b4029801640a40dc804d0b0e144c004905f008a43b4ab18ed70122439c0d98fef21de057c01b80ef00522fdc1eb8ad8809b002c814800920be011487695631dae0244877815f006e1464024c00b205206e48738037019a000c06984a50b161ab454a9231058a089c85740458012417c877803701de034c2c7844705a201062898138806f002c81482ed0012417c0698df7006e435c02090ef1f560644871800f001a1d4c3a5850b0209010600590290012417c84e956321da0544069858f088e047c289854b112a1fa44748faa806f002c8148037001e0c6c7d5841f179100de1aa813b03723872005c1710012417c0778fab1b4a002c00dc7df0ffe2e7a005cfab00124f8482f4009834e3fbc0d690e7001642bc1a580090faa1fb45e48faa8013069c7f781ab034240a40d690e70012002c857801b21de05ac7a282c505b2144c04b800301a639e471a80db01d603fc76b895321da43ac22d8217083a12d41e2898a80370d2c7a282c50a26055428b806321d61fc43f7881b0fae39e403280ff043643b42f59578801706b40d5800b0036077491b401b80160adc02a81a71fde0684814811d035a439c0d58f450006006c01b90ef02d6) (q (ReplayFast.packedGroup 6 0x5860938ffb1f7e053608c814f0037006c099413b844242fa097d113232e42fa07dc345221503d607a80fb1dd104ae1428dca824f069c0d9903920ee049c5aa8fbe822f43dc11b81172149049e07781bd1ea503ee71480fd01f603bc88790e31ea653d4260868d09160a3c0c9818f2901045e87b8e29046208ec11f90bf21c6444cab9951904a9042e14d85e12b5903fe21e8443221a0fbc88540c982fa06e406440bd88da104c9388573017a1bdc288962509c218cc26080ff2d9645dc2918116817b104c05e80810215001e55a8abb14f61a44003410bac4a4afc0da40bd8d0e104ca2992712276049cb1180bd145e06d205ec4130d0e49c4a298127227607ec085863508261a1c9389453024e588c2b9805b017a05e43a980fe824f1174271805a821749c431a84130d0e588c260913b03f615e4a29857324e2016cb9880bd02f201c407f94bf0e9a1d1c8b7812504ba069459784d5000503fe3439623098211b441182e0812714b40b1403980721f249c34039809600e42e585c90125038e019810a8127024c08e87a88197043402d40c587de12e424a95130bfa077492b813e815b077c0c381911ee9028e7be8abc813326f4064408b877a5732029cac9083a2b4a028c409038900f60958034805b1384350868116fa391a014c2f304c65942000c01300521bcc1de800f00022a5401e8579015a0ef40078a95077e1da4116802c80530ef40078001152a00f43c08575077e19fc3b4802900a204dc18a838d029a15e43bd802d03ce18e42ba8769026e014c02ad4bf0b15014e2bc85750a1e53a44c08bc30eaa3cd4213858a80a31da401e83bd001e000454a86990aea13dc280816101522ac41e791c7121a475c029805080530ef401e800f00022a5434c8769005204dc27b850102c22ac41e791c7121a475c2bc8051958e479c5664029877a003c0008a95007a0efc18a884d0ef648940164001877a0efc33f826d0d460f740e595bb2b521bcc0148001031a55640284029807a1e041de877b07ba56a413681cb005205840f781ed0cfe15d402a86612d9a123a02ac67f04da07b41ee81ef02c256a40e580292b761bcc02a86a30aea1da4045862d29d2144404c83850c1502660f783dd0d46026418382f7048600442ac81671421026678c80a30da1022e35183ed11fa0b8c17a80e31ebe04ba02ac6a30aea1e841b180ff03ce18e41f694e911fa14442b0814680a3038c171403d877a003c0fe85790aea0ef40078acf15b216245668ac70b0e29045648acb0fb62b4a009c5792c12083cb5d801321564bd40078a95016200b60938ac715562b3453f89e7224d004e33f95a5041e58249fa85790aea0f3c108802d135e004c1728037152a2b3c093934312261edc01e86252c4e57ac26581e10b2250ac5638213150900f61e7820f042200dc0939609152a4d0c487883f0af200f45558ad5158e01441098a992bbe29fa01ecad3006f15e405c40138af202e433f93f52c1200b44d78211041e029c54a8013061e03640ff817329220ce2009c3cf2b4a083c33f8575159e4fd405380370d8a179cb2993ed08221034287826700260e7417f86f3100a10bc55581272686243c437883f00be27641a7821502762c4429e8054806f569410781272686243c41f8575159e4fd42bc8769006e099c00983b3073a078417f9627158e0dbc555805f13b2434410a84cf15d500de1b781272686243c41f87f9007a143c19082030a92020c11585ff0196022c01b8aac8117017c180834f21a6415c86a8ecf17423e8a01bcab3224e29ea016c2112c120824102800f079e2a5434c95a5041e049c2ba8acf27ea029c2bc876906de085c1338013099a0e7410393a90de6022c041808705f2093440284f5076653cc062802d293a10bc288853f0aca0264289803704f5082610883cf041e58242bc82e5040a003c54a81272686243c437820923a6085e5638a7f0427449c5664209841e0b9410293f5014e15e43b482070412022c04183b3018a00b4a4e85110a7e2a64555825915a908169fa830f2bbe0364102824b06710846b5d820f016105ce187839d04e6029c206813d26de05ca0fec3e115b107ce2c48ad88353573400a40c18c6603020abc4e902a5038606a84e901c220348cb8332811306a4044815683e31c0c2a191f083cf1d5c3aa816d24fe0c7cb1986d283bf40440c58f8483a70af40c296ec83a34b14b1d41cd8f3225920e4c30906f9007638181f28003000400e4029800200a20e2c001066d06c6000830a8027000400940c980020322023c001008d06a60008642830b00043d64179800216620bbc001212105ce000839282c30004778415f80023db20aec0011a01055e0008f6a82a70004678415180023d720a6c00104fd051e0008e7c828b0004712413d8002361a094c0010dc90406000825e81ff00042f240db800215c2008c00100210356000895681a300044a840cd800207f2063c00109e102d600089408167000449f40a9800224d2053c00112610246000892e811b0004495407780020fda03ac001124501c60008920806b000401a405b80020232012c001000a1e7c3c8878d034a161c09c802503423bc2012c001000a1e743cf80230d021e443c681a50b0e13dc962879b0d3e1dac49a85031de214148ce81b5027e05c4053803507421184163802500ee) (ReplayFast.packedGroup 6 0x44ec568409581fe2a6406d8aab060202540688ad0812b1c9404a81eb0c1a0d543ce87568037240443789050e2a150c12c80d6802300442b98acf0af2006c58c80bd1596042c58a87150a8616245778df9065e290c4518b13082e21bcb5a9615161a183438291b4821700442bc801b16321c9405e8acb151e1d942c48aef08d637e445294190f3a2c34aa691ad152902f62bc801b0022161c58c401b80222af405e8a4f017a2af400d8573159e29fc33c83ab0b0e2b2c27c810b0e064cfc38a8543120a21d418480d682172b2c2038aec820f1c0c00e86d50c1a49c467240bd817a161c06dc01115b102f600d80110af22b2c05e8ac515222bc433c8406817b2b2c27c80bd11f648248f28ac8817b2cbc9a8877901a22cfa00dc1f30023004455e8acd155602f407f810702162a0c00d8ce501b62cfa085d1db28323392083c0bd283203fc5558acd0cf22b4406dc71d0e124d5c97f810b13cd02f607f8011017a29ec06d8a95156619e48ed8aa90eda09b40da8aae81b71a6455b870310ee21b205ec0ff0e3a02f453e8a87151a1c0c89491d102e21a04083826d0d4644b406d8a83073a0e846754107952a279c8ff93571222339491392712d6a18344e640bd8e3a03fc33c8107152a279c8ff890d0f664b1c98186d90e060dc457e8b0b08d62bb4b5a80bc820f2b3400880ff0cf2041c56a871d01fe1c0c97f810b82e207ba083cac315824b2c8ed8acb0b0a2afa07fc57915ad00462bc801115fe2a3c07f81070142243489995911571041e2bc8011025903fe2bc8379165d00461bc857900222cbc07ac3d306121c7442d401181ea0de42bc8ab3155e004407d80fd8b0a2b2a07dc71b09f24a0c47d87770c7e1904adc40f58af203d45598379002233aa07ac697146629fa00dd2bb01790046008801a8033043400c40f38ed60b5a056c0ad0c99012e277804a81db1afc15340eb8e0e0ff2072c3ad2b2d03163b683b28137034c2bd407b8b06067a035c07102b9012e0848dce80870b346c2403f938618cc84c403b8abe158402d401b95522ae41d58a7a802300441d68b2c80232c8c1da8bd080172f0c37980110ead002695f82b48007000c00480f520ed002600180eb1c5206ac7a980f301da03c48878ee921c61ae4114848b0559000e0938ffb1f7e04640a7801b008644440938ffb007e145c88685130016443c2238fbf029e00ec0258e290fc6484c00190f7046608c411d823f214a42fc871911303ae17f4195800902164484165813e8007049c7fd804b1f7e00ec0a780432222002c88784470fc6484c01f8517221a144c03592670b1a5cf4001823d045e04ba01fc0432222049c7fd8fbf023200fc3ee87e901c900fe0938ffb1f7e053c08c801b82660e1c09a400b824e3fec7df8119029e002c83b81c70035002e035858d007e002c886844f008644440938ffb1f7e04640a7804b1c52044427a868108f201ec2898541254210b4abc84c322160f9c34e837b1642100409f805b10c605a43f390f7026a08ec11f831b0be6438c889828b058101ee0938ffb1f7e2d34035858d0016443422781a10255002e01f806b0b1a010c88881271ff63efc08c814f009610f428b817300f6044404d910b001602e423c83870959002e0219111024e3fec28b843d1f7e04640a78cb727de002c23c86192cea444a01fc03f024e010c8888ffb096e443428b84a51ea63efc3578043222210f425b910c8137115407d403f80d6010c01f910d018a026a07dc22b022e05a402d40c5808644440938ffb0a2e06ac03dcfbf024e3fec0e38b4c807f01ac7df81271ff601ec5a6807b098e16340219111024e3fec7df8119029e144ca5b910b02661f8c435809b020e113ca90803f09e901ee021807b013706ac933407b838e06dc2d5844f025501ae03d806b0a262e0a03dc06b008644440938ffb1f7e04646e680432222049c7fd8fbf0232053c2238443089610f407f910f2216444c88681c7030a43dc03d81410fd61f7c04d85f31c79026e24994da80f7049c7fd8e29068e031485f406b80d6049c7fd8b4d1f7d01ae0219111024e3fec7df8119029e012c2898517221a04cc3f1806b29a652d407d910e80d7049c7fd8fbf0232053c09987e7113a010c888806b0aa201ec83b8ae10e6608ac1ad92db21ed01ee0938ffb1f7e0464a5c40438b36026c0d0814d221e41dc07e809b008604f40db850f1ea6442c0938ffb1f7e053c02581b9001e44241f5831b1c7a1f743f18cd10fd254a403d822b027504f60a6910f20ee03f40b0409b829a443c7df9039013641dc07e8b54813740e40a6910f1f7e026c7038dca813740e40938ffb1f7e04640a7813315c21f7466887f5035606b47a99109012e04f41e8817a8087010c0d081271ff63efc08c814f013604cc3ee8cd1008605ac15b814d221e40e409e8b1f1ea504f60798e788137010c15b814d221e3efc0938ffb013640e40b181ab001e3d4c18d814b1cf1026e0d08043856e053488781271ff63efc08c814f1c5241dc07e8b55207205e47a9801b0aa6026c0dc800f063656c471e81810a2a1f740c1813d19a205b43a580431a2a44320bccfbf20ee03f45aa81b7207105ce01d84032426003c3f1951a82c703f4079907703563d4a095d0391f7e38a4095414d82c616f40a64163aabe071a0a6cfbf20ee03d4093814d1ff5)))) (q (q (ReplayFast.packedGroup 6 0x45c9188ad30e3e049456a8543065e02f2092c01515320f3cb378abd039a294208bc015153201f41e7966f014503e625788910bd101f6566807d01f247bc09640f981f2005454c88a923be48a41bf8ad92d760e841de8abd03922aaa07cc00114fe005454c825b04ae2af45228a95077a49e203ec00100fa2b341bf91df23de0044563407d959a01f456c8171002a2a6407c879111fd03e627c8abd0b120f8c5648a9515564794454922913660e84b5d407d80fa13e42b588a92452000455e8a7f138a2aaa03ec51303e6034c0ec400180021e8408b92e500f90006092811715aa03a408b800115321c5c1e0826701f1049608b801514622a6208bc579001e0f0405c40fd87c24b42073c76901cd03c600a81a281cf1ca409b40db81a60032052c33117850246b9e86d280fb005454c406980b60514620890880cb1bcc3a5833880c3059c0924057879e1db432f866b16ae051c16f40538232581c051404580d2036a01cc3d1061209843dc8843059246fc1a6835301e208ec48b4015800200e43d0831b001e011456485850af22b1c0228ac9002a2b64566876306362b2c52984f90e36228c8ef837f079e04640739239033a0184555861515a1011656684a506361da40228df9159615e42ab916b05061ca408b8253033221a2022c01515b222948ef8d07244e244c1bf926f159601141b18ad2808b1ca41e7801515b2155c3aa92230c1a2b4447b9321041a29fcb56933500f9005618d8015008a1e641c38abd159a0c0c2c481cd15922a54130805300ae22944548887244e48a41be83cf2462161c56982d51595015e2c48a591591014e1d08286808b000401cc31b001e2b5200ac0010636003c1f0884f15a9000600085870636003c05e8acb01a61ccc00a854300721c5418d800f065e2b3201cc0010636003c01c83e114822b4a01cc31b00ae000418d800f0e0e1ccc0698303007209dc12d83a30b12019400a8ac915961c542a1805315a61cac520818d079e0df4093885109f2223c43789a1255a0114b1b405381a61ccc00a83030ece0c6c0078707159a13e438a85c70f8e17a201cc31b001e034c567806506361c1c0008303001e1ccc53f8acb0d161c542a1879b0b125aec566857915925ba41d084f914862b1c079836f1ad22aac5c7812b00a627942678cef115a0d5c6ac80390b2501962c3800182620c6c0078acd014a00040b8809100ca2b22048c31b001e034c567873302621c446b48707014a2aac000817d0122243c437873b0a8603f2048c7692da647fc90e8ac9152a2b4c2ee867f04da087c0484131863607da096c579158d04ae3b2920923ce15a45e9864b0f89049e0078acc81d721bc41c96bd2b9603aa07fc71f065d038e597812681b30fc476940cd866a4b7c0f140c98d461b3cab682a901fd031e1988136818b00442bd408789f21c8c946946880d30aec80c82c51e35009e5bd91f916ea4ce43c3920716ee1c6c5b591fb16d900660098019061e0af40624021861e1db41164019861e0cf419c812b00260084aef839d0cc609b403495e700310086187833d067204ac00981b9258a4674ad895e70cc601a400cc4ff06e9004e18780f92b9a004ca208021018e0c3c133957d019e088c0588ad515ae29fc08c87032c91004e01080190b52031c3d3830f01f209c41398351002605f4064858b096e05dc206833927060cf2010c0252d76026a00cc30f039e0c3c07c857f004202641878019018e009c3d380872dda04b4046c1510af5021e18781130256431a013c27104ce196ca2086c301b20d74071957480434b64331865b0032031ca43837504a61b3401085c12c3100860638019290e196c331837504a61b3418794c106aa0e541e7808d0e5e021c0108023004d021e06987a6804f02c45688ad326ca2b5200cc30f010e0234397826d04ce006404080c7004e4b64a3195e12dda545c8b34087861e03e200cc30f0d861af419e8019010e0316a23919c810f021c13382712aea16a42498f5a80331af406392d909ce1e9c187833d09c2059436486b5010e009c3b68019018a459c0718f3d03f603340be8508819b1db406682730069031e063836b25b1031e09880c6825f04bc6328c5918ce316c4658c5e825f04bc099cc6918ea31cc67291da825f04bc0998b7b193e1b6c6404133869224343d9813502662dcc9638b78826b2f749638be282670f5c4608c97191a3394384935682630da496c40c7861e1db411680c70262016c2728046826313a4023412f96362c945a38b3711822d02023c58b03b2213a013c30f0eda116c19c833d02da011c125805b018e13a409787530ea25bb4013919c825f0c3c6e2412d84a60522095c24f0ee1049e1e480028147028c56c411982622b6208bc283045a155c31383b8802b321c00a8117033e3c4a08bcc77000205c4567819f001e322c1de822317b615e40d48c4f16e2119c1eb92cc802b321c6448703033e322c3888c77002a05c497f4015990e067c7898c89022e2dc4b038014822f322c3818bdb23fe24343d98acf001e57fc9638b3d0d12320a085c75b0e4e286a07fc6531f25036e15d902681af1a0425140cf81a6008a04fc57f0b1a027c067820e812b19d47934011959a036c0088025012902f62c48ac8812b29fc07f8785153244e44808839012a2aac54c870b0602017c0ed832903ca) (q (ReplayFast.packedGroup 6 0x1a0c131931b0d4618ac1a08123089e056408686f902a60ce201cc0a7009209dc3998abd1556018c1d380f70d321c748ff89150072083410a83c515a5018e4d99229120e24543bc91ff161e50649988ae48093028c55e80370092018c55d832d14f5018e4d99229122a47fc56c4049812a02f405a86992d01005600a804901a2029c56886710e12162456485871596017e36a8acc80931a0c13b8abd00922a54130873300fe029c5558ad90e3a47fc34c89c912222454414803920f20854569404989e61a8c0248014802f205448683a72496488489b400586260c4405983ef0251000e069872d027202143958005002e000c55a8589156603fc5574003800a005c02f8b250e4a0034042872b0b12000c1da80e901ce03fc0464017800a017c59280850e4a150c55b808b076a005c47d92091806150c6fc858917d9000e3c6800280bf0014042872b0e4a16240758ab3155e2ad40318ab6800b01cc39280050e061c2c5db8025010100163c6879500e60214392870f0de6020404380050a86003c097805f25a21cec1d0936c810f1e343ca80730ec2021439286f3010200141b7800f020a017c54c8e0f15fa05c4180808680e716243ca8793010a1cac392807301fa00341c8813101be0284061809d08d603e207ec78d0de603f40018019022d04c600680df0142030c04e8a9508ca46ec2f440738f2a1bcc039839881d70f84962800e80e701cc05340858e5a02142c18c6a810b1cb439286f3010a2db4b0b858d0261021639680eb167202142c48c690db63162075c0850e5a1c94638872b18de2f5c379813316da1a0c075879525a103ae1d083bb175a2b2c9788901271a03ac63641338b1a1c9439686f32c2e04c60068aca810b1cb4042412f805a045c00140cb832e4b12054c0f30005015eab082ab242e59fcb45845d019500be0db81b90366167c3a287510e9e1e74017858b015214f4040805706d20dac0af8681025e48e4351907504ca051cab4844d0cd104be340883704420f14057851e8153167c3ce802f0a02162a02bc501034900be2cf8745005e069404080a92c2500be350859f0e8a00bc040868104c900be2c2802f0d4212943ce81b7037206cc0d0859f06d61d443a78657144e1b3c0978b5700ae48e422695692c4a0202097cd5f1c62367471b8e3302aa34442c78449023e1372062c075010102bea218080805f13940ab402b805600bc057400180020312096c00103d104ae00090a6824f000477e412580023d0a08bc0011be5044e0008dba8137000404d41058002583a07bc001265503ce00087a681e300041e440e98002303a073c0011809038e0008b7881bf000458a40c380022bfa05ec001151d02d60008ab8814f000456b40a180022c4a04ec00115dd02560008b18811b00045f7408b80023042042c00118e50206000857a80b70004061829d013a36b2026c0010ac2023201bc001165d00c615e809d267500b600083cc802f4d44963933f26622cfc5959419164d005600080e28023000400783c7009a000a004c0012bbe1db4187822d0af6581c0628009002a0c746328c7f193e2d145bc80a104ae1a6448888290d020044270862b0e4e3f0200ac0010eda0c3c11695df0af6581c062800900221c9c0d280a70152584c1d08c6718b603ec62c4011800215eca0c876d061e08b409781b5002209c40548289054a3354b79833a80231a043508016801350640008009002231fc6408b3b18f21c6c34b83b5012900460008df923be24140088c9f19262d1c38495fe80230004796831d06fd0026099800180021ccc00880d3001a00da000c015000200243cd8c9c8013004406980010cfe00343bf40018ed200440008031005a1a7c0048a550f421c94107867f109e09e4532402d81a603c43d0803100fa016c016858a80fb1ca42ab808880b703c401880d30b16000402d808b2bcd00c6078820f077a1e841b1800101a61da4042808100fa15e406f8139017a038407381470226468c1f280410a16162c09b80b50062539a070c081010a0f3c07040bd81e2083c3d080df0ed201f40408085077a1bcc37f9393020a039c33f80d30ed21acc8d182650179039e07887a1041e034c33f80df00fa29d42c540df8ed2037a070cb570d46051cb3e407d909e1e843b48725041e19fc34f827914aa15e40798a65002100b63d0820f0002016c723807c802b0054078820f0f421e040698769005a162c06fc72922d6140406340bd828e2804a37402d841e0ef43d083630f0219fc00080d30d4226342c28139017a022c1f28031086202d400bce47002e00b205ac6a10f42083c33f800101a61da403e805b14ea13a408d86cb0082142c06f96cb0e8e02d409b405b8f4219fc4c686a102a6016c06a86cd20023102045c7a1041e19fc000808b131a1a840a380e1121101f61b5807c817b1e8433f898d041e0ef41b18001079e18444ee814701170dac2bc807d8ac202943ae80f7142d0056069801101e2008c00a8c25077a06840d692f4802b31f4008820117c10046008800114fd0046008807d1596161c56c4011802a1e0403e80010ed22b345658a990a021c5c073944501d22b5456983bd0022171c348921d158e2444233867b12ea4c9453b407d8af202f456c8acd002a2a6403e8ac708ce56e434c8a950116028a05ec79b01a62b3403e83cf159e) (ReplayFast.packedGroup 6 0x162a005c00505b6130434a8003001e4bf419c833f0df2002c84c879d01da03241f28b570159002e3199020800b02dc00785ff000a002c08493c127a20ce44e186332c05002e0028011016e17fc001800f25fa002c3518015002e0ce44e186f90cfa18cc09f9603289a16f40034017ae7a4f443a7811101021a0436740158d46001405b85ff001e000c01f80152e7a4f442ec810317820b72008c69f0f3a1c9452e4005816e17fc001800f25fa00dc05496192afa1dac34f89c306260c4433e80c5027d000e33586630006001400b801105b6016415092bf00623f1c06080830e9e270c0074011802e00b400b8003003e1e943ce8010803f005c331866b003e0a84018401f800a299200bc005000619b4331866b0cb6050c0dd806f002e0a54146804d00361e7475c80812dda13bc249815f142e18ec01d401b87ca2d5c50340178cda198c0a1806f000a000c33582db051e0a4c021806d06d600e402b400b87ca00dc2a240058006198c32d80050f4a1e742ff800f035606b4005801b002e00dc07880b91dc22d5c00f973d289a017419c401f8156218431589c302be1b3a00bc00b0036000c00287a5035a06ac2ff826d004e375c08d82b9008a01248328a5f03122e4a005c003000a1e940d681ab034e17fc3ce866d0cc619ac13b81430376266c5ab800b052a09ac14695e520ca3f3405d82e9106220b43f08cd1002e036471a8f051e3e3ccc00f8f48802f1e949e8874f022255b2005c003000a19b433181430f3a19ac0dd8b570f4a17fc4cd81ad0356069c00780b90016005c038c15f00731d3cab640178cd619b40dd86630286010c2b690650249002eb9e92ea800b19b43318005028601bc069801700725cf4005833880730af40e985bd0631005e3368663028601bc335826b051a0af40e985bd014a0cea002c00f01a60014078866304e209b418785ff023653ec0e98cae800b034c002973d03a500162ff803e800719b4331866b019e005c001806f01a6586402180db2afa0cfc11a8004802f00e4078826d071a00b4331865b002e00340268c4105f9005e067810f02220af401280168073033c00d866d0cc6196c01c8083021e04449b4800f23323f1c19f89c30bc6035c0404039819e003cabe86ff016e00e48b196190bfe0cfc26b820a8037042495f4005862609a4331866b0cb60204002801b0b7a0ee2031c1b50101017e0d595388067020405780bf00e100ae019802a80a758d408940518d0605d41574011801203c2003cfeb0e9a331a000c0a700a2001c5658001000e00443c08053159a50ec07d870907421e1456895cd283204644668ac680a7001c008826700021db40298ac9053e56f42308a950d3256e4566405380023cb4566405195aa2b34000800725962b2a003cacd00021e04003805f0b1a018c39987110e06000c07992ff14fe01440b8867900a64c22031c00115562b5403a871d00c501d648691c90f662b1c963941915a1018e000964f1215017e2bf8ace800f00040038ee68003000456c85870021000656c80d30002153c001405d8152016e5e186c52c0501460378003025d013e07883388037006c03a81f91a45006e2518051027d000e1a8800f01a6000c02d876d0006006c54a81d50101006e00184a506a20de415b806306de03cc08c81d1037206b40df81c1205e41a47fa8f4b023a03bc04b87d326ed000e56783511532000c079869f07c2161c040805d0742006a001c00306a209dc5648063159e029c56a80b100be1a5c02796d30e722b1c486860d0f6649c4b6b401b814e2b545668acb00be006c3ba407389360202037c00f157a00442c3858515922b340538ad901ca33aa031c00f1ad1017e381881e804f018c2a780e30eda2a54007830f00e623ec8918027079e017c58d83b500de08b45b6407381c62a540079353258e2c6c3448b7280df018c2a78b7b01c603ec5b74063952a018c5bd8025804a003a031ca95016e1e0454a800f01e600640068a94804b009401c405fa58a0d0a02ed45525a20c5c080405b8d5607d4040404d8b3e1672024cb5900dd00e605b81948053120c02d401d879e1b72001c00307c2202a00ac5a72abe005404887531c89005600a93d0802f034c079401180222b2a00ac75126d100460088abd014e2b6400a8a95002e28d453f4017959a005454a8abd014e004456c871b0fee243489987cf15321ecc8eb91ef158e44f4b6b40158022018c0088acd15b2029c07d80a700222b6456682f309f21c6c55e83a1025a59cc5688709257100460148589014e00540088ad515922b1c0f8807a802300a400a8ad500f62b3401485891592029c00b801d020e0044af88ad08053029c2cf8acf0f3a2b5438a85430b122b24566801d01fe290c30692b115a5005e381867100bd001e00a879d157a028c0538029000e00e402e8abb156a236400b8bdd12d22a6201cc0150f3a029c0148007157a01fc4e4922f153224344b487b32dad001e0518abd006e001c07a8ad8805300543ce8039152a18ac1a08073024612dc03f8341002a1e943ce8039152a18ac0398123089e01e41e280a701462af400b8a990092021437c8029021a054c0894029824600a419a804d02150216091844f04c61a0c35181bb02b20fcc014842d066a0e9203fc0150f3a2b62039c0150f3a018e56c8037157a2aacb538a7e8093))) (q (ReplayFast.packedGroup 5 0x48e45ab8683001601bc19880110a2a06840048007002a1d14394811f0b1601048a0824909ca01a200ac00d01a6000c078868300de002c19a8331106e14540c18367018e0714040807700a2056c14c4011801a034c005800700061d443a584f30306060400880f10aae09242c54011800e0034069800b0ea213cc3a580150561003600380030372213a005c0070022003402d806f0016013a006c003036e00440028017023e007c00d8003001206cc003801d09be003406a8027021a010435d87430d620992013ceff01350036008800700de1d74b018339001a1f9200fc1b90005006e003806f003618ec12096030675006e003806f143618ac08540178012001c0018de10c56035407081b900de001c6f087290eb21b0c362862b011e002406a8003002e04840d795f50229005e0038de10e521d6436186c50012035400181b7000e1ca4001811509be0d9a008c017000600449db81128023001c2ab8010802f01bc19c8015800e155c37c806f00ca000c1b38011824e162a005c33b052e0ce2004c0070ac20014003806f06d6000c0d9816e800f033c002c1a10007034c002868300120204001846f0812140c97091630a21000e001800b010206d4004800f2796004400b8007016610bca22842c80230204004800500be00240078005002217fc341800300160204246813f0d3a089cad5850d034e0052003c081000a002400780cb0006005c0598007005607e4029812b2e7a0bba00bc0810012017c00240078102002400785ff2796002c059803500d64dec4a18093279a51348b1800700950056059803c8023002400186a300220012005c00b0cbe0024002800300230bcc0d581ad05bd002e3b586f90eda00245ab83e51a7e35fc0c581891c2e014c67c4009800a008c004879d001e577c00882f30015004601180090f3a000c0408011002a06d42468054802b00440118009001e020400295df0f3a000c0dd829f00360f94a40858b093e387c8b34011804600240078081000a577c3ce865f0df201c419d833905460034315801b011e43fcb56400d874a33542c5400980460034004800f000a0be417d95df00161c9401d808880170014182801b16ae00a405640098046003427980050d06000c16980090022066c00795df2b56006c005855700650046007802309e60024002868300060b4c00695df0036043403e800a801b13cc03380048017047c2798009000a577c00d8b5707ca52040e1807309e61b4c020874700c10026001869f05ce0202002c0050016027c00780f10a9e0022005c0d3001a001605b80050046001405b800b0aaa0b6c001879d0ea2020405785012c26) (q (ReplayFast.packedGroup 3 0x20c2ec80cd0d460bdc06e400b800e000c00480190722034c3b680108013001c069800302fa05fc3b6801f00120694006800b0722004603180468017001ca2a800a801b008400340098e861d14394801f000e002406980030eda02040068391036a162a006c681000e0264a2a919d002650542048f591f8d002e28180348013153c012400780de001c00680d300160da40048003034206e400880b90d02054400a80170d461a845ab858b13761ca41b34017800e000c1238265048a1d24365401580de001c00680d3001600540014011801a034c001800b000e01bc0088015805e13ca008c00d01a6000c0dc81b701e2) (ReplayFast.packedGroup 1 0x4007800706a200140698023000e000c0bf830f001200641c8838b001606c403e916b0aae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36981 : (runProg 6 (evenMask 217) (s36981,get4 s36981 0) p36981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h79 h91 h96 h106 h109 h110 h111 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36981 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3471,(R Z7264 u64 64),(R u1 Z4 1)⟩,⟨Z908,(R (R Z4450 u32 32) u96 96),Z908,Z908⟩,⟨(R Z1734 u42 42),(R (R Z5483 u91 91) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,Z6502,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z168 68),Z3679,(R Z7460 u64 64),(R u68 Z168 68)⟩,⟨Z1097,(R Z4756 u78 78),Z1097,Z1097⟩,⟨(R Z1945 u46 46),(R (R (R Z5631 u32 32) u96 96) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6736 u74 74),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z361 68),Z3876,(R Z7722 u64 64),(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R Z4883 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6010,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6890 u74 74),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4204 u32 32) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1471,Z5263,Z1471,Z1471⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6262,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3211,(R Z7071 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7331 u64 64),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),Z4490,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1788,(R (R Z5515 u32 32) u96 96),Z1788,Z1788⟩,⟨(R Z2691 u56 56),Z6550,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z212 65),Z3735,(R Z7511 u64 64),(R u65 Z212 65)⟩,⟨Z1118,(R Z4793 u78 78),Z1118,Z1118⟩,⟨(R u110 Z1970 110),Z5662,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6769,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3984 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,Z5086,Z1299,Z1299⟩,⟨(R u111 Z2216 111),Z6074,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3014 57),Z6927,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4294,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1500,(R Z5325 u91 91),Z1500,Z1500⟩,⟨(R u111 (R u110 Z2484 110) 111),Z6322,(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,⟨(R u120 Z3301 120),(R (R Z7106 u64 64) u74 74),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3577,(R Z7387 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4594,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z5575,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z6610,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z270,Z3782,Z7597,Z270⟩,⟨Z1141,(R (R Z4818 u78 78) u109 109),Z1141,Z1141⟩,⟨Z2013,(R Z5818 u109 109),Z2013,Z2013⟩,⟨(R u120 Z2901 120),(R Z6805 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z517,(R Z4025 u78 78),Z517,Z517⟩,⟨Z1344,(R (R Z5122 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2247,(R Z6138 u74 74),Z2247,Z2247⟩,⟨(R Z3078 u64 64),Z6972,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4358 u91 91),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1544,Z5387,Z1544,Z1544⟩,⟨Z2500,Z6394,Z2500,Z2500⟩,⟨Z3353,(R Z7137 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3611,Z7434,(R u4 Z150 4)⟩,⟨(R u53 Z1038 53),Z4669,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R (R Z5603 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z6710 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z317,Z3833,Z7650,Z317⟩,⟨Z1180,(R Z4844 u78 78),Z1180,Z1180⟩,⟨(R u120 Z2059 120),(R Z5958 u74 74),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2921 57),Z6839,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4140 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1415 u32 32),Z5228,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2284 106),Z6202,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4416,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u79 Z1595 79),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2599,(R Z6448 u64 64),Z2599,Z2599⟩,⟨Z3415,Z7192,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R Z7286 u64 64),(R u1 Z9 1)⟩,⟨Z915,(R (R Z4459 u32 32) u96 96),Z915,Z915⟩,⟨(R u106 Z1743 106),(R Z5493 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2663,Z6513,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z172 68),Z3691,Z7468,(R u68 Z172 68)⟩,⟨Z1102,(R Z4761 u78 78),Z1102,Z1102⟩,⟨(R u110 Z1952 110),(R (R Z5636 u32 32) u96 96),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2786 117),(R Z6740 u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3880,(R Z7740 u64 64),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R Z4889 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),(R Z6030 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R (R Z6900 u64 64) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z657,Z4230,Z657,Z657⟩,⟨Z1475,(R Z5285 u109 109),Z1475,Z1475⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6286,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7077 u74 74),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7342 u64 64),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),Z4510,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1805,(R (R Z5520 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2696,(R Z6568 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z219 65),Z3741,Z7547,(R u65 Z219 65)⟩,⟨Z1122,(R (R Z4799 u78 78) u91 91),Z1122,Z1122⟩,⟨Z1990,Z5719,Z1990,Z1990⟩,⟨(R u117 Z2845 117),(R Z6778 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3990 u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1310,(R Z5095 u91 91),Z1310,Z1310⟩,⟨Z2223,(R Z6098 u64 64),Z2223,Z2223⟩,⟨(R u121 Z3028 121),Z6935,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4316 u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1508,(R (R Z5340 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u111 Z2488 111),(R Z6346 u64 64),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3317,(R Z7113 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3585,Z7401,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z4614,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),(R (R Z5587 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),Z6630,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3789,(R Z7622 u64 64),(R Z279 u78 78)⟩,⟨Z1155,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1155,Z1155⟩,⟨Z2026,(R Z5831 u109 109),Z2026,Z2026⟩,⟨(R u120 Z2905 120),Z6809,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4032 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1353,Z5135,Z1353,Z1353⟩,⟨Z2261,(R Z6150 u74 74),Z2261,Z2261⟩,⟨Z3087,Z6983,Z3087,Z3087⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4370 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5409,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6406,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3372,(R (R Z7144 u64 64) u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3635,(R Z7443 u64 64),(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),Z4690,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1881 53),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2749 117),Z6715,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z330,Z3854,(R Z7666 u64 64),Z330⟩,⟨(R Z1205 u56 56),(R Z4853 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2066 120),Z5974,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2928 57),(R Z6847 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4158 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1435,(R (R Z5235 u32 32) u96 96),Z1435,Z1435⟩,⟨(R (R Z2316 u46 46) u47 47),Z6214,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7048 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z873,(R (R Z4433 u32 32) u96 96),Z873,Z873⟩,⟨(R u1 Z1663 1),(R Z5449 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u122 122),Z6460,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3422,Z7217,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,Z7298,(R u1 Z14 1)⟩,⟨Z928,(R (R Z4466 u32 32) u96 96),Z928,Z928⟩,⟨(R u106 Z1752 106),(R Z5506 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2669,(R Z6530 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z176 1),Z3721,Z7477,(R u1 Z176 1)⟩,⟨Z1107,(R Z4767 u78 78),Z1107,Z1107⟩,⟨(R u110 Z1959 110),(R (R Z5641 u32 32) u96 96),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u53 Z2817 53),(R (R Z6747 u64 64) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3884,(R Z7762 u64 64),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),(R Z4895 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6044,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u57 Z3000 57),Z6907,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z664,(R Z4254 u91 91),Z664,Z664⟩,⟨Z1481,Z5297,Z1481,Z1481⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6298,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u111 Z3247 111),(R Z7085 u74 74),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z7353,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),Z4526,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,Z5533,Z1815,Z1815⟩,⟨Z2701,Z6580,Z2701,Z2701⟩⟩,⟨⟨Z243,Z3760,Z7578,Z243⟩,⟨Z1126,(R (R Z4804 u78 78) u91 91),Z1126,Z1126⟩,⟨Z2004,(R Z5731 u109 109),Z2004,Z2004⟩,⟨(R u120 Z2890 120),Z6783,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z461,(R (R (R Z3998 u32 32) u78 78) u96 96),Z461,Z461⟩,⟨Z1315,Z5106,Z1315,Z1315⟩,⟨(R u111 Z2228 111),(R Z6110 u74 74),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3050 u91 91),(R Z6945 u64 64),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4326 u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1518,(R (R Z5345 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u110 Z2492 110),Z6358,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3327,(R Z7123 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3593,Z7413,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4626 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),(R Z6652 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z297,Z3799,Z7637,Z297⟩,⟨Z1161,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1161,Z1161⟩,⟨Z2034,Z5838,Z2034,Z2034⟩,⟨(R u120 Z2909 120),Z6819,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4042 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1365,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1365,Z1365⟩,⟨(R Z2268 u42 42),Z6174,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3097,Z6999,Z3097,Z3097⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4378,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1564,(R Z5429 u91 91),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6416,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3382,(R (R Z7162 u64 64) u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,Z7447,(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),Z4708,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),Z6722,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3861,(R Z7687 u64 64),(R u4 Z340 4)⟩,⟨Z1211,(R Z4858 u78 78),Z1211,Z1211⟩,⟨(R u120 Z2073 120),Z5986,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2937 121),(R Z6855 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,Z4182,Z599,Z599⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5240 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R Z2321 u47 47),Z6234,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7057 u74 74),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z887,(R (R (R Z4437 u32 32) u96 96) u109 109),Z887,Z887⟩,⟨(R u65 Z1692 65),(R Z5463 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6474,Z2635,Z2635⟩,⟨Z3428,Z7238,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7320,(R u65 Z20 65)⟩,⟨Z940,Z4478,Z940,Z940⟩,⟨Z1770,(R (R Z5510 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2681,Z6538,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z202 65),Z3727,Z7499,(R u65 Z202 65)⟩,⟨Z1114,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨(R u110 Z1964 110),(R (R Z5646 u32 32) u96 96),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2821 53),(R Z6763 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3950,Z7798,(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),(R Z4903 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2204,Z6062,Z2204,Z2204⟩,⟨(R u57 Z3010 57),Z6919,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4270,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1496,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1496,Z1496⟩,⟨(R (R Z2480 u46 46) u64 64),Z6312,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3291,(R Z7096 u74 74),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3566,(R Z7361 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4546,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z5556,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2709 120),(R Z6598 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z251,Z3775,(R Z7587 u64 64),Z251⟩,⟨Z1134,(R (R Z4811 u78 78) u91 91),Z1134,Z1134⟩,⟨Z2009,(R Z5794 u109 109),Z2009,Z2009⟩,⟨(R u120 Z2895 120),Z6791,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4008 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z5118 u32 32) u96 96),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u111 Z2234 111),(R Z6130 u74 74),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3074 u64 64),Z6965,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4340 u91 91) u109 109),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R Z1526 u32 32),(R (R Z5350 u32 32) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u110 Z2496 110),Z6374,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3339,(R Z7131 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3599,Z7424,(R u4 Z144 4)⟩,⟨(R u53 Z1030 53),Z4649,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1860 68),(R (R Z5599 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z6672 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3806,Z7643,(R Z306 u15 15)⟩,⟨Z1176,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1176,Z1176⟩,⟨Z2052,Z5862,Z2052,Z2052⟩,⟨(R u57 Z2916 57),Z6829,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4126,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1398,(R Z5220 u91 91),Z1398,Z1398⟩,⟨(R u106 Z2272 106),Z6189,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3101 u122 122),(R Z7015 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u65 Z843 65),Z4394,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2581,Z6428,Z2581,Z2581⟩,⟨Z3388,Z7179,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,Z7453,(R u68 Z164 68)⟩,⟨Z1087,(R Z4752 u78 78),Z1087,Z1087⟩,⟨Z1924,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1924,Z1924⟩,⟨(R u53 Z2762 53),(R Z6732 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3868,Z7699,(R u4 Z347 4)⟩,⟨(R u120 Z1221 120),(R Z4874 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u57 Z2095 57),Z5996,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),(R Z6873 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z619,(R Z4196 u91 91),Z619,Z619⟩,⟨Z1447,(R (R Z5245 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6250,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R Z3183 u46 46),(R Z7066 u74 74),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z895,(R (R Z4442 u32 32) u96 96),Z895,Z895⟩,⟨Z1706,(R Z5478 u91 91),Z1706,Z1706⟩,⟨Z2647,Z6493,Z2647,Z2647⟩,⟨Z3451,Z7252,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R Z7271 u64 64),(R u1 Z5 1)⟩,⟨Z911,(R (R Z4452 u32 32) u96 96),Z911,Z911⟩,⟨Z1735,(R (R Z5485 u91 91) u109 109),Z1735,Z1735⟩,⟨Z2660,Z6506,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z169 68),Z3680,Z7461,(R u68 Z169 68)⟩,⟨Z1098,(R Z4757 u78 78),Z1098,Z1098⟩,⟨(R Z1946 u46 46),(R (R Z5632 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6737 u74 74),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z365 68),Z3877,(R Z7726 u64 64),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),(R Z4884 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6022,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2947 57),(R Z6891 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z653,Z4206,Z653,Z653⟩,⟨Z1472,Z5265,Z1472,Z1472⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6266,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7072 u74 74),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3533,Z7332,(R u65 Z25 65)⟩,⟨Z966,Z4494,Z966,Z966⟩,⟨Z1789,(R (R Z5516 u32 32) u96 96),Z1789,Z1789⟩,⟨(R Z2692 u56 56),Z6562,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z213 65),Z3737,(R Z7521 u64 64),(R u65 Z213 65)⟩,⟨Z1119,(R Z4794 u78 78),Z1119,Z1119⟩,⟨Z1973,(R Z5672 u109 109),Z1973,Z1973⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6770,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3986 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,(R Z5088 u91 91),Z1300,Z1300⟩,⟨(R u111 Z2220 111),Z6078,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3015 57),(R Z6931 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4303,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1505,(R (R Z5327 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u111 Z2485 111),Z6326,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R u120 Z3304 120),(R Z7107 u74 74),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3579,(R Z7391 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z4598,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z5576,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6622,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3784,Z7599,(R Z275 u78 78)⟩,⟨Z1143,(R Z4823 u78 78),Z1143,Z1143⟩,⟨(R u111 Z2014 111),(R Z5821 u109 109),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u120 Z2902 120),Z6806,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4027 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1346,(R (R Z5124 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2248,(R Z6142 u74 74),Z2248,Z2248⟩,⟨Z3083,Z6976,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z752 79),(R Z4362 u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5390 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2507,(R Z6398 u64 64),Z2507,Z2507⟩,⟨Z3355,(R Z7138 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3613,Z7437,(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),Z4674,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1874 53),(R (R Z5605 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2745 117),(R Z6712 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3837,(R Z7651 u64 64),(R u79 Z321 79)⟩,⟨Z1181,(R Z4846 u78 78),Z1181,Z1181⟩,⟨Z2060,Z5962,Z2060,Z2060⟩,⟨(R u57 Z2922 57),Z6842,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4142,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1418,Z5232,Z1418,Z1418⟩,⟨Z2287,Z6206,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7038 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z859,Z4420,Z859,Z859⟩,⟨(R u79 Z1599 79),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2602,Z6450,Z2602,Z2602⟩,⟨Z3417,Z7193,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,Z7295,(R u1 Z11 1)⟩,⟨Z916,(R (R Z4462 u32 32) u96 96),Z916,Z916⟩,⟨Z1744,(R Z5497 u91 91),Z1744,Z1744⟩,⟨Z2665,Z6514,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z173 68),Z3694,Z7469,(R u68 Z173 68)⟩,⟨Z1103,(R Z4763 u78 78),Z1103,Z1103⟩,⟨Z1954,(R (R Z5637 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u117 Z2788 117),(R Z6742 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,(R Z7747 u64 64),(R u68 Z372 68)⟩,⟨(R u57 Z1253 57),(R Z4891 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6034,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 Z2953 57),Z6901,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z658,Z4236,Z658,Z658⟩,⟨Z1476,(R Z5290 u109 109),Z1476,Z1476⟩,⟨(R u111 (R Z2448 u109 109) 111),(R Z6290 u64 64),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨(R Z3237 u47 47),(R Z7080 u74 74),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,Z7343,(R u65 Z29 65)⟩,⟨Z970,Z4518,Z970,Z970⟩,⟨Z1808,Z5523,Z1808,Z1808⟩,⟨(R u120 Z2697 120),Z6570,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z225,Z3756,Z7567,Z225⟩,⟨Z1123,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1123,Z1123⟩,⟨(R Z1998 u47 47),Z5720,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2846 117),Z6780,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z3992 u78 78) u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1311,(R Z5099 u91 91),Z1311,Z1311⟩,⟨Z2224,(R Z6100 u64 64),Z2224,Z2224⟩,⟨(R u121 Z3036 121),Z6936,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1509,(R (R Z5341 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u111 Z2489 111),(R Z6348 u64 64),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3319,(R (R Z7117 u64 64) u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3586,Z7406,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z4616,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R (R Z5589 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),Z6634,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3794,Z7633,(R Z280 u78 78)⟩,⟨Z1156,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1156,Z1156⟩,⟨Z2030,(R Z5835 u109 109),Z2030,Z2030⟩,⟨(R u120 Z2906 120),Z6813,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4039 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1358,(R Z5169 u109 109),Z1358,Z1358⟩,⟨(R Z2264 u42 42),(R Z6162 u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3088,(R Z6991 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4372 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1551 u78 78),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6410,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3373,(R (R Z7151 u64 64) u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3637,Z7444,(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),Z4692,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),(R (R Z5618 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),Z6716,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z334,Z3858,(R Z7672 u64 64),Z334⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4854 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u120 Z2068 120),Z5978,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2929 57),Z6848,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4162,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,(R (R Z5236 u32 32) u96 96),Z1436,Z1436⟩,⟨(R (R Z2318 u46 46) u47 47),Z6226,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7052 u64 64) u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z877,(R (R Z4434 u32 32) u96 96),Z877,Z877⟩,⟨(R u1 Z1672 1),(R Z5451 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6462,Z2613,Z2613⟩,⟨Z3424,Z7221,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,Z7301,(R u1 Z15 1)⟩,⟨Z930,(R (R Z4467 u32 32) u96 96),Z930,Z930⟩,⟨(R u106 Z1755 106),(R Z5507 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2670,(R Z6532 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z180 1),Z3722,(R Z7478 u64 64),(R u1 Z180 1)⟩,⟨Z1108,(R Z4768 u78 78),Z1108,Z1108⟩,⟨(R u110 Z1961 110),(R (R Z5642 u32 32) u96 96),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2818 53),Z6748,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3885,(R Z7768 u64 64),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),(R Z4896 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R u57 Z3001 57),Z6910,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z666,(R (R Z4262 u32 32) u96 96),Z666,Z666⟩,⟨Z1484,Z5311,Z1484,Z1484⟩,⟨(R (R Z2476 u46 46) u47 47),Z6302,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R u111 Z3254 111),(R Z7087 u74 74),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,Z7356,(R u65 Z33 65)⟩,⟨(R u4 Z980 4),Z4530,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,Z5539,Z1816,Z1816⟩,⟨(R u120 Z2703 120),Z6584,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z248,Z3761,Z7579,Z248⟩,⟨Z1127,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1127,Z1127⟩,⟨(R u111 Z2005 111),Z5742,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u120 Z2892 120),Z6784,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1319,Z5114,Z1319,Z1319⟩,⟨Z2230,(R Z6114 u74 74),Z2230,Z2230⟩,⟨Z3052,Z6950,Z3052,Z3052⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4328 u91 91),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1519,(R (R Z5346 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u110 Z2493 110),Z6362,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3331,(R (R Z7127 u64 64) u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3594,Z7418,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4638 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R (R Z5593 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z6654,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3800,Z7638,(R Z302 u15 15)⟩,⟨Z1162,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1162,Z1162⟩,⟨Z2035,Z5842,Z2035,Z2035⟩,⟨(R u120 Z2910 120),Z6820,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4043 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1367,(R Z5215 u91 91),Z1367,Z1367⟩,⟨(R u106 Z2269 106),Z6178,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3098,(R Z7000 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u1 Z814 1),Z4386,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6418,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3384,(R (R Z7166 u64 64) u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3645,Z7448,(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),Z4722,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2759 53),Z6725,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3862,Z7688,(R u4 Z341 4)⟩,⟨(R u120 Z1212 120),(R (R Z4868 u78 78) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2076 120),Z5990,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2938 121),Z6864,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z606,Z4186,Z606,Z606⟩,⟨(R Z1444 u91 91),(R (R Z5241 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6238,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R Z3180 u64 64),(R Z7058 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z888,(R (R (R Z4438 u32 32) u96 96) u109 109),Z888,Z888⟩,⟨(R u65 Z1698 65),(R (R Z5473 u91 91) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6486,Z2639,Z2639⟩,⟨Z3430,Z7242,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7321,(R u65 Z21 65)⟩,⟨Z942,(R Z4482 u109 109),Z942,Z942⟩,⟨Z1777,(R (R Z5512 u32 32) u96 96),Z1777,Z1777⟩,⟨(R Z2687 u56 56),Z6544,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u65 Z206 65),Z3729,(R Z7500 u64 64),(R u65 Z206 65)⟩,⟨Z1115,(R Z4787 u78 78),Z1115,Z1115⟩,⟨(R u110 Z1965 110),(R (R Z5650 u32 32) u96 96),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2822 53),Z6764,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3954,Z7801,(R u1 Z392 1)⟩,⟨Z1288,(R (R Z5060 u32 32) u96 96),Z1288,Z1288⟩,⟨(R Z2210 u47 47),Z6066,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3011 57),Z6920,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4282 u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1497,(R (R Z5319 u91 91) u109 109),Z1497,Z1497⟩,⟨(R u111 (R u110 Z2481 110) 111),Z6314,(R u111 (R u110 Z2481 110) 111),(R u111 (R u110 Z2481 110) 111)⟩,⟨(R u120 Z3292 120),(R Z7097 u74 74),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3568,Z7364,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4548,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5558,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2710 120),(R Z6600 u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z254,Z3776,Z7588,Z254⟩,⟨Z1135,(R (R Z4812 u78 78) u91 91),Z1135,Z1135⟩,⟨Z2010,Z5800,Z2010,Z2010⟩,⟨(R u120 Z2896 120),(R Z6792 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z493,(R Z4014 u78 78),Z493,Z493⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R (R Z5119 u32 32) u96 96) u109 109),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2235,(R Z6132 u74 74),Z2235,Z2235⟩,⟨(R Z3075 u64 64),Z6966,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4342 u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1531,(R (R Z5351 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2497,Z6378,Z2497,Z2497⟩,⟨Z3341,(R Z7132 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3601,Z7428,(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),Z4650,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z6682,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3808,Z7645,(R Z307 u15 15)⟩,⟨Z1177,(R Z4838 u78 78),Z1177,Z1177⟩,⟨(R Z2053 u56 56),Z5868,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2917 57),Z6830,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4130 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1403,(R (R Z5222 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2278,Z6190,Z2278,Z2278⟩,⟨(R Z3102 u122 122),(R Z7021 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u65 Z845 65),Z4398,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R (R Z5436 u32 32) u91 91) u96 96),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2582,Z6430,Z2582,Z2582⟩,⟨Z3390,(R Z7187 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3674,Z7454,(R u68 Z165 68)⟩,⟨Z1088,(R (R Z4753 u78 78) u91 91),Z1088,Z1088⟩,⟨Z1925,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1925,Z1925⟩,⟨(R u53 Z2763 53),(R Z6733 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3873,Z7700,(R u4 Z351 4)⟩,⟨(R u120 Z1224 120),(R (R Z4878 u78 78) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2097 57),Z5998,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2942 121),(R Z6877 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4198,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1450,(R (R Z5246 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),Z6254,(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,⟨(R u110 Z3200 110),(R (R Z7067 u64 64) u74 74),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z899,(R (R Z4444 u32 32) u96 96),Z899,Z899⟩,⟨Z1712,(R Z5479 u91 91),Z1712,Z1712⟩,⟨Z2648,Z6494,Z2648,Z2648⟩,⟨Z3456,(R Z7256 u64 64),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3475,(R Z7277 u64 64),(R u1 Z7 1)⟩,⟨Z913,(R (R Z4457 u32 32) u96 96),Z913,Z913⟩,⟨(R Z1736 u42 42),(R (R Z5486 u91 91) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,Z6510,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z170 68),Z3682,Z7462,(R u68 Z170 68)⟩,⟨Z1100,(R Z4759 u78 78),Z1100,Z1100⟩,⟨(R Z1948 u46 46),(R (R Z5633 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2784 117),(R Z6738 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3878,Z7736,(R u68 Z366 68)⟩,⟨(R u57 Z1244 57),(R Z4886 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6026 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2948 57),(R Z6892 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z654,Z4210,Z654,Z654⟩,⟨Z1473,Z5267,Z1473,Z1473⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6270,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R Z3233 u64 64),(R Z7073 u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,Z7333,(R u65 Z26 65)⟩,⟨(R Z967 u91 91),Z4502,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1790,(R (R Z5518 u32 32) u96 96),Z1790,Z1790⟩,⟨(R u120 Z2693 120),Z6564,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3738,(R Z7530 u64 64),(R u65 Z214 65)⟩,⟨Z1120,(R Z4796 u78 78),Z1120,Z1120⟩,⟨Z1977,Z5691,Z1977,Z1977⟩,⟨(R u117 Z2843 117),Z6774,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3987 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1302,Z1302⟩,⟨(R u111 Z2221 111),Z6082,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3026 121),Z6933,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4310,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1506,Z5331,Z1506,Z1506⟩,⟨(R u111 Z2486 111),Z6330,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R u120 Z3307 120),(R Z7108 u74 74),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3581,Z7399,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z4602,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z5585,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z6626 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3786,Z7600,(R Z276 u78 78)⟩,⟨Z1146,(R Z4825 u78 78),Z1146,Z1146⟩,⟨(R u111 Z2020 111),(R Z5822 u109 109),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u120 Z2903 120),Z6807,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4028 u78 78),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1347,(R (R Z5125 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2249,(R Z6146 u74 74),Z2249,Z2249⟩,⟨Z3085,(R Z6981 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z758,(R Z4364 u91 91),Z758,Z758⟩,⟨(R Z1548 u96 96),(R Z5394 u109 109),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6400 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,(R Z7139 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3620,Z7438,(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),Z4676,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1877 53),(R (R Z5606 u32 32) u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2747 117),(R Z6713 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z323,Z3840,Z7655,Z323⟩,⟨Z1182,(R Z4848 u78 78),Z1182,Z1182⟩,⟨(R u120 Z2062 120),Z5966,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2926 57),Z6843,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4146,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1419 u32 32),Z5233,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2293,Z6210,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7042 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z864,(R (R Z4422 u32 32) u96 96),Z864,Z864⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2607 u122 122),Z6454,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3418,Z7197,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,Z7296,(R u1 Z12 1)⟩,⟨Z917,(R (R Z4464 u32 32) u96 96),Z917,Z917⟩,⟨(R u106 Z1746 106),(R Z5500 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2666,Z6526,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z174 68),Z3696,(R Z7473 u64 64),(R u68 Z174 68)⟩,⟨Z1104,(R Z4765 u78 78),Z1104,Z1104⟩,⟨(R u110 Z1955 110),(R (R Z5638 u32 32) u96 96),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2789 117),(R Z6743 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3882,(R Z7753 u64 64),(R u68 Z373 68)⟩,⟨(R u57 Z1254 57),(R Z4892 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6038,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u57 Z2955 57),Z6902,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z660,Z4246,Z660,Z660⟩,⟨Z1478,(R Z5291 u109 109),Z1478,Z1478⟩,⟨Z2454,(R Z6292 u64 64),Z2454,Z2454⟩,⟨(R u111 Z3243 111),(R (R Z7081 u64 64) u74 74),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7344,(R u65 Z30 65)⟩,⟨(R u4 Z973 4),Z4520,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,Z5529,Z1813,Z1813⟩,⟨(R u120 Z2698 120),Z6574,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z228,Z3758,Z7576,Z228⟩,⟨Z1124,(R (R Z4801 u78 78) u91 91),Z1124,Z1124⟩,⟨(R Z2001 u47 47),Z5722,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2847 117),Z6781,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z446,(R Z3994 u78 78),Z446,Z446⟩,⟨Z1312,(R Z5100 u91 91),Z1312,Z1312⟩,⟨Z2225,(R Z6102 u74 74),Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z6940,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1510,(R (R Z5343 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u111 Z2490 111),Z6350,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3321,(R Z7118 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3589,(R Z7410 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z4620,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),Z6646,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z3795,Z7635,Z281⟩,⟨Z1158,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z1158,Z1158⟩,⟨Z2031,(R Z5836 u109 109),Z2031,Z2031⟩,⟨(R u120 Z2907 120),(R Z6817 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z546,(R Z4040 u78 78),Z546,Z546⟩,⟨Z1363,Z5192,Z1363,Z1363⟩,⟨(R Z2266 u42 42),(R (R Z6166 u64 64) u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3095,Z6992,Z3095,Z3095⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4374,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5424 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6412,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3375,(R (R Z7157 u64 64) u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,Z7445,(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),Z4702,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z6718,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3859,(R Z7677 u64 64),(R u4 Z335 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4856 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u120 Z2070 120),Z5982,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2935 121),Z6850,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4166,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5238 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6230 u64 64),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7053 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z882,(R (R Z4435 u32 32) u96 96),Z882,Z882⟩,⟨(R u1 Z1674 1),(R Z5461 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,Z6466,Z2623,Z2623⟩,⟨Z3425,(R Z7226 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R Z7306 u64 64),(R u1 Z16 1)⟩,⟨Z935,(R (R Z4468 u32 32) u96 96),Z935,Z935⟩,⟨Z1761,(R Z5508 u91 91),Z1761,Z1761⟩,⟨Z2675,Z6534,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z181 1),Z3725,(R Z7482 u64 64),(R u1 Z181 1)⟩,⟨Z1110,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1110,Z1110⟩,⟨Z1962,(R (R Z5644 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u53 Z2819 53),Z6755,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z384,Z3886,(R Z7786 u64 64),Z384⟩,⟨(R u121 Z1279 121),(R Z4901 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,Z6054,Z2193,Z2193⟩,⟨(R u57 Z3002 57),Z6912,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z669,(R (R Z4264 u32 32) u96 96),Z669,Z669⟩,⟨Z1487,Z5312,Z1487,Z1487⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6306,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u111 Z3256 111),(R (R Z7094 u64 64) u74 74),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,Z7357,(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z4534,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,Z5541,Z1817,Z1817⟩,⟨(R u120 Z2704 120),Z6594,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z249,Z3762,Z7582,Z249⟩,⟨Z1128,(R (R Z4808 u78 78) u91 91),Z1128,Z1128⟩,⟨Z2007,Z5752,Z2007,Z2007⟩,⟨(R u120 Z2893 120),Z6787,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4002 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1325,(R (R Z5115 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u111 Z2232 111),(R Z6118 u74 74),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3072,(R Z6958 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z745 79),(R Z4334 u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1520,(R (R Z5347 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u110 Z2494 110),Z6366,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3335,(R Z7128 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3595,(R Z7422 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z4642 u109 109),Z1023,Z1023⟩,⟨(R u68 Z1857 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),Z6666,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3801,Z7641,(R Z303 u15 15)⟩,⟨Z1163,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1163,Z1163⟩,⟨Z2039,Z5846,Z2039,Z2039⟩,⟨(R u120 Z2911 120),Z6824,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4044 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,(R Z5216 u91 91),Z1394,Z1394⟩,⟨(R u106 Z2270 106),Z6182,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3099 u122 122),Z7004,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z833,Z4388,Z833,Z833⟩,⟨Z1568,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1568,Z1568⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3385,Z7177,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3647,Z7451,(R u68 Z162 68)⟩,⟨Z1070,Z4730,Z1070,Z1070⟩,⟨(R u117 Z1913 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),Z6726,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3864,Z7692,(R u4 Z345 4)⟩,⟨(R u120 Z1215 120),(R Z4870 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2078,Z5992,Z2078,Z2078⟩,⟨(R u121 Z2939 121),(R Z6868 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z608,Z4190,Z608,Z608⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5242 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6242,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7059 u74 74),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z890,(R (R (R Z4439 u32 32) u96 96) u109 109),Z890,Z890⟩,⟨(R u65 Z1700 65),(R Z5474 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6490 u64 64),Z2645,Z2645⟩,⟨Z3441,(R Z7247 u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z7322,(R u65 Z22 65)⟩,⟨Z950,Z4486,Z950,Z950⟩,⟨Z1782,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1782,Z1782⟩,⟨(R Z2689 u56 56),Z6546,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z207 65),Z3732,Z7501,(R u65 Z207 65)⟩,⟨Z1116,(R Z4788 u78 78),Z1116,Z1116⟩,⟨Z1966,(R (R Z5651 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6767,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3978 u78 78),Z7825,(R u1 Z398 1)⟩,⟨Z1289,(R (R Z5075 u32 32) u96 96),Z1289,Z1289⟩,⟨(R Z2212 u47 47),Z6068,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3012 57),Z6922,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4286,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1498,(R Z5320 u91 91),Z1498,Z1498⟩,⟨(R u111 (R u110 Z2482 110) 111),Z6316,(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,⟨(R u120 Z3295 120),(R Z7098 u74 74),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3570,Z7365,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4552,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R Z5565 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2716,Z6602,Z2716,Z2716⟩⟩,⟨⟨Z258,Z3778,Z7592,Z258⟩,⟨Z1136,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1136,Z1136⟩,⟨(R u111 Z2011 111),Z5816,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u120 Z2899 120),Z6795,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4016 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5120 u32 32) u96 96),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2239,(R Z6134 u74 74),Z2239,Z2239⟩,⟨Z3076,(R Z6970 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4346 u91 91),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1533,(R Z5355 u109 109),Z1533,Z1533⟩,⟨Z2498,Z6380,Z2498,Z2498⟩,⟨Z3351,(R Z7135 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3602,Z7429,(R u4 Z146 4)⟩,⟨(R u53 Z1033 53),Z4654,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1863 68),(R (R Z5601 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),(R Z6686 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3823,Z7646,(R u79 Z315 79)⟩,⟨Z1178,(R Z4840 u78 78),Z1178,Z1178⟩,⟨(R Z2055 u56 56),Z5903,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2918 57),Z6834,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4134,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1404,Z5224,Z1404,Z1404⟩,⟨(R u106 Z2280 106),Z6194,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3104 u122 122),(R Z7026 u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u65 Z849 65),Z4402,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u79 Z1593 79),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2585,Z6442,Z2585,Z2585⟩,⟨Z3412,Z7189,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3675,Z7455,(R u68 Z166 68)⟩,⟨Z1090,(R Z4754 u78 78),Z1090,Z1090⟩,⟨Z1931,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1931,Z1931⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6734 u74 74),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z352 4),Z3874,(R Z7704 u64 64),(R u4 Z352 4)⟩,⟨(R Z1229 u96 96),(R (R Z4880 u78 78) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2100 57),Z6002,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),(R Z6888 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4201 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1469,Z5259,Z1469,Z1469⟩,⟨(R u111 Z2432 111),Z6258,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u110 Z3204 110),(R Z7069 u74 74),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z901,(R (R Z4446 u32 32) u96 96),Z901,Z901⟩,⟨Z1718,(R (R Z5481 u91 91) u109 109),Z1718,Z1718⟩,⟨Z2649,Z6498,Z2649,Z2649⟩,⟨Z3469,Z7259,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3486,(R Z7282 u64 64),(R u1 Z8 1)⟩,⟨Z914,(R (R Z4458 u32 32) u96 96),Z914,Z914⟩,⟨(R Z1738 u42 42),(R (R Z5487 u91 91) u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2662,Z6512,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z171 68),Z3684,Z7463,(R u68 Z171 68)⟩,⟨Z1101,(R (R Z4760 u78 78) u109 109),Z1101,Z1101⟩,⟨(R Z1949 u46 46),(R (R Z5635 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),(R Z6739 u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3879,Z7739,(R u68 Z367 68)⟩,⟨(R u57 Z1245 57),(R Z4887 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2123 121),(R Z6028 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),(R Z6896 u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z655,(R Z4222 u109 109),Z655,Z655⟩,⟨Z1474,(R Z5277 u109 109),Z1474,Z1474⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6274,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7076 u74 74),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3538,Z7334,(R u65 Z27 65)⟩,⟨(R Z968 u91 91),Z4506,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1802,(R (R Z5519 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2694,(R Z6566 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z218 65),Z3739,(R Z7538 u64 64),(R u65 Z218 65)⟩,⟨Z1121,(R Z4797 u78 78),Z1121,Z1121⟩,⟨Z1984,Z5706,Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6777,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3988 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,(R Z5090 u91 91),Z1305,Z1305⟩,⟨(R u111 Z2222 111),Z6094,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3027 121),Z6934,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4314 u91 91),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1507,Z5333,Z1507,Z1507⟩,⟨(R u111 Z2487 111),Z6342,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R Z3313 u96 96),(R Z7109 u74 74),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨Z88,Z3583,Z7400,Z88⟩,⟨(R u68 Z1006 68),Z4610,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z5586,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),(R Z6628 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z277,Z3787,(R Z7604 u64 64),Z277⟩,⟨Z1151,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1151,Z1151⟩,⟨(R u111 Z2021 111),(R Z5826 u109 109),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u120 Z2904 120),Z6808,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4031 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1349,(R (R Z5126 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2259,(R Z6148 u74 74),Z2259,Z2259⟩,⟨Z3086,Z6982,Z3086,Z3086⟩⟩,⟨⟨Z771,(R Z4368 u91 91),Z771,Z771⟩,⟨(R (R Z1549 u78 78) u96 96),Z5402,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,(R Z7140 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,Z7439,(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),Z4682,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),(R (R Z5607 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z6714,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3841,(R Z7659 u64 64),(R u79 Z327 79)⟩,⟨(R Z1203 u32 32),(R Z4850 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u120 Z2064 120),Z5970,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2927 57),Z6846,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4154,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1420 u32 32),Z5234,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2313,Z6212,Z2313,Z2313⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7043 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z869,(R (R Z4426 u32 32) u96 96),Z869,Z869⟩,⟨Z1659,(R (R Z5446 u91 91) u109 109),Z1659,Z1659⟩,⟨(R Z2608 u122 122),Z6458,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3420,(R Z7201 u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3493,Z7297,(R u1 Z13 1)⟩,⟨Z924,(R (R Z4465 u32 32) u96 96),Z924,Z924⟩,⟨(R u106 Z1749 106),(R Z5501 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2668,(R Z6529 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z175,Z3719,Z7474,Z175⟩,⟨Z1105,(R Z4766 u78 78),Z1105,Z1105⟩,⟨Z1957,(R (R Z5640 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2806,(R Z6746 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),Z3883,(R Z7758 u64 64),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R Z4893 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6042,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z2999,Z6903,Z2999,Z2999⟩⟩,⟨⟨Z663,Z4248,Z663,Z663⟩,⟨Z1479,Z5296,Z1479,Z1479⟩,⟨Z2472,Z6294,Z2472,Z2472⟩,⟨(R u111 Z3245 111),(R Z7083 u74 74),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R Z7352 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z4522 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨(R u120 Z2699 120),Z6578,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z236,Z3759,(R Z7577 u64 64),Z236⟩,⟨Z1125,(R (R Z4802 u78 78) u91 91),Z1125,Z1125⟩,⟨(R Z2003 u47 47),(R Z5725 u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2848 117),Z6782,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z452,(R Z3996 u78 78),Z452,Z452⟩,⟨Z1313,(R (R Z5102 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u111 Z2226 111),(R Z6106 u74 74),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z3039 121),Z6941,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4322 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1517,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1517,Z1517⟩,⟨(R u110 Z2491 110),Z6354,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3323,(R Z7119 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3591,Z7412,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4622 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R (R Z5591 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R Z6650 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z291,Z3797,Z7636,Z291⟩,⟨Z1160,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1160,Z1160⟩,⟨Z2032,(R Z5837 u109 109),Z2032,Z2032⟩,⟨(R u120 Z2908 120),Z6818,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4041 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,(R (R Z5195 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2267,(R (R Z6168 u64 64) u74 74),Z2267,Z2267⟩,⟨Z3096,Z6996,Z3096,Z3096⟩⟩,⟨⟨(R Z784 u32 32),Z4376,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1553,(R Z5428 u91 91),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6414,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,(R Z7158 u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3641,Z7446,(R u68 Z159 68)⟩,⟨(R u117 Z1065 117),Z4704,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),(R (R Z5620 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6719,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3860,(R Z7681 u64 64),(R u4 Z339 4)⟩,⟨Z1209,(R Z4857 u78 78),Z1209,Z1209⟩,⟨(R u120 Z2072 120),Z5985,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2936 121),Z6851,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z595 u74 74),Z4170,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z5239 u32 32) u96 96) u109 109),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R Z2320 u46 46),(R Z6232 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3158,(R Z7056 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z885,(R (R Z4436 u32 32) u96 96),Z885,Z885⟩,⟨(R u65 Z1689 65),(R Z5462 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6470,Z2634,Z2634⟩,⟨Z3427,(R Z7237 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7319 u64 64),(R u1 Z18 1)⟩,⟨Z938,Z4470,Z938,Z938⟩,⟨Z1765,(R (R Z5509 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2680,Z6536,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z186 1),Z3726,Z7492,(R u1 Z186 1)⟩,⟨Z1113,(R (R Z4784 u78 78) u91 91),Z1113,Z1113⟩,⟨Z1963,(R (R Z5645 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z6759,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,Z3911,(R Z7790 u64 64),Z387⟩,⟨(R u121 Z1280 121),(R Z4902 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6058,Z2198,Z2198⟩,⟨(R u57 Z3003 57),(R Z6916 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4266,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1495,(R Z5313 u91 91),Z1495,Z1495⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6310,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3259,(R Z7095 u74 74),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7360,Z35⟩,⟨(R u4 Z984 4),Z4542,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z5553,Z1818,Z1818⟩,⟨Z2706,Z6596,Z2706,Z2706⟩⟩,⟨⟨Z250,Z3763,Z7586,Z250⟩,⟨Z1129,(R (R Z4810 u78 78) u91 91),Z1129,Z1129⟩,⟨(R u111 Z2008 111),(R Z5789 u109 109),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u120 Z2894 120),Z6788,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4006 u78 78),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1336 u122 122),(R (R Z5116 u32 32) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u111 Z2233 111),(R Z6126 u74 74),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3073 u64 64),Z6960,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4338 u91 91) u109 109),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R Z1522 u32 32),(R (R Z5349 u32 32) u96 96),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u110 Z2495 110),Z6370,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3337,(R Z7129 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,Z7423,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4648 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R Z6670 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z304,Z3803,(R Z7642 u64 64),Z304⟩,⟨Z1165,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1165,Z1165⟩,⟨Z2045,Z5851,Z2045,Z2045⟩,⟨(R u57 Z2914 57),(R Z6828 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4122,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1397,(R Z5219 u91 91),Z1397,Z1397⟩,⟨(R u106 Z2271 106),Z6186,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3100 u122 122),(R Z7008 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4390 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1571,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1571,Z1571⟩,⟨Z2576,Z6426,Z2576,Z2576⟩,⟨Z3386,Z7178,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,(R Z7452 u64 64),(R u68 Z163 68)⟩,⟨Z1076,Z4732,Z1076,Z1076⟩,⟨(R Z1919 u109 109),(R (R (R Z5625 u32 32) u96 96) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2761 53),(R Z6730 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3866,(R Z7696 u64 64),(R u4 Z346 4)⟩,⟨(R u120 Z1218 120),(R Z4871 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z6869,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z609,(R Z4194 u91 91),Z609,Z609⟩,⟨(R Z1446 u96 96),(R (R Z5244 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u110 Z2388 110),Z6246,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7062 u74 74),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z891,(R (R (R Z4440 u32 32) u96 96) u109 109),Z891,Z891⟩,⟨(R u65 Z1703 65),(R Z5476 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z6492 u64 64),Z2646,Z2646⟩,⟨Z3443,Z7248,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,Z7323,(R u65 Z23 65)⟩,⟨Z956,Z4489,Z956,Z956⟩,⟨Z1787,(R (R Z5514 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2690,Z6548,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z208 65),Z3733,Z7502,(R u65 Z208 65)⟩,⟨Z1117,(R (R Z4791 u78 78) u109 109),Z1117,Z1117⟩,⟨(R u110 Z1968 110),(R (R Z5652 u32 32) u96 96),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6768,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3982 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1291,Z5082,Z1291,Z1291⟩,⟨Z2213,Z6070,Z2213,Z2213⟩,⟨(R u57 Z3013 57),Z6923,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4290,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1499,(R Z5322 u91 91),Z1499,Z1499⟩,⟨(R u111 (R u110 Z2483 110) 111),Z6318,(R u111 (R u110 Z2483 110) 111),(R u111 (R u110 Z2483 110) 111)⟩,⟨(R u120 Z3298 120),(R Z7102 u74 74),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3575,(R Z7369 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R Z4590 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z5571,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),Z6606,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z264,Z3780,(R Z7596 u64 64),Z264⟩,⟨Z1137,(R Z4815 u78 78),Z1137,Z1137⟩,⟨(R u111 Z2012 111),(R Z5817 u109 109),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u120 Z2900 120),Z6796,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4023 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z5121 u32 32) u96 96),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2242,(R Z6136 u74 74),Z2242,Z2242⟩,⟨(R Z3077 u64 64),Z6971,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4350 u91 91),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1535,Z5356,Z1535,Z1535⟩,⟨Z2499,Z6382,Z2499,Z2499⟩,⟨Z3352,(R (R Z7136 u64 64) u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3610,(R Z7433 u64 64),(R u4 Z147 4)⟩,⟨(R u53 Z1036 53),Z4666,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1864 68),(R (R Z5602 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),(R Z6688 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3830,Z7647,(R u79 Z316 79)⟩,⟨Z1179,(R Z4843 u78 78),Z1179,Z1179⟩,⟨(R Z2056 u56 56),Z5954,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2920 57),(R Z6838 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4138 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1409,Z5226,Z1409,Z1409⟩,⟨(R u106 Z2282 106),Z6200,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3105,(R Z7030 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z851 65),Z4414,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1594,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1594,Z1594⟩,⟨Z2598,(R Z6446 u64 64),Z2598,Z2598⟩,⟨Z3413,Z7191,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3677,Z7456,(R u68 Z167 68)⟩,⟨Z1093,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨Z1937,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6735 u74 74),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z353 4),Z3875,(R Z7711 u64 64),(R u4 Z353 4)⟩,⟨Z1235,(R (R Z4881 u78 78) u109 109),Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z6006,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),(R Z6889 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4202 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1470,Z5261,Z1470,Z1470⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6260,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R Z3206 u122 122),(R Z7070 u74 74),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z905,(R (R Z4448 u32 32) u96 96),Z905,Z905⟩,⟨Z1724,(R (R Z5482 u91 91) u109 109),Z1724,Z1724⟩,⟨Z2658,Z6500,Z2658,Z2658⟩,⟨Z3470,Z7260,Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36981 ok36981)
