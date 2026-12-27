import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s29227 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 86870344515614) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 7600869293167915466782) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 1026932871938015286) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 140748226920460) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 963872583899070522) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 783720896786710572) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965257) (lf 9298122885732774887482) (lf 7583965257) (lf 7583965257)) (node (lf 1007675) (lf 140747421237268) (lf 1007675) (lf 1007675))) (node (node (lf 14161191059) (lf 86869471903772) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 1026915280557473836) (lf 34638441930791) (lf 34638441930791)) (node (lf 14094516378) (lf 126451891093588) (lf 14094516378) (lf 14094516378)) (node (lf 3359007) (lf 1044931881311469616) (lf 3359007) (lf 3359007))) (node (node (lf 1946329101) (lf 112155823800348) (lf 1946329101) (lf 1946329101)) (node (lf 69823216607263) (lf 1144009971320422446) (lf 69823216607263) (lf 69823216607263)) (node (lf 1908841) (lf 124807858618438) (lf 1908841) (lf 1908841)) (node (lf 3506533) (lf 140749300285488) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1204363) (lf 918828890909671468) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 1144001175226859550) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 139646433132598) (lf 13893197963) (lf 13893197963)) (node (lf 679987) (lf 8117243010447808053262) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 113258624057422) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 810742498980167724) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 9372080998813587701818) (lf 1728659) (lf 1728659)) (node (lf 14093884494345342271550) (lf 7969786155846221561878) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 98966046916740) (lf 1144008871808172060) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416614568) (lf 963865983540707374) (lf 12416614568) (lf 12416614568)) (node (lf 6376054815) (lf 1144031961552978006) (lf 6376054815) (lf 6376054815)) (node (lf 3309873) (lf 972885282389688388) (lf 3309873) (lf 3309873))) (node (node (lf 10551960982613777399830) (lf 117653516222492) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4765294659) (lf 837768494254080052) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 1044959919260631078) (lf 909421) (lf 909421)) (node (lf 3482023) (lf 140749837156408) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 95666572296238) (lf 188423) (lf 188423)) (node (lf 15637815465) (lf 9371864810638310735902) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301325) (lf 138546787516470) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121131093) (lf 1153022669206519822) (lf 8121131093) (lf 8121131093))) (node (node (lf 113810124955787) (lf 117656670568534) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524526737) (lf 8412553061706957799468) (lf 97318524526737) (lf 97318524526737)) (node (lf 103367511432038939215151174) (lf 9298122895628379537484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 8560262110191096102934) (lf 3162371) (lf 3162371))) (node (node (lf 963857191810515078) (lf 918833285130780700) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483357) (lf 9371783754641110941742) (lf 483357) (lf 483357)) (node (lf 193520221225040) (lf 139646433427568) (lf 193520221225040) (lf 193520221225040)) (node (lf 3293509) (lf 6789194542823244169252) (lf 3293509) (lf 3293509))) (node (node (lf 855771350710796430) (lf 1135032458745249820) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026930679425286276) (lf 1026919677798547508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859787) (lf 1022435875822960708) (lf 1859787) (lf 1859787)) (node (lf 3375485) (lf 972886377472131142) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1253509) (lf 113258757996598) (lf 1253509) (lf 1253509)) (node (lf 3020251173) (lf 8486466131094915432478) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644899552838074382) (lf 8412643141396086767674) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523800663) (lf 855771900063236116) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715087) (lf 139647037456496) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 927836088755142700) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 9298185947122674466894) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 1153040262198132762) (lf 3244301) (lf 3244301))) (node (node (lf 14563942553) (lf 126450682740764) (lf 14563942553) (lf 14563942553)) (node (lf 4228341815) (lf 95665565368366) (lf 4228341815) (lf 4228341815)) (node (lf 8707908163813707907236) (lf 124805308399638) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490133) (lf 7010591507102250238000) (lf 3490133) (lf 3490133))) (node (node (lf 55528894341157) (lf 7895981169550786134046) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 1144013269855240244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 127558583386206) (lf 15906676941) (lf 15906676941)) (lf 95666571690012)))) (node (node (node (node (lf 548875) (lf 86870478979102) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 9297969747952281223198) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 1144026463994478646) (lf 15638012101) (lf 15638012101)) (node (lf 17114718415) (lf 1153018271025725452) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624270987) (lf 102262098051079) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 7895990184446622285868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912791199944) (lf 1026922977675739194) (lf 114912791199944) (lf 114912791199944)) (node (lf 141304224719069) (lf 855771900197453846) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013756563) (lf 810742494416699420) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1035922479812231212) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 138546787582036) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 972878685319921720) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 112157702848540) (lf 1302559) (lf 1302559)) (node (lf 140200551768223) (lf 963869282075590708) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642343) (lf 124809335013468) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457383) (lf 8560145035292481929272) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 1026915281966759980) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 8412553054010376405022) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 117655797940278) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 828750301896310798) (lf 2007251) (lf 2007251))) (node (node (lf 1171471) (lf 1135020364855738446) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 918828887084285996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995510293) (lf 9298086866831360507980) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304358887615) (lf 828744801116946454) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 47832446984211) (lf 918829986595848220) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716906541208) (lf 95665565122606) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364418639) (lf 1135032458745348196) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522871) (lf 972891879459455056) (lf 3522871) (lf 3522871))) (node (node (lf 88521357615247) (lf 8053751836) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161600707) (lf 7600977391653600460852) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 936845486160740400) (lf 909387) (lf 909387)) (node (lf 3391859) (lf 7969930293024530235454) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 98964972666932) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 8486430102297896402974) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132676) (lf 1144052852273938486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566517) (lf 8560226076996030562318) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600770206283894702214) (lf 1135024762902249558) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318457376912) (lf 9297996777246626889772) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804250415303) (lf 112158240014412) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 792721505682587674) (lf 3482023) (lf 3482023))) (node (node (lf 5972893719) (lf 1026919677798285340) (lf 5972893719) (lf 5972893719)) (node (lf 8389091373) (lf 918829989012013102) (lf 8389091373) (lf 8389091373)) (node (lf 811043) (lf 1022424876948422668) (lf 811043) (lf 811043)) (node (lf 3342663) (lf 1153035864822644772) (lf 3342663) (lf 3342663))) (node (node (lf 10805821584) (lf 1135033558256893980) (lf 10805821584) (lf 10805821584)) (node (lf 56630687948871) (lf 1144013269855010868) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 140752723673156) (lf 1941613) (lf 1941613)) (node (lf 3473789) (lf 1153040265822011472) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1384593) (lf 126452763508790) (lf 1384593) (lf 1384593)) (node (lf 3020201997) (lf 1026907583976079390) (lf 3020201997) (lf 3020201997)) (node (lf 1071971074416656582) (lf 9298086856935755857978) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7986667575) (lf 87970863104020) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 774706000279355420) (lf 11879456909) (lf 11879456909)) (node (lf 3557072917) (lf 1026915279752036396) (lf 3557072917) (lf 3557072917)) (node (lf 14564376776) (lf 113257751642190) (lf 14564376776) (lf 14564376776)) (node (lf 3244303) (lf 140748495519780) (lf 3244303) (lf 3244303))) (node (node (lf 102815008776339) (lf 139646432886812) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309039) (lf 963865985822670894) (lf 4228309039) (lf 4228309039)) (node (lf 57731273252903) (lf 972859989528608790) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490135) (lf 8560118009296671146032) (lf 3490135) (lf 3490135))) (node (node (lf 88255274414894044227608580) (lf 9297933719155262193694) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 918836583665713206) (lf 4899528773) (lf 4899528773)) (node (lf 15906480301) (lf 6789068428839538032652) (lf 15906480301) (lf 15906480301)) (lf 9060139036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 86870345056286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 927828389891850270) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663051) (lf 113257214492726) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 1153025967607234572) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155085) (lf 1144016568860000314) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 783720901215895596) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912656949392) (lf 1035930176930496570) (lf 114912656949392) (lf 114912656949392)) (node (lf 140754468896988) (lf 972865490509299734) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 46731190542357) (lf 927836086473162780) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 1135001672419770412) (lf 1515577) (lf 1515577)) (node (lf 68725718556749) (lf 9298185951520720978006) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211559) (lf 140749837697080) (lf 3211559) (lf 3211559))) (node (node (lf 34636696870927) (lf 113255335444508) (lf 34636696870927) (lf 34636696870927)) (node (lf 1144019321196232862) (lf 1135006070465806388) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738633) (lf 1022418281489170468) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391851) (lf 1153029269094957112) (lf 3391851) (lf 3391851)))) (node (node (node (lf 172037) (lf 1135001673023848492) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 9297996769550045495326) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 125351842578486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023603) (lf 990879888481943566) (lf 2023603) (lf 2023603))) (node (node (lf 43433863667727) (lf 125353251864660) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688749) (lf 94565516623916) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726246480931749908) (lf 112157702914124) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140754603065534) (lf 7969876227838769135638) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 84023517546404981246148614) (lf 1026916379263352860) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 7600896323561772761134) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376104025) (lf 9372081021903331885156) (lf 6376104025) (lf 6376104025)) (node (lf 3440955) (lf 990910676015480920) (lf 3440955) (lf 3440955))) (node (node (lf 105014166282383) (lf 1035945568885194780) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734412128323) (lf 918833288083767348) (lf 46734412128323) (lf 46734412128323)) (node (lf 109412288176133264657432618) (lf 1022424879901212728) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408249) (lf 1153040264614051902) (lf 3408249) (lf 3408249)))) (node (node (node (lf 598033) (lf 98965107114036) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 9371873817837565493278) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 8412634134196832010298) (lf 1695823) (lf 1695823)) (node (lf 16980549813) (lf 140747018584078) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187857) (lf 126452897808486) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 7896125292435443646508) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 1144026463994839116) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 972865490777735194) (lf 3178761) (lf 3178761))) (node (node (lf 10268893333) (lf 1135006070465789980) (lf 10268893333) (lf 10268893333)) (node (lf 1024053) (lf 7896134300734210031662) (lf 1024053) (lf 1024053)) (node (lf 1859747) (lf 1022421578547707918) (lf 1859747) (lf 1859747)) (node (lf 3457357) (lf 1153018272770555942) (lf 3457357) (lf 3457357))) (node (node (lf 11208532131) (lf 139646433361948) (lf 11208532131) (lf 11208532131)) (node (lf 118210990497987) (lf 8486529193584326639668) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584194605) (lf 1044959921408114758) (lf 7584194605) (lf 7584194605)) (node (lf 3383707) (lf 140751447769168) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646761) (lf 138547391594550) (lf 1646761) (lf 1646761)) (node (lf 792728653582860428) (lf 1035914783767707678) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071971074416623758) (lf 102262098264122) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 66527500640313) (lf 7231952420594004721684) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14027202705) (lf 837756396002066460) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025317) (lf 1135001672419541036) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311374549144) (lf 1144027563506466894) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195157) (lf 1044926383753330726) (lf 3195157) (lf 3195157))) (node (node (lf 12550660251) (lf 963872580610506780) (lf 12550660251) (lf 12550660251)) (node (lf 8523341871) (lf 1026916380605972526) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777063) (lf 124805308432410) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440993) (lf 1153029268558086192) (lf 3440993) (lf 3440993))) (node (node (lf 99517413531813) (lf 7600842271570151194654) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 1026922976333217846) (lf 5436416069) (lf 5436416069)) (node (lf 8523751535) (lf 720660612170072076) (lf 8523751535) (lf 8523751535)) (lf 117656804573212)))) (node (node (node (node (lf 1597573) (lf 783720902088310828) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 1035914782559354910) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679563) (lf 117653516222518) (lf 1679563) (lf 1679563)) (node (lf 13577312604388730732592) (lf 140746884366348) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81000833945388945089052676) (lf 112159112495180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458762415) (lf 7527082324569524437036) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761491) (lf 1135009369001164858) (lf 1761491) (lf 1761491)) (node (lf 14093884496544902529118) (lf 8117306065240637866006) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 83418980840614172431630340) (lf 1035922479140667420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639543) (lf 810743597954924590) (lf 8120639543) (lf 8120639543)) (node (lf 16980353229) (lf 117655798153302) (lf 16980353229) (lf 16980353229)) (node (lf 3359023) (lf 990896382364319806) (lf 3359023) (lf 3359023))) (node (node (lf 52228882882575) (lf 113257214492700) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 837768492375031860) (lf 516145) (lf 516145)) (node (lf 1049465172316979368) (lf 1022413883576811558) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375473) (lf 8117540271112959230008) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1220741) (lf 927837185984806919) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 7896125284738862252062) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849485) (lf 126451354222646) (lf 121509793849485) (lf 121509793849485)) (node (lf 1108019663920054450) (lf 7969741115451901263886) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81605370723245044590043142) (lf 138547391594580) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583703081) (lf 7527109346167288709164) (lf 7583703081) (lf 7583703081)) (node (lf 52232775720983) (lf 8412679180088710447180) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249059068) (lf 8117504223624242528278) (lf 17249059068) (lf 17249059068))) (node (node (lf 711652314142883974) (lf 1135002771930857500) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 102816283967642) (lf 8486340039101441851438) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585318752055656528) (lf 1135033558257041510) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3440961) (lf 120957017243740) (lf 3440961) (lf 3440961))) (node (node (lf 105014031999119) (lf 1144031961552699420) (lf 105014031999119) (lf 105014031999119)) (node (lf 125907571876035) (lf 927840486801653812) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941675) (lf 140752723574840) (lf 1941675) (lf 1941675)) (node (lf 3506553) (lf 140750642462788) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1253511) (lf 1144013270459334708) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 86869472346142) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 9298077849736501100602) (lf 52232238784527) (lf 52232238784527)) (node (lf 8121147495) (lf 8117243013746342936596) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 9060679792) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 9298077842039919706156) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 8412679181188222074958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 1153018271965249562) (lf 3293449) (lf 3293449))) (node (node (lf 10805780629) (lf 113254932594716) (lf 10805780629) (lf 10805780629)) (node (lf 8389042221) (lf 9298086850338686091310) (lf 8389042221) (lf 8389042221)) (node (lf 107598678076773038304280612) (lf 1022418280415428628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457359) (lf 1153025969352065062) (lf 3457359) (lf 3457359))) (node (node (lf 12013854883) (lf 6420241643651337650206) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 1035926877858742324) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 990910671921840216) (lf 8389501005) (lf 8389501005)) (node (lf 3506559) (lf 140751984640088) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1812045835) (lf 927843786880041018) (lf 1812045835) (lf 1812045835)) (node (lf 1062944631225090188) (lf 1144001175227334686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434573) (lf 8412679170193105797178) (lf 62127843434573) (lf 62127843434573)) (node (lf 13872496543862660726840) (lf 7674701299961603538964) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1812127763) (lf 963857187447488540) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319124) (lf 963864886311043116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14765670602) (lf 1144031961552699476) (lf 14765670602) (lf 14765670602)) (node (lf 3227927) (lf 936845490254381104) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 102262634922012) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 95665565597742) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394310) (lf 124806382223408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375461) (lf 972874282844225584) (lf 3375461) (lf 3375461))) (node (node (lf 8412526037914533249156) (lf 9297942726354516951070) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 1135009369000722486) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 936836692819181580) (lf 7449927759) (lf 7449927759)) (lf 9060614172))))) (node (node (node (node (node (lf 286727) (lf 837756401035460638) (lf 286727) (lf 286727)) (node (lf 88858040197222780681601030) (lf 7896017198347805163550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 1035940071326974006) (lf 15638012103) (lf 15638012103)) (node (lf 17114718439) (lf 1153011673955860492) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 1026922978548154426) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 6862972516317008347180) (lf 34637904994319) (lf 34637904994319)) (node (lf 7583965201) (lf 9371909862027747311674) (lf 7583965201) (lf 7583965201)) (node (lf 2072701) (lf 720660612841160726) (lf 2072701) (lf 2072701))) (node (node (lf 10403111059) (lf 1134993975837704220) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 1026915281094344748) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810525) (lf 8053981268) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 140749300826160) (lf 3490079) (lf 3490079))) (node (node (lf 51129237020685) (lf 963882476215304220) (lf 51129237020685) (lf 51129237020685)) (node (lf 105015911243935) (lf 9372080992216517935150) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454243941) (lf 124808529707088) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359079) (lf 1153049059767681072) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335435) (lf 918828891043889196) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 7600896314765679738910) (lf 7046766631) (lf 7046766631)) (node (lf 1663171) (lf 1026938369496236086) (lf 1663171) (lf 1663171)) (node (lf 111830139851395718072385586) (lf 675618015739559950) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918813498284261508) (lf 113258758275150) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 9297969755648862617644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076869) (lf 927853679062138956) (lf 51133264076869) (lf 51133264076869)) (node (lf 115457101795695841518534718) (lf 8117360108436166410262) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 98966248267908) (lf 810743593928343580) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416614552) (lf 1026916379263418414) (lf 12416614552) (lf 12416614552)) (node (lf 8523604047) (lf 9372081014206750490710) (lf 8523604047) (lf 8523604047)) (node (lf 3359031) (lf 140750643003460) (lf 3359031) (lf 3359031))) (node (node (lf 10551960982613777399822) (lf 125351037141020) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13356277955) (lf 837768494790950964) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 140752723427366) (lf 893003) (lf 893003)) (node (lf 3506545) (lf 1153049060304551992) (lf 3506545) (lf 3506545)))) (node (node (node (lf 319495) (lf 1135002772535476270) (lf 319495) (lf 319495)) (node (lf 15637881001) (lf 927828390294700062) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323533) (lf 139646433361974) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121131061) (lf 1153025967741452302) (lf 8121131061) (lf 8121131061))) (node (node (lf 113811198697611) (lf 117656804786262) (lf 113811198697611) (lf 113811198697611)) (node (lf 797232803100295312) (lf 8486340038001930223660) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038939215151126) (lf 9371909871923351961676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 1153040261929697302) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 927840484519739420) (lf 1253401) (lf 1253401)) (node (lf 1024059) (lf 7600977388355065577518) (lf 1024059) (lf 1024059)) (node (lf 827491) (lf 1144052852273938544) (lf 827491) (lf 827491)) (node (lf 3162439) (lf 7010555471708161441828) (lf 3162439) (lf 3162439))) (node (node (lf 88521290481808) (lf 1144039658134208540) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026932878448541828) (lf 98963563380788) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859755) (lf 1022438074846249028) (lf 1859755) (lf 1859755)) (node (lf 3391869) (lf 1153040265150922822) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1384581) (lf 8926167094) (lf 1384581) (lf 1384581)) (node (lf 3288703013) (lf 963857189192777758) (lf 3288703013) (lf 3288703013)) (node (lf 114912858300559) (lf 8486430117691059191866) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800631) (lf 936836693356052500) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456911) (lf 138547391594616) (lf 11879456911) (lf 11879456911)) (node (lf 3825639461) (lf 927836089292013612) (lf 3825639461) (lf 3825639461)) (node (lf 66526426882133) (lf 1035941171509903438) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 140747823890458) (lf 3260685) (lf 3260685))) (node (node (lf 14564139161) (lf 7516635164) (lf 14564139161) (lf 14564139161)) (node (lf 4228341807) (lf 1135002771931168814) (lf 4228341807) (lf 4228341807)) (node (lf 9003056068993060733092) (lf 1022421579084578838) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359063) (lf 7231952435987167510576) (lf 3359063) (lf 3359063))) (node (node (lf 88253503491431971867082756) (lf 8412490003615593103390) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093574) (lf 1135006070466347060) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906676909) (lf 140753059471464) (lf 15906676909) (lf 15906676909)) (lf 98964972404764)))) (node (node (node (node (lf 286739) (lf 963857190736281630) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 9371756724247253647390) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564335817) (lf 963883575726948406) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 7231952416195958210572) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476885643) (lf 102263641997370) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 8412499018511429255212) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 941365585509941392) (lf 9298185936127558189114) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141304224653533) (lf 882793497961725974) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161240211) (lf 94561624227868) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1035922480349102124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369933) (lf 139646433427540) (lf 8389369933) (lf 8389369933)) (node (lf 3260709) (lf 990893083829436472) (lf 3260709) (lf 3260709))) (node (node (lf 17044242358287) (lf 112158239719452) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015844126878) (lf 1026919677798301748) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500755017) (lf 15235022942) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506535) (lf 1153025970560024632) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1597603) (lf 1026915282100977708) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 8486340030305348829214) (lf 3825606697) (lf 3825606697)) (node (lf 51132458639373) (lf 1135024762163740726) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007219) (lf 855771899660582926) (lf 2007219) (lf 2007219))) (node (node (lf 25840603766799) (lf 1144027564110495822) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 927836086473244716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 963882476215369804) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754603131118) (lf 1153022669743390742) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 47832447049751) (lf 927837185984806940) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 1135002771930923054) (lf 1531963) (lf 1531963)) (node (lf 52232641437727) (lf 1144039658134306916) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178809) (lf 990906277968969808) (lf 3178809) (lf 3178809))) (node (node (lf 105014166282395) (lf 138546787287068) (lf 105014166282395) (lf 105014166282395)) (node (lf 14161633475) (lf 918833285667848244) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 96763667791920) (lf 909355) (lf 909355)) (node (lf 3506547) (lf 936853182406590526) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1368199) (lf 963869285364187188) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 927828392173748254) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 7600977394952135344186) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564565) (lf 1153035863346249742) (lf 7852564565) (lf 7852564565))) (node (node (lf 7600842263877932630150) (lf 1144031962157006934) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318323159184) (lf 9371783753541599313964) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311441649815) (lf 1135019264605814860) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 828750302701617178) (lf 3514795) (lf 3514795))) (node (node (lf 3825410069) (lf 1035926877187244060) (lf 3825410069) (lf 3825410069)) (node (lf 8389091357) (lf 918829989548884014) (lf 8389091357) (lf 8389091357)) (node (lf 1876195) (lf 972854491970469900) (lf 1876195) (lf 1876195)) (node (lf 3375437) (lf 8560262117887677497380) (lf 3375437) (lf 3375437))) (node (node (lf 88521290481808) (lf 1144040757645852700) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 963869284357554228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194661) (lf 1022431477910601798) (lf 7584194661) (lf 7584194661)) (node (lf 3506557) (lf 990906273539784784) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1646737) (lf 8926396470) (lf 1646737) (lf 1646737)) (node (lf 97318390292621) (lf 9298185920734395400222) (lf 97318390292621) (lf 97318390292621)) (node (lf 936862535504150670) (lf 9371873833230728282170) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114783975) (lf 140748226986004) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940557) (lf 783713199668314140) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 1035922479140995116) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374549144) (lf 1135020364117442638) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260687) (lf 828753601639153702) (lf 3260687) (lf 3260687))) (node (node (lf 10671579283) (lf 918836583665713180) (lf 10671579283) (lf 10671579283)) (node (lf 4228309023) (lf 9298122879135705120814) (lf 4228309023) (lf 4228309023)) (node (lf 108203214782563847118798918) (lf 1022435872735952918) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 1153022671488221232) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499043) (lf 9371720695450234617886) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 927843783054671926) (lf 5436416071) (lf 5436416071)) (node (lf 1135037413527748780) (lf 720658413146783756) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 102263641554972)))) (node (node (node (node (lf 1138821) (lf 1134993976576671774) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 86867056181278) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 113257751363638) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510992432) (lf 1153035863212032012) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 42333143965709) (lf 1144016568994218042) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155303) (lf 9297942734051098345516) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 9298194943326812946490) (lf 1728595) (lf 1728595)) (node (lf 140754468831452) (lf 990879889018814486) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 46732801187861) (lf 94563637493788) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655861) (lf 1144008871808729132) (lf 3825655861) (lf 3825655861)) (node (lf 51132995575837) (lf 1035945569556414550) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227943) (lf 891817190561988670) (lf 3227943) (lf 3227943))) (node (node (lf 52228882915343) (lf 963883575726948380) (lf 52228882915343) (lf 52228882915343)) (node (lf 139650795946142) (lf 1144013269854765108) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108608659657) (lf 1022424878559035428) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457387) (lf 936849883871707192) (lf 3457387) (lf 3457387)))) (node (node (node (lf 303109) (lf 810743599364210734) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 9371783745845017919518) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939107644646129676) (lf 125352379449398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859795) (lf 87970460450830) (lf 1859795) (lf 1859795))) (node (node (lf 81604190059559036492267526) (lf 8926396500) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7583703087) (lf 94566053494828) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726248130400518164) (lf 112158239785036) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204243271870) (lf 8117450180428713984022) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84023517546408279781031942) (lf 1035923578652311580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 837765193840148526) (lf 104466155454634) (lf 104466155454634)) (node (lf 6376104017) (lf 126451891175526) (lf 6376104017) (lf 6376104017)) (node (lf 3473723) (lf 118757993988184) (lf 3473723) (lf 3473723))) (node (node (lf 87421577519247) (lf 117655261069340) (lf 87421577519247) (lf 87421577519247)) (node (lf 46734412161093) (lf 9371864822732938641460) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958125) (lf 972878681226281016) (lf 1958125) (lf 1958125)) (node (lf 3424633) (lf 140750239809598) (lf 3424633) (lf 3424633)))) (node (node (node (lf 598041) (lf 98964972961844) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 963857187447930910) (lf 11745452195) (lf 11745452195)) (node (lf 44535523139599) (lf 8486421110491804434490) (lf 44535523139599) (lf 44535523139599)) (node (lf 16443547829) (lf 1153049057485979662) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973581) (lf 1144040758115811430) (lf 1140973581) (lf 1140973581)) (node (lf 3691405347) (lf 8412634126500250615852) (lf 3691405347) (lf 3691405347)) (node (lf 1108004270019068102) (lf 963883575726997582) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211529) (lf 990879889287249946) (lf 3211529) (lf 3211529))) (node (node (lf 10805780631) (lf 1144013269854748700) (lf 10805780631) (lf 10805780631)) (node (lf 368669) (lf 8486430111093989425198) (lf 368669) (lf 368669)) (node (lf 1876069) (lf 1022424877082640398) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7010591501604692099110) (lf 3490125) (lf 3490125))) (node (node (lf 11476967587) (lf 138546787581980) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 1026919678603984948) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501029) (lf 140752723689542) (lf 8389501029) (lf 8389501029)) (node (lf 3408255) (lf 1153049061915164752) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7379454317793767374980) (lf 139646903238710) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693907620) (lf 9298194927933650157598) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1071970524325265550) (lf 102262635135034) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13872496543863466164312) (lf 7969822183543728963604) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 918821190502694940) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 1144008871808499756) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564262040) (lf 9372081009808703979598) (lf 14564262040) (lf 14564262040)) (node (lf 3277077) (lf 140748629737510) (lf 3277077) (lf 3277077))) (node (node (lf 12550627475) (lf 1026922976333217820) (lf 12550627475) (lf 12550627475)) (node (lf 8523341855) (lf 9298185929530488422446) (lf 8523341855) (lf 8523341855)) (node (lf 128108608413863) (lf 1022424877887946778) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473761) (lf 1153030368069730352) (lf 3473761) (lf 3473761))) (node (node (lf 125906229502117) (lf 783713202218582046) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 1035930175722176566) (lf 5973286981) (lf 5973286981)) (node (lf 7584211023) (lf 792721504743063564) (lf 7584211023) (lf 7584211023)) (lf 125353251864604)))) (node (node (node (node (lf 1138823) (lf 810742499852582956) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 86868935229470) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 7516880950) (lf 13758980235) (lf 13758980235)) (node (lf 974965) (lf 720657313769357326) (lf 974965) (lf 974965))) (node (node (lf 81000834017446539126980612) (lf 1135019265209892940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105904783) (lf 7600869300864496861228) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 1144016568390123578) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544902529086) (lf 7969741119849947774998) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 810731505810817156) (lf 94565516541980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639541) (lf 810743598491795502) (lf 8120639541) (lf 8120639541)) (node (lf 16913244364) (lf 1135024762163953750) (lf 16913244364) (lf 16913244364)) (node (lf 3440943) (lf 104464342827070) (lf 3440943) (lf 3440943))) (node (node (lf 52231030431767) (lf 113257751363612) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228325425) (lf 7896044232040197341236) (lf 4228325425) (lf 4228325425)) (node (lf 1049465172316979368) (lf 1022418281623388198) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408241) (lf 972878680890736696) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1351813) (lf 963865986829303854) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 918821192918990878) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301381) (lf 126451891093558) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007157) (lf 1153012773601722382) (lf 2007157) (lf 2007157))) (node (node (lf 96217938927759) (lf 138547525812308) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703057) (lf 7600896322462261133356) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 8486466156383682871372) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249059068) (lf 936831192174034966) (lf 17249059068) (lf 17249059068))) (node (node (lf 7895918115861830975622) (lf 1144009971319816220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855786745484361882) (lf 837765195719196718) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520355475544) (lf 1144040757646000230) (lf 193520355475544) (lf 193520355475544)) (node (lf 3473729) (lf 140752253616220) (lf 3473729) (lf 3473729))) (node (node (lf 720663361889681550) (lf 1035953265466703900) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 125907840311491) (lf 927840487338524724) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958115) (lf 1022424880303865918) (lf 1958115) (lf 1958115)) (node (lf 3539321) (lf 936857580453101638) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1384583) (lf 102263507337270) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 1134993975838146590) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 9371864826031473524794) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121147479) (lf 720660612706942996) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 138547391594608) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 9371864818334892130348) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270018969750) (lf 8486466157483194499150) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326217) (lf 1153022670011826202) (lf 3326217) (lf 3326217))) (node (node (lf 12416393365) (lf 5637586972) (lf 12416393365) (lf 12416393365)) (node (lf 8389042205) (lf 963865983540953134) (lf 8389042205) (lf 8389042205)) (node (lf 107598678076771388835266596) (lf 1022424877485293588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391829) (lf 1153035864956862502) (lf 3391829) (lf 3391829))) (node (node (lf 12013887651) (lf 774706000950558750) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 1035926878395613236) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389500973) (lf 124809066037336) (lf 8389500973) (lf 8389500973)) (node (lf 86870478536732) (lf 1153049062452035672) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 1812062219) (lf 102263507550266) (lf 1812062219) (lf 1812062219)) (node (lf 1062946280693858444) (lf 1134993975838441502) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965263) (lf 8486466146488078221370) (lf 7583965263) (lf 7583965263)) (node (lf 13872496542763149099064) (lf 8117540251321749930004) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10134659219) (lf 1026907583170199580) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 9298122878036193493036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14765670554) (lf 125352379449428) (lf 14765670554) (lf 14765670554)) (node (lf 3277079) (lf 972874287273410608) (lf 3277079) (lf 3277079))) (node (node (lf 1946378261) (lf 1135009369000722460) (lf 1946378261) (lf 1946378261)) (node (lf 34638307647519) (lf 1135002771931398190) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076870068535266394278) (lf 124806919094328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 8560262124484747264048) (lf 3391845) (lf 3391845))) (node (node (lf 8412526040113556504708) (lf 810734797969588254) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 1144016568389681206) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 972865489838211084) (lf 7449927727) (lf 7449927727)) (lf 9060679708))))) (node (node (node (node (node (lf 155659) (lf 927828393717252126) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 810734801861902366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 112157702848566) (lf 14027399365) (lf 14027399365)) (node (lf 16040911055) (lf 7010555458514021908492) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 102262098051077) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 7527055302971760164908) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858317001) (lf 8486529196882861523002) (lf 114912858317001) (lf 114912858317001)) (node (lf 14020088513050675347548) (lf 792721505414152214) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013723795) (lf 1144001175226662940) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 9298185928430976794668) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 138546787516500) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 855785095008075832) (lf 3178789) (lf 3178789))) (node (node (lf 6241361941) (lf 1026932871938015260) (lf 6241361941) (lf 6241361941)) (node (lf 140200551866543) (lf 927840484519755828) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755045) (lf 118757994029144) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408231) (lf 7674701319752812838968) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597579) (lf 94566926155820) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 837756397747126302) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 1035945568885194806) (lf 1663115) (lf 1663115)) (node (lf 2023669) (lf 720660612304289806) (lf 2023669) (lf 2023669))) (node (node (lf 918828891447050372) (lf 113258624122958) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 9371756731943835041836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076821) (lf 7896134317226884448332) (lf 51133264076821) (lf 51133264076821)) (node (lf 141304358953199) (lf 1153018271696814102) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1237015) (lf 95661135872028) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 1035923578652377134) (lf 101716906541208) (lf 101716906541208)) (node (lf 6375989279) (lf 9298194966416557129828) (lf 6375989279) (lf 6375989279)) (node (lf 3424567) (lf 108862389338182) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572064459407374) (lf 126450682986524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14161584323) (lf 9297996781644673400884) (lf 14161584323) (lf 14161584323)) (node (lf 892971) (lf 1022421580829409328) (lf 892971) (lf 892971)) (node (lf 3539313) (lf 7674728344649111994430) (lf 3539313) (lf 3539313)))) (node (node (node (lf 581639) (lf 1144009971924451374) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 7896134291938117009438) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 138546787582006) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566565) (lf 891790797853736974) (lf 8389566565) (lf 8389566565))) (node (node (lf 113811198828687) (lf 117656670634070) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318457409704) (lf 837764096207568940) (lf 97318457409704) (lf 97318457409704)) (node (lf 103367511432038389123694614) (lf 1035940071998275660) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3416479) (lf 8560280124589605617686) (lf 3416479) (lf 3416479))) (node (node (lf 1677910037) (lf 98961684070428) (lf 1677910037) (lf 1677910037)) (node (lf 3959857181) (lf 918829987132964910) (lf 3959857181) (lf 3959857181)) (node (lf 843875) (lf 1144052852273938552) (lf 843875) (lf 843875)) (node (lf 3211591) (lf 8560081973902582349860) (lf 3211591) (lf 3211591))) (node (node (lf 88521290481808) (lf 126451354222620) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026932878649892996) (lf 98964100251700) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1663147) (lf 124807723860036) (lf 1663147) (lf 1663147)) (node (lf 3416479) (lf 140750776680518) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646725) (lf 117656670355510) (lf 1646725) (lf 1646725)) (node (lf 26941055082509) (lf 963857189729648670) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 927843785336537146) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986798679) (lf 972865490375082004) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940559) (lf 139646903238776) (lf 14026940559) (lf 14026940559)) (node (lf 3825639445) (lf 9371873825534146887724) (lf 3825639445) (lf 3825639445)) (node (lf 8120901719) (lf 1035941172046774350) (lf 8120901719) (lf 8120901719)) (node (lf 3162383) (lf 828752502127525924) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 8053506076) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 8486466139891008454702) (lf 4228341791) (lf 4228341791)) (node (lf 9003074083391570215076) (lf 1022424877619511318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424599) (lf 7969822198936891752496) (lf 3424599) (lf 3424599))) (node (node (lf 88255274378863047984037892) (lf 774706004842872862) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 1144013269855305780) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484301) (lf 720654015100207116) (lf 16980484301) (lf 16980484301)) (lf 98959536390151)))) (node (node (node (node (lf 548883) (lf 86870344990750) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 837756396002263070) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638077641) (lf 1026933971449659446) (lf 15638077641) (lf 15638077641)) (node (lf 16040714415) (lf 1153022669072302092) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 102263507845178) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 8486285994806401679404) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912791199888) (lf 9371972912422530613306) (lf 114912791199888) (lf 114912791199888)) (node (lf 1153060609204256988) (lf 891800697216483350) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1220629) (lf 837764092583575580) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 9371981911925203976236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 1144052852273938516) (lf 6241755165) (lf 6241755165)) (node (lf 3309861) (lf 101165807943736) (lf 3309861) (lf 3309861))) (node (node (lf 34636696870935) (lf 1135019264605519900) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650796044462) (lf 98963563135028) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500754985) (lf 127558583844968) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539303) (lf 7969876246530466807864) (lf 3539303) (lf 3539303)))) (node (node (node (lf 7158066364012550996100) (lf 94566926385196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 837756399626174494) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947140) (lf 1144031961552699446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023651) (lf 936836692953399310) (lf 2023651) (lf 2023651))) (node (node (lf 43433863553039) (lf 117656670355540) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450033) (lf 1026915279751790636) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 1026932871938080844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153061708850118846) (lf 7969849206241004863510) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 84022336846697872777953286) (lf 95663149137948) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178124557991190806554) (lf 1144009971319881774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418591) (lf 1135032458745413732) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277113) (lf 114359947477072) (lf 3277113) (lf 3277113))) (node (node (lf 88521357582479) (lf 139646433132572) (lf 88521357582479) (lf 88521357582479)) (node (lf 8338874188302428700867) (lf 7896125296833490157620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 1044959919931719728) (lf 811051) (lf 811051)) (node (lf 3252619) (lf 1153035866567475262) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 1026919680013271092) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 927828392710619166) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132620) (lf 918836584202731578) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852433461) (lf 972855591146553358) (lf 7852433461) (lf 7852433461))) (node (node (lf 7600842271574581174406) (lf 125353251962980) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466419) (lf 7600977387255553949740) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1144026463994773580) (lf 135804250415255) (lf 135804250415255)) (node (lf 3547567) (lf 855771900465889306) (lf 3547567) (lf 3547567))) (node (node (lf 5972893717) (lf 98963563118620) (lf 5972893717) (lf 5972893717)) (node (lf 434221) (lf 9371864819434403758126) (lf 434221) (lf 434221)) (node (lf 1892579) (lf 1044959917515800588) (lf 1892579) (lf 1892579)) (node (lf 3391821) (lf 1153040262869221412) (lf 3391821) (lf 3391821))) (node (node (lf 10805772432) (lf 8053981212) (lf 10805772432) (lf 10805772432)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389533805) (lf 1022435875957178438) (lf 8389533805) (lf 8389533805)) (node (lf 3539325) (lf 1153042464845299792) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1384601) (lf 9060614198) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 9371972897029367824414) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 963872580610719802) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114783959) (lf 6789194534027151147028) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879587985) (lf 810734797835190300) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 94565516869676) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564376728) (lf 1144027563506401358) (lf 14564376728) (lf 14564376728)) (node (lf 3326223) (lf 855775199403425830) (lf 3326223) (lf 3326223))) (node (node (lf 102815008776331) (lf 927843783054671900) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341879) (lf 8486529190285791756334) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798886) (lf 124804636852246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 7969849220534656024624) (lf 3375457) (lf 3375457))) (node (node (lf 125905692565667) (lf 783713200205316126) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 102260219002934) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 7969669056758351577100) (lf 1957999) (lf 1957999)) (lf 113258623778844)))) (node (node (node (node (lf 1204357) (lf 1144001175697211422) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 963857187447685150) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 1135020364117164086) (lf 13893214411) (lf 13893214411)) (node (lf 13577312605488510795824) (lf 8560262104693537964044) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 42334217805837) (lf 1026932874152804428) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 9371729710346070769708) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 9371981919621785370682) (lf 5839167571) (lf 5839167571)) (node (lf 139104597410012) (lf 87970997321750) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 83417800140907063963435012) (lf 963864884028997660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 9372080991117006307372) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 1035945570093285462) (lf 68725718556701) (lf 68725718556701)) (node (lf 3260711) (lf 936853186835775550) (lf 3260711) (lf 3260711))) (node (node (lf 52231030431771) (lf 1026933971449659420) (lf 52231030431771) (lf 52231030431771)) (node (lf 1144019321196232862) (lf 7527109350565335220276) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108541542600) (lf 1044959919126413348) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506539) (lf 8560226100085774745656) (lf 3506539) (lf 3506539)))) (node (node (node (lf 565253) (lf 95666571755566) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 7600977379558972555294) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114897932) (lf 1135032458745249846) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859763) (lf 140748226936846) (lf 1859763) (lf 1859763))) (node (node (lf 81605370651179753903570950) (lf 9060614228) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288702993) (lf 1135001672419295276) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 1135019264605585484) (lf 1761367) (lf 1761367)) (node (lf 17249059068) (lf 891795195900248086) (lf 17249059068) (lf 17249059068))) (node (node (lf 118207768879251) (lf 95665028186140) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466155454618) (lf 7896044228741662457902) (lf 104466155454618) (lf 104466155454618)) (node (lf 6376071249) (lf 1135033558256975974) (lf 6376071249) (lf 6376071249)) (node (lf 3522875) (lf 1044953871544025176) (lf 3522875) (lf 3522875))) (node (node (lf 105014032031895) (lf 117655797940252) (lf 105014032031895) (lf 105014032031895)) (node (lf 55531042086981) (lf 927840484922605620) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941731) (lf 972878682836893752) (lf 1941731) (lf 1941731)) (node (lf 3449251) (lf 8117540277710028996676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869320014184452) (lf 98965107179572) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1035914782559600670) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784583) (lf 918836586081779770) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023543) (lf 720658413683654676) (lf 2023543) (lf 2023543))) (node (node (lf 3288473615) (lf 1144040758250029158) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 918828889500385324) (lf 12550840499) (lf 12550840499)) (node (lf 972895731106496662) (lf 113257751412814) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227913) (lf 87971265757210) (lf 3227913) (lf 3227913))) (node (node (lf 12416393367) (lf 102258474139676) (lf 12416393367) (lf 12416393367)) (node (lf 1024045) (lf 927837188266770478) (lf 1024045) (lf 1024045)) (node (lf 57731139018789) (lf 124805308383252) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408207) (lf 1153022670817132582) (lf 3408207) (lf 3408207))) (node (node (lf 12013838499) (lf 139646433427484) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1026919679140855860) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693645) (lf 124808529166416) (lf 7315693645) (lf 7315693645)) (node (lf 3441023) (lf 990910671586295896) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1138699) (lf 139647037456438) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 86869472575518) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1135009369000935482) (lf 1712209) (lf 1712209)) (node (lf 13872496543863466164280) (lf 8117396136133673811988) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1543675923) (lf 927828389891653660) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 8412679162496524402732) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832787611) (lf 117655261069396) (lf 14832787611) (lf 14832787611)) (node (lf 3162391) (lf 828759099197292592) (lf 3162391) (lf 3162391))) (node (node (lf 12550627467) (lf 1035930175722176540) (lf 12550627467) (lf 12550627467)) (node (lf 34638576148527) (lf 1035923579323858990) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726941351) (lf 124805576917028) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 7969930285327948841008) (lf 3490145) (lf 3490145))) (node (node (lf 6641602578041397330052) (lf 783713204097630238) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 102262098051126) (lf 7047028805) (lf 7047028805)) (node (lf 7584210991) (lf 828750301762093068) (lf 7584210991) (lf 7584210991)) (lf 126452897726492)))) (node (node (node (node (lf 1204359) (lf 94566925910060) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 86869472100382) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 8053751862) (lf 13893198019) (lf 13893198019)) (node (lf 958515) (lf 720658413281001486) (lf 958515) (lf 958515))) (node (node (lf 81000834017453136398098436) (lf 113258623828046) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015105872015) (lf 8412526040109193527340) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1135009369001230394) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902398014) (lf 8117315072439892623382) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 83572884127876) (lf 94566053412892) (lf 83572884127876) (lf 83572884127876)) (node (lf 94300641405253634983526424) (lf 837765192095285294) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6376054863) (lf 1144031961552912470) (lf 6376054863) (lf 6376054863)) (node (lf 3457327) (lf 140750240350270) (lf 3457327) (lf 3457327))) (node (node (lf 52231030431759) (lf 1135020364117164060) (lf 52231030431759) (lf 52231030431759)) (node (lf 466993) (lf 8412553066105004310580) (lf 466993) (lf 466993)) (node (lf 128108541313192) (lf 1022421580158320678) (lf 128108541313192) (lf 128108541313192)) (node (lf 3441009) (lf 8560262128882793775160) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1613957) (lf 95666438012974) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 918821193455861790) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 1144040757645852726) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389599349) (lf 7674638246268285353998) (lf 8389599349) (lf 8389599349))) (node (node (lf 113810124972175) (lf 139646903238740) (lf 113810124972175) (lf 113810124972175)) (node (lf 91882494582086001678942224) (lf 837764094328520748) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641470487) (lf 963882477960216652) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105598) (lf 1153035863883120662) (lf 2105598) (lf 2105598))) (node (node (lf 963853893275631750) (lf 98959670804508) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 483381) (lf 837765196256067630) (lf 483381) (lf 483381)) (node (lf 193520355475536) (lf 9372081023002843512934) (lf 193520355475536) (lf 193520355475536)) (node (lf 3522881) (lf 17181179998) (lf 3522881) (lf 3522881))) (node (node (lf 855771900802187414) (lf 125351842578460) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 918844288368394372) (lf 9371873829932193398836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958091) (lf 1022425980218163268) (lf 1958091) (lf 1958091)) (node (lf 3187075) (lf 8560226107782356140102) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646727) (lf 112159112134710) (lf 1646727) (lf 1646727)) (node (lf 6862972516324592599178) (lf 1144001175227105310) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 927843783457488954) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121147447) (lf 792721505279934484) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 138547525812336) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 7896134299634698403884) (lf 12550824083) (lf 12550824083)) (node (lf 1108003719927611542) (lf 963883577471844430) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 855768597904474138) (lf 3178765) (lf 3178765))) (node (node (lf 14563877013) (lf 117653515976732) (lf 14563877013) (lf 14563877013)) (node (lf 8388976669) (lf 1035923578652622894) (lf 8388976669) (lf 8388976669)) (node (lf 9003074085041039229124) (lf 1044959918052671508) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424597) (lf 1153040263003439142) (lf 3424597) (lf 3424597))) (node (node (lf 8338730055520019054755) (lf 6862963501421172195358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 98964100481076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315497005) (lf 1044959922616074328) (lf 7315497005) (lf 7315497005)) (node (lf 94567060045852) (lf 140753058463838) (lf 94567060045852) (lf 94567060045852)))) (node (node (node (lf 9597722763) (lf 102263641767994) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 1144001175227400222) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 963872582355566650) (lf 7583965261) (lf 7583965261)) (node (lf 1024123) (lf 8560262109091584475156) (lf 1024123) (lf 1024123))) (node (node (lf 10403094675) (lf 1035914782559158300) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 9371909854331165917228) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14765605018) (lf 1135032458745249876) (lf 14765605018) (lf 14765605018)) (node (lf 3326231) (lf 990888685782925360) (lf 3326231) (lf 3326231))) (node (node (lf 1946378253) (lf 1144016568389681180) (lf 1946378253) (lf 1946378253)) (node (lf 69823216672815) (lf 1144009971320356910) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076843046387410583718) (lf 124807321747518) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424613) (lf 1153040263674527792) (lf 3424613) (lf 3424613))) (node (node (lf 1368103) (lf 6862999530218191224862) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 112155823800374) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 990879888347725836) (lf 8523735119) (lf 8523735119)) (lf 138547525812252))))) (node (node (node (node (node (lf 286731) (lf 86870344761374) (lf 286731) (lf 286731)) (node (lf 88859811120682653817520134) (lf 810734802398773278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 1135019264605519926) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 8560081960708442816524) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 102263507779642) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 7600842279266732589100) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858316945) (lf 1026922977138868282) (lf 114912858316945) (lf 114912858316945)) (node (lf 141304224719085) (lf 828750302433181718) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161207443) (lf 783720896249823260) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 9371972904725949218860) (lf 34638307680279) (lf 34638307680279)) (node (lf 8389369941) (lf 139646433362004) (lf 8389369941) (lf 8389369941)) (node (lf 3195173) (lf 936849888300892216) (lf 3195173) (lf 3195173))) (node (node (lf 6241361933) (lf 1035940071326973980) (lf 6241361933) (lf 6241361933)) (node (lf 140200551866527) (lf 98961684086836) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273498697) (lf 124809066578008) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424615) (lf 7969849224932702535736) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335443) (lf 94567060373548) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 7896044219945569435678) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 117655261069366) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 792721504877281294) (lf 2007267) (lf 2007267))) (node (node (lf 918828891648401540) (lf 1135020364721520718) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651726) (lf 837764092583657516) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972254741) (lf 927853681478058060) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358953151) (lf 8117396137233185439766) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 47832447000599) (lf 837765192095219740) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416516248) (lf 95665028251694) (lf 12416516248) (lf 12416516248)) (node (lf 8523603999) (lf 9371981942711529554020) (lf 8523603999) (lf 8523603999)) (node (lf 3473719) (lf 140750777221190) (lf 3473719) (lf 3473719))) (node (node (lf 88521357615255) (lf 7516880924) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624729795) (lf 9371783757939645825076) (lf 13624729795) (lf 13624729795)) (node (lf 909411) (lf 1022424879364341808) (lf 909411) (lf 909411)) (node (lf 3359091) (lf 891817186132803646) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1171591) (lf 98964972421172) (lf 1171591) (lf 1171591)) (node (lf 3154485291) (lf 8412643126002923978782) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629901) (lf 139646433427510) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566549) (lf 1153030365788028942) (lf 8389566549) (lf 8389566549))) (node (node (lf 6420178585566483398790) (lf 117656804851798) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318457409680) (lf 837764096744439852) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311441748167) (lf 1035940072535146572) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 140747555454998) (lf 3449251) (lf 3449251))) (node (node (lf 3825410071) (lf 963869282075574300) (lf 3825410071) (lf 3825410071)) (node (lf 3959791645) (lf 7896125293534955274286) (lf 3959791645) (lf 3959791645)) (node (lf 811075) (lf 124805308317708) (lf 811075) (lf 811075)) (node (lf 3260743) (lf 7231952429390097743908) (lf 3260743) (lf 3260743))) (node (node (lf 10805821592) (lf 126451891093532) (lf 10805821592) (lf 10805821592)) (node (lf 1630279) (lf 1135006070466052148) (lf 1630279) (lf 1630279)) (node (lf 1071986468854513834) (lf 1044959921273897028) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3441021) (lf 972891875030270032) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1253521) (lf 125353251864630) (lf 1253521) (lf 1253521)) (node (lf 3288702989) (lf 9298122870339612098590) (lf 3288702989) (lf 3288702989)) (node (lf 131405666967695) (lf 927843785873408058) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798647) (lf 990879888884596756) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 1144052852877934716) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 963864884029325356) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901717) (lf 9298194954321929224270) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 972867690203643940) (lf 3211535) (lf 3211535))) (node (node (lf 10404098780955983101962) (lf 138546787041308) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8523341883) (lf 963865985285799982) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1022425977131155478) (lf 1892455) (lf 1892455)) (node (lf 3473751) (lf 828759094768107568) (lf 3473751) (lf 3473751))) (node (node (lf 88255274414891845003001860) (lf 774706005379743774) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 9372080995515052818484) (lf 1646665) (lf 1646665)) (node (lf 16980484269) (lf 720657313635139596) (lf 16980484269) (lf 16980484269)) (lf 98965106622492)))) (node (node (node (node (lf 548899) (lf 86870479208478) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 918821190502891550) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638143177) (lf 1035941170838618166) (lf 15638143177) (lf 15638143177)) (node (lf 62129454063665) (lf 855760901323079692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7453250302387237781643) (lf 1135009369605242938) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 783720900679024684) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912791167120) (lf 1035930176393625658) (lf 114912791167120) (lf 114912791167120)) (node (lf 140754468897004) (lf 936836693490270230) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 46731190509587) (lf 918828887084204060) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 94566053969964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 1026938370301657174) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 1044936279357980728) (lf 3162407) (lf 3162407))) (node (node (lf 52228882915351) (lf 1144026463994478620) (lf 52228882915351) (lf 52228882915351)) (node (lf 139650796044446) (lf 98964100005940) (lf 139650796044446) (lf 139650796044446)) (node (lf 66528037642341) (lf 17181728928) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359083) (lf 8117450199120411656248) (lf 3359083) (lf 3359083)))) (node (node (node (lf 106501) (lf 94566926450732) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 837756400163045406) (lf 7046897705) (lf 7046897705)) (node (lf 100344827885064449117683724) (lf 1035953265466703926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023635) (lf 972865489972428814) (lf 2023635) (lf 2023635))) (node (node (lf 43433863536651) (lf 117656804573268) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288719405) (lf 1035922479140749356) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 1035940071327039564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754603131070) (lf 1153025968278323222) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 84023517438318590189256710) (lf 963865983540641820) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 7527109347266800336942) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364353055) (lf 1144039658134372452) (lf 69825364353055) (lf 69825364353055)) (node (lf 3391803) (lf 140751448309840) (lf 3391803) (lf 3391803))) (node (node (lf 105014166282391) (lf 1026938369496236060) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 918833287546896436) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 1022421581366280248) (lf 614443) (lf 614443)) (node (lf 3375481) (lf 8560262132181328658494) (lf 3375481) (lf 3375481)))) (node (node (node (lf 204817) (lf 98964972896308) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 9298086841542593069086) (lf 12550774955) (lf 12550774955)) (node (lf 8707854107422429315212) (lf 7896125300132025040954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549861) (lf 1153040261392826382) (lf 16980549861) (lf 16980549861))) (node (node (lf 7600842271574514024582) (lf 125353252028516) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3691421747) (lf 918828887621337132) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 1135019264605880396) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 936836693758705690) (lf 3383707) (lf 3383707))) (node (node (lf 5973155865) (lf 98964099989532) (lf 5973155865) (lf 5973155865)) (node (lf 434205) (lf 927837186387722286) (lf 434205) (lf 434205)) (node (lf 1859779) (lf 124805308334094) (lf 1859779) (lf 1859779)) (node (lf 3440973) (lf 7969786164642314584102) (lf 3440973) (lf 3440973))) (node (node (lf 2617548835) (lf 138546787516444) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 9371909858729212428340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194637) (lf 124807858077766) (lf 7584194637) (lf 7584194637)) (node (lf 3359103) (lf 1044949469739335760) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1646745) (lf 8926462006) (lf 1646745) (lf 1646745)) (node (lf 130304007577741) (lf 1035914783230836766) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656526) (lf 1035930175722389562) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577781975) (lf 1153018271562596372) (lf 16577781975) (lf 16577781975))) (node (node (lf 14027071633) (lf 86865042718748) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 94566053740588) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311374549144) (lf 1135020364117508174) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178773) (lf 972868789715271718) (lf 3178773) (lf 3178773))) (node (node (lf 10671579275) (lf 102260219002908) (lf 10671579275) (lf 10671579275)) (node (lf 4228243487) (lf 1026916380069101614) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563297027211302) (lf 1044959918186889238) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408225) (lf 1153025970023153712) (lf 3408225) (lf 3408225))) (node (node (lf 125906229436579) (lf 6862972508620426952734) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 963872580610506806) (lf 7047028807) (lf 7047028807)) (node (lf 7584211047) (lf 8117243009348296425484) (lf 7584211047) (lf 7584211047)) (lf 113258757996572)))) (node (node (node (node (lf 1335429) (lf 1144001175831429150) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487942) (lf 1026907583170396190) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980291) (lf 1144027563506122806) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488242360368) (lf 1153040261258608652) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 80999653353768227677749252) (lf 112159112429644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155279) (lf 6862999537914772619308) (lf 105015240155279) (lf 105015240155279)) (node (lf 5704933443) (lf 102262635364410) (lf 5704933443) (lf 5704933443)) (node (lf 2089087) (lf 140748227002390) (lf 2089087) (lf 2089087))) (node (node (lf 83418980732527781374738436) (lf 1026915279751708700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655849) (lf 6862999539014284247086) (lf 3825655849) (lf 3825655849)) (node (lf 68725718491165) (lf 9298194958719975735382) (lf 68725718491165) (lf 68725718491165)) (node (lf 3309863) (lf 972881983854805054) (lf 3309863) (lf 3309863))) (node (node (lf 34636696838159) (lf 1035941170838618140) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 7600896326860307644468) (lf 516153) (lf 516153)) (node (lf 128108541542568) (lf 140752723410980) (lf 128108541542568) (lf 128108541542568)) (node (lf 3285391) (lf 1153035866164822072) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155205) (lf 927837185984806917) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 918821191039942686) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 1144039658134208566) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 7010510423617259749390) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723237347941498886) (lf 8926462036) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703085) (lf 1144008871808253996) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721031) (lf 1144026463994544204) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249059068) (lf 1153030366324899862) (lf 17249059068) (lf 17249059068))) (node (node (lf 118208171548823) (lf 95665565057052) (lf 118208171548823) (lf 118208171548823)) (node (lf 104466155389082) (lf 8412553062806469427246) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241853521) (lf 1144040757645934694) (lf 6241853521) (lf 6241853521)) (node (lf 3350935) (lf 140751985180760) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031887) (lf 1135024762163740700) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681079912863791333380) (lf 7896134304032744914996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941707) (lf 1044959920468590648) (lf 1941707) (lf 1941707)) (node (lf 3473785) (lf 1153040265016705092) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1187975) (lf 1135006071070359604) (lf 1187975) (lf 1187975)) (node (lf 11745452171) (lf 86868935475230) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 918836586618650682) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523817079) (lf 7969669061156398088212) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957263) (lf 8926462064) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 918828890037256236) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270019068054) (lf 1135020364117213262) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260681) (lf 140748227035162) (lf 3260681) (lf 3260681))) (node (node (lf 14563877015) (lf 112155286749212) (lf 14563877015) (lf 14563877015)) (node (lf 1024029) (lf 927837188803641390) (lf 1024029) (lf 1024029)) (node (lf 107598678076773038304280644) (lf 1022407285298987028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440975) (lf 855775194974240806) (lf 3440975) (lf 3440975))) (node (node (lf 11476983971) (lf 1144052852273938460) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 9371972909123995729972) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693613) (lf 1044959922079203408) (lf 7315693613) (lf 7315693613)) (node (lf 3473791) (lf 1044953867785846872) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1006739467) (lf 927843786745823290) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907596) (lf 1134993975838375966) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465229) (lf 1144016568389894202) (lf 5436465229) (lf 5436465229)) (node (lf 13872496543863466033208) (lf 1153022669609173012) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1812111379) (lf 86867055984668) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319140) (lf 963864885774172204) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832722075) (lf 117655797940308) (lf 14832722075) (lf 14832722075)) (node (lf 3211543) (lf 855780696961564720) (lf 3211543) (lf 3211543))) (node (node (lf 837756402512576650) (lf 102262098051100) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705591) (lf 1035923579860729902) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 124805711134758) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 1153035865627951152) (lf 3514795) (lf 3514795))) (node (node (lf 8412490009117514285188) (lf 783713204634501150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 102262634922038) (lf 5973352521) (lf 5973352521)) (node (lf 8523735143) (lf 855771899526365196) (lf 8523735143) (lf 8523735143)) (lf 8926396444)))) (node (node (node (node (lf 1335431) (lf 837764097616855084) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 1134993975837900830) (lf 3288670247) (lf 3288670247)) (node (lf 1695947) (lf 138546787287094) (lf 1695947) (lf 1695947)) (node (lf 974931) (lf 7969669057857863204878) (lf 974931) (lf 974931))) (node (node (lf 112711552835723) (lf 963883579015348302) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458745999) (lf 810742498443296812) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728707) (lf 1144016568390189114) (lf 1728707) (lf 1728707)) (node (lf 14093884496544365527102) (lf 1153012774138593302) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 810731505810817156) (lf 1135001672419213340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 918829986595913774) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523604055) (lf 1135024762164019286) (lf 8523604055) (lf 8523604055)) (node (lf 3522863) (lf 936856485370658884) (lf 3522863) (lf 3522863))) (node (node (lf 10551960965571011592206) (lf 1144027563506122780) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926021652528) (lf 8486340042399976734772) (lf 175926021652528) (lf 175926021652528)) (node (lf 128108407095464) (lf 1022424878693253158) (lf 128108407095464) (lf 128108407095464)) (node (lf 3457393) (lf 1153040264211398712) (lf 3457393) (lf 3457393)))) (node (node (node (lf 122887) (lf 95666438078510) (lf 122887) (lf 122887)) (node (lf 12416589993) (lf 9298077834343338311710) (lf 12416589993) (lf 12416589993)) (node (lf 130306960662733) (lf 8053981238) (lf 130306960662733) (lf 130306960662733)) (node (lf 8121131109) (lf 1153018271159943182) (lf 8121131109) (lf 8121131109))) (node (node (lf 113811198713999) (lf 1035945571099918422) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524526761) (lf 7896044227642150830124) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232641372183) (lf 963882478497087564) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105596) (lf 972859989193064470) (lf 2105596) (lf 2105596))) (node (node (lf 963857191877664902) (lf 837768490630152220) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 483373) (lf 9297996778346138517550) (lf 483373) (lf 483373)) (node (lf 193520355442768) (lf 138546787582064) (lf 193520355442768) (lf 193520355442768)) (node (lf 3547567) (lf 140753058922600) (lf 3547567) (lf 3547567))) (node (node (lf 855771900802154638) (lf 125352379449372) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8412634141899923931268) (lf 963869282075836468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958059) (lf 1022431477776384068) (lf 1958059) (lf 1958059)) (node (lf 3219847) (lf 1153035867104346182) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1187973) (lf 113258623778870) (lf 1187973) (lf 1187973)) (node (lf 1417261) (lf 8412679154799943008286) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 7896134307331279798330) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523800679) (lf 828750302298963988) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731956877) (lf 139646903238768) (lf 9731956877) (lf 9731956877)) (node (lf 837768498751226002) (lf 8412643133699505373228) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777753) (lf 963883578008715342) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 1153035864151556122) (lf 3195149) (lf 3195149))) (node (node (lf 12416458905) (lf 125351036895260) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 95665028497454) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229092) (lf 140752723279892) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473749) (lf 140748629196838) (lf 3473749) (lf 3473749))) (node (node (lf 1351717) (lf 7527046288075924013086) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1135006070466281524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484325) (lf 140751984681048) (lf 16980484325) (lf 16980484325)) (lf 95666437472284))) (node (node (node (lf 10403029131) (lf 963872583764852794) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 9372080983420424912926) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436448785) (lf 963872582892437562) (lf 5436448785) (lf 5436448785)) (node (lf 1040507) (lf 1153040261795479572) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 86868935032860) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296204436) (lf 8486529189186280128556) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 120960373571738) (lf 126451354222676) (lf 120960373571738) (lf 120960373571738)) (node (lf 3277083) (lf 96767761432624) (lf 3277083) (lf 3277083))) (node (node (lf 6241361947) (lf 927853678659469340) (lf 6241361947) (lf 6241361947)) (node (lf 69823216672799) (lf 1135002771931463726) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870067985174806694) (lf 124807724400708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 1153042462697816112) (lf 3457381) (lf 3457381))) (node (node (lf 30239724199971) (lf 7527082316872943042590) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027399367) (lf 963882476215304246) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 87970326233100) (lf 8523735087) (lf 8523735087)) (lf 139647037456412))))))
set_option maxRecDepth 524288 in
private def p29227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c643e887988e3b17a482046cd8be21b2633f869a8d8f0adc30a45758a96193c2ef855e8893076410c435d8a96178c820420f82e21e42105d05b0f9d06962d981a50462082c5f182330b7e09cc550835d129d0836366871e84172154105820d17ca182c3018218841b15d4224820f041621541069075043115d6224820f0c0a41cc106420f86da2e3a106c67f034a08c411b905d17aa150c2f681fd0d461f543eb86c70d921e1c38e820d1636083c8378bda841b1cbc5ee420b97ba06941058b1b171e0da41068bdb0cce08c411b905d17aa150c2f681fd0aea1cbc2b6871b8e36410e3da87868e5f06942f685bf0b6607f42bb9043154115de12382b1050d15d62c0858320ba2f52191c3230b6115c607482c88893198c5c741a5a0ae07640e8802703fa11245ed85710aee15d430386050c062c6c5dd8be50a462e3c331867f20d217b42df85bb0b661a8c3e987d50fb21b1436386cb0e5e1ea4392870320ce124c31484990abe2f2c5e28bd50c96150c31182d117460ce40b281a4a0cf2e3c2de850102ca417c5e59061174606960b88a07016204ac0d2506184920b44196505f971e215426984dd02ae049409c830f02e20b445d144498892199c5c7444997ba11245f1856720ae0744830905f0c7619148338bd4a0c311245f190610cfa415c0ec85ed0f821b3c3e7907117ca1a6c8348b1b20eb1834839c523177541c62b3885520e1417e2b3844917c617342a2905703a217b40fe905f20ce2f542c19074a0bf173433e85bd0c52417a833c5bb0b66419a830c44917c6159c2a2905703a217b42dd85b303fa2f7483b8bd520c216042ce856d08121e0c2b286cf0c5218ec839507788922f8c5ee85cd0a8a415c0e885ed03fa160c32290758ada1e0c36787790f3215642e685ed0b7e16cc3098263055a09cc550506197ba11245f1905703a216ec2d990610abd41ce3e085cd0cfa16f482f50618ace21548308be520e3182c10b50618c7618a483044498a8a415c0e885ed03fa1124837c56d0b024174836cbd520d7160c5ee505d8b7616cc82e50698b7e41a2224c7830d9e2f142248bdca0d30d7c1c08379140e2e8c832c17106751a6633f86988893159c2dd85b320ca11245ea90678abe3ff42b244498f321de42a285ed0b7a16cc3258448a0cb1e643bc85450bda16f42d9863b0c9e2f54224c5830b96155c1d783b517621464224906388ea184282bc85520ad418632f867f0bda16f42e686990f9e1b3c3e0905f8d0a140c27c505d8c9e157a3a5c7cf0fa21d2a82dc7d10f8141663d0871ca0af08443038214a0ab012c108860720591b5e3cb86d6a0a70e8c1ef42ff807608c40e881f885eb0bd431582fea0a303b40e6504f809608cc14982108203126427d40ff820203fc31c504d85aa0cca825c6310c6e134a780d04b1dea08bc780504b845608b478750498072056c039504783a207da822c04d074e10541ee5043846608c41394ee5845a08a477a826d1dc9410612785c6a07f181420a85c6823703f408d503d8716182c1c7503b849617a420c85c6a04701ac0348057042a00ac1f042259dd640b481182251dc940e679f860f1e5d40de2a6866b0c7140d607381c2a0670c9c037859c814300dc05047078f7e1c1a00bc04b002d40b6118902ca063057c0e5502d8096074410a50239e0a3bd477582932039005e10a801700e540760258233042d406e02a83cb0da21d0e3de87429fef177c327868e9fcf19fc331837f0d4533fe07d812089d7019c27547958ea616c43658794891b271469b901b06be30e4331848d1a2619fc28f869d0f9e1b3c80e876d19fe2346270853a891b3f9c53789c511a240b42469023205112364e28d371fce29bc80d8c390cc60d7c33f848d0d3a1f3c367876d1fee404635e8f3c9fef12640d784d5203a137c29d448d9a6e3f9c537901b138a148c7fb901119c60e340db848d205f1834239502d987201ac0378071039a34cc35e832706323c42815c16b02de00b2814c4991fe6140421183de9fff19fc1688663065a3ffc34d4cc5a01614e2246c419083e13dc6628ce30a1a148c23b8fcb09131224035848c886311dc2098430a04f18dc280502584b2096c0e4c1c90a01408e0b89022a03727147f38a6f2036408e1a08c8ea0430f54016501f88ee14f280ec50919fd406e0b8835320362c24127833aa0370b541a78bd8a0330b5417e501789c214e22aec54b0ab9405637c87ad0dd1404e20c84fea023148c28f8ce31fe6344a807c5e508321a54806c62909fd1cf6366873c9fcf3f9c699500b9fda1db2804c12b0341401e24c9003883e13e2800c41f0a013ffe3e98ffb8f8a1cba7f3cfe70c8233fa7f3cd371ffe3fec69a8d370cae149c33f869d20022f6432890030bce3f9c58450038f9e1b3c3b68ffb1a6a34dc29386950a06400a800cd370a4e195c33f869d0f9e1b3c3d790010cee0c5461c500588ee14e2801c53b2003139c67f4fff86fe30e27fec4090b393fee1ab89c49ff3139c33b4ff78a46147c6718d131feb05c47f9c41f0f23126428043238f8a1e42190c32300da0c827f8c4e50cb63fbe321831b0ced3fb63e887ce9fd713fc7f4c63706713f9e1a989c49fcb126427c4fe38a0a12b27f0c4ff0393127c250802c838f071c03381c89fbf147420983c908b9165e033806d059516562ca80710b2d) (ReplayFast.packedGroup 6 0xe4091455f8a96157a2b1c54b0ac515f62a6857c8af715342bd45798a9a15e20fac03b03e907e601d81f883f700ec0fd43bf807a0efa1dec03d07790f0e01e83c2878300f41e043c5807a0f122b0c54b0ac115962a58564a1f7011c87d507b809641ea884c4e51fb1380e13382631c051b063608010a20f031c04380890b8d44162c483191f45440e7c18f7d0ce23daa588cb1105660adc5494b1196f60abc588510187c2153c1d48638a1ff170c12d82590c72127624d849d005943f62fb856ca1f703942318089019143e602684d4a1ef15442e181f904e943d6209847708bd43ce72182811eb14346012842121a143c621080c1011d43be0b081cca1db058c18f4f199bee39840c18f18a15315142fd866721d91f0e85487c2a1db08042b650eb86da3e2a7a9c2011ea51d663d08758a1d3131c31c50e1855e4382873c2cf06260c2a38cc7d10e31435e86b8054a1cb015486b809ca1c7141480b50e1848e0a1a3c3c51b200d1d5e3c387b50ead1dfe3d0877e8dcb00fc3de86e50169437e2fb856a8dab1eb436a8054a193015486481e2a1bb1df43da87c6a1b70a4c10946f58f7a1bd23d4c7c50f52188a86cc4bb113d1bc63df86f0a1af1b7c36950d581ea04ba869c157027143461f084728e4b1ed43924aa3869e0d4c55150cf8f7a1b92866c36706da2fe2865c7890e651b7e3df86dea1931c1c36947098f5a1c22863c0e500e543160b18072a187182420f86b30c5e13e2860c0ef039601bc247507f8c1641fa85fc68106ee1dd2850c669214142f607681ca8ecb1ed43b247358e7e1cd285dc7270f131e843c450b989d242de2708fd8a16b140431786b2a16703c424890b180e20b2a857c68f0c560cca856d0670b8d42ae2e886c6a1531f143b750a78cbe17dc34c50a581c60322851c5c10c6613fa850c12b061d425e1e4856aa0f305c419b44318a1a177404a84309fd702541da84329fc33f8419c8feb05b641e236bc6d700a93f862e2825904b63f823c9c5f10d3116c63c985b0a12b04ac76350878cda1aaa83ac67d0cc21a72827c33b204f18dc7f4c2db05ba2ec683a8500971f13f427d85c51fd11b1636287c2963718a434a4aa188f2185242ac2550b8d1f3e12a83850c161acc318833a8adf0314237443584aa0e143058333058f18c435941a5834a253c84a82c710a615bc28c8bb10d4210d455080a50d9f02540e38dfe8d4305d42129027213d10d6127856f212a421c344851917622f1421a81a5212e0b1c42a88530d4218d431b82db05ba00b45c784230b8e140419786cf17ca182c0e38b1b06d23c6a367c1a5140e0b1c1bf904e8d43093c163885510a60ce4199817309ea13dc1af90670b8e18e42f686a90caa2f9435087cf0d9e1db429e847d17b91a7e33f869ea13f096c0ba8338a13b01ac03781c4886b253c84b9095058e17242f385df15422f545ee8095076a11f421a874d0d8a1dbc29e456f834a425c163856ea13717f434f5097929e14245e250958d7e421e0d282c72107071c79e504f838e3c6a3bac6630d391b2e36587748adf071c79c44ed820605020d2c56f0b8a413c27690830d7205c40d250838b8a16dc19b83330c5613dc34a44eda09e15bc2de86b109d9413e2b785c5058e0e1c5c7832121061ae47d0904f058e06ac79e5083858e0d7c1c38be50cfe2e3c331869d0f9e1b3c3b685c5210605c419c50838b6e0b1c42a88530c560b6c16e869520e642642818bb1203e2eea827c33905b60e747c08f3d209e06bc7af83051d8d13b65f282c7171e0db47d941a5858e0e1c19d863120be2e3c0d2860b0c062c6c2768bdaa10313842614e0f82fa383a276c20106d23d5a274c4e900de13b282fc3870d6515be42a8853041e05c45e5850109fa18dc2818bc509c24094163833b06be0e1c1c18be5163619fc2ff869f09b71f3c367876d0a750b1e26d824f15420d4c4a742c5858e01a416244dba12a2f942b78bcb20be420c20f82db177614ac26d8a06a0bf15bc5e5905f0a0205c4840505fa0be15bc5e5909517ca18bc359838721031484503505f8ade2f2c84a8be50b7a18245dd852b140e05c41c39027067515be84a8be5212e281c2b786090a4a2eea2b7d097212a2f9433686b30d560e1458d856f21022eea2b7cb8f06be126442a8853083e3fcc27c817502e6140c83390870b8e42442e4868b17b62f8c2a285fb0cce19f484d87c10d9e1c8c3c1905f078e15ba84dc68506aa1914550835d17a9425e84a8be50cda0e1c35990658b7a083a26dc38720c9135626d862f09a91a6e2ff867f0cc60df434d5095a12a0ce431b82db212e2f2c294900117754266210841d0059425e8418790a12b05c42938a06a12719fc342820b211d42461ed866f0afe11cc234829d01ca031a847c67f0cbe17dc34d508d8482166a845c5450add421e0fe8201210e2f6a844c54d0c0a421e1ed866f0afd421620a871ca107108c21285c510aa214c83b802d05ba0ce2840c5230a4a2f941c38a06a0ff0e14356507d846e08c42af507b8a9a1544109478f8d9e1e3c2d8507985ba41d62129074a0ef02340b99075884600b2839c41b082e00b21d5c639011a0eac085802ca0e30adc309506f8b0615b2834d0430fa9419e2a785510059417633085290d311d463d08750a0b7184c82bc7c30f8a1e6a397cfed0f311c7e2e885770c26)) (q (ReplayFast.packedGroup 6 0x4786632847718a9477e1a089cea3bb179c34751db83be15628ecc6050cde0f6c2bc51d7881e167a8eac37f0ee9474e1c0869ca3a3194434751cf849609da8e6c24b054d472e12585c6a393182c1c286b28ab70ed42ad51c783e60bf28e2cbaf08ee2ee287fc2d521fe41328e1c3190ced44a63299128a3831a14105869ca37f43fc19c4a1b8d5e1ac43188a1aa37b19bc31c51bb8ca615722edc5db0d09130e09584e3098546e60a88138a36f0b5419c51b583e6157a8d9c66f0af542ee3338201215242ec18551b185aa0cd2830c60120c1096e12d8336a35f16042bd51ad8eba19da8d5c14109da041419a51a98c7a191c68151a78db21f028d2c6d50dd1468e038806d09e543d6058860121e91da63b484c2a103125484051a18c7a445a8cfc5c504ed46560ab813ea30b039c2255113846a085a883c06900da071250dc5bf066521b650d9113220e4654436886b0a4e14842928c43184e30448c2866d083e3fcc304868b0d66258c856919d86822fd2856c17502e60cc4856519b80d60efa1d5c6a90d4e0eac8205195a226465435e519982c213cc8cbc06b0395465660d9107222630fc2739195180a14144b181c71b163ce4799868909d212643368341069e18e45fa82d5171946568838c1b187e139c20c851909f212642749193838e3cca8c8c15f064d463e36587b8a31b019c248518b85aa0be28c4c66d0d65459e2979166a30f054c09c51858a42149461390071821460e0f985e30ac9460603384f2a2ff198427084db89b61a728bec24f066545ee16a8638a2f31f0c29d517784aa0e4a8bac7d30d8a1a128b9c5d30c8a1a128b8c087019d45be11e8564a2db093c826516b810202828b4c6470cc213843b7c76f0a75444e50d91132105459e1b9909aa2cb0e941de51638cd6180c355476f8ede1db43628fed0d0a45762d08698a0fb16041e385788afb15e42be85b30c0e41f48ae8210a2c316048afc4df0ce545760e8855ea2b70e8c1ee475f8baa138432584950a0a0ed4256842d0ea21d7a3b4c7690c45456609c8021019d455e11b8210a2ab0cb412285c6a2a7129c74051518bbe193c346514f8f6a4536339914b8ec61eba8a4c31105ed449e2ef9126a28f021406351458d8a1ec28a1c23b064d4506081913f82aa04e289ec16309e544ee26f813909ad44e623b8fd0a26f090c2ce51358da61c3c1015133854e0aa41298214a2630954199512f810a033a896cf3f1e6e19c4788512b8b0a437e2ea90dea25307cc17b5033a0663f727f1c3b509c212543258fe2a24f193c2ae50a5810a4292892c0850191448e2db868ca243040c0bb511f8c16421a88ec5851fb5446e2ab9119895a1d843c051178a1644562ec86848f4311dc3d051138a4e14842928c43184e4434608511181ca0332887c5e50d1d44363049086a21703bc0e250178a0e405a883c96306ae310287ec4d721ef040c09c50e58c82139c33950df876a155a86dc5e7058943562728672a1a30924196509784821672848c0e30199418612385b088d716f423550339f4219c47ec502987460f827ffc6090d553f7e27186729dcb181484847d1805e43923e2c047220d1efe2a590f68f7b006c868471f85621c7a3dac665212d1ece1178ee48f5b08fc81947ab809a40a23d3c3771ffd1e862fc8fde8f3f151487e4797808243523c1c54521bd1df602590da8aef17d42bb477b86ea41823bac67f0ee9155e2a18556822b00c408a456b8a8a15aa0f2c03303c9079e01981e683c700cc0f143b7806a0eda04dc02f0135025e0178096813300bc04c409d805e0272098c041026104be020812e82670104099412d808204b208cc031023102ce01f80b2816f00fc05b40b5807e02d205cc03f017108160218204840f010c10342038086080a0f4c03303d108260218208822f00c408b43cd808a0f321e5c04507950f3e02283ce8d3b19fc34e456d8a8a15b23a6c7c50e991d6e3e2875a8eef1f143bd46d98fa21b623b1c7d10f051d1e3e887628e471f4439147018fa21c0238ac7970e291c2e3cb870a8dc71e5c37146eb8f2e1baa39fc7970e8d1c4e3d687128df31eb437c47298e7e1ca23b4c7770ed11d863bb87608ea71ddc3a947038eee1c0a2d8c7a10b611dae3d0879e8ebb1ed43d947498f6a1d7239bc7b50ef91c8639b87488e2f1dac390470f8ed61c5a386c76b0e1900463df80108d831ef436046db8f7a1c3a311c7ab0c451b663d3862280ab1b6c02a46d38db20152368c6d300a91b0e368805480231b0c0084433876a17543258433012209e40ef855aa0df17bc2a2906ea13719fc84d432d8d020cb2342c67d0d091a8e33f86a28ab3150c2ac455b8a86156a869c04921a5429602390a48893012c22450558462415283ec54b20f9414e026905289db0124276505d8bfa4172823c231208d046e01c811a8423012c10842138096084a10ac04b04290866025821887c301341f043e5809a0f921efc04d07bd0f7602683dc87c701341f142178096085a0fbc03b03ed403e28c900e814b00dc05240a3806e028a0eec55103b90eb62a783ac824300e4090411d80720472065c0470195033e02380ce8aff15342bf4cff807233fa09dc049027504f6024813c828301240a0413f809204fa066c0470199031e02380c68193011c06440a7806e029a08fc039023d04e602481388247) (ReplayFast.packedGroup 6 0x9ac41c41e5840e02dc8b181e501a2120c7818e011e5e034c71a86e505924964038806d048208cc11f846509e23cfc7798f111e4e49cc79b41e5840e02dc24281e51c0238d47098f1116421b9a7e9c06d23e11b9e03b80b50dd21b9c37c87130dbe026c12f82c50b2e09f43059105027e1ac474b8293028e3bcc11083051dd304b400582029c2701dc11f8b21016a1b9c36f809b04be165c1934b218312064c0cc8ed709da3a5a0f2c20703ca380241cc4630c12171a0f2c0e30dca0b2411f82330472090410d82c504be081c79f8ee91de63c440f286e1013601d403c80cb018e3b5c30481b70d6107963848713039e0792372c60b052e1ac2242c2071e0512060af81cc840f49845908839090202dc8b1820700d601a406880ed01ce03842ce84851fa60acc15c860f1f92384c725802f00ee0e9c8c88f96874f00fc1fd8671029e2da436185210a3a1b92103cb211072120405b9163040e0e9c93881cca4e712dc33885691a2949c6036815f0b3a0b247e984850c1e0acc7e48fbf1f2e12dc3388b68874f458c1f183e10c1200941d386b108de06c40634b21816e49b241cc481016e2c840b090c100d601c420781cb107244141648f8096432c8424080b724c23f447ec847d24ca12141598b4b09ca2d1a930d105038d2c8624080b7164209f4159926d24ca1212590c0b709d2120405b91630832071c882926124ca121493a85010356069c0b88b21107249dc9384b219642183c9398fd324ef100c1f14b219f5a3f2475e84b916420d8459a5275a20a458c317849f0d5e0f940d881af24e249cc7e48ebd1f7e392c25c845b16a149ce23d853516a2440c7e152719fa23f647e28ec708f612ec5a852618c121054930526f836211ba936c161218249a603581cca4c311bc0d886b0a20b182c1c486b0951b2a245488a8d09ca16247ed4fd39fa614d47ed4f838a3a3f62242cf811efa14d47bb4481816e458c24086091ffe1ac4312862f090a0e240e34af995f2139c2728ae695f32bbc2708af89ebb17a48e5448581de3e0c15984851eba1034931859c9ebb03bc8828491218210547ec81cd00da057c0a9821716ca3e7c7618f5d0a420c144f681ab0a014416077806f00e20ffc20581cb064e3f0c7ec81af16ca440e25f8ec2890b03bc2428207092112160778485082a440c2ce859500da08f42f081cb0aca06c48148472a20703bc931919116ca13942708b6096cb2c845b2910516d13e0e0778f83218249940e381cd1f023df40d7806d02be3a9410b859d1ed6440c25c8f51060a30a27c1c06f00e210341ff840b064e085c1648f831ee63df48818f511f0215a425b8d14a1830584278448181de123c103c06f039902de05b90870b7a19b435781c703561e4205bc207223e443405b8481218120e67e888378c1e3f72240c06d056e0aec15c82b31e5e40e423d8481048608dc11e883710723c447798ee9039e49a436886c30e0e1b6c0f183130405430605b820722c63cbc79e90390a6a3cdc207859c8dbb058c19340b7840e0adc15d82b30cda443424484271e7a430424780e501d638d4700807701361b7486780b30a4a02da860c3ff08163d2624c84d29dbf01c4034848e840f19b4357911f221a081c92c90c11efa102c24780ef1e05081e88f9261040e120c9364207a23e19b4357926124de0b1412f835f210e17b4103847d0b9e3cbc30a80ed0f4a0b2439e806d043608e4119839f03963d247ad82e3031206ac0d881cf03c63b7c725870500f61b92937c47b24db49947974207a23e49849328f3d1e5e4994162825f090214d479b8207059203a40718e011c6a01dc04d86dd219e02d40c4819303323b5c74b926b8206434a103c06d043608fc120823904663c4479f8ee91de600cc0e7804324d21b4436187070db607960f281e30b060c4c10352698296051c7358e9724cf03ec08e526581da0b24931c06d039949867c08f771e0614d492e8f7ca4bf039c877525d82c2073403584f2a4b7173482d50c189be3c0c86080ef035e123c1ff84d4a4b303c4247925780e20b2292ac5e724a7194434a4437886e110c2e35251844e00cc02081470dad493e78d81991d1149360848638846308c4108524b822a001404b524981fa0472923c5730b39491635e8f1ca48701fc0515241860a073c103523f80ee02d404c923d8dbe1b9a05bc077016d48ee03e80df019148e611c81f8a0b7416c3425237a13247e291ac23b03ed48ce256875b0f61489e9138326a4631d7433a522f8b421b22916c65d0cb630aa915c6d90f5d48a603d80b4a44f056c17e522581c60a5c3e2522380de01c4193521b80d2486a910c49909ad487e0aa8326893b127426b50698cbe423c8348782a43b18c431b84d6a437019c193521980de0c9a814c3fd2051485e3ae87d4a42b073c0f1521384da07da908c33d069a0d3c486520f8d3e4836805853ca2ef0b5419c91770669482e127920523b948260ae8122a40f093c19b52058c560ce2901c41320c148062708113092a12ba8ffc153027d47f607080cca3f71bc437b51f98c0a171a8fbc18b1c5547d623b8cbca3c71b2c29d508189c2478c840455b8baa156a8f9c34106a62b128f8c067059147be12a833aa3db195c34e51eba3d233d42738d18a3d313942708d02a3cf0c84782428b83fa0a2a8f2c1030275478e29d87470ed9))) (q (q (ReplayFast.packedGroup 6 0x126449784a1093e18bc31b893112761acc10385bf0c1224cc1f2833b12560f240b8912f11d614ac7d38e45032e3ad47928153027549e6304905ea2a71a148a28672a2770f6c8ec929909ba15fc8698237004e08421e8c3d124f224da3f0d2890c210f461e889368fbf04ac74a43d187a224bc498893b25061f7c3f084e5227624ac304841f09f21404281817111d614848a989330bde162433987b70f721e24365856b0a720f1c23a8468a2a719ac8b18207229f42b434586bea2770f4449784e5126224ec941845108f6147482d89330cd6180c82f913aa0b717cc2a28589229d3b967638fa11273055409f45c98ec61f021e8c3d1126224ec33687e10bda17bc2f986b320be24cc495854d083e3fcc0ba8ee487a30f442e489298a02241e2e283388b9324c449d866d02ea1f843ef817320ce4a0c950847b08fa24ac4948609083e401c8a9871d0a321acc8568503120e24e42e482b720b54a86498893b0cda0f440ba87e10fbe05cc833863925064a8449586091ffe107c80391530d6642b428186890b9224e430890570d094a860b888eb08a2149489dd13b09124a7e0e38f2ca2774a0c20c84f90a06146449c85cd1fd31a147d5c7cb0d9614f21e8c931127619b494187df0fc20b6c16e8925253a24ac7f4817102ea0cbc83b88eb005a13e4281852508f63eac2448519087624e41d685cd0d0a0f443e5848f0d96019c89d85389f570dac7d5529d8cda18247f9832f0d654a6e0f59272a5330f6c33784d2a4fb178c13b51538b0247644998589126d40e610781710b8a0cea7fac58f0ce524c681c8931126d2c862f285190d2924c62f88ff50d321f4c3628b2112721f543ae86970d7a3fdc498858f0cae4a0c93e4ff58a3e24bc291852712563fd4475503f8a9a40fa7dccfb922a63f6294bc4190f214a560b89000a5271b2c2a05291a2de19ca947c673229615aa946c2d901fe0bf2945c67525131d743ce50718ba241c293ed27d0ce94a1e2c786128f03485c36445578aae10b43a98780a50b0b3c36c5283926e190449652818be2173c23e8610a4ff16041568612a4fb0c64492527b84860c9a93cc65d12492a362f886570b1e2a34364527786fe40228a4c7d70faa1dfc3ae85590cea077c8a45275a0821f5a939c2d520320bdc0ad811ca4e318c419c526183e6178c13952318eee1e6a8f8d2310fa9476e2c7855922de19d28dac58f0aad45be3bb87b0a19f1dfc8ed4b218b9a27845b0863d16421a12820c76b0c2540e63318924a037402c34c4f278e5e1a62709c16506592d9624c86389653178c8da4b218a1e24b2546c72f0c21278628386470d092106244849101ca11ca09ac027004204d424e483f81fe11c241cc2e703c51d061f083dd208a47e238bc13d0e1b041c08286388ddb01f406f80a1014648ec06386e7882a18347ae400d801a001422b80b507961b9639086ec890b03840d481c2874f0e9c361448381ea0462223c4470872171a238c159023911ae386874087c715a410243a78dea1b6c0968203031209f406342bd881a124215dc6530ac90ae62358470840f180c35941e58da61c5c15e414386e20d8c1b48bfa816f081c79e8207016e458c0f2848502863cbc81c85351e6e120c2ce4143816e07941038d8f090a0adc8b181430c1644142748f37057201a403380e50dce167409f8e3510723cfa15cc48f092210547ae8af8828702dc0f282b3090a081c8b183e30c123ffc3588625028613c4036816302ae085c2ce8f111d2e3bcc79f830516521624592414385660f8c15c82bb074e124420a842708a2363c15b8f370a623cec220843f08763804791802f07e620fc10b859d0dca3bcc54681430086410436186d10716433c36f81890172026c71a8079036e3b5a41fc83f22de165241fc2b705660ab4546839d1e2208ec13d46e59e6e16741938f3f1e2219c4420883f00e50e9e034806701ca03ac373859d09e238d47008f3f1e6e01dc01783a687c70f8c2478edf00ce167427883270dca2d92373c06900ce0c9c788448583ca081c2428f2f207214d42078f36890b0f9c038806f03ca0aec15c820708160ffc2028485064e3c4479b8f271e461b940a78045074200d480d46e59e6e12dc7934485881a01c403781e5056e0acc05b916308a214742928489090a0c9c5b244858c16441435589e10c5a40ea0f2c207016e458c0f2851d08f61494242806f00e21b9c8828a1514ca0c9c53083190b123e5c2068fa2890b079422880b722c60f8c242848f01e203947b9845b1c7d12160f2847b040e3cba0f2c20703ca109c23e86e5090a1b9e035807105923c0a372c1e508fa081c05b91050dce01bc0388327027e3cbc205840d1e0644143728f371c6a3cfc78888399d2e19c40cc84b914c91b9e0f2847d084e081c242cf031e5e0a4e078849083cb081c05b829303c910de220849085273c0c07484371e5e14d479b8293059201c4241c06d09e10a4e6c791630c16441437286b11c6a0a4c1488ef3090613c40b181570b2e3c4474b826f03320c142e38a0f082a2842241c06f081e100409f8f3f1e4e3a5c2b48199097e298221bc0e91b1e458c2418e35090a182c88286b105260a447798437092201bc20683ff081604fc79f8f271e6e3a5c2b484b703322982242c0e9058a0b2492c826b00e2182421b849089071b94162925904de) (ReplayFast.packedGroup 6 0xbbc2f38627013a1a5498b85c30c6a0edc1f982f9085209e407490ef1b1a146423544298a96154491c43f382ba13ca1dbc54f0a96179c313809d07e60bbc2e186350aa201ac0378071076e10a413b8273014607e401084d9823a0be2214c40b0802103c1f3807100de01ac2a5855104be1df46bd8d7f1b1a360c6c0822f008a11ac90989871a8e036c21487bf023a358407e81471ae205f43e8446b9af6170c31a862704f20bdc6ba924324120b8c6b88d5502f64b521dbc09d0816100420783e700e2153c2a585e70c4e0fcc17785c10c6a1544213844b09b20be40fc877d1afe36046ed8d750742363412f87b30aaa07a423583b68efb01bc93444d9813a13a4200862d0c661efc26e43f3880e0f0204ec2ef0bce189c34a862d0c66152c2a685510a9e097c1f98cfb078201ac037807107ce101420483fd1aba1df41e18427088a07346bd8d871b1a35dc6c0809d0ce215a43df8d0109b2138468a4d5d8a9e152c1f983c100de01ac1778d5d039a35ea6aec3f30a96153c1e0806b00de07341cb8d7c99f7170c2a5854f1b1609da3dfc15124cd0fce17785e70c4e1a3c98b8cfb1b0e35fc31a854b0aa2189c01a83f30f7e0b8417b82f903e200ec9098d5d1adf03b40ac81cc9abb15342a585950aa235ec6c68d47029e08bc33892dd02fa35c407e811d00b205448338d61010a01046a780d30dae1cb418e8305042a35da3dfc54b0aa21efc67d8d7b05ca0b8c6aa8d75263207e267dc62d0b7649940e386bd17830e2435947bf99f62f043df9262978333ec97d85c30a9615440fc827901d24ba45e04cfb8a9a152c2ca8d7b1b4236325e0c54d0a9616545e08da11b1a35740e684a702a635bc67d4da18a961534338906c97b741ac5ed4bc18a9635646db84a725a22f026b7c67109ce36846b78305170d355e17282e31aad4c5e17785e70b8609dc98b931502b2039c0e6531980da07c409153178bce170c13982ef0c4e18d42a5855105f207e4034806d039a4c566bd839d1af10bbe17792198a9a152c12192190b35489e9138320a5cb00d40198d92a1af0fe41fa8dbea193073c8644ce382b64922177c5e70b86338c177409d9b1a351c6aa8d831aee361c017818101b602740218223029a435a967c54b0a9e0f0a925c6f12495261e2a5854d1b1a351c6aa8d831afe0604214898b130e16144c24ce382be073407680e704ed0bbe2f386270d2a170c96782ef04e609e411f8ce302b60c9a6c5c4450785338e31a854b0a9e189c17e93010652058c0aa8ce3088a0efa671c6330c4e18b426c863505fa35546c08d751ac24b946c384bb05d22efa177d2cf0bce189c34a85bb0b824b341778ce31b1611040758489014601f42395313806200d46ad4ce3a59a0bbc671826d1b154c3e07182970591362e6c68d551a8e060496e4ce384764b3c2a68551042a16ec2e084690a9a36346c18d811aee362c6bc860f19c54c2600d805701454b3e2f386270d2a170c9679309261e09cc988c2ef25994c3e2f386270d2a4b3c984930d82b64bce11f8326a59f01342e1854d0a9e0ffc1f0843704f209dc01d823b01e24b3c9798072a61315342a7930924460f7a984d309047e18d42a585510c4e36346aa92dd0302351c90982fd06414c262f385c304ee09cc11d930883cb183c0f25309806e01342dd85c108de037c03e9067260e4864984530b9b0e362c29a8d82a6130134316854d0a9e0f8409a8072a60f058c20084f2a60b1bec0974ce388aa15a4671530380d2019c194530180de01c41944a8d8b962a3296ec54b0a9a4b7297fc15325fb06bc0e147bf80be1efa97dc15902454bbe07e8120a5bb4b7497792f98b12163c4dd506da0da2f6a97bc4050fcd4b362a5855125994bd62aa8d7ea5e70554978c62d0c66135a977c54b0a9a4bb64e2858513794bae05e846ea5d315342a88214a5cf152c2a8823d03f1446e2ea83b522354b966bf84a71b0d1f9e2a5854f0781079614081e48fc71f8c3f38072a5c710ec20283bea5c30c146b052c780724b1a67dc54d0a9616546818cfb178a34042c18d951aba0b9c6db52df80be01840e652dd8a96153496dc9bf139a160c4e352d982b6048a96bc54b0a9a269c4d2858313454b562a5854d129a252c2c18948a5a71014075843d09214b466c885551b6110de0758436a59f058c039823f047609d2965c16f25954b3611d81f8a59705ac8334ddb9af635d41738d549adb373c6ed84bb1ad94b262e086330a014b1e07e807f20cd4b162e0863309f11efe03480ed01ce1efa961c0690399055e2078156a583193c34a52bf8be2195c3644b298ca62ca295ec5b30b720a9a95dc5e30ab94ae61d183c0a56f107c23752b5899e134431c52b3846a0852958c0fb02a204f2957c0e901414ab6318862b0aba0e8c2be52ab85b60964199411f82b2047a8abc57f22ae15e2954c565047a1572953c139041e04f25a1c47d08f62d0a952c5e904f146d631f91b4a30b03bc8c2501b89ce195c80d853aa54703848a352a18092011c0e0528382e2409c7d351ad89d23cca812c93306713e9e0b8833b12671714812493181da43ba497c36d0eea0c648d687d48aaf0ed42ab48eb8cc61b221e8c3d11269055e0ab84f28dff1bac37f47b58a8a1ed21e8c931127624cc1c388eb07a212644978925025612840a085211c8b071c74a493387a2)) (q (ReplayFast.packedGroup 6 0x3a140cc8e26a78308049e053bf8b12184a5f1d3bf17c60c4c62253bf86324efa9f8d03100d246429f7c4b9136d4fb612a8336a7c724cc9f153eb86a627a29f4c34d12a134a669f8d290b0a34d29f3c58f1a7142d619d85bf0b8a42d29f2c62f0a0147be1c291eea7c7409c19c53e19fa642f29efcbe1069e27428edc5cb23b54f7604080a2a7b7356403f8278a7b3172c2c791b5154b48c430940a781d2029a2f0c5e106a60d3c55253d78bea184a9ddc1ef005907d69dd81f507793e661c193ac96273b240be8df28bc3254c1a689208ac7157c2b183fd074617841de4a959f322a5458953cda79a2f941898c46a7ab01341ec802ca7a701c427753d18c6218dc35985bd0a014f3e075933c9f830f247e047638ec61e62858c24105953e6615b82af16f9349e2c48d269f1f01ac8584e759f3239d42538f8ea79b0c6c18c8b92a797012402381bea7934ca42ae93c788064aa29e2c0f105952a561598a94a097412c9e1d0d309b94aa6954859d0ab907d69dd8071081207d42af53c18cb217bc2c4856d229619d29dfc31b17214ef69448672a09f24cc82753bb8aca4aa40fa53b98f12422a83ac3730a5a41d22b7c60d0add23ae1b688eaa76f09541c1833aa4eb01fc052478f8f1e1e62867c58f0c7e172c93a92bf055a1f5c8678272a4e70cfc80cc3411225136616a84d901fa406491a82f889b30b5493981f700da08ec26c53b58806167a9d9c24905a208049d8c30b050e4ebe82c872698434ebc1b3836118414ebe63b836d17d94eb612a904ca75702f415c502582e240929d4d12f019e021c19c4151927204fc0a882f8a74f19149d29289273d4e962c79346a747195c3318c1ca743174c3228558a73f163c9b94bb18c6e0b645d8539d883e42b29cdc2d5213e05cc24c906722f54d1e2fa9346a73310940165397893e108c27c53738cba4dca38ec4190e394e5601d80630072018419382f4a44f489c17b43a980560ea49ba539383d607729c8d2750cae0e749c7c58f271b47c495f52758be2172c95f858f24e94e2e1a7834d12254e262c290a8a70f100c1ee4acf8bf6160c9a345d78baa175c567528ba516184a9c2c023049a3562857c5e7049e42ba9c1d217257d4e0618a865d0ce948de2a69236a2eb17348ba492f8cae24ba82dc66520b545fe28f917e898719a42615101809a44029bfc06724914d1e2e69346a5d301ec974400d81ae003209ac061026946e607d91b88e3f17d438f53758c064dd2475c5f111d52c6e28c8b1aa32f052c8cb534588824d1298bc0d7262d026e06c809aa473052491c534188464d023d9c21d0f6548fe069923ea6d7056488543e384460f8a41cc2271071475629391d4a1eb149487a531f81d24daa20dc161263d027e20d809ea6fb19b48e45215843a48528dac5cb23691ed62fc87b4a42708e4909479f8cbe1e7a3cbc1450f2d1e0e32f87828ef71a043bd492787a2249a96ac07d25a94dee0ac9248a5730ff495c5379880e1f9a103c66b040d460e3299182a2b70ff48ad505583a24152829c3fd20a5411e01d9046a6ef183406282aaa6eb19ac8ab5175a2ea23aa9a6c2d926994dce18c8674a6e3103c279536f88323f929b6cc4119320dd45bd50c5847e43129b5c23904da0b2a9b4c40d0482167a9b2c15b26c94d9e07580a6a6cb0bcc98d536183664d849b1c60d228d4d860d991248dab01040a486d4a37707d48dd81f6a6bf08fc7e98326a6bb03a499e535b81c6451a9acc5bf0b8a11ca9abc0ef03994d56075844124854d4e07790ee811b023404585c6a6a306240bb534f81de1242999c0eb26654d3616b802c84630744118534b839205cc01646ad8c160e24356509985ae0b6484c5349882610b29a3c2b30c250aa60ac81c285430aa42df82a0963710642f28b1b09f14b062ef92c0a68b110c03f90a3010149de29691d524ee1c0c3ec53438c4a18c417c5341804a00a424f817709fd4cfe073933d80fe02827d3c6371f4d027e04f8251011d4cee12487a6a67339347e384571f814cde7f6905ca49b06ac27e481787e20e8422a8816a08b0ae48149329208a1814237410b82164932961c06d25854cd62008072a62f01ec98b40558e420152999c43d014509ee0b084f284e309c42dc827aa6630584968532f85c20c82993c179264d0f0620483c0a65b1114051532b81ce028a994c3a307fa0ef2993c07901314c963369266a6470fac1e551e5834e4792990c07701a602d209dc70d0275037e03e80df0145205e25f83ca902b205c40a8072a63f102c278506d81fa41b298ec015003a01ca98dc0ff02390bc617882eb0c71492e36f924a8107090c2cd40818102020c2e35319850a02ca98bc45701694ba60c5828101654b660db9146a5ab037c05052d1806e039c039446388c6119c2e3526988161242933c6090d65491e1d283c2a47312ec097519781ee0b9c08a409b84ca026a86bc06d00de491a836c15d023913ae03584eaa0d705848cb90c09bb708740e781e69b4301ec05942f385e64b626aec6510c9e07e26acc27304f203a405147778eee1e126abc08520cd34566ab8d9105d2356267dc60f1b052f56172814b02292f4e0a280f502592f462a5854d17a22f542c48bd2930f435c6e383f11bad1ece174921488d7037c03e80c6876f00ec01b827885df01e404b409d8a9615341db9317211a) (ReplayFast.packedGroup 6 0x4982a87c6510d214e063219380aa1b07ac9c24ff58c7e3fd2a85c5050a122622a84c47d1751406e2fe85232035541e2f391d0aa071834a81550589ca14e2a6fc3db29bd540e06282a4a00b148c80255018eba470aa7fc3db09b953f6291847b0a71448e27d84fd0c52448a36cc5ff0db153ee33784991fe60f6ca7cc1b509b953de12582a4a9eb19bc303857aa67750241ef4b5982fa380236cc5fd16b1188e2a183b50c4515262ff933a85a7152416986d8a4fb093c93e54f382e2083c2e28336a8c31904a3054f18bca146434954b3a966421aa77c24f058515f6a0d91830afa093499493748e3f1624100871e9bdb02546f654e3a9c646f2a76c10d05e953ae30691caa37b15348de4777a7121ddc89553e5883e4f947ff4105820a0502948c641076a4a422afc6030cd6157aa74cbb10ca640daa73c13709e5505e3209416a96f173434251a78a86469c8b94ffd86fa50d22becb292836501c8c181f304a20ee47fe909700d252da2aec55d265215f2a72c607237a538ea6f82d717620f6481551bd893246f2a70ce130a0141f6013817688bb104c308907d08b902ee03480bb2265536e24c94cf1fe54ee638681408ecf4ee43b3410189321404a6d8100a9bf19bc24c84dd09a615e49b8c13726e153762c490cb8ef6432c85454db8832146aa6cc5f122e9535e1259260a523163c94891b4a9ab4bbc09082dd0669534e82685b923a1534620c85191fc916c620985b0a257190489554cf8cde0f6c94c926b09b953360b890272071532e2c4856aa993195c3c950ff8ca243faa63c54d0b2a378aa30c49528c112ce3ae87490c8212cca29867289ff106428c84fea98b02340bb54c3818a18342b785c5054d53068c485bd1fc952fe2df8276a45f48bc3425399a72e4e6427c5161a3b2458494c54bd8bee422a3b2c4d7260e1372260c65b09c612543b2875d098241f47ef54bb8c4e152c82382f6a973144488a54af8cda1ab4a5754b7814609c2a5acfe50b7a421aa59c5bd0f2152c63368638a95f525481e9086a86319b47f281010b821094a184e71807a00e47384409a8da1022a56c6bf0d5d52ae03084f2920f05c4483820ea953126426b81b528b7516c3c854a7a6ce4adaa52c03b00720bf2a51c6bf292952861b89434a93f1af4348549d82e24edaa4dc201211550d62ff86c8a147428ca1a84fe819706fc0de80850195126e26b84d509360f7a42ac60b10a952660469430a92f0b5485a52538a32179492954958cda1aba92bc06b24ad524e305903aa9233e7c73b84a71f21523e328910ea16b0e1c0b890b4a86b127c25094350b8d48ce320923323855236478948b8712499a6f8c1811be1522690d8480a7ab4f548ab5487a8ea1502a42d1c32907463c2a05285a50a470aa40c161039551fe9449478a50b4a143d7547d870a44c2942c65d250948ae34082d10cba48ac8e1547b8c0615e28e5c5e7013a472aa3cc2b327ad1e563ca9348a8ef19b45e054758ed61dca838c5ef0b12196483854738bbe1592a37c2b328dd51c628284e70c8250b42c791190efe187c3db8672a8df17d430a546d807a00ec2b253bb86d60e7a204d3bb081151ae1c293aca8d319b426951198c820ed488c942ca8cf49a420591809783182c5e051c38cba470a89ed301227951961ab89d4a8c7152c1e05417892a505a28ac5110a2a263aa30c4e31fbe517ea2984aca84f07cc15d9427238d51761a8835712a5516e5d894598b8218e25d8c2d71761515e9a68638a8ab183423754538b020ebc2ae545185aa4edaa27c04b009a15fa38ac2030e2a1bea9dfc5ef277d51361ab89cca8970d5c4bb544986ae26caa23c9e5055e27d2a22c3570a22262a2b6c5ef0b1219642b6428ba56e02a414554438cda3d22a20c357121515862f18560a87f182c8c4543d86ae14444b54b9f886a0f42258cc8516522e7a01ac031006a12c2145c6030cd6081c2bd835f051550ee1aa8a8292eb0d5c4ba4a81856e0acc5405439883e13f2a1bc341193d50d612b8253005950ce23c9348a863042c0bb53bd883e15ba3b0c42508464d3401681eb05ed188e25687610c453f7e3208fdea0e34ef4838542f8c1a107c2e3542d876a46d2a15c021023950a60d581c2a84f0ebc08684b0a84b18342344fdf8cb63f7aa11c06d0b3d50862e5858f0c21507e23c8610a46317cc2c785cb076a11e48da92310c2150762cb92f2a83707cca0380251ab14ed62bd93b50afd15de2fa90590ed615dc8d790708e370a1c38d856c9f1b0cf47c65415a82a2e928d7c1fd235d4e4e16b9392a833180c335857aa82f138c2575415869e25ea7c6c34112a139d62d6832c9ce33e347388e74a72709349c943a5874a501aa09ca310682240aa08c34112cd503e32083b5273e45bc8da455f83fa15ea204c2bb0812157aa06c341067e247aa05d1df19315026012802902ed501e8c18b29081310241de52878b964a1a8e3c653238d50161da93d8a8071e743ae867aa8032f9c9ffc34f13ad4ff69ed81eb20ee42b29fdcb1506a6275a2d8c5dd0b614fe674881991c5d3e3673a84a509523e32739ca77056627e2718ce311d26066479c4e719ce2128c7394e299e1a3a1c0cc8e289d973b2c786818f1d0d4fde9fa81811cab395473481991c354fd66ff8de5033237aa9f9c34f141146de12791b6954317cc5504e859dfe)))) (q (q (q (ReplayFast.packedGroup 6 0x19843c954c78d8a45caa5ec6570d3112c65f994bd18de12c464a866306da1b24a6387d4a9b7094ca1754c78eba546c64847a9859e19343d4430f8c821d243ae84ad1fea19cc1d7830f19092ce64ba8c928963531c64784b118a6173c336926718c611eca3b8b39192251bc3d186cb2982140c6378ac389ce1502258c4b10b9a534464944b1a9a2324ca3b8b390cda499c631847b192252f4a6f87c90ed6185430882b10b02163c56183510961531ea3b94bd06be2fcca6394db18a5537e4f08c6ea9b7323c05b94d10d7d531e59c8c8f0566173c23e861519221e9418c873d073d52f664785f10bea3254a3b8b38a977031420f902b07aa40baa5cd4b917d50a3e11981d7051e0842a5cd1d917dd11863ac8460a1930dcc4be421d843a4322774c6f90e263ba2a3dc0770165517e27a8638a18b101c01e804701c64312a13cf7d1cde129c7b84f239e463cdc2538e6aa7ff056408d4dd989920ae25f3c36b1e092a7e54f8be706a24ffa5f3ca9f28ba2f9a54fca9f284e109c6ec84e72a361ee4365854108fa2f8254fd42706421af4a8d87b70ea21dfc27383191fee3e7c1a784e90a0a2a7c4e15427a84e2c6c4c75427869e2c6c5d95423a74243748b9542186820cfc49052e98b4e00d4944c341135948ae2a594c6a3bf18d4a5d5181870e4a0a8b7c0d525d100361f5800c826b016409a455b8c96156a8aac65f2979452e32394b8a1bf192c86f43a780860e9a8a4c63f229144760348490a17f01a42cf50198b0a34aa7fec5d50fed122e205848a9ceb1abc35886250b661a3a6efc66b28f537664a9851317653616355903d0d5d158e11885628987148426146918d2245ca6a5c5df28d92d762c787e08fef0ed43fb4aeb80ce122a550c585225645bc8724a9f876a175489587f71396267c54dc60529b51a462c28690938b01ac8c04985818a40ba3cac4130f291fde23b93488fdb172c2c78ff525121f82186c5ef0b120c323f0c5f308f618423b2c5ef0c211b063ae90e48d23451487245ada296439213dc5df0c9e139c32087490eba09ea2a3c3af061f1604893430d8fc2439213dd45f21c901d623b8540806b00d403a86bf068602dc8ef41298b9e2a8203ac129006b00d4273951b0f720d0419e833f0d9601d47fb94f104f6140c3f695071222243c48d9231122d09ee7fb86930d22179c3288a9b153e2a649188a9c80eb169c1a0833d067e01d4168865d06c20c64a8d87af0e460c3409287b90d961ec42738641061e1464345868906820cf428187ed1ff61a0413d84e90a8e12543d48db3243612046c2454793661b044c1427b893219b426b84dd0eca0134200827b09e60fcc03085470b591fb64a689410d8311f42a045ad85f218d45d8816509ee45522a3c6a91e090c3e2d3831906c200d4a8d8341067a0cfc03a82d10cba1ebc391830b03fa0c3409287b10d024b04273864116360c3c2748547092a1ea42a18dd90a0a26122a3c54724aa251a2a3cadd15ee2bd49188ad0861f4e5c24c866d2982135c26e86a908020f7c27994230af50b4e2f9847b284101d635e8074806b190432e82d10d0200d435f84e72a361ec41a182d3221a13a46ef87a9092a02dc68d42d3806a04a62d3812786820d0c4eb40358b4e139c19f8341067a00d47fb8075221a13a48b180b70b2a271488e89bc80eb2484a838952806b0b4432e831906c2546c3d88ffb0fda140c19e83410f5e1c8c186830f0eb6139c32086810a321fdc25a8495282e049c09484e90f520b4c01a81150b5a151c6d986ef065a486c360807500f2028c6a547f78d7a0b4432e83612a361ec47fd833f0fda107c304868b0a060cf41a0875b0c821fdc2a585c7048a0cb40b285011fe6124c31b8947284e24523fbd51b0f623fec19f831906c20b4432e87af0e460c2c0fe8341067a1fb434586bd0c121fdc28c830d024a2bac4d7940f13052bae20f86091fe61264a6d866d02ca16543b2832d048a171c96e8db68fef107c48d87f90fee253404e94eb2726171c49a82510ef605940e447ed9ff61904340841f09f213f424981651cea1ea22d5c66f29fd169e80c83770cba1b242d385ab05a22bac32087ed083e546c27387b124563fec24994e08fdb2bac19e864129be406485f83770cba1b242fe85a70b563ff484782d12a36139c293851f0f6248ac7fd8493065a0d040b285010b821fb44cb88f50fde24ac4a194e513252baea8e865d29be0ddc80c86c9217e17b47fe908f15d6536c28f834113412bae20f8b5d29d60cfc575551da0320ddc32e86c90bfa0d044c854e58ca25392a6fc3432a3a190480c83770cba1b242fe85a70b564afc168951b09ce1ec49158ffb09260cb40b28501083e33aaa6dd4df29b550361a1940caa3b0d0c80c8377257e341280cc7d50eba546c19f90190faa1d74a8d951caa4b107ca75551daa3e5474a91c5e723a2548634b86bcaa3f0d0419e8944a9eb07f4a7a551d868650343ea875d2a3a0d044e0863f273e273aa8ecf8d0faa1d74594858106824dcc32089aaaa37190427391c2aa33197467e83191ff319047fc55178a46149c52755158a3650e2a89c47b0c29544623e85cf0c29514e2f886108b6317f42d84ccb88f6332a93fc523203d48be3d887af0d8a3fb49174a8da57e1f543ae8a8d0a6e3fd2187c04300820c3a217c61128a610ba930cb2924fe) (ReplayFast.packedGroup 6 0x19443b487350f9a33bc23d87c3241a0a2a3e6c6510ed2067c34b86b50e6a1f3485c8d1e8f9b067c34b86510d6a26f43298a9b0e0216547ee47cb86ee31123e1c50913a51da64de87350b9627840cf87350be21f047f686990cc61984614819f0e6a17c43e08fed0d32198c34f835f033e18ac3b4903906ce2fda3b4c19f06e6287239ac9bd0ca234fc2e9819f13c21f047f6876919d217f439a86988ed3067c34b86511a7e26f42e989e10f823fb4853848d0d6a2a6c27490b71a311cd63318c3e8e0316042c191d91a710d26609837729b10a2e0cf865121360db4622419f833e2dcc32886250d7e3ffc05b8ce884c312542708768833f26f414585d304c22dcc52f8627033e296453a85f308f6141c8b987c90ed61854159835513ee524c4f3419f86921cd464b8b730c4a47245bc85250162340c14582610c52141c4de862522e61f043e587010d96234429d8d1909be4a5c26b8165033d1cd64de828b08f614942e987cd192a143c4d443498e6a0a2c1308b730c4e1f0c5bc949306922c3a3e1c7c3051626f43e6c5d30a4a141c23d8fab13c11f0e39a828b04c22dcc3138b610c1640ec1a48aee8e6b0a2c5678261051626f42e98a3d069614944b287c3252e05943bd87350f9a27823e1c7c3136928f651e828a959f0d2c4d44a3d869627323e1c47b13c21f0c80b47698d020b4409586690ed10a2e32886bf1a7e02dc5b9426196e61944312826105162dfc30587f78d7e1aaa145c65104c226f452f8a7b16e618941458cef0a271afc7ff428b9a7e342466783b50b9643d43aa874d2866144c4e9426196e626f431d86290c4a09846818cb30fee400c2818a3d16c217d488a87c90ed6416430485d305661e54567947908ea34042c0828a8fef32cc68189bd0ba618ec3128cd50fee2d8451ed1c9068631ca3fbc4791352145c3cacb3922290986a9782608e9f19443148d4484c351145b986251ffe1fdc4de8a5f0ca618a435591630b6616fc2de85ed0c161654280912f16ae098451e8cc71696160c72942618ba619f42a183b508f250cc3ca874f0e6e156c86f81df0b0609849ed8b0a96af18948b189bd19fa33945ab87370b061e749a347f7937a174c66485111a621f243a88cc9137a194431487f719d2351628d90029a6314448b989bc99fb3ffc8b18cfd19ca160c86f4cfd9ffe329a630c5830ec9297e52f8b738ca251946a24a5f8ca21afc52f80b711ae23648c08343192d297e35f80b71a7d291e1eb9156937b194c4de8b7306ae26fa4dec65316e626f41ab89a2937b2dcc329862b137a478c32b850709ce33f42e689e10f8e1f043e5875d1fda1b2ca70879329fa149c5238a5f293a54c454d8c6094bf2dcc67e85cd14be278267ed1e316e6194c31d8d3094bf1f1c3ae8a5f0ca633f2698c6571a61297e8f18b7314be149c3b74a5f96e6478c2ff865714be1b243e986c513c21734283863b0bb60d0c3298b0114d2321ca9cc171236d297e1b891e2948f291c52f91618c7618a48b05537880608f42cf55358b9a2782a99c4190a014dc68ec929926e216aaa98cc79006a308a8f1d1e3137a54b632893b58d7e458a89dc605227507c611881f127694ff619893fca3c7194c8f18b72937b194c5b9952d16e618ec273850719c2194c4de552f8ca21afa729c0b11ca554b61ab89ba937b0d5c4de552b92e600d44af4c6198c200d460655198a4e136a8a6c659229a1e7a8f1c357138534c66188d2d8a0e546c1b6922e99fb546c5914ce18cb217342c491529917321c01a8c3096e7194c3288d2d16e630d467e84e72a321ee4a9591e296e7194c3288b731a62322c53585210a4a344467094e58d7e4432645c6530ca22dcc6988d2d19fa1894a56838729c92dce32986511a5a195c6458b7329421f543ae9519186954ae28489c09917194c3288d2d19fa139c31d8c8b14d6149c4978c349917194c3288d2d19fa30d401a8f991915539661a80351915128e2e5858f09454cde99b87aea7b3314401a8c00a3e3195c8f894c88947184c9ec879d09461d747fa4c919a0a34242c78cfc991f1d749b98c1e98f70c6460f4c6f925a4e9c4ad4c538b12160c696475f88ee104c3af44db86e6136a5f9d4c908fa3312187ca2b12ea324c6378bf318f612542708c8f1922196ca728c530a0a14ec187877098c714247984bf392ea324c6378c9109ce122c6478a2b29a2314c0e3847d1e66519c7964a2b92ea324c637848b1456323c64885250a42139c6318c7b083e3f94a68850318a611f42a087710eba546c5f9552989d23f620cfc125033d1dbe283864709ce195c3b755278c1211a2a7fc08522414d3e20083e091a31484468501f8a4a407a094c2b302514a4604281769fd342749a74c958c8a3fa2642c0ed05952ce682b946e8a730c6c32186748963107c4c2448ba9fe2ce42588c7b191e122c3b88c6f17e6324424a84e10a0a19a4187448ba9fe323c23e848b18c6109c59c84b118f6107c63784e10a0a14e428f8c950c122fcc6488669252232142ef864f279211a44208405081a449aa8ec4e51fdd438e15b81289f9711dc28e90e2891753fc2098477096231ec28e8b390916140c63784e10ebe14e464287710bbe193c3a4875d28c23242245d4ff096231ec63784770a3a114421384e10a0a3f547e584eb091553fe62994e596362ce2a70c51f29bf)) (q (ReplayFast.packedGroup 6 0x5c44f98651219a067c129862909ce26f4328876f1a36175c51545a9a002140420c8ca88a2f19443148517065605c428084191251145e12989bd0f861f1c3ae863b137a067c12989f30cae0d0c696850721ca1a442c094b9061d0f464f9819f04a6195c4de863b0a2e14448a587c90f821dfc3a88fed2256437ca5085810e9e1b242d483d1114e0d0c3bc48a78cae34b21e8c9bd0baa094c315862902e252741e89001236e3fac543474f84a626f40cf851722961f243bf90df0b02195c3e08fed294244ac21389f30c560d7c1b3836d0e9e1de4a4e903916a11de6a5c89748ceb0ed432b85f10b1e46d4a0287790efe3fb43db86c9073619d228bc5170ca218ac51e88a7115240946344a3d884e1d3a28bc4270ca218a46a2819f0b4e145a515cd1b19d6055c69a476f8cae1dba4f9c51f09b524a6314892918b24a54654492992520d5c4bf49298c5240040b8835712d5209e831856e82af476494c81570b551b0632b88270b0a423c36087d4904f147c53045d7833e26f42c286570c7618a431285d68edf4e0c7fa46d98b0a4a3a251c5d30cae17c42c786d922e6128c1cc93908db317c432b87c90f8e1f043b5875d1fda184c33a839b257d17b6a1690dd2295150e2c7941e84a7067c26d8657137a18ac31485270a46147c36c82530a8617b46698343120e31722a1ca4313e6294ca5090070fa6140ca634253937a1b642e984db0a3e148c293819f0cae18ec12985431486294c8038503245e424c8b08a5484a71b6426d85230c565274129834318b9094e315949d0db2136c28f819f0d2e26f432886290c4e351420f900320024ef44c28503087e01348b9942f0f82094c7f69395184252ec95f8cf48db3136c29185270ca2067c3148a5b19ae40040b88a708bdb400c28191730f823fb4a5083571259175e834908f078e1f54269875d22bd16c64d5834118e9150e1b98a3c89b7067c2a189bd0cae136c2fe86990fa61b148b985b1125228aa26dc19f0a8626f42e986570c76175c5ab85030bae16c40cf84db0c7618a449784e50832400c7f28cd28baf150c1a185ed17da16c60cf876f0a87067c31d85430b62139c49745b18a86067c4de865109ce297c6204543833e194c328863b1922341463d91f08a2f194460a44db904e145c26d819f0cae19fc4de86510c5618a45a7949d02e246dc80086d90d321f5c2eb8af1180e195c36c86990fae1dfc2a1942d0b622caa578c171236e2ad22d8c67f048e16c467545d78a8632d45b185d715e2480c66b4b4f969e209c28b8651183e19440cf865706ce1a743ec86cb104e139c4c6853a969f1944413851717f1209e4de83430bda209c8b98357287a25ba413c5170bda067c1a186570ca218a43e08fed0d3235142fe8bea8bdb067c26d86570c5618a4312949d02e2400441387c70f823fb485386990d3a52842f685fd06be2d4c5a7903909822d42413c171137a18a460c91728a2f067c64a89bd0ba62dcc2d384db0cae145c0b88ca7236e0d5441345178d2e18ec6268c212382145c4b74ca782e2329c3e6c7c11fda1f32653d1730a064e547f04c9596e6067c32b89bd0ca218ec1b68319271e34125b9cb73033e169c4de865112523164a078c989253136c315862902e224a25b9c19f09b6195c4de863b0c52174c5b9817116ae306628184fa96e7169c32b863b06da50f48e04b5786da47025a5c5a718312636284850513192ce664c85a718812c2e1b68a1e95df4ff48b64acf86e60db4477437d87020df44774a8d86ae25ba538cc750b4e307a51ec36d1425279e1ab898089b7067c32b89bd13ce136c51e8a710a1e0dcc54689a694e328f426d89e70ca2067c4de865706e62a346824a3d89b6279c0cf86570ca6194431d8a3d06e61a743ea875d183e32449b94a3d833e195c4de863b0ba60dcc8e044db93ce067c32b84e7147a136a52fc6572992485c7fa4a3d947a1424283865112cd28f60cf84e70c7624ba515c50f13ef0d0c4b749e7833e195c4de863b13ce0c641b6892f271e139c52b49e793ee279c0cf49f78ca2287a4f3c76f14251f361b687748f970d0c4bc47c38ba627823c3c0e924851da615682a68ecf0d4c4f347358202071c0588525225e38ca380c34119391316282849509c212b21a4c6290c4a4f0c269428b8ece13120cfc19f0ca234241ab89a8833f1c04145819f0c7618a43b48787083213e428085030f861cd42938a4d02e20d246334735833e1f0c2f889bd0e020a2c3148787083213e428191730f921dac3c485d30c76149c28f873514ca2a6c53885830cbe424c837925b0c221e0c13f8475078e50944fb47358516067c28f87010c521e1c20c850102e21cd463f834b13691cd6314828b0f0e10642808171033e1f0c2f889bd0e0213e428191730f92174c31d8a9b0e6a1f2c8ba8c3a8e6b160c39a47c3851618a43c3841909f2140c3b489bd0e02174c0cf863b19d2149c28f8a751a324dc43e147878ed20a2c0cf86510a3e1f3468c878719d11f36380819f0d2e194435a85070ed21d3c653848908fa146c7e647cb94560ddc61d47c39a66424c1b68c3e8ed30a2c291819e8e030a2c4de86511a7e172c0cf86290a4e147c2918a7b1a3e33bc8008a9b0e02107c0b88d39193a1cd43eb87cb211d1cd62f886290c4a1e243b587830c220f1c23a846909ba0ae49d593608517) (ReplayFast.packedGroup 6 0x1a460b8920a8ca346dc16a91c719c644a22fcc76b24c116b603f802c8b57139c2708d208b27049c4be8357194115f60cf803b00720bea2b1c48725d515760cf94a48a2f0b5481244c7898e13a226dc19f05ee4d9417e44c5a08e130e2bf95370af512be0cf82d5294a1d3a1d4c2b713b10a1e15982af13c9094e12984e7033e0a1c1d484e91872309405b84950cb6147435f8c0f083e12bc601847d0b9e141488c8c2f0bbe09ec9e4879d130a51bc59244af883e14644b090c3249a318a1d4d47718722c9405b86bf29a2300c23e85cf0a0a1504a3a946e850f00d4a4b830e84a719040cf860322c6081c335835f07120e1ca2786bf04a600d432e951b06321edc3d887af0f721eec3bf876b0eb61c8c365873d24a60ea42c0857b050e07f418582cd237a12bc62a8c8718fa0ed426244af8b1e314459b847d0b9e51ba1d4c4e7095e0ea4597847d0a0a1502257c641033e315444390df29c6322c63e84c5075e460c562835312ed0ea6159839e84a7458c35f86030cd6513c0cf82530752177ca3694e28753094c26186030cd6513c0cf886729c5094e103838922c61afc1c384c31636094a143c66b0c0612bc6ef4253a2c61afc103835f0cd6180c0cf84db050e4f645ff885d163e2fa42ef855d0b023f7c3db87b10aee3fec55482530752501a143c66b0c06190423e85cf0a2e2fc45918c230bea0acc124946f0f3a1e643ae87190ca646bc14345178d7e19ac0cf85df0aba16042be85050b9e11f42738a81290e186226dc66b033e309c4358bf5164e301464584950cb6141413d85df0aba1cc42c9825322ca460c19f8ab08987458c10386bf070e0e242618b1b09b6163c5fa834112c5136e320861f180a2ffc58f85cb28fe3f7a261c4e70aa6180c335944f033e538c032806300c221ac96f859f09e6163c79a44af8ac615ea129c6030cd6513c103835f0a9a067c31c94e9059a1de20cfc5f90986067c25784db0b5a094c4de86510c4a144c28b86030b56293c29084c10ee21a422d5c6030f861f1c26085211421145e0cf84af04a6189432885ad0a26136c27189bd115214842d584db033e12bc1298651137a18942d685131152339c2c289291339130e0cf84af09b6138c24a85ad04a626f4328863b0c4a1cd428988a90a2e130a39ad52d04a51a46348899c8bf3067c25784db137a17e4271851d0b551ad60958e908bf318ec4de819f095e136c27184510cb616b412986510c4a14743f68a770bf2180c2608771139e1a4628488d08b5b094c31590b50b5917e669a85f919d516b612986910c12067c26d84af137a194427184b509d21afc7c185ac8d23094c32886250fed16b62d680350e8e31a22d6cbeb0686305226dc4af033e26f426d874704a619444de819f095e24cc26d87c30f921dac34893b5274a30e226dc4db0ca212bc0cf80352821136e26d86510c4a094c35a8bf912ea287c499827d0b5a1cd460a45ad8ca2094ca7286b489b7094c328862509b616b44bac387295916b612989bd033e12bc49985a90ca24ed464944db937a067c25789330b5225d426d45a98cba16142d6938889b7136c4f984db033e12bc27386b51266094c32885a90c061afc84345a984fa29cc05885250b51136e35a893304fa194426d8d3493e719446754975833e197425784e7126626f42e5858f28fe3fd235ac975137a067c25786b5126617d42c7863b0566141c92d4975a8921ad6328819f245a30ac49989bd0c760c6468d85cb0b1e1ad2499d52f126612bc129819f0c4a25d45b38c2720fe00d463e4975833e12bc4de865113e625d459349f384a6189483f94ae92eb1d1c5bd49338ca21afc05b8252843b010c10e45ab8a0e16aa454ca4f0d2229223bcc2491c251b660e38f368b631afc05b44af895e0d0c2d844af8b6212bc54646b5856617d494545b18ca212bc2d845f98cb60f242fc86d8895f194435a84af1a091b0619889328d6b12bc1ab89a6895f189432882532392067c4de858f0b9618ec35a84af16c51ad60cf862504a647244de835718dd12bea3c8c8f0f39094e2578253135a19441ab8d0c8ca7196c86a45438be6150a257c65104a612bc4eb819f09ce194435a89bd04a612bc6a185cb0ef229fc36085091252348c3298cf30fc211eca4346538ca62a6c2ca88a91fb524a62848fdf231e2342454d1991e7d1a4632c85070d21187e86f877f0f6e139c28290e50c3e446a453c1d304b912be0cf89bd0d8218ec27385d313c2141c3e487c70efe12ba3bcc19f09ce1de428389bd0ba6278436087c90efe18ec3e384af8e921d7433d93a10ce6187c25781df062253b23bcc2530ca231243288253033e00d46508171236e4fea3b7c35713951d3e57791b68e8f1f0c8a2951a8d83067c4de858f04a6175c0cf82530ca226f42c78d428baf0d5c4e845aba2f21f0a2d4c5a9138a46640668e328b533ccc8fe8e4c8a2f1d1c3d791c289b718a4312913a87a318141ed85ab036611ca129c4db0a4e19441e885170b522c2c12945a987a2145c32884db0c5216a40ab851f14cd16a628b865107a2545c26d42538a2e0f440cf825309b626f43288a730bae1b0228bc63b137a067c12984a307a2136c32b86290a2e16a428f8d2d0d2229bc1e88629142a055c50845a98a06144427c8419083e28d228bc52309b50f4626d85230ca218a41e885170b52))) (q (q (ReplayFast.packedGroup 6 0x13842638f30841b0f1c1c38bf5060e31f4334860907122cec1af830f205217ec100908b0f0a1e34362820d0e5243848738ac51742460c64383d328724e5c0db83e107fe4ada1e9c50322e6326428c8c710d9e2a8462a4307883e18241c3838916762fd424c94fb0f2219b48038307061e06dc0da8503078e199c2fd8201256e135c845847509be4a4c3c5421380ea084c51685210a4a31f4632830707a612647f98609299e0c3c886866d10da199c25e86c10eee3154279806d18e24ca436786bf0b3a2a848938c868eef319480385190d7d1b0624c8ff3200e135c08186c10a320a1a360c49125224ada25ecff30cda126403384f321f90c1e4ec8ff2850f512c64c421380ea084c3048307101e2034143841f0b6a18cc9ce8500850f203c40686c1083e18242e3880f101a12f4531838513ea295c27087770bce071c27482c5050e3bea3bbc7f714ed12f620f8609221a401c8a78ff2860f148430483070eee421c25e4777860e1afa25ed4491a350c1e43681c7060e3fcc35243078d9e107c304838516360c1c3bb88b519ea22cc25e90068eef2c6c19886cf083e1824a8584e70eee401c4ec868b009a0f4c2e3939d2956361a3bbc4e91182230c79884bd8d1642b2183d1631fee421c6898d0f16ce33d43bb8cbc842701d410983070a4a084c407880d14ee071c47f84bd0cda534451d848908ee360c9f1832f16ca0d3c0cf8a04860f0c1c3fbc35711fd127e833819f0c72127c94d802c860f01d4109852b0d060c1c420866d0f2216f43fb4841842614ac352c8c111864f8a183d449070a44bc197868310da1b3c18c86bf0cda421c2dd8b65033e0c84720835706a202c44914213933222844518a4b0a4233743368933033e4e6c3a7407580ea1a9418393250cda084c29288a3114226644208ceb21fe24ce1a78bb890830c1c34194a28cfb14d478a4213860e28aca1f89f5264a084c1b4886c842727d4525912f040e19f422d8459038e3c4c78a83ff1dbe49641ef8ef700560a041098eec8cfb071c7154307860e12f6292851d14c50c1e1838a4b0a423372183c2070c12499c20f862f0a0221b44998a63137a273418484bd060e210433e89f3256d19f6933862f083e140430486550c4a430c103867d08e627ce21a91468cfb140c81483ff0922146421f8a7723524aa433e91a714d121063678a6309ca107c035806909d627cc24380e501e22104899902313ea38e41418f4e93e7107c95b846901c2408c77749cd8c121b3c86192670c5e107c280893314c6139447f820714de13b44e6806b00d213ac2ce8ec10b0a29a41ae89e513e64adc0708e9093e7121c9aa8ded147527364de86cf24ce18bc20f85011266298c272820714de13b443684e9086a27d48a382011c3e3a6c141901d1d4126f636792670c5e107c280893314c6139427689bd09d23ab24ded2670c5e107c280893314c612fc30486cf14c613941038a6f24ce18bc20f850110da430c2818655086a27d42fd820121161e2c365854108ea4adc951914709d63c5a499c4ed10da081c290836b11b2066421a8d1310da2d9c1008933042e01a488391471c5524ce77692a31c6d23660e38e888d4b01d451686a50a4231f2352c075145a4c942928c6480eb24a4638892917ea24a449986a50d6616f427c850324ce319428e8c7d192e499c632951b09ce52b43dc94d10d9601d462a46a59252081c245888b110e24cc0c486250caa18b43368c7d17ea1b3c272851d11b2319435286bf2186107c80085190d16140c6388c550b8e12545509233190e0ebc2b293c9075a074c8154933925218bc24c926718fa1474632492982e24f4485a48d98d5e1ac431785bd0c121404525817118c9235e25b84bb1d8d1cc602693348d9f27343678929192e1cc40b881c715023ce42848d028d9f24a464b873102e2071c54086cf1992146435f8f3c8e631b3c66484191252325c46c88d70e6246043c88a75038e34642748ab113e51cc63678cc91a821af43988d030a1234fc49981011a3124ce28f91688d9f2bbc36789bd12662c3c4948c9715e20e145bc82c5055e071c77f4af18d7a420a577c6cf137a24cc5878929192e0e1c1c186bd16f20b141578f80937b24a464b8a81156229d41c38d410a46147c4de4ab19502148429289bd9a323fcc67446cf92662c3c2138929192e236446b9283209e2a0493a86cf139924ce4948c97126645b44de4a8d8bce1a524decc3f17ba24a464b88d911ae0c841898a8d230226f2546cd410d7a43aa4deca75038e2f9a499ca8d1252325c46c88d71266179c4e6850d137a1af48c086a927c6071c85684f71e712a364948c9711b2235c9f18a819252325c46c88d702e205d40b98a7520ce149c29085251a82346467484990cda4a747ff900316ca1a2435f4a718d7a3f42530c5051ff9188e32585050c452956228851d08ee12247e34a3da1424ebc1464a2b8f2216f48c449f3a3d23cca4ecc66d0932510c26e81b524d526f64e69507069e2f724bac5e7049e481434a4933a89a34fa494c34113992346063914704b522a6304847290bb148c2938a4c8fdb0ffc1f046a38cc214b435147c38d7e4412212c19f0b821094a2b4779a8b214023a7c19f093219b4a2d473588420304239459b8a9a152c2cd4731a21e106428c900c8e4708f40fb4719833e0bf417c823b2321) (ReplayFast.packedGroup 6 0x15f404e85e08afb5174a0045798c4e12cc31a82f70a9615442bc805b03ee027435245798c6a1cd43ab85c30af20ce42be86830b2515f631a85c30eae1cd42bc83390a9a189c25982f7205a16ec2e98b411942027424b9315054a0a8c0d8838e8af315e42be85d3a8420274093457d896618d42be85c30ba62d0419986c10725174e25986350afa189c17c80fd20ce02142a682f7205a16ec2e182a50556125c160809d19420e0c8dc82a91af64b846bb4579896618d42be862705f203f483380850a9a0bdc81681df0b76170c2a583571276270c15285d3055a27442bc85ef154a4e8239ac54d0e6a153404e8b0d0a9a0d4c4e547578a9a154413e82190eae0e346ce84b31b5e0c6441e4885862607846c84757a59215342a8827d04321d5c6ce8393035635da3abc88504fa12cc2a687570402234c36083931b5e0c146be8d6302a642f2442c27d0a9a22143ab820111a64b2436083931afa369495182811aa122162a6855104fa08646cc84b3073a366a422c4971b59210633385fb06ea4eca41ecd3b188e08045c0480d92d24ba44be47b58f6a360225ec4bd1bc512ce25992230fcd12f625e854b0a9a1b3c80c8d368fef152c2a792e28f6b35dc2b48d8c87eb0fd41fd8dc08f1b364c6ed8d9e8f1715342a892b28eef058c193807109e51a9635288e68edf4a2463b475790ea23541008844896715442a584b3047607dc04e854d205a00ec90c85c30c6a1aec6f18da30b260ce439a85691ba6013436081c71b1d15e62bc89d08e6b1dbc69e4729847e4f12259c6bd0965162e2c58d8c896748642a58de31b92365c2aa84b31a551b060b4816d20cd1a961ab87fe8d3703bc24045db981232dc668803518b5103e20785d687a7090c1e945d78482166a24bc54b0aa2125a131c2631af116a66a38d7904ca35d221ec43d077d16362a6854f09960f822c5d2f51ae915e62a5854d1396160c4e145179b2e36e41738d5e898f152c2a6806b00d2166225ec54d0966163c2c18d3a8967152c2a68d271a5d125e11c81f6891b363467d8d78889b17042a585b50a9e101422683c288ff114406644098206355a1ecc9c50816123a1e9c40d0b350f464ea8be50226342a1d9c40b09e50ec620590c686b70abc15b883c862f1e843ab87b4860f392c22d8fbe85d718f467042bb9fa23f1422b8e50850f016402e84f0844b19b424c82528427107c45441ff8c121054239411180b20174279410f8bfa52f205ec6030cd6513a057c56f0fda2612056c63d0b9a17c432b80ad072e0e6494540ad8c7a17342f88657257e4e343eb839d20810156331836d21cd00460088055015a02bc05e810f02e20442087c51f0d4902f60578d1d017a148453c40af815e238446f8d43021e145c9ef41578cb22a82087c6cf10da043c0cf8a9f1a0d043e0878a7911be238424c852519da3fcc0b9817520ce089431c410f8d9e19bc69b86550c4a29e42928ced083e3fcc80385030a32341c666810f154234aa087c6cf1a0e139c43685df2792043c23a86412909043e3678d0709ce21b469b846905721834951914716fa01a44e28201042e3bba057c0af083e3fcc803820f02e605d42938a57101e203453b90670a3228ec08786550cde1234367886d09ce2a8453485df02ae1f5434d89f504aa50ba0abc6412a01043e20f820f200e146451d8ff302e620340ba880f20ce295c24c86cf02ae195c2468aa114d2193c0878638815f07fc2918171015d07fe2938523149502b602a8011015a084c0ff42538092013426e410f821e013411242138932175c109852314963fcc12994cf14dd094e2eb82130a46292c47f90070a0621b4367863d06b6281412987d30d8a176c8b989e50ca229a2129c36d211d089616d9021021d084e29385d683ff004405685d70223147c2938a62821f18c482540ad80aa004405680bd91c205c446f93e2815b01540b8851f0a4602b4057c8a311424f8a056c171200218dc7f988c11186409202ac2870022326c28f85270a4628b463e849918ca107c7f983d1061e197c63894d118aa25dc803850311122214367864109ce2a84643864f0bbe4f244c28b3b17ea080434d914d0fae1f543ec858b0b1a1e24259827b0d96455408884970a824c8c23f805480eb53ac1c6401180ea084c1c38887111602f4632851d18fa12643368253193253444bb8c55091211dc0088423084a0d3c5d04011870e31f4a688c5512ee19b424c888b1112221c442838916762fd40c4835f0f224b2c0d5816b02de06dc0da89d918e238b426b8e8f265202b4057906d1e3e398c1da83b10766044c08781110f2e321c5d086f70df6193c2ef82bb0812004436b863905d60f640ff83170449094e03a8213070e02f4632851d18fa0e2459d8bf5041a458c843830f0b7a08043c881ab036e3bcc71a821708b23b7c797420d8d061afa05ec07504260e1c1838c7d083e1824445888707122cec5fa820d08d211cc39a81b7017a072480093e528721544249862f18e2094c18785790afe0af40eb843f08c5094e2708609083e11cc05e84690a061b3c35f85a92466146464383af057a449a106c075042608341e9807504260e1c5fa82530f6231c4a8d86ce84a7159c03a8213070e1d6c638850300ea084c1c3830718fa25dc367941704a6044c5d043d3870e0c1c63e841f200649344bb8c710a12)) (q (ReplayFast.packedGroup 6 0x367c92580430da2252c2c38948879f003c31a810d0c4e0be2188c00f021a18d431382f906210cee0078db101b2034c6d38d5300a206a46cf829525450c466bf80ef26aa370c99e8945013a141c4a842ef8a96153410d822f1b8e10342cc400f9afe1a6c00742a380c206cc09c40ab852e4b62007cd7f09020cec6d3878b1b3e02ac6dd827f0b76170c151800f0e0e02e436f805f00ae039c0708d491aa60c4403b809702f235cc9658d531b7e16ec2e08dc508de067422c89f081570bbc05580e703023522055c15f0f16367c19d8da7043e003c38380b9008602ac0189429038635cc0d781b11aca354c0a291a522dd0bbe0af833b1b4e003c383878b1b3e02e436f82ef1a92039c6d38d9f1b7e16ec2e085c3038606c46a982a51b8a11bc140845912550f36073815f28510bbe188809705de01dc6b98d5306ef06ac07090308623152c2a8825f04ca48d46c942098daa1ba2101c15f217902e66df854b0aa2037406b80db1b4e354c6a492130d2a364c12f87b281570f9c188400f8f161bdc0188d9f008608246b2814504060f4c368800f06ee36fa007c00f1b3e08246b28145040600c402186f707a61b4406880f5017209f406886f70e8a102c1ff840d1b8236f46e39239097615a40c480ab079e11fc6a9400f9b3e08246b28145040600c402186f707a61b440688377001e36fa1bbc0dd1b4e0cee6bf823f2321003e37b820907a635946cf87110e8a02e420583ff081a37046de8dc709760f8c2b4800f079902e61048d650dee03d431686350a9a189c19d8dc125e244046de9239031202e219dc2091aca1bdc1bb81630f2e062419d43d39aca15342a783e706220f4c6e383ef1b7a0f7c1f08465096a37146a981990f2d0fd61f3862d0c6a15343138dc107da4bc42e943118a961534188437781e2371219dc1cb1afd082619d82091b76055497e8d7e8677055403483268623020c4c3420982aa367c104827f25e6369a104c35f0c5a16ec2e182091b4e0a8c1888dbf06ee1acc19d836d164d0dde2a5854d0c1e16546e343118d3635fa104c35f0c5a16ec10486b30675082611f835f02aa367c0218711006215343d683f51b8e0c7c36e82231b82053436880d1062236fc39482c9085245b46de856904120ddc18744298b8615342a783ff263a0f7c9bb81388623036c06b8d7f1a92354c0d690348407088c2bc8dc681e312d42a6854f097212fc6e0934f1b7902e68188d7e80a7010c11186d0809f356c41e8d9f0c6a15343138311009e19141008d9305f60b9c4a54051809e03b402883051aca054c05c81c280a3014c2bc8dc70ce2014205cc1af035a36ec25e8d5280a7014c6e3854b0a9a30ec2598c3280a703b4027827d04820b22027c04f029e35fc028c9311b81013e2bc8dc7009e014c02882210086152c2a880b9092e484c214825f013a3524170802f0da21b0c36b86df0db61cb41018209063a001c2c2809706ae30d205cc0431b264b940e7913480a716441828d6501f622246bf40518442152c2a683e707ea3594182908d07ea3594029805107ce371c4c383ef01e236f4247845108ca37146a9819901723ba437447058b0a371a2c8c5911afd0fd62a5854d07ce0fd48468dc687eb0f9c1fa83ef0b1b16346de4591862219142c883011b760c146b280ed25fd191631a862705f210a22c8cd5b02964c4c11081fd0086364c0e782e704061c4436d87070e561e3418e804f0af21b0c2c88dc68af3152c2a68594809f088406886451b26073c15a8da7009e35fc36d857904063594180815325fa36ea15ac0d5073635fc6a9811f9b7606c40e3404f8e0a0ad439586451b26013c1108d7f10ea354c0698d49110a4abc0108889063a0b84173811f1ab5222618283011aca36ec0a981af0271221612f82e3242921d66bf80d110ea0e5c6dd48758c6606c414b9091108b451c80042b5856a191632286c1873a369a322c3110c6a152c2a88627242610a46a482f9072e034c6bf8dbb1aa605640d890bc856b07f418c831b1b261e3490a825f056a369c3228dbf01b6352434a80d71aa51a5603e92ae8c8b152c2a693691b8e16142c78c388ba744046de457984420c1410144c786da2c7225ec54d0aa209f414282191b3d12ce2c285830d9d0cee19d86b709790d661b5836114650cee04e85d306760d641af84b30b8618d42a585510666323456583691682131c0fd8885174d131e2dd85c30c6a189c8ef82f7092e0a8a19dc6450d6e0cec04e84c70af20d6425983971b6d15e62a68c3d0a96228461b433b8a9a30f42a58c3706b212cc19d88a11b6e0e6c6d6433b86b20d7c2dd85c30bc20a8c596887310ea0d641af85c30c6a050c1b7833b0d8228821acc3590af219162da86270d1e2224624457da58e4b221acc8450af2152c25986350aa2189c34a83591892027439182f70af90d662c0854d187a152c61b86452846077c1ac82ad188617bc92d46958af225a42bc85b50c4e140c34a8357189121162a68579187a152c61b88451143161462348458af22284624809d096636dc31a86270afa0e7442282f691431a0c35c488986ae25a21acc4b30b8618d42da862704e60bdc55b8359172512f62a5854d0b2a12f241ec54d0aa21d5e11982148e6b038415446a5807215442a7808501fa00b2263c4c7216117862a68551046e08522bcc5790afb) (ReplayFast.packedGroup 6 0x36346c183f91aea08a401982a30da61c3c0488d7b1aee3634114854b25721efc3da92411ac102466c683f91aea08a46bb804300660a8c369870f0122073c2e1823f20920ff46c083e3259e09f495282c285474de46c381490f7e3582115cd8d1b060fe46aa822b1a8e036c15282a3029605346bd90c51b0d0a8e0188d7505de35dc0e780431b1a08a4019803d0a96153c36886df056a35c41519326856b0bbc6bb80e3008e15442a78085081200b46b080f3074e0c240558d7c854b08ac6c680310b86152c2da854d091a16a413a8b0109662c22151c427078508ae06f8d83088a089e9bc8d890a6e361a029cd7b1b1a19c402940319b1a00c46bd822f25ee360c1fc854b0aa2153c9bc8d87029e19c402986452426125c01f8d4704be0f0c95c8d7101b6109c6c0817d008a1f42029c48d0d9d00c66c692f71b06152c2a8823b259a4c440fb82e11aaa4de46c3814d044e00c422280de806300c412f83f90b8616d46a3827701b606049258053056a35da113cd871aaa36346c484a5030a4b5a098c54d17b62f4208fc0010a9a04c422890530fce101408f41e78efa1f9a0b3c7eb0ff6169c3f4413182620004113816703cd07a62dd85c108dd079e2a592b91b01059e00081e90a96153c20283bf0a9a109c0b380ef03ce062491f859525ba35320f4c54b0a9e00041e080a90b7617040f4846d1ba2152c2a6822a844f04c405480010b7617042a5854d078e089c15192f708da375c115c99704562652151c54f28c5079e0f381c4844f0f1c09880a90b76170423a846d044e00042a5854f078215344cb854b132a3634115c5831331089e00081310b820f1c2dd80a908ea11b496493790c5a18cc26981e303ca264a10ac059039907a62dd85c10a9a11bc82941e780de1f9a098c1312591059e2a5854f080a10f2098c13103ce18cc00085c102ce13e20f3c00103ce11343f341e7815200042dd85c10a9a1fdc237905303ce047e08f8dd508ae373a0f3c00126f2153482986330c5a134c0f181e50a96336466d81e70b0a337a0f3c00126f2152c3fb854f078237846eb85351bb907966b681e5096e12e46b341e59b9a12fc6b541e382a64792098c1310002355496281670302351a0b3c54b0a9e01fc222919b265904c600080fd0fce01bc08e411f88b2116c6e54097a47a025a08ac6ff02cd0436184883481e30c3c63f83c918cd02e61708cfe801711049b340018002356c0058d7f009f05649ab403f808e1a92007c54d0a9e1fb2001c62d0c6618d43138002801736fc6e280011ab618b431986350c4e14d46e08003a0da1de2000cd7f0016369c0078db1007e00046a480e70016369c0078db1029615342a881c7031206ac0d781b11ae635946a98dc501ee03c409786fb039a1bac036821522de367a000c003000205e46b98d7f009e01460d581c6809f003c0058da71b6200fe1cd8dba8017003c6d8854d0aa235fc02887571b3d000e0078db1021a08ac1138da70c8a364a000c0031b7e003c6d8814b0002359407a833b022a1bcc005870b0171002e07a80411b7e003c6d8814b006215342a786ef0de61bd436b83e7130e0fac6de83e1096a04c418285e11b3d00060018dbf001e36c40a5810d006218d42a686270092047c0f4872d0de60c440008d53007e1b4438381e51b260bec1739197022a35cc079800b03c6079c1518d4904ca369c4a5804f063a15e438242a38aa2153c01b85ac83cb000c6df83110062047c0078db1029600046a9803f0da21b7c0f486f3009204342dd85c30a9615442a7803b0c8a369c0f282e1022a03cc00280f7005a35cc03f8d49012e097c39190471b8e367c152860f050224d20f2c00f021a19146d3803f1b62052c018854b0aa20bfc97381fb1b3e371c12f81e4800307a43798049001e36c40a580011b2600ec2048d7301ee0b9408a400183d21bcc1518da7000636fc188811f0092003c6d8814b00620b9c8cb81151ae6000400584090da200dc3838d4904ca078a151c049001e36c40a5810d0c8a364c1739197022a35cc07982a308110c460078db101a2037406b80db1b4e354c6a48d7f00a201f40d68d9f052a031a0f4c0031b7e1c2c0f480b981ba035c05c8da71aa6367c177c233056b0a5483d41e98062000c6df811f001e36c40a586d70086367c0078db10a9607a417f8d9305ce1f920f4c10d0c6a1534313902d05f5047e1f383f707d616346e04003801e36c40a5810d006218d431382ef062235cc07b800305c20bec08a86450de6369c08f8d53007e035436b8d7f01de07340b0815307e9047e007810d0c6a189c00182fb0c8a369c6d8839b023e35fa001cd7f001e36c40018051107a367a001c3d31b260c446b980f7001e36c40a5833b022a1bcc3718da70006352413283ce800703bc2dd800326ce4d1405040039b4e0f4c6c983111ae603dc0078db102960cec08a86f30e161bc4177854d04be07a490a88391b3e000c4a582b50bc2371a15ac00f1b62052c0188587056a1b421e9c00f1b62043432286c0879f01e406c80968677003c1728db08623003c6d8854b0aa235fc077831105c20b9c6c9926303f10c46007810d0c6a189c19d82fb062236c41e7804f12790f3e6c98d490b8616d46d3827504ca242219dcd7f0622352419d800f1b620bbc0a580310a9615342a883cf25ce07ec17f8dc704be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c0f0889522961f047f688eb10cd0a8e13281e1002600ec01e8825116602b42c0858f0ac222c2132c1e104ca0d54417426583c222dc01b803b049609948a592a51131099636780130f823fb4475886e83c3078418e8325054620841328325863a078401b803b113620c412592a4863b0d3418e42658bca00dc01e8264863b018402f806300ca4e541a987e286233fb416142658832146422741e186220c74152806100c60c9c0f088cf10ce0efc18c82e7109a0a8c41487f3007200dc04a81131bd1078613281e1054620ba0f0c265063a0ed40318061064e00ec01e8325027a214c0f08f46864b00e401d82f484cb0c741da806300c20c9c009805f07860c9412f82cb063200dc01d803d1e8e382c1328f628787192c33a886a864b503c151882c863b0a9400993a3116e22c4431863f0b4e21ec1738849062a0db49c788b2862322e4471842700c2018c1e182e7064a0c44030806509e6146c73842ef909a163c42742e785aa1572087d0052016043a161c523021d062e0c9818b1d290986719818f1c3904f609e8853062621ba09ec3190636211a057c3431f19006676691f71d11005e29087de802b1484799401385860bbc161813d05ce09840098863113a22dc030805f00c6019418c8327041a22e415288b3091e22c42cf847b0b1e3e52009c015002605dc305806100be006403180650712031410380af002e171415540afa8ee0e2410380ae84c30b0c09e801500264d441e7880100ca0184a3b84ef079e0984161831d09c6018c0308327071251dc02f801900ca2f041038631002e0f842ae82b5108e217c18d851d1f350f3e13082c300c2019401a831d100612d427784e3071212d4030805f0032018c0328207002e122c1f082b510ee14747e042b5818a4d649bb42618586018402f801900ca223443784f3079e098440894770712031410383e103fe0ad2130c86f111a018400a81890272098446283a78cda4882130c12b007200f429084e11ad2395c75884ab04c10c7618e8035074d0c7643f947710050b9e00a8013220a05da09ec2c305ce0c7488f88ad10c64414403812b00c2005409e88b700c64f9444e83270a560c64754431d80c2017c01c8019007a0194279831d27ca0f7c25a83dd07a600d442f83ef10d219ac35683e287df139c1f743d389ce0f4c42d43ef87923f0a1e9c06100c60f4a1efc06100be00e401e83df10fe51dc1f1c1cb1e450f7e3058035210e21921e9c32706323e7a18ed3e50c160c7484388c4863b229402f806509c21b3c247847b1f910b9e161831d05ce223443783cf0c161afc1e98ff311890f4e15288cf05a21a0424a866909c2188c19f8899105e10548e543cf914a018402f806509e6123c367847b00c2017c1b083cf0712072c40885251e590f3e01c803d1f4a3ea42538e78874f2004a3b886485cf0b0c18e82e7110e00d443542e785860c740318065074e1f1ca9a82e70b3e154c1df42e785860c741d387c72a6a018403284f309ce0efc2c782e6878721c401a888e85cf00dc70a803b1e9600e473e806100c61afc1938f9d272a0a8c173826910350e9e030806509e60c743ae83a70b1e08341dfc3bf006a220c152888e877f219c1528870874f139c32090e50ca6197443294770d7e018402f806300ca0a942cf81cb1e690cee32c858921c90c7645b8061002a018c18e838910c60c9c09c8319100e018402f81cb1d950c7643d8863116e0184031831906c20c9c18e834311710c7645b806300ca0a9445988b10b3e163c7c442c3886a0b0a188c87110ae0c5447142c3917a21cc47282c3153d0bbe43988bd11ca00d4448409780ee034c04b947a85872394439855d25d20b5444842b5818a183424892b6854b193c6a542a38496179c1db426b84d6202c294880484d714b4297889e845705a416e93b683cf0ffc232848e82630dcc1b28b40823f48240cf931a8157079c4b8813112da047c4bd80ab200d079e0f384e512f1079e0f3897d0cc2147c098896d0c7625dca7087d50eba25e452f867312e61624187860503ce25f4330851f0c4a193c4bd896f09821f1c3ea915d13c104c60988978845309ac8b541318452079c4be8523033e24fc31d8657021e1f543ae81310ced08a64bc84e712dd079e4bb81e712f1089e8ec830e83cf18940f3896d12de089c4b9864f0a25089e273819f127e0c6c31d86270b96163c1a6861f0cf624344b587b70dce1daca3c892683cf25bc0cf893f063618ec27381e712e6193c2d841e78b96163ca018b5c82630c544aa411f833e0d4449f40f391d6255206dc35112f502ae4bc896f0c9e25cc31d80ab0b1e25da05cc5d50aad02ae30f851912d5026ea99851a812310342eb407d87420f2a03cc7150259014e80a8bd28087038c055403f92ba169c4b840318a9a2f4409884b30b1e2f62000c00103ce047c000854b0a9e353c1e092f71b1a00c46ba82290066011c01e854d0aa2360c1fc822b26f2361c0218d7900a6037401f87090daa358407d906700fa16a49598d770172485201fc03f1ae21b84113854b0a9e362c1e18d47084e01e404d4043a6f2361c6c1854b0a9e010c06d8d471b1614dc6c44043806235d41778d77039e038c11593791b0e36346c183f9045200cc023803d0aa2153c0218d4700fa00b407980fb1ac205241d38305261a35ea021cd770086) (ReplayFast.packedGroup 6 0x11f42e787b70f5e1eec3b58fed0e7a438ca3786cd277625b4493948d12f91b4616a86d112f618ac59046d7a2c60c3a368c63705aa0b5c2d789550db625f436887d30d8a1f543ae82d90dae0d548b9890d12e62ca42c089790c7a4dca368c663286a1dd48ea89270a3e23c436889708db7083416a80b712ed1b5e3f585030b591186100852b07921182368d47712fa1fac291896d0bb240022d7c2d50da225542d7863106d20db44938bc112f91b462d786310da22f041b0836312491b461b086d08dab101424846d186ce25a22d7c5af06ca0d8447745af85aa23c41b589548a8f3cec0c38e00885b173c3b58751085a151c3084461816218048508a3d0e4e16bc2304013808e004a153c08501160a9a363c4e129c2147c66243bd9d8e0c0c7d0437988ee2b8205dd133017601c424842df86ea0de46044237a54207040de80e100e507d6025823700e5075616f81f5077a0752352c1811cd11a6e6fb81811cc11a6623e847713311a561348555066919ce8f0847d08f6312a338cbef17d60c5c5f441d583aa15922c8c5270a46147c52242df805200ac16f429b853643ec2e34335866a2ba226cc47d24190cd648b869b122e14242c88ad30a320cd41af84d9160e45fc57a900715be406c58145918a0a19cc560833506be1364583917f15ea16443ec86cb24fe2b7c20f8a9b041e2bfc4f1865f0ce1164626c8b07211e1a6457f852315362b7a0fbc2d703ed0cd655685910d2a0b5495583f706691a6e1ab8b048d2b136458386951581136626c8591953a0d3c48b44d98d8e2a2c352869b16020acc16286d10ce62b04415819f05aa245c2c8909f1642278c0e380a506de3bf477b8b130d161aa427b84d88da71264a5846d1922e142457446c78ce62b044158591155a278c1b5838528d62c0c1908319038e3c12360c1fd27611ab606780cd004601a410846a5816e2c0234dcb0506ae245a34cd1ed16051a562d38b028d1f067ca4f46758a4e3cf2212c423084919ce5748aad006a2c0a338cb0309ce546216ec4db033e01b411d931b05f105a616e8169066919a62fd949a8ca709ec3b8464d988611f4604464b830237d2324c50517e51916037918c8bbb173c23e876488731774363421f8a3e3fb4a6f410f847e08ec13840b38a46043a03cc5b70b7a10e4040932a800f0adc1578b48800b087c77486e90166001400380788c4708e4031461f83be0f8a309d01526410ac615893d6882f105c1d643b180fe05da10ec4790439004e00983b08c0b004c3a7449f8026127a212c0130849178e00987308bc3004c82745d9802652ea2ebc01327a9175600993e28ba7004c81545ad80264e622d4c0132999166600994a88b23004c8c0458d8026428a2c3c0130ec115a600992828ac7004c5d8455f80264e722aec0132049155e00990988aa7004c9a6454f80264d2a2a1c0131f4d14de00992ca8a5f004c8134513802648da277c013237d1276009849c8757004c1d544d9802642b2269c0131fc113060099076897b004c83941c980260722016c013005901ce0098072895709dc128824f02ed128e319862f0c524ee2246c5fd0cc2147434c900b1f95122e6ae868e825b051c096447f884e295210ec5d90f2900ce019821c88db172c2a1435b8a120d6a1acc36d06b1119620a856287d3141c4c643df8c7e0f7a1e7c51f079d0bbe07b82ee82bb03940ae407d87d201f222ec2d500c500ee210803a889b034ca3d443d833e462a214c19f22f50bf60cf82fc8813067c8a443fd8c864a121fbc19f09b10c3632c830c87eb178ca0d4151833e05421f7c66f22750be60cf82f887c718fc8ed43df8cae4e3a1eec63f273d0f4e0cf928c879f141c8b443c384da4d721dfc199028a03d425f800926090ede78e8f3d033a38d2132c35704c90d6e326920086530acc77c431d8d7a45420e5c05900ae072c17d431589764ce2185ceb508ae3aea17dc04d008e3cb471984571e490bde29b8f2c841754d410594e085df05ec5ea42e9833e0bea152c2a509ce138453242a594a6139452c426586a2095e1aa890880131bac39f80b500120f2a0aec465019104f603580690b39047e0ae811e818717cc3b5875908f21172047c75d0e4a197418a9381061616042af4065810a1ef2031c19f05ed01860da914080bf067c16c82fc807b0524097403b84ae030c047403986062f4a009d395002500de1c38928802700f401d8039006e004c1598351108500ee01e803706a2236a01cc03700ca004c02f8063059200f4030803900760ca4471831b1e820ba4736406586a200f601b8013007600f442b8833109e17342fa82b3108e214c18e813d0cba4e9c1aa928b109a206c2c08560806f0a94341801300c2017c01b803b00c601949ca859f05920ca413882ef105e099440c881b105a0c6c159858f1ed10bbe9ca82ef069a214a177c06300ca0a942cf801300be0b249ca835b076e0d3417743b7806e00ec7a282691c0d044e089850909ce39ea192c1791db10c7631e864910a50b9e100805485471e4c10594b684cb20c4152882883c317c4309401383c20d540f080130546099440e8035103e0b9c1a8881a80270a8c00981e104ca1a0c34b8061007a018c35b831d064a17a42f18897119a0ed4193886b06323e42192c24b076d0c7612583b70546004c0f082650c7a17a42f184a30546)) (q (ReplayFast.packedGroup 6 0x1ec43ad835b12f914fe546862924aa4b0458d9003067a2f3c5eb8bbd17661d7c5e4448d9636123429f869d157e0d4c4b8469d8a3e1a742708fd50a0a14244b5469d957a0d4c4b7453f96364b04a4f8629033e400c29f887e891b4b0454692550c52400c34e8b1b091a317c6278c7918da31fc161874b14c112364418b99172e12345ca4883910a138444185051e61220e3308c571106312a442c66118e63174441d3372a391a7658d8a8d0c52400c92a869d10ff0cf45d68bcb177e02cc5db469d951a18a492a92c10a7f147c1b386610d3a1f6436587d70ea2400c19e83410a7e25044a48a61128514fe28f8bab176a2f1423b84e50a7d02ce28284e7016521c635e86928b5716ac67c84e509c2342a40dc8711e751f9e3f3881a8e5f3cc479c85351e5514ce3978efe85ef14cc17b487b80de2baa439c8730d723cea43bc24d005921d643a8399072e3bd243acf05073a3bda439c6b910e10bde17b8f3290e321c479e45338a6214cc79448718a623cda437ca51086227aa435c5a7006a341a2d4c3830b5121a696a94a68db71b6c36748678d9e326c9748c428db725dc36d896290cb3b8c70c81791d01218e34c898885bf2d3416f8c5a83d337640f4485f86320c6c5c2485b8b8214dc3c84857808e013415c485382ee0062427c3872929008e011907c909b28ec23b8a4a90933cec79785331e790a4614882990b8d0a0e14b902e8327064c715427fa1e609fc1418e3a864b0c947374847a5aa4cf40e04843882a549a41ed2970a3520e6892882a906f23d4293899e8bb317647f94219a2260862158c5d10561120e0a284828c0b18bc08f442f844a18121d5c5cf085d07ce19783aa83e307cc0f845d78cde175a2ccc19f0b3120d64b7850712f520ce28388f686c70da41b18a0c82630dbc098483186ca4322417c91d121a169c485482d81de123a309c6130f2d07a615c81e921d11ffe7e888371f01059e0b387fe8fef25ac19e89408e5f0e7478640dfa47611ac06f92d5082a53aa366c6cd0e5e0782160c2b3056e2a2215fc2c1057e01ca3f2c8ed067a23c20c2c1851cce05fc72d4185830a1f92166c2f5059a0be210cc23104320b5c03144438fee3caa050c44301411b8679386148b8b172c2e88334868f0d2c1a389e8897b3b5c74b818f1e79113e0729146860f113c2e281dd09790aee370830705750c160c28e6a81bb035c06e8e3e800b0c14002482b9d2e3cf40cc8e3490530a6c3e248259ffe18bc8014163904a058c17c482585f2450c17e4821836e44ba40fc23f21d90c1675e8f5b060a3e5a230c2db00590dee1bd8460903b240447b88ef006a23c240dd40d121a0d544bd40a18102028213bc5e904ed20662f4824d04e920469088353152d00167bb8f5b1f2e3af472580d5028e0012403c309060a3e2a180ceaf1d3e0c04755456184da1582401c60b0199200614b90908e0b1c1478147f7830e37e23f9cdf303023972174c14705d11fb62f785f3132d1f9e1a0835706a62b220fbc1f705f1096e13293e9123d05a6955816904b507de0fb82f48fcb05ec76947df8aa60be2174c3050009011616b82e8808301140208e8c8fa3058c9e986dc8147020405147cb9cc606046fc442b885637c472d47bd86820d5c51847bb9e0e0e5c78a47b38b6a170c13c47ad9bf205f476747958b6e467a3c7c5b3297d1e2e3c58de7030e399a3c6c7cb13a51e2e0c281811bf91dd61c381be8147106405147658d3211ec4bf467ba5f24b6a33cc3131825186e33c861b0cf51d861ac8a0d06ce2882385c2b70e151d5e1b48f608e9f0acc5a1473798a64f9c692473188f65422396cedf27891cae1f095268e4f0cbc31c45559d663b142aa8e988c33186471643a985660ea2391c59d0b2a08f4a39441d9df20e7478343d78c1211bc15c841d07c10986103860b2265006600c82611c4a065c74142ab84aa0e14155422387ae4dd2110c22304411c5602580728e2308e411f82f48e1f11f423d8a348c333a3c0cc8f2c8c2f0e240df45a18c32168430b470b85662a42383c2b705662a1a382c39d1e211bfe2ce80bd00e51b5607286d48deb03840e646e588ae4c5c372807c8de70e7477d46ef836a46e2371cdfb02fa3b42117cdff02fa3b52111c223045e3baa110cef104423c3a12dc25b005912a632785df278e449a22ad211127e0cfc484442b82f605f46f34261803206440c68e1c800b0a04002418b8856062c130442b9c4a3a0c0cc8ed4877f0fac22a83be830712a4215818313011b8615d845908aa391a192c3251c111b6e2d389d08b0f00d44c845598da2258c3678035134d0cb619f891a859b1564368832d0da20b342d385590ab70cfc48e4559aa460b360ef82cd0fd2258c2ad81f312be259431f858f0b96156439b879d05a651e44ac89250aae53aa2adc2cd0da20cb619f890a85e31a041248586859b1b4436d89d5067e24740f986d1067e247492a89bf0dc21b4419f891d05e21fec2d782cd0ab61ccc19681650ac5161e2fa878f28dd0bc63fd86310c6a18dc17886d105b218ac12489370c16161c8e546e18a32262a2adc77f03be156a36dc6d1006a19740ef89a7067e0c6448983e303e6268a2adc55b13511b4616a897705aa25544bc85af0c621b444b5847d0b9e0c6432e896f2a3651c43db86db12e61dac486946f07ea092c49346db856e) (ReplayFast.packedGroup 6 0x1de60b8898489df087c09a8631120e15a20bcc0cb043e21944c28178893b08544ba8931258603b410f85690ef213bc0d5816d25560ccc318849c92eb25d410a89878a5e15a24c2d3cd0a463fcc223497581961c1228bd3550a6d00c69158517006124ee0bd8ed692673ecc7d885351f5924ae29a860f1fb51b963728f7684eb4af413a427f84fe3dbc7a882851c7d24a699e93cf138a21fa372cf731c7e3dc43728ed889df1de493884ee8cf303a433c4923898e4f3242dcdeb02fa3a0a33cc22927b913be26b86790c6e13ba2ecc85b29b61762486d3cd0a46111a3d5c49909aa135c33787aa81471e4442d80a285bf131c16f47cb92521f2a42fc5c10145216638586ce893b1354026849c8cf3189431484d68c9b21644868bc484eb092c32682748197032c35e4573899243a2223c44710be19e20f3c0e503cd07d629a8efa827b07d42b9813c916f248c764464da39a41541504375916e31aa16fc2df0c9a11f464d837516f924a612c85351bf60604732426584ca2a8a325c64b1cbd248e0bd8e5c922f027448b44c786ce131a469cecf02f6398a065c21f019621c630493251fe6107c0da81b708de0e9c35f94d128cd194e59d8b5f006a2c9a26cc5890b1e2db2065c4d9043e51dc336834f026a1afc19080cb0d525344244873111a63cac731868b030210743298df881970d3c26c821f28ee081c0658137064221d492b9259203a13cc3dd8871109a11ec29a84471e1921c65c686cf06322c644388b8d1ea62f6224dd4d12485032e10394770cda032c03589c50935194e16280e9013a4f7209ac1230242482409a44d9843e136499281ab1fe5136610f8653035e1362329c21f0cda081c3be925d0ca6126a408c3411021194e0d38a2a89b349741d34483890647ec5e9421f869e087c1a0803709b22e6c58d8ba31742234c4448b99172a196c23e9471092a15043298b9c922f093c2f3878f0f2a171a486c319170d23065c4831917951cc639891c4888f217c5dd422981d208a42234871971a0da458c46f599fe056437a81c082f339dc76d81791c192166189831b1839214635f8fcc90970c4c18d8c28843f087c460834f043e212c1ab8bcc90970d5c5e3850922fe0db45c84569869e13661a083571749085602b8214812b21cc04a8af8843f136410f834f109614ba26cc21f09b205c41a788590ba9136626c834f10a221c45d7850d0ad22f0c1af917e89b3147c2f894e10fae1f643b586cb069e21c448684d90a7613845d5490d82e2140c286897528722a6439890aa90e305c4807421f843e0d3c1a08b9a8edb19149ab47498a3221c229fc36d17dd087e35e821f29e2233c1a78be1179214fc5d9847d0a821dc43a4875d1fc62f5c2ef864f28c22f9210fc6bd29e20d3c469851f121a13848bf853b06ce1db410f8ba0921b2f0c5d584d98a3e1364a7048e591ca329423e8cdc91cb11ec8fa48e382f23b8246fc51d08f6541244ac4e11129236e3318bee91ab11dc6654223817a182420f85c704a209340e482230ba522e645c8c4e91a714242868baa919f14242868cb681ab3e047af8fa11ca203547634007800e2b52466c2af15ed23160b894388c3b162418c83690c3923061ab94008abb2f245c98a9f17c914be0b8852f0ab91cde97792430a6f14dc735456d8e6e34a22b5c5d30391131e1b884c6856b17bc2c4856d0ad607f41e382b4917b2d2c67b48b9997e169c5ff48b799e24ba460b48b38b4e304238fc3690e3d187685d861d278122c68168d58915b1e74a3c408f859e023a452c8a50d9122a61c184fa914b0d7c27dc171254215a2061c5cf0185026e04d84fa8ef30954a7746a5871a3c7229bc1811c010b6e319862d0a6d09663528dfe83bb096416d81dc8a6f18d429b877885d338447b780d91145035606a82e891473dbc7578e431f160ba47ac40a38b6e16f4051418d831a3c6a450c4b9096e3a320c7c18f1d9a066c741489d99a6139c66f48999dfa14c477f4403a1b648920fac40321ae07d21b1c3631131226e18d8313143922664f7836113d9225e1b2836b10da11f45f4489599aa1394669488d8c6a125c17e487390e62232448c06f00ce123a447cc7309ca31b2446ccab09ce32fa444c88909ce13845e54889977e13945e24887a7da2342426cf17072e3c22387c70f109921fe43f8f36826304c43b0488588d24d8c15c48839bf2099c77c487f9e7a14d4797418f831e0654744487389ca1384659412d860604b2431c56305f110262c78408829f139c27089b481d703ac4d441498292053a3c5c4e701d713944d040a181d602849b3414f829e3a1a0c6ced5031a3a523afc76510c50c161828f3a807f00fc4da474b8cc2198c4ae472f8832107c24446f381d6490a34ec06b217d14fe5e484e1179d134e77d80d51c5d12366418cf9185a00d469043c5828e3a4217bc2f709ce13845b442f796c213945ad418385ee1cba089c8731636044c26988730d1e21c42f3927525de1e2c0c183c509c2251c1a68914878b4e2c4a2418390e2179c93a92ef10e2179c9608dfb1cca3cc40c18f21078a01ac038930105961bcc78443b582e2134a089c8732582123429f8c8318ee0ed4590900f033e4bbc5d38c9f022625f21dacc7709c2323462d875f0a0a0ed46358fb5248e400a29fc48d2842495429f8c8318ee327c5d3865b2a3a))) (q (q (ReplayFast.packedGroup 6 0x260c0188341189e0e1c42548558682260a423c8471306212e1a9834115a245b46274847975a0d3c4c14089a2e202240674779938e258401a89a48e9f1de449b45b3a4ae0a4a003c74f000e11dc57082af16a9131e1a086728287050c26344c58e9626e432d89d485fb16cc2ef84c505f9201e0c393f489b313642598b750b1e2dda26ccb7109b22dba263c4c7100d115e12888768013035c22b8008907f06348ac8190905318f48a9481fa0da14da408c19f244d201e596836116811f164bb897912aa18741874089811216ea113c5810b12089a3dac26313a9166e8db8f990f6a245c2cd92428247048c367459ba6fe166a3dacfd326be145a3d9cba32a0e2b1a3c0d1d10139145e924843c82d3145c0b4458792b2161c4b64779925a249c01a89248e8326d44ae89a1006a25c2393c727136d1cde30e890087c30f84109472d868628ba394d40908451c9e1a18970853f444414f829a8e3b1dac2bc4717889e20aa2b9c0e5224900060008572845300041144679800219e2111c0010445100e000840281430004050470d80025312148c001052104ee000813a8ddb000441446e780025262369c0010e2d0a6e000829a8d2b000436942dd80020b72348c001296118160008604823f000408f468d80022d9226dc00109b519de000945e8ccb0004842408d80020232331c00110a9193600086e68c930004a17463980021c72214c00108510206000808088c70004231410b8002042a31ac001263518ce00092b48c5b000438643d380020f4a315c0010dd91886000883e8b8f00043a045c380023d720f9c00103e5170600087c481ff000407f45bb8002171a2dac0010c7115f64598c648af31734a29455195aa23ac554454d84023bca2a5c651081d135e2f885f71a69127e1a1896c892f195c331896488ab000435387268847009401584230391064e0c9869a8007188400143fb959e1b22104c3fb041101e69558078881f0d5c9f543dba44644da16dc659050d0a2e1b590088247306c4358c7081931efc091812125de019c01084a1200203240c542878bde532a141d3f91e65098e4d68a9f12d1064e0c9825884a7107ca2a419d91da0d44481418f8eba4dcc4ad418d831e06320cac20714564c9499d4193833a135a0c8c193032206540ce8e248323064c76a81911c65064e78d81931d9907ee1ab93f2814f09bc05341e5909623020eac51f221105e6273864882a304140a8409d90221152048c62b03a9003e16a849e80071994145400180060854000400380020f6c026804b009218b4319854d04a60a1c0f287b5117d000604880011ade0244000862d0b76170431a8d8f03f6027424b80030b6a018c09a800f058a1af439682830d6501c6038911c80074c2c001800081230b6c048857900021a3433b40918afa000616d8001081e02440bc81fb013a125c44685511a2a152c2a689491296253c484858504c5154604e888d0b6a207c985440f8002152c2a892130c6a0bf4207935d0c9a170c31a833908a9103e04e81fb8d7e363a048c40f01224c2a000c5791b1e00040fd809d0d7d00062bc80008b6b027439442639b2a09a46a640018b8616d41398001075e152c13141fb8c6a152c2a881fb0d220be2313c7bd12060d0c478458b927a00d44a742db8c4e0b6a131cd750b16098c19a46778f6600042a586768d2300041d785b50aa208ec8dd468da6224c5233bcd751a8e1a546c642db85b6071a253c51f0a46227a08cc4a7023119366b8817b1aa9184e02e80570921169e00e805902390d76526835d1421166e90d843c89df139c59944d79c3606046f2443b89ce223a1edc05d00b6166a1e2ce1711c639fa022c231008a08421d4c6fb00790c0e1d4944686030c04181864c86bb288c2d38a5085d3229c022825c85bf10ec28d421f912a22720fcc78f04e21e541ae81f8836b226c4fd8319140d05e66a381811aa905b67ac88071d5d05a649d8e6a8293403434640cb82920f1478440a38a9a107c8fc407982d205b401640758cae1e0433b4031864201e4065821f00ea44342288031096a062405181a727fe06a499f8179036a1de440841799d02394476386131c31028e10f8ff300e901e6065803100f24bbc494853680eb01d401880a3035613ec40840a3843e032c03a92fb042a1df49618031014652540bc80e725a204dc42340a380ea087c92e877d035e1eaa03ac0310196087c03a80cb12e901e601880cb043e135c03ac84f102100c6065803100ea42bc10f94950bce062434892c3042a497405181a70352135403c83db29e217640b7932b042e49943b682e905be001203cc21f019600c4348925d0146069c26a807500f2525485784ef29e24ca47dc890d2921028e10f80cb0d2201d403c8215292a05e407380a28deb14d47cb4691843e032c01885e700ea525485793cb12ea176478e89231e21135e065821f1e22261479e41b59cee383475586131c8101e69ff86f480eb00c404e80cb043e01d40d589872966448c3c8807902f101d601880cb0d22087c0658031036a443420f8074836b087c01880cb29e212644ba866d296606d426b89c50e6d261e67f92ef2412048c03787aa92eb3cf44868f108c9b0c247aa44ef984219347c5449d96b23b5a018c0310092261a018c49d043e032c27789750ad214dc182931f04ca00c413790650cf1) (ReplayFast.packedGroup 6 0x13f4924863705f20b74193425d828e097431286891ffd097620f81d70c1221a40a382c509d204b4134905f1ffe499c34585bb05e60bdc3a7803104ba2c4c371830b0e150bde43482c505ee0c24018825d16261b8c185c4e505810c263e2833f0c3a246217bc2c510b2027412e8b130ab61f1212ec08d04ba0b5c33b42f38eda49ba134c1d7028e182417482690d1602da174d02908d109a630485bb0c5e075c43482c5025a00dc800816f114e159427480b70d4e0ba415983691c0a3d0c7b6826915f10ba62ca84d905ee3dec1cc8fae83af2c6c0a3412d83ae051c1799525025a0cfc559412d85e60cfc30481d728ee0e24a45866b05d2051ca9282f30d0219540628aaf025a173c2e28aa903fe40a425442f3828e075c1c4830905e65494185430992ca0c245fb430b92162a9c184d3ad00610bce17481d7291619ac01b84b1277a0c3c1e38475056e0bca0ebc2e903ae051c05b803710e20c24185834117ed0c2e185834117dd0c2e185834117d90c2e284830b06822fa2185c4950cb613942e7847d28e215043b987710ed609eca378b228613255c4ad874f12ba25942e7847d0a0a196c24a947128de257c13d879c85d3258c01b919c83af051c92981d6849b10f417441d783ae0c240188321049a13a44ad89610e9e24f44ae89650b120acc271831b1eca3e74183d257212d0936018896283af051c2f2822303ad076e0f883d283af051c103838703ae18242f284150b760974045900e83af051c33586090bca10542dd84650056009c0eb824d03a6076c2bd85192582146405e85e5078245ac1834309a9a2051a179c58905b61d8c2d042ef874a460a0a3c609028e16c401b940b0b6200dc1a18c7d18e2004427086bf2a510a160cf85530b6906b62f4824d0b750586023804d10ae07fc309414d8c12051e4389086828b17a42e34133878e11d44218b2e825f199c15990a90e36410c2d288ac825b0ad4821879d018a04b49df82450ed104b62a285ef0b120ad43c2904306461e7420888268233013421183e4822f3ccc7f48fc6822b02bca0a810d8ad20d441a1893e81ff17cc209847908bd03ee4a781a506822e8a07cced50f0e14ca07bc521212903d6a37874e81cf0dcc5fd408192020c6c476403b810200ea06ec2c50025034e18c8ee4816b0a5c2014099a30e47fc03dc66d0c5901de41184cd232901ce588801280a70e74009cf030026071a022c0fb227d004e78180131f0100f6018874e802701ec75280f7031200f47be8161008a3b6407c80531c7e011c07080130362178c0398f771ede3dcc20384bf1ee2205c39086fd025a1e5c0998f6b1cde0c2423882f31ea2009c07f92b30cde13a2029c03d1efa01ec7528053096a12fc7b984012181014e0548045007a3df40c480530816101c20086e480a701ec75280451db200f47be816101ee0624029807326a603447bb845924521ba437c879701cd014e022807b1d4a3b6407c8189009a015c7b9845b00a61bec08a84811ed5014e375873f26424c5c03e8e091eee4b4c7b840458a9206a471f80451eee116406e803d1efa058403d8ea501ee06240a280f5077e3dcc02684010bc64cc470493210dd21be409784b509d501160d58f6f035238fc01e8f7d02c201ec75280f701de102c38a80731ea20a84142810c807b01ec7528189097200f476c81a9035638fc05a815902be39bc3cb85350dee1bec7bb86df0dd601141858e08808b39bc7b78ea501ee062403b80d326421134029845104fa3d4443d84270132011401840b5807a02d476c403d80f63a9425c81890a6a3ddc03d8ea501f200f437b86f101de12040278f6b05de39ba05ad37b03563dbc0d48e3f00f63a9425c84df01ee39bc07a85351eee03bc05a80730e2a11cc7a882a1050a20ea08ac07b1d4a051c0c4812f097e3e0207bd2c31e05039e1f98e6e816b39bc1f3840b080a0ffc7be8f71284e3dcc0a683a108b612dc1e587450de2045c08c82e1006101ee0a981c7039a02d473781a71db203dc7c080e701de0c9403d8f76816b03ec238407b831206b471f80dd00f6116408a80b48207040c0d391868a934dec7374531927e254c2a4893c886f20bc490430b80de10dc7bf85311f01065e1858e2280a7065c184805326311c6e2fd82010e35211e32986ce904718b48694679912204fa114c5890b063222053c6790452029a36ac3ff1bbd11ce02490f888d311cc36a84688f9f0b544834551856e154456d87cf109600dc55c47cf856e0acc542855115b6182c3e790870932211c55c866d10460cf454c819f085e10940858fe510ee1a2c386487786862b62423c2b70aa22b6c3e782b326fa2a123e7c2b70f9e211c55c47cf856e0acc542855115b60e143e789df15520dbc095836b09da2362435c499084a1e422a8c2b70aa2243c1ab8ad88aa30adc55485510faa1d7434b8ad707ba0cd442ac6bd1fed212e15b88478682243a204c409257d0dbe65f898306de212c1a78bad108e330c51c86570a0621cca8c484b86de330c45c898300620d4ca9c8ad0908f1a3c423436f86de260a423c35719810dbe1b78b47108e0e141a08c4e8e7706ac8db436f997a0acc65f884b14720dbc5ff83190c3a1cec9dd8cbb175a023c39c473b8e762154627473b8c3a32ec301866b06320da4159839f0e761ce42bb875d15a20f743288cb89097)) (q (ReplayFast.packedGroup 6 0x1a1446b87c90f120b6a00ec0370036051c1ab834118d1006e00d820706be0e1c1c486030cd600c400e8071003f0d04023401d8032179c0f881db003a01249c2801f0a25012600c8415207e06b400fca4708ad007600f83411662319c1598319073e1ce43ae951b18b9006e00e801b00910136961877d0b39012e77f81f51df1012601b812d003f0d045f5401b806e00c400f801b24aa140c1a0801b006201240eb8b3d025e160459482288093199c30e8319166213bc2c4861b0f6e1ee43c4876b0d960a1c2ee81330a81006e038801b067e2cc438f8c66803f00dc1c4860b28ee13a400f8071008e0cfc1b08add15c613942c483191f5e0f6c7c3404786a62aea00fc5e72396007c1a08c6718be162418c84e50c361edc3b585dd0832312a00fc24b26ee193421088b0803b00dc1a0830e80372aac543861d15c5006602e8049008e013402c8019014e007402582b9003613c410a81cf0682007c43c87751009006e025801b008e013400e82b91196129c0258047009a007415c889f042a0bea00dc047009a007415c801b1156011c026801d0572012c25381110096011c026801d0572018200dc01b11c2015c02d401b8096007402c804d008e01742948161003613c499c401b8096006a0b0c52900b7012c02c805d09e2016a030c215039d016e00e804d008e012423d8061032d015e023804d003a0ae402584a711961474455401d88ea015c02e801d091e184c0b0805a82cf05a4182416182c20064018819f02e2012c590801902ce222c1a588dc82cf00640b388e70696224a0b3c01902ce22ec1a5887c82cf006428486c711020d2c464405b8c26015c02e848f08ea029c02c804d008e012402d880f042620540888b1b02ce202426a86c71015007610a8059003a047400c842b030a110498440a7840a029c42b818900b2015c0238049038a062c2d3821b26aa0732102c0a7009a012408884d502c2148429388ca814f0134024811109aa062402c805700ba07142478225014e0812112c05700ba123c02c8189038a0134024811109aa073a10dc5a7009a012408884d5008e38c41418e55094a22bc79284bb1d2908160c4826b115614ac46541cf809a01247928e951e660bec86c41cd84b200620e5c4e50a3a3cca053c189009a011c1098049014e218400b889e837317c437041679026141c40441559fb2235c7e240bd8cae5462053c04d008e029c112880b0a3a04441529338814f14940e54061862a3eea025c05900ba13cc239401f80b2015c02d805d0dfe14740258061003e08944634061844a230a00fc47b0b12007a025c0bd044a22fa00fc04d008e3ef422d8e488037230c27088b48033016402b81cd003201843fe8057003e016c00d85e702aa012c24586930e0a029c164404b8fd21fe43fd804b0e9e18743fa80bd0d79012e3f487fb0632055400c80470092012c0b383831c521f6a053c24b04e609e414c80a682ab016402d832680371f7402c805700b6017400d834d0fc5006e02d805900c21ff4193801d023a0b3200cc05900ae073400c801d0036011c02493cb10a61f6a00cc01909f61f6a00cc047009206240aa80190ff2062402c8057008e012402d805d038606e43f187e9063e0c4c71441b980ae062402c81c300c21ff4026804700b601740cf916d209a2c8493a87dd05964d642488765110501860308683008e012410a81b90fb61ae441541b9842a011c02481bb068605c43f5415580b2015c0e1406182aa016402b81cd008e01243ba806082ab08943f8805900ae073405e87f5009a011c3ed852104261fbc1e48f2480c30d0c3f5404b8096011c30582ab003a006c023804900c205dc0c587da80c3011c0248616808b055493d80611da20c84979832705c2086c11d82351dce06e489f804500bd06e677781cf1df63cd40c481b91c5e134c1408da10dd21c243898ddb0966081212ed1c30e5909362f9951283b3199c3344109821211840bb41d786d20d8459e40bb8f1a0d5c380409186320c4c07d407183ae04b404880710d9e0c64162814d03b202ec103838723e60cb43678c7d09ca00447b387d11ef102ee096809100e21b3c18c81d901760e1c8f9824d067e25da126ca8f158a210458440bb825a024403886cf06320b140a681d904ba0d4c1268a8f15ee098405d425d8d9e0c6412e893504c31f443ab425d936624d427283691ed9093603882c503b2024409683530eda2a3c1b48ef680e30534a45866b00e242cc13441d9855a02440968071006e1b3c32982af158a00d45764071871203141308071298503be157891a818323345b340a385661d3a048c14d0c12024405192b681770c642728f791eea3d94a4481f48147024405d820709d206c40c180bb040e03040a39163070e0e2405e866b0c121a2c344809d01de18dc26d88a7014503be2da828505ae291a048c0bb03ae0974072814703ae02ec12e921b01de01ac3228207070e0e2433581d90d3a193c36981bb05ba177c304808d0c9e19ac33b80a3012218d412642dd828e075c05d825d03b24b0434e423191323bea0ecc1d701760974034820707120e1c33586090af608c410881d91022027212ec491057a1b5205dc1d70c1209741c480c504d242cc05d4269818a0e24a618f8f07ad097620f825d2186075c12e882509d2182417981830c8a1a9c1c3809d09f2) (ReplayFast.packedGroup 6 0xebc59b91832875047e177819f023e0bdc5908b2e85ef2cf45998641008a2cd427282f723862c7217bc505167a19040228b35092a13943d887b90eb61b2c2568fe31f960ebc59b8b31230601c2177c03d023f27bc0228b350a422cf4272919313de011459a852120d60bec3e88f0c808b2cec599874f008a0d3c58b40458e9e2cf4022925d05ee2cfc1828b4109ce0d4c541811f055a49540cf82ef0a3219cc1ec87770839011659e82f7167e0c145a0874f09ce047c336804525861df40e3801d08a211ec416818507320e748c88f84808b0e641ce8f171e1201141d3411f833e19b408f83091fa6499431a8e650e2206042b88dfa86133bec3be81c7003a114423d882d1ee9047e33691a3138a047c92e82c90fe6126c45b4307925e2c72182c30916620c1c2fb8304860f1a5c0a18b3d0cae1b243ea875d060e2cca184cb33167a0b0c3ea875d060f546c58e430595360c3a17dcb3d06322c7217bc3570e9d0bce15b80dc85df2c8454d8b2f061e173c23e830c85cf00c41a7834113f90b761a780fa81d7053c075425184a210842dd42db85661362165c0c30ee50afe7848f070a6a3c32158c65723da485c7fc42af8cda460ca0382ef26520ee426e94e728d10aae2df86a9209907d61ef89a2816b07d43ea875d17fa279c65a80b5196232cc35e83dd1fee32b20faccb1016a0abc65b40b583ea0aac05a8873196632ac274852117fa0c647cd42ab816a21cc65584e917fa486c1558a37127240c435a42aba436488c248832105561afc15889810b360d0462642b1816a21cc65884e90aa201c4a0e8ca308f63dd2155c2ab196632c48828b4517fa458c30e8cae855702d427488730db102d605a81f5946e00dc15540b5816a2d149be82aa816b062405a80b1194632cc24c827d19620fbc657861d17f902d615f8cb1056609f40c482cb19460ac49928609031202d416d86450766442c2d982311c4e1a2c07286ec816b062405a81c703123bfc71381f5138a126442240b59fa6495c85e80b509e638bc29a8e3285b7062416d8fd3217a02d471642db8312071c77c42cb88a211ec24482cb1df247f471e42cb9fa642f48488e2c857f32c4159827d031244340098ca309123f4c85e847b1e5d0ac64f38cb485570aac62642af91d62ff2155c34113010a660cf828f8d7a477200bc4ed002d0a1e4ea89d10bda270a142c351128906762df85b901ca1702084c4a12001020647780811206042448282850f9a0672142c28511fa0204481819d0f823fb40848905050e23d42fe89010cae0fea143c109120a2a6c28f88f8850b0204481819d0f823fb40848905159e423a040c109120a0a14143874f051e23d4291837d21361f543ae89010102195c7fc88f6851f24040848905050e1d3c2ff829906fa1a7c3ea875d050a23b432b85391fe2160447c91d9051d0a6608489050a3e23e454d828f8212241447e82870e9e0a14476837d211e1f5439282e711dd0a1e40e810910aa23ec47f828711d204244828acf0bce09548678900850f0a141a688ec850b067c084890511fe17c4142874f056623bc47587d70ed6544459088f2850b042448288ff11de23ac3eb87510efe0a14474824b24aa140c2f385190c9223dc1fa88f311ea23ec2098432850b0424482925311e623fc2f882b72a221e647f688eb11dd0676341883306aa45cc47488fb033a1944313419d8d060672084c10912060d540ce862711d20b54328947d11de23ec3a788ff274e2402084c8ff11ee240427389010c820a1408488f508f617cc14788fd0c060a1c479850528e2104c47d842d0f6e470c477428f920211ec320905b061a23e42e794d111e50a1e28c863924aa1f92142c8e9050a0cfc4784285850a2404195834d11da067c368946b206e1d3c477861d11f90a1614289010c6e18a434a88f909d21e2c47b874f0566042447a847b0a3a3f1c92c8f78850b18bc8e4881c850313a40c1427b8bca1c348074109808e20745cf86090bea0acc1b4873711fa19ac480951b0f6e1dac2bb951111d2199447940198032042213cc019050909ce00c886a84d7006422b426980321ca2130c019084501e600c8078844b0064431421b8032176210ac0190ad5081600c852e83ff00641da41f3803216a2089c019022507c600c82be83b700643ef400f8032003a0ebc0190849073e00c85e0839b006425741c9803217520e2c0190ba5065e00c85ac830b00642cc4169803216320b0c0190ac504ce00c855e825f00642ab41118032154a053c0190a9d018600c92d080bb00642a1405b803207ca02cc0190981015e00c81c8805b00640164049833e1a52023ca1d1426015c50a84e3092a196c0238a1f0092283ca38850508fa285c13d87710a81012602c8a1d1426015c50a84e309d2011c50f84150bca40fc02489db056e016c2c09419051e071c77d405b8bca3f7c3db876b056227b4331833f141901260238a1f0bca19ac304864d0cca0124506833d03b627ea02cca1d1426015c50a84e309d219043048a190b120cec83887b713b61dac2ee8a0f0c9a19944f6836307160acc7d783071ed9015e50e8a130c82011c50f8609264a139c54d8a190b12196419d90710f6e276c3c4876b0bce0a1c2ee83c7141e210c0ff84870dd9011e3418a1f0d7e173488693e5104a458c50a84ed143a140c50c863d05d6)))) (q (q (q (ReplayFast.packedGroup 6 0x109c24480f5137e4b04281842d0ee6407c0408037135225e47e589b528ee1d3c159833d05e236a407d82af058903d607a875114c226a207ac7731352173c2828fcb14c2407c4da8753010219b43d18bc101e902ce04781a50166275407f89a90a0a05a44df8a610ea21dcc93f41699352141420985f3085a1f5c24b8792816721540478169134602cc4e14169a8e20b4c4d683110f3102b60e283a6811f266c047899f02d2023c056899d133e195c07982990faa250c3ae831b1ff22642047c0ad133a06942e784270b0e256418c81e10186250c19081ed06be0e143a7946f0c3a1e74047899683db45f431884891f0a1eec1b481c717821d3a0f0c959063207840d2891108720adc3d2873d03da4eec04041ed806e161a0f0c5f1133e1fb433585f50e9e47242c340ad8b9e266c056899f03c217d43f6874f0cd6472424f41e1933607b42c781e1132907b60d2899b0c7a173c308879d0eba4dcc4ac41e186aa24442c08b2906a2250a056c5f1015a017407983510686163c48887d7128625b44ca824f0bf107360e38f2a838b069c0d78a2a834b109c3b2416980f2244208bc7c11fda03ce079874f092e5282079c8eb01e60cac08b81690cbe25840f9808122ce2a6c4ac41698be21b241af84fb159d045e2f8874b022e1b22079c0f306ce4afc0e640ff8a46266a02ec35501fe06940b485d1056e198428f81b908f611d404081c50e9e07841c193bd02e201743b284ff133907860b48081277a0cfc4b641c584be1a5c0e241a580f226d20b4c07906e617c407f874b0d920cfc4bc89b50a5a1f64381825f0d2e0d340d282d502d2071613e86bd05e505a63a78255067225940b2828a81ff03fc03c869702d2159c1aa89d310aa19ea0b4c16901fe160403c899b23b2271a0b4c07904be17c433f81690e9e0b141b881c50fae07364758964838b091c2e882b720b21dac14490ab08a611646d5906082d3174415b81690102459c3eb876b049905a60f98079067e25e208bc35f06e6020427d895481ff174415b81e10f323fb4475896500f3174415b865700f20cfc366836d06e203fc3a740798b1e045c19f95211fee25cc08b85890b1e160415b825f069a54847fb82f30026257c03c8597283a0c640e24079870608ac7cc913100f225244a585df2559045e15b825f0d2e1adc17980130b2e05a408b836d063250747c58383038b42f4788416984be1f9a08bc35512cd03fe4aa85d1056e195c366835f275a174415b865703c21e743ae8539127903de30486648187541c2f382ab0c720732007d09f001d00fe01f8651135e172c8b6835f05aa1a5c4da84c5081100fe39389710be2030c3b5803f0e9e0cfc15989152a22495428c836e812f251c04b87d706a226dc01f874f0ed617c434b82b3069a544448a836f0bce1d22061c7d7012f23ac4ae403f812e030c01f836e812f1dac3c480f71362025c3c183c7022e245407f84b11325045e3c489b10f3e07f43b5928106de1d6407b85f10c9a264c23d85230fc216842d185cb055a117c4d780a905420e0c4b8833d29ae251a04bc95d1362197c2a280f70cfe16042c189af224e15d401f88eb06de1f4c1dd89a1012e245459481ed128e1ea42498519038a404a07fc5f108f642aa061c5e50be2181c20c85190b7605a4122825502ca25c43d3895c812f0cfc1a689711f32251a01fc76b0be211f485589150bce092c04b860701ee19244c98523018618c4a4e803e812f24542f3876b2502160423e85cf0eb21d4413e80f7031217c44d88c61135e193c95d90290962264c291841301fe025c1d540f78d2e26e4040852715e103c692987b4812302444b28091063624f205fc25d01ee03c4008847d017e31fc290851d145e006c4bc40bf81ee03c400884e9084e08a421d811709123fa405f85210e5e53ac85989dd056e3bea05fc645027e3fa42448a2717de0c641418f09017e0ad69118490845303dc07880110b9e109c1c48bc1040e195418785ef0b1218443ce90430eba0ad433883190876186a08bc0f709d203dc21d81c71e5103c607b8427022e19cc24480f10cd62f0411482ef08763f1a177c0f709d108a65fb8c7f145e04ac75d91ff1e5903c618782ef0d9e31fc63380f1062e3eec2c0822922b6449a177c30f05de31f45f783190b123e4c1ed8fce85df13942748fc6822f045ca928070822f03dc08b86cf17ea28b463e865d025631c42829080822f109c07b847d09d20bbc21d811685df31fc08b84e118e503de07b860b28ee19b417782f79fe6401c344868b0dcd0bbe17784270ce651dc00882f7145e28345118a252a36104c2f992310a0a1edc2168a2885ef14946338beb18ba546c28284e729050bbe21384890ce651dc94f425d8d7e03de88280f68233139400a40f7838e03dc17784b509d2139479b40f785de03dc6339105145e2fdc25a93e5038e005a07bc11901ee327417789790eb61d3421887b306b631ca08cc2ef0eaa1e8436b40f784ba0bbc07b8c6717ee12d430591050d5628bc335812b0a5603c47638fc509da046207bcbf70d0612d40a393e5145e13b407b425da20a18f417784b509ca46843e3875d2a52148412e8a0c85df52bc63f8c6d09ce13a488286d8823f2cf408f8045166a2d04599851f09ca1904183411f85de2cf40228b3509ca2ccc24a811f167e141c58e92330e8e) (ReplayFast.packedGroup 6 0x30d4120823c8477257c34b823a84872e2c1a7895e847b090c11e87c08487143ca5b42418c7a30ca11ec5f11fda090450b823d06be0d9c5f894f3114a1984611424186e6459c84786a3181a30bc54d8c22847b4afc619423984723002119c189038e30cc1198c2309d20462119c23d046619b424c8429047f0d045f8423d869e2e2c11dc29906a60cd211cd253006108ce1a78b8a8457018c12188108453493c715422581fa017c11d82f8844702140ae84d4843b08fc31141f583ea269a0afc15f0642464497982d5220e08d49db8383090a0a8210dc40f0101071604081c50852189a101c54b038907f6214826904f1053694e814c83f3057c0ac822483a300c4086419984ca014c2b44181a55607e2028c1c900a2093c83c81c6822740cc3ff86ce82073e7c37a8fa080a707f408189170d6e014a081c203049e07443188339066607f448b810303561adc78841038406040c21e81fd122e1e543c7927d23721adc0098eab0e0a3e84154936b01c21a742378f971c823e8c22c81990c1e292a081c27124fa093c0e8863106720ccc0fe8277122e040c11e85950b3e475c337811303564272081c21b03fa093c48b86b70026074431883390666080c3c7927d04e20e740c086b700260e747d087050356087417f810307263aaca7b80e1290204341078f9f06a246cc9f7421b83fa093c48b86b704060744318833927fe1c120e8c20303fa09c448b878f24fa074410d82ff0986165435b821c843709c43ca91b703d6088a0e8c7950f1e49f4138821b09860bfc0e891b70447029c214421ba4fa245c10783570ad9029e35080a709ea4e5a0c0ce0d030239da107c67b25da1b3a089c51b0225080e0879191049e09dc0fe810f122e1adc10141fd8f1e49f4076838703fa19b4353866b041e086c0879190843710d4195821a843b004c1ce8fa2843741ac2ca821b0d9e0044819421b8b2a004c1ce82db1f45083e12781fd0f1e03b435382770e0a043c101c6dd064e07fe322887e80d7451c897844f00d61caa0fec78f0d56245c35f41fb900e38c2076c2c722f903a678b867d1e3500ce5c7803301d2010c1074033806603a65c7817502e64aac9cb802c80672e3c0ff81fb01d23964019935d1bde060404081fd040638c2019c1fb01d22e3c0ff8e93217a03b40af81fd043a37bc137885f052200ca074c21b171d00ce0748033059107ee5c781fb043607fc0fe93f11d2507ee5c7821d1bde07ec749421d8302396410dd37b1d25083e5c78ea3073a3a4c1bb8ea683fb3a9c72c843d05ca04320fdcea3079a0e74753410d929a03ec0bc863d021a254c32b81f703f6401c54d850312960a8ca5b82eb0b121f2429a871c83f705e40868953128e082c4a2417992a2055e086895301f6195c0fb841f03f6140c28c89451282139c0bc8ff3153605944a581571292177ca8c8081041e086c298874e82f303ec086895303f6251428c8941128e147c0bc894c83f72534086895303ee401c4a3851f01f6139452f831d129107de4a1810d12a603ec16187d50eba24f4a8d8944821b04344a241f386423e6a086c10d128e13842c5893f09d200dc0408133838e0052086c10d016e2532086c6bf021a53444a0805512990436099894129a2254408680f704ad04ce09981f3029b4434304866d029a0bda0f9c133021a2542099ca9b129612647f9910d264a1824336927902664df422a81730d0e1d3c49e863b069225441e391170b920762039c2c500e507b62bf93870af503be16280a3002501e64c58989121e01e44c740a38e9e028c07741e18352071a060c2c1018107363c087e6811b088c038403b811a00ea023c12d008d0436341810c838b00c40fd41b3836653fa0e1c189112d06962148d84833b0ef47d9416d860205b20c7cff72a0e07da0a5c03512d504e60cf8621044901ee09c807b027d01a6233829b033a118a019c2391d32097c1198e9d047e3a9c17182411d8a01b403f92491cb21c440a580331d7208fc75382391d320b8c120806d00d24ccc2b08555129200c40e18e9280670fe401980d71c423a4c0d4846a80130fac00441698736004a08bc29526b503d6033883e811f0d9c907405581ea02e408b89d713a6023c0d285cf135648c44e0805500f2247a02ac9d701e6275c4e985f30fae1f543b587250eba18442c08b2912a218442c489c90b02185432b8fef0566138c4b3874f136e53d402a4117811e06940b48117031e03cc3eb87d30ed61b142368579229616044d18b290509063e07987d30d8a452c03c8912822f05a408b89a882d302e44d680b913aa023c0d285cf084e0a1c28a914b0f921d449a483af06aa24844b49183153d045e08b914a80070dec095852b0792000a07fc037010102e607a84270a3602e407a89d301ea023c0d28427091203fc28581cd006e27da07fc5110c8e08740e687c30e9d02e60d2808f01ea02e421380ff1356268c9cb83551226501c14240ff81ea069421380ff0912214207fc42707d102e605c92310a1626aa05cc58f0c7e104c05c89ab22e6415c23640f5811e069405980f501fe18fc2c7947105a6063c3ce40ff8b9e03fc4d1830d0a0a26ec335860302d2020429282cb203d05a601b952a81ff104c2f992c10a0610b43b988df1586109c4d0901f010208144b7951f055e49ca07ac0b3011e104c2f981a50b9e)) (q (ReplayFast.packedGroup 6 0x6c084811d02b60e3c0c682a51099021e0358109024101ae043806b00ca00140e3801b0a3202ac27489c51fe6490c12c808d227a192c2ae85270369023603591a300361b7435e818e810f01ac055868302f21ddc16640719366095c4dc406b80e2006c00281c700d61af40b3407180d61a0c0558179059a019428c806fa4360ad2035c005038e006c015c6bd10fd002e06c8f3e800b081405581d100360a64032801b000a146435e80ef039a4ef42dc85df001642cca818013086e411c701400580ca006c28c841f00561af403592c324ba1db4642856f00262a5413781d501823fcc0d4800480d7006c35e802b00ca1464035887f1e6e002c3228e01012a3fcc924816680d7006c35e80650a32107c4e292690ade017e0a186a4805702ac0e8801b0531008e21d8c7e8037019428c80ab083e11440a6860909d2008c0e88071006e04b42f394eb04a2018c046805705d205948c1805f00d6006c367884700560da418c81ab29123e1a035c74f041e1f14865877880bf03ac00d91ea805716547998f35041e006c1a080108047053427480ab08a2071c01188891e660c8478482770a4206d2011c609029a019428c841f033e008ca3580c30392028c03782e90e46449c1fb802b00d60f82011c0650a32182413480a110d2067c0e3814d083e044434585bb004640040b0862f0942136c0e98057010e11bc322813b023a10ac0dd402380ca05340e381110d1609a4050819f0c12146420f802301461c34174805e822313a405b91eb1e6d017e07e82d90042076c112805f244644dc8dd40a38c12019420f866b22c6081c122868b047502860cf8609029a019428c841f0bce53ac12885bb2a1a04441358057094203f481b82f900d6486c911849107ad0196055841f00ca0284051934109fa13e401184a1005a0ec4042813129d61834129827b21660e3c1534131838e0e440988f1b02ae49541628ef70606149c54a415782ae4bbc78c40e786b21d841b280e6830713f427c84a10e19028e03280ab0d1e0742050c8c5038e019480386bd09d2206a032d0070156107c3049003218613f427486290426071c0328183070a2a3405082c5089e13b411880a303f60c0a109c1d124aa01c2032d003094218bc31b8629200e13a420f84fd0c12071c0bb870d04f6060c04285e70c8a084c31a83ff013a0bf403240ab8156047c36740f3867a25e2055c41f042e02aca7588a9242102ae13f82e1042e00c43a7820501560cf44be40ab8bea0acc07987d70ed6544419e896b01562c8210bc27f023e1af410b811f038e0b8433a80c907a239aa13fc11f05c20534274833d04fe071c10b834f050703ac00a89b484ff00c401b897884df0b1442c86bd0025016e0cf916d00b646da0f9c489058a1d7c0518ef8823f098c13f803706360cf417082630062047c3a084e909ca09bc4b6851d03e509be17082630062047c3a084e5067a09fc274831b025a0c846d98db507fa12544b7411f867a0b84131803112ee0c6c13f864328ee047c15985f504de25b409682270f8a0b3c32e8369251642242d286c084df00c422894d104dd09fe13f820504c509fe13f865706360b841318031067a25bc7fc87af1fda03cc4bb427f85c2098c018880c84c7098c1a7816d04fe0a0ca68814d09121d9402a929f0a4a25fa141c31b09d20d3c17081c706421e2c784427fa65e0c6c1a7826304fe269c27381c71e12146419e84e9138a49a44c48011029a1a6494f427f86360d3c0e389a71e16139ca858f0929a213a213bc1e5088e05360a69007221a1a2434a4263869e07d4170826283eb0c6c0fa816d0a4e0dcc158938a83eb05b4293834f06e60ac4147864f03e909be02a87f684bf269c02a80b484bb337c6698c5f006a302a12bc05d1229093602a898f00ba243a125c0551315091e18c836d07bd091601380210216015a10bc217048702043b3808104860d04517424381020b740618298842f29ec1ab808082db0d3c040413f827e05040368029004e08440f6414b9672350a09bcf3d03363a5a097d303083901d61b6831900e9044e4ab814b13150136284850f14b50016018877d258604bc20f8a9b0ade11bc30486bd1fe64994009804d258606240d59489042e00140b6811304fe24ac593412f85720f540cf84cf026e18cc26881a704f201840978242846b3d241ea8234848711bc2df90f0846b12647f9816f04f102fe05f811e80c70b5c9c981eb00c608d440841bb831606ec040423f8c0a026a11ec4f5085108b6116823d207a03a211ec22d047e08e4315835f03221d843058362845b16fc116823d066d09061cb82be847f08b411ec0e900972c6c1cb8399057e338c3e58787009508b6116887e84771c34198823284731b8c3d68535045d08ce27b85ba845b1aa435e4163a0da058a037c06f2446145a059c0b31331082623e837882471b3c36d812310ce142480d857c81b308b401780d90412113200ec01d18c908367078edc8077183401d4047986208ec61b820d186a08cc50b804712be00c4061823e808f08ec61b820d186a08f41198047181a11ec50b8b230bea0cd4855879b0e9a257c2188238847b083461a823d142e08ce119895e847b08ec61b8c33025a2f04a3b8c0d0cd6308c27484e50a3a08f2106c23b186e083405b423d986630bc2ca85891fad08ee121895f0476) (ReplayFast.packedGroup 6 0x510455a4023800a1f9a00fc005028d007600286bb00e5006e034829e800f0e1c8be4005800e007434b804b0062006c14c80048037001c0258031003a1a5c3474005800a0154025802329a2006c03a801d0be2140c1a98341003e2a9c291836d241d008e00d805900960154011801d000a01ac62f8abf0a4611ec2e882b711b606e2035c5f1067e2b74291847b011e14245734059800e012c01895390046001492a851911ca007428180550be20164291805b8682317a02cc08f0a7e483a025c0550046007434b804b012e00fc038404b803a015434b800529a212243b2804b0a4629c202ac01d0d2e001402a832b024501560118055003631f202ac01100aa007400294d100362fd46328c550ce60db42fe805a80ab008c00e8697000a015429189b329a212243af8a7080ab00144cc404b803a1a5c00280b312fd008e011801d0d2e1af428f84b5000a13a410f8fd88047007434b86bd0a3e12d400380232a0e00c427480eb1fb1008e00e86970d7a001401184890a3e41743ec86cb2272008c00e86970d7a147c25a800700f200c4a8788730a0614ea011c01d0d2e1af400385e50a321064a47814902e2027200ec01d00460014025898f00aa2742025c01d01e2008e011800516361222011c023000e00dc002808704be023408f84e703a2067c02589990ab2262434a874109d211fa025c0370172044a011c023000e00dc00281f7023e03ca011c0070046541c88280ee8047001c961877d00460114a4482cc808b05643df937b046d008e35381ab232204e200ec007000a00c40cf8059006e008c92e8045003a2c8426340458efa0014416401d8046001c056801d000e00dc00283530682007c0258abe803b0d04003803124aa140c0cf8b21006e001400e804b008a31f2025c51d1f8e1384447404598fe0dbc21d80bf290e04a2011c007006e00c40cf800500d6022c7968341003a004428e80451e52008c00380370062067c035808b06823cb400880450cda10bc0c2804b1e29011627489c5234651dc02282c90651022e0038031033e2c8401b8005098d021e28c94d1050101ae0028b21091101661a980070062001402c851929a2495427485ab15e62b9457e85090a3a3f5202cc00700b208142ed4059919e001400d83750ede50dc23b84e70a821dc43ae951b06822fea00dc205000f01ac0e38007000a006c043811f03ee016479c936f0a1a142405a4059800e0014043811f03ee006c0e380590a32032412c83211cd205ec07c4087800a021c0458519011b092c367408b810e071c00d806b1e724dbc4c585051351021e00382dc8037001c02c80050a4a006c07d834f1335006e02c85270a4a01ac24c81c7000e006c002811f12862ef4a68866d175204d424487310a1a3c547978f2b0d120d044698455172d01ae0038059000a01ac2908525176e047c66f406b838e001c02c868300d605e408f84e9050501ae00381c709d20d3c4448f32800f067c02c801b000a071c043800700d61264a68842f0cda50c4244810b02ee069404580850d16024411990d30d5203a2035c059038e021c003801b000a01ac2f285190832403c0c184ed0c160232035c059038e021c0038269000a054404880df012a001424481c709d208e40354095a24a021403392492436076a048c4890c32131c3af408d871644bc1144007833e001416a946b0186072458d8695058a4ea427684891d0a001c30c4087838e001404382d503922c6c24486bd02c621fa043c38f038e006c92240758ce60cfc1048acd08f62b52035c4890e821d7c12f84e11e510196292883680b301ac02c8075163601940e3800509120a02032c1c7000a1464244870f09d2019203ac19f038e006c002849929a210bc33684890e1e06940fe84291e2a022ca1886a90d1608ca035c081038e01ac02c801b000a280407d8a05016e11ec03a849929a212244ff8f150a1a261c795868905ce11544694075940613a40e5406b823e090a02cc005010201645288a7d04c6282c0cf8b21293e2904281847714ba139c2a087730ea221bc5308a6d280e1944134405b8a1a483a02cc1c700b2071c00d8005039201ac02d8591054a46b2035c2d5065e06d48f3405b838e4044002885d0a4607d45218a0109ce19040cf91bd142229242fb807480b3006c02c8523071e3c6a02cc00506b9006e00d80e70036001458d835f00b2071c035943f00b644f44e291a3059221d202dca2b1cea001458d8489038e016c34484f70cda09141d8943f0d16510c04e819524ae12aa035c1c7091213a4190824080b753041404059838e0d7c00d8b1b000a016402d84e9138a28aca1f9125248641b40c9836280b701641af801b000a2c6c244822d2312054402d81c30e1d016e032805b1e5901961528f2880b7066c7474059833e006c0028b1b091202042d7875f04be1a540a784e90e8214847e3401b800a2c6c244835f039205cc95581c700b2029c0cb801b143610d4345806500b60b540b1804b03e501960e3800516361224190806501221d7c7834065864210d40e481c7000a2c6c244806501da08b44e291a324860b240c04065858a21d200dc1c9000a2c6c35e81c706be534c85794d524ea14dc040824d06d6258a002c065000a071c00d851900d6021c83692490d7a07fa043c0050036021c8bb8ff309d201ac3df8005038e))) (q (q (ReplayFast.packedGroup 6 0xaf40498743011a1b0a057c85b20da3a4474a85351d1d0236315885b1e02045c1104081a68607f202ac46b00aa2344071801680eb001c933405588d601d402a8363041a020203ac46b26b6005a038c4ed09464002035d0f724d607fa026c04d0171005e00b83990222004a00bcef71bee099c035803310ea01c406d8017006901c677b8df704ce01ac01980db22da00d2035cdf710ea1a6c0be8ce31d9901360388121009a1dac05380f10bea039c035928700c901ae0408199029d013603580a7009a11ec046847d00ea1ccc04080b3082a182403880f102f606b42f4825101de1dec0b2805680d7029c026847d00ea11ec04680f700d60d4c040404d817a1ccc03880f1014e020402680b3017e03e428e808d019218bc335900101ce03bc057816529b9032604680710716499a05fc07101e203bc3bd834502ca10bc03d404d800e013405f87730a82138407c8499032502f63b9804d0a7901c63058161070a01c2046c03301e501360268080809704dc78e404786ae0d4c046403f800e3ffa019c0c906a20d5c0868033236e05941a186d12a720204025803f0ca202f493b8046817b03241a88357021a00cc1a186d12a720204025803f20ea1f4c36291730a0646dc0b9800f0c5e018c0cb404ba36e05cc00780070ca219544e189d50212049c009839d13a2163c15983e30e9e077c22e822b02be3cfa01fc0c900660d441ab810d236e05cc00780072a720d0c3688651009600fc4d9404b833e46f40e381090b2a083c79f403386ae0d54066835706aa244c1aa835701920d4408683430da200cc490804b122a241c48e808109ce02f2025c35506ae03241a8810d06861b4401983cf124100ce0cf8007006e1a54214808102a2012c48a812b0392244c27a8507006503261ab8035819200d407640c986860322066c507122503264bb80c9030625f2064c979019a195c4b7813509ce25dc2e6820b01ae20a43a0822712d900d606680c9006a036206bc657037225ba056c00702223ffa03bc19f00ed0286293920e81330d5c075408381d60d5c4da407182221ac202ccf3b02fe3b5a00bc10f0301000e001809c802b1c5c25e400390da029c04880950006021a003c00700b2005c03880ff006e001c02c801700e200540ac4071831204ca00bc017000e13942708c1c802b016400b8007006e01c400a84e506ae02b200ac03700b2071c79b800700b200dc0e386a722da0c8400a81b51e1101c60e380810232259202cc66d09d1005e02c8357000e19b401b81c70102005c29081cf0d4e3cf200bc1c7002e020202cc0070cda016407684e909ca00dc31280810a4204ac75f80991e6501660038111086a037402c81c71e7a148405b80a680b30e1c8b68030800f19ac336800701d603ec0508319038600dc07c836b038e071491180d700e219448b6805901061a9c2c28f3e81af19b4003835301ad070e3368007038600c406b41c3864219b400380fb01d60c640e580f8800f19b400381c306a2074450141c38312001c190866d03ca070c0e5c36b038e071678886a71e09070e336800703ca0c844ae80310377071c0888f10800f06ec335866d0c6251f410c8357038645b400386a70e9e26c40e3854c83870d5c1aa866d122906ee33680fb06ae2572093c0b506a2043409386d1043a04a41aa89210ca2270c4ea89d112d2204432e83190c3d06e632385230a0e0a8a001c2010bf6000a089c73b22d90016836800481bb044c06e41a581160b4404b40df86ae0d0406f400f85aa003a02ec05d01b50016002823e829700140a5404d800a01320ccc00504050656002825a832700140e24191800a086a0c7c00503310616002940a830700142d84115800a04520bdc005068d05e60028be28177001405d4167800a2ce20b0c0052825056e00284d682b300142074157800a0b7a0a7c0050c4d053600282648293001446a4147800a20f209dc0052a29026e002809a826b001441a4131800a1ef2096c005276904a60028592824f00140934101800a0402091c005295904860028e72823f00149b64113800a2c42088c0050d7d042600286ba81f7001461540f9800a299a07ac00516d503ce0028a4e81e300144fc40ef800a287a076c00513a503ae0028d1e81cf001453d40df800a320206dc005123d0366002896681af00144db40cd800a25ea064c0051355030e00289ce818300145ef40bf800a296a05cc00514fd02d600289d68167001451840af800a29ca056c005188902ae0028b7e814f001453b40a3800a2e0a050c0051a2d02760028d1a812f00146204095800a33aa048c00516f5023e0028d42811b001458a408b800a3262043c0051a6901ee0028a0880f3001428d4075800a28fa039c005152501c60028afa80d700144f44069800a17aa032c00514d501660028d10801312ec0044055832206340c4805900aa067c0a8807b0cda4c9403388030d6501560c881890c56015402c91b1031a46e421588311e35015602c8189031a01547f9815080ab01940c881890c5606348dc842b00a901960c881890c5606348dc842b00ca0cdc9f691ab264a45c2032c191031201a4032860b01ea0332032c6b30cda0192034d32500cb14843a0405983220624315818d237210ac002810d015e096c90380da80ab0624032400d9f92035c7274009801200341d4404b800a) (ReplayFast.packedGroup 6 0x460c74b8e01001a0e3413e864d205e19141ff81f10922004c34e800b1c6900660888018803f41b400cc537002200149aa8f2e802f02dc02f4011802e007c0208011003213a200fc0550d790066424936f0de5005e088881a8023044402c400d91220472002c079001a11d4088801710fe468c36e887f09d204040b78499000a00cc018801103b6105c2228536802321fc274810102de00cc01880110932106426482790746008c2f4844b05ea0f0c38240178222003420c8475002e13d443f8019138a007c03b8025260e0082012c02d110a20e2010c02d0066020403f808527ed00360218109008a1df48608033038e00c40c48475001a06ac0d881af01360084089801c80431284130802304d6051401b82b9004d00360108033038e00c417080450efa43040c4841908ea13ec01185e9004a078c0f08029230a112c2408103001a14d47638e81033a3ee4241400d88ea3ec4761800d1cfe3edc01c83f10df60e6c928801304da3d32014d04522b600dc013c2bb04b900960e384fb00461df4961802501c2120401f4025813600cc01884190382027c0a9802520a201840174021838e10642388029004e008410a40518a3a148c246403f807e026a024c8bd0875011620c925d0066071c961877d0f2206ac01881a7008a00d690e87188067000c0198049016a01740078034806f00dc0aa8eb709723f0a026d37b0e31010e0c18002807f18bc09c8114803f0454007801e802f00fc2808499094607240e3802d0316005c01a403f807e071c20f85bd0b6e00b4026818b0c56200404481c9239e008a01fc03f020e026a01fc101028100ae35e82bb0e0e004a007c205001e0c8401581ba801f044402880030086004c127904d236e003c1c18053005a18ac415803f00ad010e16a824f209a46dc10e804302e2015e016882b243e1bbc21e400f800e0e4c159800e80ab001c274866d1fca12640eb81148093001c01a401b8006060c03783210222006c0c4801d2a7219341c6401b805a0e3c41584bd05aa006c0b18048809b06340de802c8093042440d403f80da43da01ec40d01ca006c248401d806600b400e83830045007600e8007004500de1e388d722060552016c033000600b403280ef009a091c073402d83220584328816d00f500ae0198178801f00cc0078037015603d4051851f09ca0424a94400f8f9e00f2003c435001e02b40038fd3006e4f84015935b24ae01240018293168600b487b8618801f00dc0074007806e001c007c0490276073c01583850092000c2448b430222071c7974007807e02b41c280490056000c5a18489070e071c3a7800700f205cc0ba8443014a490c007812e809310d40198003009218e401f86a9016d0126015874f06a601ca01fc007024500ae0888037007e012413e8697005613a400386af00aa071c25e867910fd0156276882100a90126427910d04fa001c34b94b3296a52540b9832f104213dc0e3868d00560d2441584cb254e224443f402f83d62062012c4f500ad007e0a68194802305c408040038066000c01780108007009400184990092025400f850108321cbc0a48a70803f0594012808f009202542fe801f014e21b47f387d90e060dfc0d181a1015204940848055838e20aa024c0490122009404780031536056c80385031fe6059400f80a710da0dfc7f387d90e06068c054825308ea0282024c0031fe6059400f80a7004a023c54d80870cbe474c3ec87030fae1e241c0815b200e140c43681d9078e068c05482b908ea483a012c0c3004a0d3c060402580061264061866d08520d04045401f818600c400f808f0092059c367401f800612640cf801f006e19b4a3b842f0d22022c0d2810b0122047c0b2816f05ae43443998789004a180c2eb40258122025c0018087089208040ec8f57078e53e200fc0c30022000c01294770122092400f80950c0219b4195803104e6059404b811f0ef61ccc82c8789025a021c10081d908b60a32012c01106560092001c097030a000c0538055006e023a02ac1850006029c0248031018501260b886972a72514400e402582961b3a001c18503120124047809d0256000c1c2802503120dac46c4025820a13b48f74003813a0624290812b004a01540014025813a04ac024808f004a0624290805580e23912012c6030122001c04e81890a42025409f80b11c46033c356802503d90126367809d0a5a04ac0c4811101a500be1a080c2805b1a5c015c03300990066836887e802f18ac21591b90c561cd400c802b002e06340718887026100ae01580e3052e4c3c063806d2855006e21f801a805718ac00c873500fa0014371802f031e072401187950f1e09c403c82ed0b8608bc1c884b90092037a00cc07d0c56021407e817709ee13d4015844f0ae605740ab825508c60eb421f8019005a0ccc021829d031e014c0ee81ef00d100ae04280fd02ee41b439a802f0c5600ac074806700a605640c7819b275a0152033d06d10fe021407e8177214a01d435e402b80fa021407e81770056031c033811b047a001c1c9402b8e6a021407e817720da10d4015407d8e6a18ac020c1110a8d00be39a91b90c5637ac31591b910b6338c8dc862b10b6061c749906d1d22021407e802f02ee3a5406580af01ca113c2b9815d02ae088c12a864908a2010474688a11d1610fc1f6836f00fa)) (q (ReplayFast.packedGroup 4 0x3c1c68015035e1df4a4481890012004c0944015a77a001a004c6bd1fa23b1c7288fd901aa1ffc004813d1f89004e28f85230f56016a008c6bd00260014a448001001e008c0088143002a0e6c0814015a4be43bc07082748023001435e925d1265003e0038189001e00740e74001800e00c40cf80050352004400782d5002a49b449881e900023e640154015800e0044007800503561af449994892586040c64281688023002c0038005035206ac0d3803103121af4a44893100464b0c92f90ef04ea018c06881430422228a005c007000a069c01886bd017604a40ea80df243a0132003c1c7000b002c00280070d7a003c0168675008d002e102800582220044002800b002201e4220849c801b139c0a3808280170044088800b005a3cf4290800526aa207c006882b009615cc111803d003644b404c400d8222002c0088005001a43dc0359121112210fc01d4005800a3cba006c02d089e00541db90f709da0e5488688908017044400581b7001a3c740c18142801b002c0889105018a007c0d9811110fe079c26a803700b6014479e400b8222007c006800b1e6d0036088801f10fe00640b581150dde4ac478e9495001a08d426884b10285002e0088111003e21fc00c935509ee05ac0059105002d002e008887f02ae04540c481bf003a) (ReplayFast.packedGroup 2 0x66000c0c1800500020024003800d02e2106c005400d800e001400481a7000200c40279353006900260078001000e00c40cf86bd000a1cbc27e879100f21404220841b0c5e188443283c50b56147c041800d0091000600080070062001400481f920a10026002925d000e001400881b10002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29227 : (runProg 6 (evenMask 217) (s29227,get4 s29227 0) p29227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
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
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h48 h64 h78 h91 h96 h106 h109 h111 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s29227 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4062 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,Z4941,Z935,Z935⟩,⟨(R u68 Z1853 68),(R Z5448 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2822 53),(R (R Z6792 u16 16) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4388,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R Z5058 u91 91),Z1135,Z1135⟩,⟨(R u48 Z2047 48),Z5557,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7171 u64 64) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4748 u78 78) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,(R Z5179 u120 120),Z1346,Z1346⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z5780 u106 106) u124 124),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3460,(R Z7432 u16 16),Z3460,Z3460⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4839 u78 78) u106 106),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1573,(R Z5311 u124 124),Z1573,Z1573⟩,⟨Z2666,(R Z6322 u16 16),Z2666,Z2666⟩,⟨Z3782,(R (R Z7686 u64 64) u111 111),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R Z4965 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),(R (R Z5472 u91 91) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2928 57),Z6913,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4538 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1176,(R Z5085 u124 124),Z1176,Z1176⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5586,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z3236 u64 64),Z7233,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4767 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5213 u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2408 48),(R Z5815 u124 124),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3550,(R Z7463 u16 16),Z3550,Z3550⟩⟩,⟨⟨(R Z728 u16 16),(R (R Z4859 u78 78) u106 106),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u1 Z1663 1),(R Z5336 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),Z6442,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3830,(R (R Z7731 u64 64) u111 111),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4244 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z5001,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1965,(R (R Z5504 u91 91) u120 120),Z1965,Z1965⟩,⟨(R u57 Z2949 57),(R Z6991 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z322,(R Z4606 u120 120),Z322,Z322⟩,⟨Z1211,Z5109,Z1211,Z1211⟩,⟨Z2210,Z5678,Z2210,Z2210⟩,⟨Z3317,Z7285,Z3317,Z3317⟩⟩,⟨⟨(R Z545 u91 91),(R Z4787 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5234,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R Z5870 u120 120) u124 124),(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,⟨Z3639,Z7501,Z3639,Z3639⟩⟩,⟨⟨(R Z757 u111 111),(R Z4892 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1762 u106 106),(R Z5376 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2747 117),Z6610,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3873,(R Z7824 u111 111),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4328 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u30 Z1081 30),Z5024,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2003,Z5536,Z2003,Z2003⟩,⟨(R u57 Z3011 57),(R Z7073 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4720 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R Z5144 u120 120),Z1288,Z1288⟩,⟨(R u48 Z2243 48),Z5741,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3375,(R Z7391 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4808 u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1554 32),(R (R Z5274 u106 106) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2609,(R Z6174 u16 16),Z2609,Z2609⟩,⟨Z3713,Z7634,Z3713,Z3713⟩⟩,⟨⟨Z882,Z4912,Z882,Z882⟩,⟨Z1815,(R Z5414 u120 120),Z1815,Z1815⟩,⟨(R u117 Z2785 117),(R Z6702 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4084 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,Z4950,Z942,Z942⟩,⟨(R u68 Z1860 68),(R Z5453 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2846 117),(R Z6828 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4407 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1153,Z5064,Z1153,Z1153⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5574 u124 124),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3196,(R Z7193 u16 16),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z430 65),(R Z4752 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5183 u120 120),Z1358,Z1358⟩,⟨(R u48 Z2361 48),(R (R Z5786 u106 106) u124 124),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3491,(R Z7439 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z705,(R (R Z4845 u78 78) u120 120),Z705,Z705⟩,⟨Z1599,(R Z5318 u91 91),Z1599,Z1599⟩,⟨Z2671,(R Z6334 u16 16),Z2671,Z2671⟩,⟨Z3789,Z7703,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4166,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z4973,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,(R (R Z5478 u91 91) u124 124),Z1937,Z1937⟩,⟨(R u121 Z2933 121),(R Z6935 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z281,Z4548,Z281,Z281⟩,⟨Z1180,(R Z5090 u91 91),Z1180,Z1180⟩,⟨Z2154,Z5661,Z2154,Z2154⟩,⟨Z3246,(R Z7245 u111 111),Z3246,Z3246⟩⟩,⟨⟨Z509,(R Z4772 u78 78),Z509,Z509⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5219 u91 91) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2418,(R Z5858 u120 120),Z2418,Z2418⟩,⟨Z3579,(R Z7474 u16 16),Z3579,Z3579⟩⟩,⟨⟨Z733,(R (R (R Z4865 u78 78) u106 106) u124 124),Z733,Z733⟩,⟨(R u65 Z1700 65),Z5352,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),Z6469,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3835,Z7782,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4274 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),Z5007,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1971,(R Z5508 u91 91),Z1971,Z1971⟩,⟨(R u57 Z2953 57),Z7025,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z329,Z4616,Z329,Z329⟩,⟨(R (R Z1233 u96 96) u120 120),Z5113,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2223,(R (R Z5702 u120 120) u124 124),Z2223,Z2223⟩,⟨Z3335,(R Z7295 u16 16),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z555 4),(R Z4793 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1509 30),(R Z5254 u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5998,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3651,(R Z7556 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4896 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1782,(R Z5381 u106 106),Z1782,Z1782⟩,⟨Z2753,(R Z6626 u64 64),Z2753,Z2753⟩,⟨Z3877,(R Z7836 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4350 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u30 Z1093 30),(R Z5043 u120 120),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2024 u111 111),Z5540,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3015 57),(R (R Z7079 u16 16) u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4733 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 Z1305 30),(R Z5151 u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R Z5747 u120 120) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3385,(R (R Z7410 u16 16) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z637,(R (R Z4812 u78 78) u91 91),Z637,Z637⟩,⟨(R u32 Z1558 32),(R Z5282 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2623,Z6213,Z2623,Z2623⟩,⟨Z3722,Z7641,Z3722,Z3722⟩⟩,⟨⟨Z890,Z4919,Z890,Z890⟩,⟨(R u4 Z1822 4),(R Z5419 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2789 117),Z6737,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4110 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),(R Z4955 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1871,(R (R Z5460 u91 91) u120 120),Z1871,Z1871⟩,⟨(R Z2880 u64 64),(R Z6855 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z228,Z4418,Z228,Z228⟩,⟨Z1157,(R Z5070 u124 124),Z1157,Z1157⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5578 u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R Z3207 u94 94) u125 125),(R Z7197 u16 16),(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩,⟨⟨Z453,(R Z4757 u78 78),Z453,Z453⟩,⟨Z1394,(R Z5188 u120 120),Z1394,Z1394⟩,⟨Z2365,Z5805,Z2365,Z2365⟩,⟨Z3500,(R (R Z7443 u16 16) u64 64),Z3500,Z3500⟩⟩,⟨⟨Z719,(R (R Z4849 u78 78) u106 106),Z719,Z719⟩,⟨(R Z1603 u96 96),(R Z5325 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2680,Z6358,Z2680,Z2680⟩,⟨Z3803,(R Z7711 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4182,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z4977,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1948,(R (R Z5495 u91 91) u120 120),Z1948,Z1948⟩,⟨(R u121 Z2938 121),(R Z6942 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z301,(R Z4566 u106 106),Z301,Z301⟩,⟨Z1186,(R (R Z5098 u91 91) u120 120),Z1186,Z1186⟩,⟨Z2161,(R (R Z5668 u106 106) u120 120),Z2161,Z2161⟩,⟨(R (R Z3261 u111 111) u125 125),Z7267,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z517,(R Z4778 u78 78),Z517,Z517⟩,⟨Z1487,Z5224,Z1487,Z1487⟩,⟨(R u48 Z2455 48),Z5862,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3593,(R Z7479 u16 16),Z3593,Z3593⟩⟩,⟨⟨Z739,(R Z4871 u78 78),Z739,Z739⟩,⟨Z1717,(R Z5360 u124 124),Z1717,Z1717⟩,⟨(R u53 Z2736 53),Z6502,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3859,(R Z7790 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4300 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z5011,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1977,Z5526,Z1977,Z1977⟩,⟨(R u121 Z2979 121),(R (R Z7035 u64 64) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z334,(R Z4696 u120 120),Z334,Z334⟩,⟨(R u57 Z1248 57),Z5129,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,(R Z5706 u124 124),Z2235,Z2235⟩,⟨Z3351,(R Z7302 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z574 68),(R Z4797 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5259,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6066,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3675,(R Z7577 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4900 u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1793,Z5403,Z1793,Z1793⟩,⟨(R u53 Z2757 53),Z6646,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3881,(R (R Z7841 u64 64) u111 111),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4362 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1123 u94 94),(R Z5048 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2028 u111 111),(R (R Z5547 u106 106) u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3072,Z7120,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z379 68),(R Z4737 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1329,(R Z5155 u106 106),Z1329,Z1329⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5751 u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3413,(R Z7421 u16 16),Z3413,Z3413⟩⟩,⟨⟨(R u109 Z641 109),(R Z4817 u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 Z1562 32),(R Z5300 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2646,(R Z6234 u16 16),Z2646,Z2646⟩,⟨Z3760,(R Z7666 u64 64),Z3760,Z3760⟩⟩,⟨⟨Z901,Z4926,Z901,Z901⟩,⟨(R u4 Z1831 4),(R Z5425 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2808 53),(R Z6764 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4122,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R Z4961 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5464 u91 91) u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R Z2885 u64 64),(R (R Z6882 u64 64) u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z250,(R Z4502 u124 124),Z250,Z250⟩,⟨Z1164,Z5076,Z1164,Z1164⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5582 u120 120),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z3232 u64 64),Z7211,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z464,(R Z4763 u78 78),Z464,Z464⟩,⟨(R u32 Z1401 32),(R Z5204 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u109 Z2382 109),(R (R Z5811 u120 120) u124 124),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3536,(R Z7457 u16 16),Z3536,Z3536⟩⟩,⟨⟨Z723,(R (R Z4855 u78 78) u120 120),Z723,Z723⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5330 u106 106),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R Z2715 u120 120),Z6402,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3826,Z7723,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4211,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),Z4993,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1959,(R (R Z5499 u91 91) u120 120),Z1959,Z1959⟩,⟨(R (R u121 Z2945 121) u125 125),Z6966,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z306,(R Z4582 u106 106),Z306,Z306⟩,⟨(R u32 Z1200 32),Z5103,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2196,Z5674,Z2196,Z2196⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7279,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4782 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5230,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z5866 u124 124),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3616,(R (R Z7483 u16 16) u111 111),Z3616,Z3616⟩⟩,⟨⟨Z748,(R Z4875 u78 78),Z748,Z748⟩,⟨Z1741,(R Z5369 u120 120),Z1741,Z1741⟩,⟨(R u117 Z2741 117),(R Z6530 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3863,(R (R Z7816 u64 64) u111 111),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4312,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z5018 u106 106) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,Z5530,Z1986,Z1986⟩,⟨(R u57 Z3001 57),Z7049,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4712 u120 120) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),Z5136,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,Z5719,Z2239,Z2239⟩,⟨Z3357,(R Z7342 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4802 u78 78) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u30 Z1518 30),Z5266,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2582,Z6126,Z2582,Z2582⟩,⟨Z3684,(R Z7604 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u65 Z851 65),Z4904,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R Z5408 u120 120),Z1805,Z1805⟩,⟨(R u53 Z2761 53),Z6673,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3885,(R (R Z7847 u64 64) u111 111),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4380,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1127 u94 94),(R Z5053 u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2033,Z5553,Z2033,Z2033⟩,⟨(R Z3077 u64 64),Z7139,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4742 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1337 u94 94),(R Z5162 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z5760 u106 106),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3425,(R Z7428 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z657,(R (R Z4823 u78 78) u124 124),Z657,Z657⟩,⟨Z1568,(R (R Z5307 u120 120) u124 124),Z1568,Z1568⟩,⟨Z2660,(R Z6302 u16 16),Z2660,Z2660⟩,⟨Z3775,(R Z7679 u111 111),Z3775,Z3775⟩⟩,⟨⟨Z914,Z4935,Z914,Z914⟩,⟨(R u4 Z1837 4),(R Z5429 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2818 53),(R Z6787 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4066,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z938,Z4943,Z938,Z938⟩,⟨(R u68 Z1854 68),(R Z5449 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2843 117),(R Z6805 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4398,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,Z5059,Z1137,Z1137⟩,⟨(R u48 Z2050 48),Z5558,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3158,(R Z7173 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z424 65),(R Z4749 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,(R Z5180 u124 124),Z1347,Z1347⟩,⟨Z2348,(R (R (R Z5783 u106 106) u120 120) u124 124),Z2348,Z2348⟩,⟨Z3465,(R (R Z7433 u16 16) u64 64),Z3465,Z3465⟩⟩,⟨⟨Z670,(R Z4840 u78 78),Z670,Z670⟩,⟨Z1593,Z5312,Z1593,Z1593⟩,⟨Z2667,(R Z6326 u16 16),Z2667,Z2667⟩,⟨Z3784,(R Z7687 u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4144,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z4968,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5475 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2929 57),(R Z6914 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4540 u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1177,Z5086,Z1177,Z1177⟩,⟨Z2147,(R Z5653 u106 106),Z2147,Z2147⟩,⟨Z3237,Z7234,Z3237,Z3237⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4768 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5216 u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2409 48),Z5816,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3572,(R (R Z7467 u16 16) u64 64),Z3572,Z3572⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z4862 u78 78) u106 106),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R u65 Z1689 65),(R Z5337 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),(R Z6446 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3831,(R Z7732 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4246,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5002 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1966,(R (R Z5505 u91 91) u120 120),Z1966,Z1966⟩,⟨(R u57 Z2950 57),(R Z7008 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z323,(R Z4608 u120 120),Z323,Z323⟩,⟨(R Z1229 u96 96),Z5110,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2212,Z5679,Z2212,Z2212⟩,⟨Z3319,(R Z7286 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z546,(R Z4788 u78 78),Z546,Z546⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5247,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5871 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3642,Z7503,Z3642,Z3642⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4893 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1763 u106 106),(R (R Z5378 u106 106) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2748 117),Z6614,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3874,(R Z7826 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4330 u91 91) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u30 Z1087 30),(R Z5025 u120 120),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2007,Z5537,Z2007,Z2007⟩,⟨(R u57 Z3012 57),(R Z7076 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4722 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u30 Z1299 30),(R Z5145 u124 124),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2245,(R Z5743 u120 120),Z2245,Z2245⟩,⟨Z3376,(R (R Z7396 u64 64) u111 111),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1555 32),(R Z5275 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2610,Z6198,Z2610,Z2610⟩,⟨Z3716,Z7635,Z3716,Z3716⟩⟩,⟨⟨Z885,Z4915,Z885,Z885⟩,⟨Z1816,(R Z5415 u124 124),Z1816,Z1816⟩,⟨(R u117 Z2786 117),(R Z6710 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4088,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z944,Z4951,Z944,Z944⟩,⟨(R u68 Z1862 68),(R Z5455 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),Z6831,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4408 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1154,Z5067,Z1154,Z1154⟩,⟨(R Z2078 u112 112),Z5575,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3198,(R Z7194 u16 16),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4753 u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R Z5184 u124 124),Z1363,Z1363⟩,⟨(R u48 Z2362 48),(R (R Z5787 u106 106) u124 124),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3493,(R Z7440 u16 16),Z3493,Z3493⟩⟩,⟨⟨Z716,(R (R Z4846 u78 78) u124 124),Z716,Z716⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5321 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2674,(R (R Z6338 u16 16) u111 111),Z2674,Z2674⟩,⟨Z3791,(R Z7704 u64 64),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4168,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4974,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1942,(R Z5479 u91 91),Z1942,Z1942⟩,⟨(R u121 Z2934 121),(R Z6937 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z289,Z4552,Z289,Z289⟩,⟨Z1181,(R Z5091 u91 91),Z1181,Z1181⟩,⟨Z2156,(R Z5663 u106 106),Z2156,Z2156⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7247 u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z512,(R Z4773 u78 78),Z512,Z512⟩,⟨Z1447,(R Z5220 u91 91),Z1447,Z1447⟩,⟨Z2419,(R Z5859 u120 120),Z2419,Z2419⟩,⟨Z3581,(R Z7475 u16 16),Z3581,Z3581⟩⟩,⟨⟨Z734,(R (R Z4866 u78 78) u106 106),Z734,Z734⟩,⟨(R u65 Z1703 65),(R Z5353 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),(R Z6481 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3840,(R Z7784 u111 111),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4280,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5008 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1973,Z5521,Z1973,Z1973⟩,⟨(R u57 Z2954 57),(R Z7026 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z330,Z4620,Z330,Z330⟩,⟨(R (R Z1234 u96 96) u120 120),Z5114,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2224,(R Z5703 u120 120),Z2224,Z2224⟩,⟨Z3337,(R Z7296 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z560 4),(R Z4794 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1510 30),(R Z5255 u124 124),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6009,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3671,Z7559,Z3671,Z3671⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4897 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1787,(R Z5387 u124 124),Z1787,Z1787⟩,⟨(R u53 Z2754 53),Z6630,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3878,(R Z7837 u111 111),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4354 u91 91) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1105,Z5045,Z1105,Z1105⟩,⟨(R Z2025 u111 111),Z5541,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z3036 121),(R (R Z7081 u16 16) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4734 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R Z5152 u106 106),Z1316,Z1316⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5748 u120 120),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3386,(R Z7412 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u109 Z638 109),(R Z4814 u78 78),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u32 Z1559 32),Z5283,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2634,Z6214,Z2634,Z2634⟩,⟨Z3756,(R Z7642 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z895,Z4920,Z895,Z895⟩,⟨(R u4 Z1825 4),(R Z5420 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2805 u120 120),(R Z6749 u16 16),(R Z2805 u120 120),(R Z2805 u120 120)⟩,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R (R Z4956 u91 91) u106 106),Z966,Z966⟩,⟨(R u53 Z1874 53),(R (R Z5461 u91 91) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2881 u64 64),(R Z6873 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z243,Z4420,Z243,Z243⟩,⟨Z1160,Z5071,Z1160,Z1160⟩,⟨Z2083,Z5579,Z2083,Z2083⟩,⟨(R (R Z3208 u94 94) u125 125),(R Z7198 u16 16),(R (R Z3208 u94 94) u125 125),(R (R Z3208 u94 94) u125 125)⟩⟩,⟨⟨Z459,(R (R Z4758 u78 78) u106 106),Z459,Z459⟩,⟨(R u32 Z1395 32),(R Z5189 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2366,(R Z5807 u120 120),Z2366,Z2366⟩,⟨Z3501,(R Z7454 u16 16),Z3501,Z3501⟩⟩,⟨⟨Z720,(R Z4850 u78 78),Z720,Z720⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5326 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2695,Z6370,Z2695,Z2695⟩,⟨Z3806,(R Z7720 u111 111),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4190,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z4978,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1949,(R (R Z5496 u91 91) u124 124),Z1949,Z1949⟩,⟨(R u121 Z2942 121),(R (R Z6943 u16 16) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z302,(R (R Z4574 u106 106) u120 120),Z302,Z302⟩,⟨(R u32 Z1191 32),(R (R Z5099 u91 91) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2162,(R (R Z5669 u106 106) u124 124),Z2162,Z2162⟩,⟨(R (R Z3263 u111 111) u125 125),Z7268,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z519,(R Z4779 u78 78),Z519,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5225 u106 106),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u48 Z2456 48),(R (R Z5863 u120 120) u124 124),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3594,(R (R Z7480 u16 16) u111 111),Z3594,Z3594⟩⟩,⟨⟨Z742,(R (R Z4872 u78 78) u120 120),Z742,Z742⟩,⟨Z1723,Z5362,Z1723,Z1723⟩,⟨(R u117 Z2737 117),Z6513,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3860,(R (R Z7795 u64 64) u111 111),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4302 u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R Z5012 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1981,Z5527,Z1981,Z1981⟩,⟨(R u121 Z2981 121),(R Z7036 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4706,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1250 57),Z5132,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2236 u111 111),(R Z5708 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3352,(R Z7303 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z577 68),(R Z4798 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1514 30) 32),Z5263,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2560,Z6070,Z2560,Z2560⟩,⟨Z3677,Z7579,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4901 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,(R Z5404 u120 120),Z1796,Z1796⟩,⟨(R u53 Z2758 53),(R Z6650 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3882,(R Z7842 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4366 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1124 u94 94),Z5049,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2029 u111 111),(R (R Z5548 u106 106) u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3073 u64 64),Z7123,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z387,(R Z4739 u78 78),Z387,Z387⟩,⟨Z1330,(R Z5156 u106 106),Z1330,Z1330⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z5752,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3417,(R (R Z7422 u16 16) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u109 Z644 109),(R Z4820 u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1563 32),Z5301,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2649,Z6262,Z2649,Z2649⟩,⟨Z3761,(R Z7672 u64 64),Z3761,Z3761⟩⟩,⟨⟨Z908,(R Z4927 u106 106),Z908,Z908⟩,⟨(R u4 Z1833 4),(R Z5426 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2809 53),(R Z6781 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4126,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z4962 u91 91) u120 120),Z970,Z970⟩,⟨(R u117 Z1907 117),(R (R (R Z5469 u91 91) u106 106) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2914 57),(R Z6886 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z251,Z4506,Z251,Z251⟩,⟨Z1169,Z5077,Z1169,Z1169⟩,⟨(R u121 Z2123 121),(R Z5583 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3233 u64 64),Z7222,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4764 u78 78) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1407 32),(R Z5205 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z5812 u120 120),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3539,(R (R Z7458 u16 16) u111 111),Z3539,Z3539⟩⟩,⟨⟨Z724,(R (R Z4856 u78 78) u124 124),Z724,Z724⟩,⟨(R u32 Z1611 32),Z5331,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2716 u124 124),Z6406,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3827,(R Z7724 u111 111),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4220,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4998 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1961,(R (R Z5500 u91 91) u124 124),Z1961,Z1961⟩,⟨Z2946,(R Z6970 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z315,(R Z4584 u106 106),Z315,Z315⟩,⟨(R u32 Z1202 32),Z5104,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2198,Z5675,Z2198,Z2198⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7280 u111 111),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z541,(R Z4783 u78 78),Z541,Z541⟩,⟨(R Z1499 u125 125),(R Z5231 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),(R Z5867 u124 124),(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,⟨Z3617,(R (R Z7485 u16 16) u64 64),Z3617,Z3617⟩⟩,⟨⟨(R Z753 u111 111),(R Z4889 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1744,(R Z5370 u124 124),Z1744,Z1744⟩,⟨(R u117 Z2742 117),Z6570,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3864,(R Z7820 u111 111),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4314 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z5019 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z5531,Z1995,Z1995⟩,⟨(R u57 Z3002 57),(R Z7053 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4714 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),Z5137,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2240 u111 111),Z5720,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3359,(R Z7352 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u30 Z1519 30),(R Z5268 u106 106),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2585,Z6138,Z2585,Z2585⟩,⟨Z3708,(R Z7622 u64 64),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z854 65),(R Z4906 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,(R Z5409 u124 124),Z1808,Z1808⟩,⟨(R u53 Z2762 53),(R Z6678 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R Z3976 u78 78),(R Z7848 u64 64),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4382 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1128 u94 94),(R Z5054 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u48 Z2038 48),Z5554,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3078 u64 64),Z7163,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4745 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,Z5163,Z1338,Z1338⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z5776 u106 106) u124 124),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3427,(R Z7429 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R u30 Z658 30),(R Z4824 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1570,(R Z5308 u120 120),Z1570,Z1570⟩,⟨Z2661,(R Z6306 u16 16),Z2661,Z2661⟩,⟨Z3776,Z7680,Z3776,Z3776⟩⟩,⟨⟨Z915,(R Z4937 u91 91),Z915,Z915⟩,⟨(R u4 Z1838 4),(R Z5430 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),(R Z6788 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R Z4040 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4080,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z4948 u120 120),Z940,Z940⟩,⟨(R u68 Z1857 68),(R (R Z5450 u91 91) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2844 117),Z6820,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4405 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,Z5061,Z1146,Z1146⟩,⟨Z2057,Z5572,Z2057,Z2057⟩,⟨(R Z3179 u64 64),(R Z7190 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4750 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,Z5181,Z1349,Z1349⟩,⟨(R u48 Z2359 48),(R (R Z5784 u106 106) u120 120),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3488,(R Z7435 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u30 Z671 30),(R Z4843 u78 78),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨Z1594,(R Z5316 u91 91),Z1594,Z1594⟩,⟨Z2668,(R Z6329 u16 16),Z2668,Z2668⟩,⟨Z3786,Z7699,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4150 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z4969 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5476 u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u121 Z2930 121),(R Z6917 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4542 u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1178,Z5087,Z1178,Z1178⟩,⟨Z2149,Z5654,Z2149,Z2149⟩,⟨Z3242,(R Z7237 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z493,(R (R Z4769 u78 78) u91 91),Z493,Z493⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5217 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u48 Z2410 48),Z5855,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3575,(R (R Z7471 u16 16) u111 111),Z3575,Z3575⟩⟩,⟨⟨Z731,(R (R Z4863 u78 78) u106 106),Z731,Z731⟩,⟨(R u65 Z1694 65),Z5338,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2725 53),Z6458,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3832,Z7770,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4252,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z5003,Z1023,Z1023⟩,⟨Z1968,(R (R Z5506 u91 91) u124 124),Z1968,Z1968⟩,⟨(R u57 Z2951 57),(R Z7019 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z327,(R Z4610 u124 124),Z327,Z327⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5111 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2215,(R Z5698 u120 120),Z2215,Z2215⟩,⟨Z3331,Z7288,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4789 u78 78) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u30 Z1506 30),(R Z5248 u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5872 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3644,Z7510,Z3644,Z3644⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4894 u78 78) u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1764 u106 106),(R (R Z5379 u106 106) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2751 117),(R Z6618 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3875,(R (R Z7831 u64 64) u111 111),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4334 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1088,(R Z5026 u124 124),Z1088,Z1088⟩,⟨Z2010,(R Z5538 u120 120),Z2010,Z2010⟩,⟨(R u57 Z3013 57),(R Z7077 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4726 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u30 Z1300 30),Z5147,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u48 Z2248 48),(R Z5744 u124 124),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3382,(R Z7400 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R (R Z4810 u78 78) u91 91) u124 124),Z599,Z599⟩,⟨(R u32 Z1556 32),Z5280,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2611,Z6202,Z2611,Z2611⟩,⟨Z3719,Z7638,Z3719,Z3719⟩⟩,⟨⟨Z887,(R Z4917 u120 120),Z887,Z887⟩,⟨Z1817,(R Z5416 u124 124),Z1817,Z1817⟩,⟨(R u117 Z2787 117),(R Z6716 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4106 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,(R Z4952 u91 91),Z947,Z947⟩,⟨(R u68 Z1863 68),(R Z5458 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2848 117),(R Z6838 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4410 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,Z5068,Z1155,Z1155⟩,⟨(R (R Z2080 u112 112) u120 120),Z5576,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3205 u125 125),(R Z7195 u16 16),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z440,(R Z4754 u78 78),Z440,Z440⟩,⟨Z1364,Z5186,Z1364,Z1364⟩,⟨(R u48 Z2363 48),(R Z5788 u106 106),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3495,(R (R Z7441 u16 16) u111 111),Z3495,Z3495⟩⟩,⟨⟨Z717,(R Z4847 u78 78),Z717,Z717⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5323 u91 91) u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2675,(R Z6342 u16 16),Z2675,Z2675⟩,⟨Z3792,Z7707,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4174 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4975 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1945,(R Z5480 u91 91),Z1945,Z1945⟩,⟨(R u121 Z2936 121),(R Z6940 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z291,(R Z4554 u106 106),Z291,Z291⟩,⟨Z1182,(R Z5096 u91 91),Z1182,Z1182⟩,⟨Z2157,(R Z5666 u106 106),Z2157,Z2157⟩,⟨(R Z3259 u125 125),Z7260,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z514,(R (R Z4774 u78 78) u106 106),Z514,Z514⟩,⟨Z1473,(R Z5221 u91 91),Z1473,Z1473⟩,⟨Z2420,(R Z5860 u124 124),Z2420,Z2420⟩,⟨Z3585,(R (R Z7476 u16 16) u111 111),Z3585,Z3585⟩⟩,⟨⟨Z736,(R (R Z4867 u78 78) u106 106),Z736,Z736⟩,⟨Z1706,Z5354,Z1706,Z1706⟩,⟨(R u53 Z2732 53),Z6486,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3854,(R Z7786 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4290,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5009 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1974,(R Z5522 u106 106),Z1974,Z1974⟩,⟨(R u57 Z2956 57),(R Z7028 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z332,(R Z4678 u120 120),Z332,Z332⟩,⟨Z1235,Z5127,Z1235,Z1235⟩,⟨Z2225,(R Z5704 u120 120),Z2225,Z2225⟩,⟨Z3339,(R Z7298 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4795 u78 78) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5257,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6022,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3672,(R Z7560 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z4898 u78 78) u120 120) u124 124),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1789,Z5388,Z1789,Z1789⟩,⟨(R u53 Z2755 53),Z6634,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3879,(R Z7839 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4356 u91 91) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,Z5046,Z1114,Z1114⟩,⟨Z2026,(R Z5542 u106 106),Z2026,Z2026⟩,⟨(R u121 Z3037 121),Z7107,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4735 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1322,(R (R Z5153 u106 106) u120 120),Z1322,Z1322⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z5749 u120 120),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3390,(R Z7414 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z639,(R Z4815 u78 78),Z639,Z639⟩,⟨(R u32 Z1560 32),Z5298,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2635,(R Z6222 u111 111),Z2635,Z2635⟩,⟨Z3758,Z7655,Z3758,Z3758⟩⟩,⟨⟨Z897,(R Z4922 u91 91),Z897,Z897⟩,⟨(R u4 Z1827 4),(R (R Z5421 u91 91) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,Z6759,Z2806,Z2806⟩,(R Z4006 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4118,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R Z4957 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1900 117),(R Z5462 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2883 u64 64),Z6876,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z248,Z4490,Z248,Z248⟩,⟨Z1161,Z5072,Z1161,Z1161⟩,⟨(R u57 Z2086 57),Z5580,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3209 u94 94) u125 125),(R (R Z7199 u16 16) u111 111),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨Z461,(R Z4759 u78 78),Z461,Z461⟩,⟨Z1398,Z5192,Z1398,Z1398⟩,⟨Z2367,(R Z5808 u124 124),Z2367,Z2367⟩,⟨Z3503,(R Z7455 u16 16),Z3503,Z3503⟩⟩,⟨⟨Z721,(R Z4853 u78 78),Z721,Z721⟩,⟨(R Z1605 u91 91),Z5328,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6394,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3808,Z7721,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4196 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z4991,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1950,(R Z5497 u91 91),Z1950,Z1950⟩,⟨(R u121 Z2943 121),(R (R Z6945 u16 16) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z303,(R (R Z4576 u106 106) u120 120),Z303,Z303⟩,⟨(R u32 Z1196 32),(R Z5100 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2189,(R Z5670 u106 106),Z2189,Z2189⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7275 u111 111),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z523,(R (R Z4780 u78 78) u120 120),Z523,Z523⟩,⟨(R (R Z1496 u94 94) u125 125),Z5226,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u48 Z2459 48),(R Z5864 u120 120),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3596,(R Z7481 u16 16),Z3596,Z3596⟩⟩,⟨⟨Z743,(R (R Z4873 u78 78) u124 124),Z743,Z743⟩,⟨Z1729,(R Z5363 u106 106),Z1729,Z1729⟩,⟨(R u117 Z2738 117),Z6515,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3861,Z7808,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4304 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z5016 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1982,(R Z5528 u120 120),Z1982,Z1982⟩,⟨Z2999,(R Z7038 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z340 4),Z4708,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R Z5134 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2237 u111 111),(R (R Z5714 u106 106) u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3353,(R (R Z7304 u16 16) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4799 u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5264 u120 120),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2576,(R Z6110 u16 16),Z2576,Z2576⟩,⟨Z3682,(R Z7587 u64 64),Z3682,Z3682⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4902 u78 78) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,(R Z5405 u124 124),Z1802,Z1802⟩,⟨(R u53 Z2759 53),(R Z6662 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3883,(R Z7843 u111 111),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z175,(R Z4368 u91 91),Z175,Z175⟩,⟨Z1125,(R (R Z5051 u120 120) u124 124),Z1125,Z1125⟩,⟨Z2030,(R Z5549 u106 106),Z2030,Z2030⟩,⟨(R Z3074 u64 64),Z7124,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4740 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1335 u94 94),Z5159,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u109 Z2328 109),(R (R Z5757 u106 106) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,(R Z7423 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u109 Z645 109),(R Z4821 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1564,(R Z5303 u120 120),Z1564,Z1564⟩,⟨Z2657,(R Z6294 u16 16),Z2657,Z2657⟩,⟨Z3762,Z7673,Z3762,Z3762⟩⟩,⟨⟨Z911,(R Z4933 u120 120),Z911,Z911⟩,⟨(R u4 Z1834 4),(R (R Z5427 u91 91) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2810 53),(R Z6782 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4130 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R (R Z4963 u91 91) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2918 57),(R Z6902 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z254,(R Z4514 u106 106),Z254,Z254⟩,⟨Z1172,Z5082,Z1172,Z1172⟩,⟨(R u121 Z2125 121),(R Z5584 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3234 u64 64),Z7223,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4765 u78 78) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1418,(R Z5208 u91 91),Z1418,Z1418⟩,⟨(R u48 Z2406 48),(R Z5813 u120 120),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3540,(R (R Z7460 u16 16) u64 64),Z3540,Z3540⟩⟩,⟨⟨Z725,(R Z4857 u78 78),Z725,Z725⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5334,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6414,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3828,Z7725,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4238 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4999 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,(R Z5502 u91 91),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z6976,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z316,(R Z4586 u106 106),Z316,Z316⟩,⟨Z1205,(R Z5105 u106 106),Z1205,Z1205⟩,⟨Z2202,(R Z5676 u120 120),Z2202,Z2202⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7282 u64 64),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4784 u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5232 u124 124),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),Z5868,(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,⟨Z3619,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3619,Z3619⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4890 u78 78) u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1760 u106 106),Z5372,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2744 117),Z6602,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3866,Z7821,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4322 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1070,(R Z5020 u106 106),Z1070,Z1070⟩,⟨Z1998,(R Z5532 u106 106),Z1998,Z1998⟩,⟨(R u57 Z3003 57),(R Z7070 u16 16),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4716 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z5139,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2241 u111 111),(R Z5721 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3372,(R Z7367 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4804 u78 78) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u30 Z1520 30),(R Z5272 u106 106),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2607,Z6162,Z2607,Z2607⟩,⟨Z3710,(R Z7626 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z859,Z4907,Z859,Z859⟩,⟨Z1813,(R (R Z5412 u120 120) u124 124),Z1813,Z1813⟩,⟨(R u53 Z2763 53),Z6682,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z3980 u78 78),(R (R Z7852 u64 64) u111 111),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4384 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,(R Z5055 u124 124),Z1129,Z1129⟩,⟨(R u48 Z2044 48),(R Z5555 u120 120),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7165,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4746 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),Z5164,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z5777 u106 106),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3430,(R Z7430 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R u30 Z660 30),(R Z4825 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1571,(R Z5309 u120 120),Z1571,Z1571⟩,⟨Z2663,(R Z6314 u16 16),Z2663,Z2663⟩,⟨Z3778,(R Z7681 u64 64),Z3778,Z3778⟩⟩,⟨⟨Z917,Z4938,Z917,Z917⟩,⟨(R u68 Z1848 68),(R (R Z5444 u91 91) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),(R Z6789 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4044 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4082 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z941,(R Z4949 u124 124),Z941,Z941⟩,⟨(R u68 Z1859 68),(R Z5452 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),Z6827,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4406 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,Z5062,Z1151,Z1151⟩,⟨Z2060,(R Z5573 u120 120),Z2060,Z2060⟩,⟨Z3195,(R Z7191 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z428 65),(R Z4751 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,Z5182,Z1353,Z1353⟩,⟨(R u48 Z2360 48),(R (R Z5785 u106 106) u120 120),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3489,(R Z7438 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u30 Z672 30),(R Z4844 u78 78),(R u30 Z672 30),(R u30 Z672 30)⟩,⟨Z1595,(R (R Z5317 u91 91) u106 106),Z1595,Z1595⟩,⟨Z2669,(R Z6330 u16 16),Z2669,Z2669⟩,⟨Z3787,Z7700,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4152 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4970,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R (R Z5477 u91 91) u120 120),Z1924,Z1924⟩,⟨(R u121 Z2932 121),(R Z6934 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4546,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1179,(R Z5088 u91 91),Z1179,Z1179⟩,⟨Z2151,(R Z5660 u124 124),Z2151,Z2151⟩,⟨Z3244,Z7244,Z3244,Z3244⟩⟩,⟨⟨Z503,(R Z4770 u78 78),Z503,Z503⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5218 u91 91) u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2411 48),Z5856,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3577,(R (R Z7473 u16 16) u64 64),Z3577,Z3577⟩⟩,⟨⟨Z732,(R (R (R Z4864 u78 78) u106 106) u120 120),Z732,Z732⟩,⟨(R u65 Z1698 65),Z5339,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2726 53),Z6462,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3833,(R Z7779 u111 111),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4254 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),Z5006,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1970,(R (R Z5507 u91 91) u124 124),Z1970,Z1970⟩,⟨(R u57 Z2952 57),(R Z7021 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z328,(R Z4612 u124 124),Z328,Z328⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5112 u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2217,(R Z5699 u124 124),Z2217,Z2217⟩,⟨Z3333,(R (R Z7291 u64 64) u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z554 4),(R Z4790 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u30 Z1508 30),Z5249,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5970 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3647,Z7514,Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4895 u78 78) u124 124),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1765,(R Z5380 u106 106),Z1765,Z1765⟩,⟨(R (R u117 Z2752 117) u125 125),Z6622,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3876,(R Z7834 u111 111),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4346 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u30 Z1090 30),Z5027,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2013,(R Z5539 u124 124),Z2013,Z2013⟩,⟨(R u57 Z3014 57),(R Z7078 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4732,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R Z5148 u106 106),Z1302,Z1302⟩,⟨(R u48 Z2254 48),Z5745,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3384,(R Z7406 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4811 u78 78) u91 91),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u32 Z1557 32),(R Z5281 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2613,Z6206,Z2613,Z2613⟩,⟨Z3721,(R Z7640 u111 111),Z3721,Z3721⟩⟩,⟨⟨Z888,(R Z4918 u124 124),Z888,Z888⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,⟨(R u117 Z2788 117),(R Z6733 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4108 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,(R Z4954 u91 91),Z950,Z950⟩,⟨(R u68 Z1864 68),(R Z5459 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2878,(R Z6853 u111 111),Z2878,Z2878⟩⟩,⟨⟨Z225,Z4414,Z225,Z225⟩,⟨Z1156,(R Z5069 u120 120),Z1156,Z1156⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5577 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R (R Z3206 u94 94) u125 125),(R Z7196 u16 16),(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩,⟨⟨Z447,(R Z4756 u78 78),Z447,Z447⟩,⟨Z1367,(R (R Z5187 u120 120) u124 124),Z1367,Z1367⟩,⟨(R u48 Z2364 48),(R Z5803 u120 120),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3498,(R Z7442 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z718,(R Z4848 u78 78),Z718,Z718⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5324 u91 91) u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2677,(R (R Z6346 u16 16) u64 64),Z2677,Z2677⟩,⟨Z3801,Z7708,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4178 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z4976 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1947,(R Z5494 u91 91),Z1947,Z1947⟩,⟨(R u121 Z2937 121),(R Z6941 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z297,(R Z4556 u106 106),Z297,Z297⟩,⟨(R u32 Z1184 32),(R Z5097 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2159,(R Z5667 u106 106),Z2159,Z2159⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7264 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z515,(R Z4775 u78 78),Z515,Z515⟩,⟨Z1485,Z5223,Z1485,Z1485⟩,⟨Z2421,(R Z5861 u124 124),Z2421,Z2421⟩,⟨Z3591,(R (R Z7478 u16 16) u64 64),Z3591,Z3591⟩⟩,⟨⟨Z737,(R Z4870 u78 78),Z737,Z737⟩,⟨Z1712,(R Z5359 u120 120),Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z6498,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3858,Z7789,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4298 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),Z5010,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1975,Z5523,Z1975,Z1975⟩,⟨(R u121 Z2977 121),(R Z7030 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z333,(R Z4682 u124 124),Z333,Z333⟩,⟨(R u57 Z1239 57),(R Z5128 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,(R Z5705 u124 124),Z2230,Z2230⟩,⟨Z3341,(R Z7301 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4796 u78 78) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5258 u106 106),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6042 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3674,Z7573,Z3674,Z3674⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4899 u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z5389,Z1790,Z1790⟩,⟨(R u53 Z2756 53),(R Z6642 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3880,(R Z7840 u111 111),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4358 u91 91) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1118,(R Z5047 u120 120),Z1118,Z1118⟩,⟨(R Z2027 u111 111),(R Z5546 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z3039 121),(R Z7117 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4736 u78 78) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R (R Z5154 u106 106) u124 124),Z1328,Z1328⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5750 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3412,(R Z7418 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4816 u78 78) u106 106),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u32 Z1561 32),(R Z5299 u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2639,Z6226,Z2639,Z2639⟩,⟨Z3759,(R Z7659 u64 64),Z3759,Z3759⟩⟩,⟨⟨Z899,Z4923,Z899,Z899⟩,⟨(R u4 Z1828 4),(R Z5422 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2807 53),Z6760,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),(R Z4960 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1903 117),(R Z5463 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2884 u64 64),(R Z6877 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z249,(R Z4498 u120 120),Z249,Z249⟩,⟨Z1163,Z5074,Z1163,Z1163⟩,⟨(R u57 Z2091 57),(R (R Z5581 u120 120) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3211,(R (R Z7201 u16 16) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z462,(R Z4762 u78 78),Z462,Z462⟩,⟨(R u32 Z1399 32),Z5194,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2368,Z5809,Z2368,Z2368⟩,⟨Z3505,(R Z7456 u16 16),Z3505,Z3505⟩⟩,⟨⟨Z722,(R Z4854 u78 78),Z722,Z722⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5329,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6398 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3823,(R Z7722 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4209,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4992 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1954,(R Z5498 u91 91),Z1954,Z1954⟩,⟨(R u121 Z2944 121),Z6962,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z304,(R (R Z4578 u106 106) u124 124),Z304,Z304⟩,⟨(R u32 Z1197 32),(R Z5101 u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2194,(R Z5671 u106 106),Z2194,Z2194⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7277 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z526,(R (R Z4781 u78 78) u124 124),Z526,Z526⟩,⟨(R (R Z1497 u94 94) u125 125),Z5229,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u48 Z2465 48),(R Z5865 u120 120),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3613,(R (R Z7482 u16 16) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z745,(R Z4874 u78 78),Z745,Z745⟩,⟨Z1735,Z5364,Z1735,Z1735⟩,⟨(R u117 Z2740 117),Z6526,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3862,(R Z7811 u64 64),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4306,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R Z5017 u106 106) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,(R Z5529 u124 124),Z1984,Z1984⟩,⟨(R u57 Z3000 57),Z7048,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4710 u120 120) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R Z5135 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2238 u111 111),(R Z5715 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3355,(R (R Z7306 u16 16) u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4801 u78 78) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5265 u124 124),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2581,Z6114,Z2581,Z2581⟩,⟨Z3683,(R Z7602 u111 111),Z3683,Z3683⟩⟩,⟨⟨(R u65 Z849 65),(R Z4903 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z5407,Z1803,Z1803⟩,⟨(R u53 Z2760 53),Z6666,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3884,(R Z7846 u111 111),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4378,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1126 u94 94),(R Z5052 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 Z2032 48),(R Z5550 u106 106),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3075 u64 64),(R Z7127 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4741 u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1336 u94 94),(R Z5161 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u109 Z2330 109),(R (R Z5758 u106 106) u124 124),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3424,(R Z7425 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4822 u78 78) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1566,(R Z5304 u124 124),Z1566,Z1566⟩,⟨Z2658,(R Z6298 u16 16),Z2658,Z2658⟩,⟨Z3763,(R Z7677 u64 64),Z3763,Z3763⟩⟩,⟨⟨Z913,(R Z4934 u124 124),Z913,Z913⟩,⟨(R u4 Z1836 4),(R (R Z5428 u91 91) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2817 53),(R Z6784 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R Z4964 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5471 u91 91) u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u57 Z2921 57),Z6912,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z264,Z4520,Z264,Z264⟩,⟨Z1175,(R Z5084 u120 120),Z1175,Z1175⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5585 u124 124),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3235 u64 64),(R Z7226 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4766 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5210 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u48 Z2407 48),(R Z5814 u124 124),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3543,(R Z7462 u16 16),Z3543,Z3543⟩⟩,⟨⟨(R Z727 u16 16),(R Z4858 u78 78),(R Z727 u16 16),(R Z727 u16 16)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5335,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6418,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3829,(R Z7726 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4242 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z5000,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1964,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1964,Z1964⟩,⟨(R u57 Z2948 57),(R Z6981 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z317,Z4604,Z317,Z317⟩,⟨Z1209,Z5106,Z1209,Z1209⟩,⟨Z2207,(R Z5677 u124 124),Z2207,Z2207⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7284 u111 111),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4785 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5233,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R Z5869 u120 120) u124 124),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3620,(R (R Z7488 u16 16) u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4891 u78 78) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1761,(R Z5373 u106 106),Z1761,Z1761⟩,⟨(R u117 Z2745 117),Z6606,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3868,(R Z7822 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4326 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1076,Z5023,Z1076,Z1076⟩,⟨Z2001,Z5533,Z2001,Z2001⟩,⟨(R u57 Z3010 57),(R Z7071 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4718 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),Z5142,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2242,(R Z5722 u124 124),Z2242,Z2242⟩,⟨Z3373,(R Z7387 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4807 u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,(R (R Z5273 u106 106) u120 120),Z1553,Z1553⟩,⟨Z2608,(R Z6166 u64 64),Z2608,Z2608⟩,⟨Z3712,(R (R Z7631 u64 64) u111 111),Z3712,Z3712⟩⟩,⟨⟨Z864,Z4909,Z864,Z864⟩,⟨Z1814,(R Z5413 u120 120),Z1814,Z1814⟩,⟨(R u117 Z2784 117),(R Z6685 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4386,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,Z5056,Z1134,Z1134⟩,⟨(R u48 Z2045 48),(R Z5556 u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7166 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4747 u78 78) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),Z5178,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5779 u106 106) u120 120),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3446,(R (R Z7431 u16 16) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u30 Z662 30),(R Z4838 u78 78),(R u30 Z662 30),(R u30 Z662 30)⟩,⟨Z1572,(R Z5310 u124 124),Z1572,Z1572⟩,⟨Z2665,(R Z6318 u16 16),Z2665,Z2665⟩,⟨Z3780,(R Z7684 u64 64),Z3780,Z3780⟩⟩,⟨⟨Z928,Z4940,Z928,Z928⟩,⟨(R u68 Z1851 68),(R Z5445 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2821 53),(R (R Z6790 u16 16) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4048 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29227 ok29227)
