import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29381 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490133) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 8486322024702932336686) (lf 3825606697) (lf 3825606697)) (node (lf 55531042086981) (lf 1044959917515800588) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859787) (lf 108862389141536) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 3539325) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 12214452278) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 15235334214) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 999913478834225208) (lf 958515) (lf 958515))) (node (node (lf 10182981044251920580612) (lf 12483338298) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 138552156323916) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 6936714440123032567822) (lf 122610110881943) (lf 122610110881943)) (lf 1024123)) (node (node (lf 4228128791) (lf 8926265428) (lf 4228128791) (lf 4228128791)) (node (lf 94905178115550791936065562) (lf 1026932871938080844) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280612) (lf 6789140491931134230550) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227943))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 918829987938271278) (lf 3959808043) (lf 3959808043)) (node (lf 127008023060679) (lf 936830092997951508) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315497005) (lf 7969822192339821985828) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 11543830572) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 963870383869182006) (lf 1450033) (lf 1450033)) (node (lf 12322920480632667160590) (lf 6936615359831718608908) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056419) (lf 7969885257028256448574) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 688133) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930803) (lf 15435874388) (lf 34638441930803) (lf 34638441930803)) (node (lf 53332287348821) (lf 7969849201842958352398) (lf 53332287348821) (lf 53332287348821)) (lf 1139548161054703804)) (node (node (lf 12013838499) (lf 1135033558256893959) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860077) (lf 1135024762163740750) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407143297191) (lf 107762206408726) (lf 131407143297191) (lf 131407143297191)) (lf 3309873))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 102266661453876) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047159881) (lf 1022431475628900388) (lf 7047159881) (lf 7047159881)) (node (lf 7449927759) (lf 101166210285606) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 95666437783598) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026295952) (lf 138550948364346) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1080978823225868432) (lf 7674512145478718750734) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852564533) (lf 999917878491414608) (lf 7852564533) (lf 7852564533))) (node (node (lf 14564139161) (lf 15301927012) (lf 14564139161) (lf 14564139161)) (node (lf 135802102669463) (lf 131956025983066) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558312547386998810) (lf 87970862596116) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 17047716080)) (node (node (lf 99517413531813) (lf 125355869110316) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 125352379449428) (lf 1564735) (lf 1564735)) (node (lf 108807456308923179341512744) (lf 6789140494130157486106) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473723))) (node (node (node (lf 1253509) (lf 3539315) (lf 1253509) (lf 1253509)) (node (lf 8707709974640019669132) (lf 1144013269854961716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107553867) (lf 936849884207251512) (lf 6107553867) (lf 6107553867)) (node (lf 13577312604388730732592) (lf 999907980739133488) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3422724115) (lf 1035926879268028468) (lf 3422724115) (lf 3422724115)) (node (lf 12282388627) (lf 963872582892437562) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623764) (lf 6936669404126758780942) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 7986667575)) (node (node (lf 10403094669) (lf 963882479369502796) (lf 10403094669) (lf 10403094669)) (node (lf 11511025036863824265240) (lf 15436021862) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287299617) (lf 118757188632596) (lf 53332287299617) (lf 53332287299617)) (lf 3244301)) (node (node (lf 127005338427555) (lf 981879282807242796) (lf 127005338427555) (lf 127005338427555)) (node (lf 1144019321196298414) (lf 1080989262411497568) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 892971) (lf 999890387479085088) (lf 892971) (lf 892971)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3473751) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 11677581358) (lf 11879653543) (lf 11879653543)) (node (lf 125907840311491) (lf 1022408384407977998) (lf 125907840311491) (lf 125907840311491)) (node (lf 1663147) (lf 118757993938976) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 3441023) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904807) (lf 12214599734) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062963875027697860) (lf 124809469624400) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811091) (lf 127555697705016) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 102263507501114) (lf 1237015) (lf 1237015)) (node (lf 134702859493557) (lf 14630469710) (lf 134702859493557) (lf 134702859493557)) (node (lf 122609976631447) (lf 6789194530728616263694) (lf 122609976631447) (lf 122609976631447)) (lf 2072827)) (node (node (lf 4228079631) (lf 1035945571099918422) (lf 4228079631) (lf 4228079631)) (node (lf 105016045559963) (lf 963882478497087564) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307497435301) (lf 6789194535126662774806) (lf 130307497435301) (lf 130307497435301)) (lf 3440941))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 963865983540953134) (lf 12550774955) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 972859989528608790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177901) (lf 7969840206738331500580) (lf 16175177901) (lf 16175177901))) (node (node (lf 783705509597364358) (lf 981879285692973100) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672361) (lf 1035927977907241014) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412361) (lf 7674566187574735667212) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 999917877283455038) (lf 1859763) (lf 1859763))) (node (node (lf 3825475609) (lf 14362386518) (lf 3825475609) (lf 3825475609)) (node (lf 31339772698647) (lf 17046683732) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 7969885230639977381902) (lf 66526426865737) (lf 66526426865737)) (lf 1720444884832141374)) (node (node (lf 8338730055520019054755) (lf 95669054717996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1423205656064114732) (lf 981902372551442516) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9076870067985174806694) (lf 999913476552523798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473717))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 12080283700) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012103) (lf 1022418281623388198) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 999903582021468198) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715087) (lf 837768495663366196) (lf 10805715087) (lf 10805715087)) (node (lf 3959857203) (lf 8412634134196832010298) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 5903633721598635327502) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 14899937368) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107127819) (lf 16107233392) (lf 6107127819) (lf 6107127819)) (node (lf 105015642742935) (lf 15301640288) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 7969732111551181389844) (lf 122610245001371) (lf 122610245001371)) (lf 3293443)) (node (node (lf 8412526037914533249156) (lf 138550008840236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341807) (lf 138546787582036) (lf 4228341807) (lf 4228341807)) (node (lf 128108608659625) (lf 7969840201240773361690) (lf 128108608659625) (lf 128108608659625)) (lf 3277117))) (node (node (node (lf 1384593) (lf 3424633) (lf 1384593) (lf 1384593)) (node (lf 34637904994347) (lf 98964100251700) (lf 34637904994347) (lf 34637904994347)) (node (lf 14698520779) (lf 12349038648) (lf 14698520779) (lf 14698520779)) (node (lf 132507191877809) (lf 999917876343930928) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 837769595174993974) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1080966172667281466) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 84671925010446) (lf 1761367) (lf 1761367)) (lf 16577781975)) (node (node (lf 12684894357) (lf 112159112495180) (lf 12684894357) (lf 12684894357)) (node (lf 101717107974297) (lf 138554572243056) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401054597152) (lf 6936669408524805292054) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227925)) (node (node (lf 8486285992611741450374) (lf 94566053740588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4765294659) (lf 9372081028500401651824) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 6936804522011184791584) (lf 909355) (lf 909355)) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 11677728814) (lf 12416524453) (lf 12416524453)) (node (lf 1026930679425286276) (lf 1022421578547707918) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389533805) (lf 1044957170078908448) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797105876965343236) (lf 100064484048903) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 12214796342) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062962225558880396) (lf 122060287008856) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 8560145037491505184828) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145171) (lf 1080966174076698682) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702322458773) (lf 16107044942) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 8560081961807954444302) (lf 135804116066455) (lf 135804116066455)) (lf 2072701)) (node (node (lf 1318945) (lf 1135026961791287386) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029098) (lf 8855473095452583051340) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003056068993060733092) (lf 999900282412793878) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408175))) (node (node (node (lf 172037) (lf 3457381) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 8412679163596036030510) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 15234973722) (lf 4899528773) (lf 4899528773)) (node (lf 16980484301) (lf 104464611000356) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 1080958477629521964) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 12482936890) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 7969732107153134878732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389599349) (lf 114362363281476) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 14630469639) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 126458199326806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564376776) (lf 999917874062229518) (lf 14564376776) (lf 14564376776)) (lf 17114783935)) (node (node (lf 55528894341157) (lf 102266124582956) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685107373) (lf 1135024762163740756) (lf 12685107373) (lf 12685107373)) (node (lf 66528037642343) (lf 1044957169407819798) (lf 66528037642343) (lf 66528037642343)) (lf 3473719))) (node (node (node (lf 335889) (lf 3457393) (lf 335889) (lf 335889)) (node (lf 130304007577765) (lf 125356405981236) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564335817) (lf 1044959919260631078) (lf 14564335817) (lf 14564335817)) (node (lf 17114718439) (lf 7231952435987167510576) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 12080701492) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 1026922976333381690) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 7010438366023221690382) (lf 14698569923) (lf 14698569923)) (lf 8121147495)) (node (node (lf 12550627467) (lf 16912449541) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651925142) (lf 16912449632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331803290) (lf 6789194534027151147028) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3383707)) (node (node (lf 56628540203047) (lf 8412634126500250615852) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672815) (lf 1080981566367072342) (lf 69823216672815) (lf 69823216672815)) (node (lf 8855486620552901755048) (lf 999903581216161818) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195205))) (node (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 34637770711055) (lf 9298122882434240004148) (lf 34637770711055) (lf 34637770711055)) (node (lf 981896882577490058) (lf 972880880249536572) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175145169) (lf 7010609525898806263864) (lf 16175145169) (lf 16175145169))) (node (node (lf 12013723795) (lf 100064484245558) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 13690896460) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713788998) (lf 6936696425724523053070) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 66528440164409)) (node (node (lf 103364831690900) (lf 125351037091847) (lf 103364831690900) (lf 103364831690900)) (node (lf 833265998702641304) (lf 139654889193596) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892579) (lf 84672461881366) (lf 1892579) (lf 1892579)) (lf 3162391)) (node (node (lf 1384489) (lf 94566053838892) (lf 1384489) (lf 1384489)) (node (lf 14161584323) (lf 1022407284762116108) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133264657432618) (lf 103364830920736) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490127)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 138550143057966) (lf 15637881001) (lf 15637881001)) (node (lf 56630687948871) (lf 1022435872199081998) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693645) (lf 7231916400593078714404) (lf 7315693645) (lf 7315693645))) (node (node (lf 11611021453) (lf 810742499986800684) (lf 11611021453) (lf 11611021453)) (node (lf 8781442908838841073806) (lf 100061195911222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322785372643846045710) (lf 5903597691702104670220) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2007219) (lf 999913479102660668) (lf 2007219) (lf 2007219))) (node (node (lf 963870385950048390) (lf 13691297868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002839869819446395028) (lf 14362001492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 999900281875922958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1711436586065690684)) (node (node (lf 2617548835) (lf 1080989263955099748) (lf 2617548835) (lf 2617548835)) (node (lf 9224227823600260169882) (lf 9372081008709192351820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798918) (lf 7674701301061115166742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522863))) (node (node (node (lf 1220741) (lf 3457383) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 9298194936729743179822) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 1044959918857977888) (lf 5973286981) (lf 5973286981)) (node (lf 8523751535) (lf 127554355527716) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957263) (lf 819750798618968110) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 125356808634426) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912656949392) (lf 7231952416195958210572) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566565) (lf 118760544075846) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393365) (lf 1106016) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091751) (lf 139652339056726) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564262040) (lf 6789077440436839301140) (lf 14564262040) (lf 14564262040)) (lf 9408965512754617893054)) (node (node (lf 95119098552483) (lf 11543412780) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 126450683084884) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129454227529) (lf 7010483408616565243930) (lf 62129454227529) (lf 62129454227529)) (lf 3309881))) (node (node (node (lf 1253511) (lf 3391859) (lf 1253511) (lf 1253511)) (node (lf 6936768500368374268044) (lf 138550545711156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 124809469362224) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 103365904662576) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 98965106884660) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 963872580610719802) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 82472901722126) (lf 48933972369429) (lf 48933972369429)) (lf 8523800663)) (node (node (lf 981886983751221386) (lf 17046741118) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515577) (lf 15301804132) (lf 1515577) (lf 1515577)) (node (lf 14967062742) (lf 7010609506107596963860) (lf 14967062742) (lf 14967062742)) (lf 3260681)) (node (node (lf 96218610196643) (lf 94564443078700) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200551866551) (lf 1026940569861783642) (lf 140200551866551) (lf 140200551866551)) (node (lf 909421) (lf 6789140497428692369440) (lf 909421) (lf 909421)) (lf 3162439))) (node (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 1144013269855305780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249124497688531386436) (lf 1022431477373730878) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8892402629997261095088) (lf 104465953177656) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7748434236364146507923) (lf 1026920779524898870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 125358016593996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110882003) (lf 87970459942926) (lf 122610110882003) (lf 122610110882003)) (lf 13872496543863466033208)) (node (node (lf 2214813719) (lf 8926462030) (lf 2214813719) (lf 2214813719)) (node (lf 34638710399003) (lf 112158239735884) (lf 34638710399003) (lf 34638710399003)) (node (lf 59930430971941) (lf 7010483406417541988374) (lf 59930430971941) (lf 59930430971941)) (lf 3178789)) (node (node (lf 7046766631) (lf 7896017207143898185774) (lf 7046766631) (lf 7046766631)) (node (lf 8338874188302428700867) (lf 1022421578413490188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941675) (lf 999903581618815008) (lf 1941675) (lf 1941675)) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 819750797746552878) (lf 7046832169) (lf 7046832169)) (node (lf 97926090784102505085681668) (lf 1022399588314824718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859755) (lf 7969930276531855818784) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 12214501430) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323589) (lf 13959454800) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 118759604551736) (lf 974947) (lf 974947))) (node (node (lf 12147925139) (lf 12483354682) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740181) (lf 139651667968076) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 7674584203072756809742) (lf 135804250415303) (lf 135804250415303)) (lf 1040507)) (node (node (lf 4228128783) (lf 125353251864660) (lf 4228128783) (lf 4228128783)) (node (lf 94905178124557991190806554) (lf 1035940071327039564) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076771388835266596) (lf 90170020102166) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 95663149400110) (lf 3959775267) (lf 3959775267)) (node (lf 127008023044291) (lf 1022431474555158548) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177957) (lf 101166076067876) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154255887) (lf 918828890909671468) (lf 3154255887) (lf 3154255887)) (node (lf 26941189365801) (lf 981884782378696758) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 7674485122781442850828) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 7969930293024530235454) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 1089620) (lf 2214797333) (lf 2214797333)) (node (lf 31339772796951) (lf 16107044948) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426882133) (lf 104463134605326) (lf 66526426882133) (lf 66526426882133)) (lf 2089087)) (node (node (lf 11476983971) (lf 1135039056419192944) (lf 11476983971) (lf 11476983971)) (node (lf 68723570810925) (lf 1080989262411497550) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394310) (lf 7969885235038023893014) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309875))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 9297996781644673400884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 15235055652) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 8560118003799113007142) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 981880385204600878) (lf 5436088337) (lf 5436088337)) (node (lf 1080961228892078224) (lf 139650460008506) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728595) (lf 7969660050658608447502) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 14899871824) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 15436128358) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 14630715482) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696388194831515674) (lf 999887088138846228) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2081008)) (node (node (lf 125906229502117) (lf 126455380754476) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576148527) (lf 1080990361923141716) (lf 34638576148527) (lf 34638576148527)) (node (lf 108807751456828358694338600) (lf 6789194537325686030362) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506491))) (node (node (node (lf 1384581) (lf 3252619) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488437388) (lf 963869282075836468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214667) (lf 972878681226281016) (lf 5302214667) (lf 5302214667)) (node (lf 16175194345) (lf 114361021104176) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570207763) (lf 1035926879402246196) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 8412697184591615311930) (lf 12550824099) (lf 12550824099)) (node (lf 102762974708232082422267924) (lf 7010456380421731205134) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114783975)) (node (node (lf 12684845205) (lf 981896874993221639) (lf 12684845205) (lf 12684845205)) (node (lf 11511308765289750265880) (lf 138553901154406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 193520556769360) (lf 14899380244) (lf 193520556769360) (lf 193520556769360)) (lf 3326221)) (node (node (lf 127005875298467) (lf 94564443127852) (lf 127005875298467) (lf 127005875298467)) (node (lf 139650796044470) (lf 1080990361923141728) (lf 139650796044470) (lf 139650796044470)) (node (lf 909411) (lf 7674638256163890004000) (lf 909411) (lf 909411)) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 11677630510) (lf 12416524455) (lf 12416524455)) (node (lf 125907840344261) (lf 792711606386950158) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224444023323630321834) (lf 999917875270189088) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 125356540198966) (lf 96218744414351) (lf 96218744414351)) (node (lf 936861435992506508) (lf 1044959922079203408) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 7231979464182001549372) (lf 811059) (lf 811059))) (node (node (lf 5838921751) (lf 102263641718842) (lf 5838921751) (lf 5838921751)) (node (lf 101716973625493) (lf 786510) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 6936768483318561112078) (lf 118211661586583) (lf 118211661586583)) (lf 2089211)) (node (node (lf 4228046863) (lf 117656804851798) (lf 4228046863) (lf 4228046863)) (node (lf 105015911276699) (lf 8486529206778466173004) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229124) (lf 999895884366217238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457325))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 95663954755630) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789254) (lf 15234940950) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16980484325) (lf 103365099356196) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174434898054) (lf 1026915281966759980) (lf 79174434898054) (lf 79174434898054)) (node (lf 62125695672337) (lf 1144014369366933558) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192783) (lf 999887087601975308) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 14899724350) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 14362402902) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 119861129461846) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 114358739402766) (lf 66526963769417) (lf 66526963769417)) (lf 1720444884832075838)) (node (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 103916399665325) (lf 1026938369496236116) (lf 103916399665325) (lf 103916399665325)) (node (lf 1908841) (lf 118757322850326) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 936839988602601510) (lf 14027399365) (lf 14027399365)) (node (lf 16175194343) (lf 118758396592166) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 12080021509) (lf 11879456911) (lf 11879456911)) (node (lf 3557187619) (lf 8855355991966666555450) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 6124994650483552600078) (lf 14698602707) (lf 14698602707)) (node (lf 138554908639412) (lf 127557845188696) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 6107389979) (lf 1089656) (lf 6107389979) (lf 6107389979)) (node (lf 135802505322647) (lf 15435874400) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410684874907) (lf 90169885884436) (lf 120410684874907) (lf 120410684874907)) (lf 3416479)) (node (node (lf 8412526040113556504708) (lf 139649520484396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705583) (lf 139646433427540) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789404873) (lf 7674701303260138422298) (lf 132506789404873) (lf 132506789404873)) (lf 3309885))) (node (node (node (lf 1646737) (lf 3449251) (lf 1646737) (lf 1646737)) (node (lf 26941189349391) (lf 1135006070466052148) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 122058139525176) (lf 13758980235) (lf 13758980235)) (node (lf 16175177961) (lf 14899609648) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013707411) (lf 12214902838) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286643) (lf 102262635233338) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587159) (lf 999883789201260558) (lf 48934106587159) (lf 48934106587159)) (lf 16577781943)) (node (node (lf 12684894349) (lf 1135019265209892940) (lf 12684894349) (lf 12684894349)) (node (lf 833265998702641304) (lf 139654083887216) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 827491) (lf 7010456384819777716246) (lf 827491) (lf 827491)) (lf 3277077)) (node (node (lf 8486322021408760414342) (lf 963864886311043116) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5570601027) (lf 1022395190134030348) (lf 5570601027) (lf 5570601027)) (node (lf 811083) (lf 7010591498306157215776) (lf 811083) (lf 811083)) (lf 3359055)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 125356003328046) (lf 15637749925) (lf 15637749925)) (node (lf 1026932878448541828) (lf 1022425976594284558) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584194637) (lf 6789149506826970382372) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797121270329483268) (lf 1089543) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131404458745999) (lf 138550679928886) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062963875027648652) (lf 1859806) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056437) (lf 107764756545596) (lf 2056437) (lf 2056437))) (node (node (lf 819738705199775878) (lf 1080966174210916410) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 6936804533563976614036) (lf 983118) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 7010591488410552565774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1711436586065756268)) (node (node (lf 6509830169) (lf 131950321729632) (lf 6509830169) (lf 6509830169)) (node (lf 9224227824150620029082) (lf 1035940072535146572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074083391570215076) (lf 7969840199041750106134) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440943))) (node (node (node (lf 303109) (lf 3506533) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 981880384332185646) (lf 12550758563) (lf 12550758563)) (node (lf 5436416071) (lf 1022413883174158368) (lf 5436416071) (lf 5436416071)) (node (lf 16980484269) (lf 107763145932836) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 94566926450732) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849681) (lf 117660227125306) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178579145) (lf 90169349013516) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121131109) (lf 999913479639531588) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393367) (lf 14630838362) (lf 12416393367) (lf 12416393367)) (node (lf 93696104703966975552176150) (lf 131955757547606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564376728) (lf 14899331086) (lf 14564376728) (lf 14564376728)) (lf 17114718431)) (node (node (lf 88253503491431971867082756) (lf 8412553061706957799468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 119853210615892) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500755017) (lf 6051252716781923729434) (lf 66527500755017) (lf 66527500755017)) (lf 3522871))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 103915728511117) (lf 126455917625396) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638077641) (lf 1022418282294476848) (lf 15638077641) (lf 15638077641)) (node (lf 16040911023) (lf 101166881374256) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 918833289090400308) (lf 14026940557) (lf 14026940557)) (node (lf 92484965266054652776169490) (lf 1080966172667134010) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14698569875) (lf 7305586271203111387150) (lf 14698569875) (lf 14698569875)) (lf 8121147479)) (node (node (lf 14698111115) (lf 16912523388) (lf 14698111115) (lf 14698111115)) (node (lf 9076626847213796245654) (lf 17046683744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126020317460381850) (lf 6936768486617095995412) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178761)) (node (node (lf 88858040197222780681601030) (lf 8855355984270085161004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523341879) (lf 1135024762164019286) (lf 8523341879) (lf 8523341879)) (node (lf 1049465172316979368) (lf 118757591285786) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227973))) (node (node (node (lf 7379454317793767374980) (lf 3219847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 1144013269855109172) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 12617277500) (lf 1679437) (lf 1679437)) (node (lf 16175145137) (lf 103366441533496) (lf 16175145137) (lf 16175145137))) (node (node (lf 14161207443) (lf 100064618463286) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 117661435084876) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713788950) (lf 7010483402019495477262) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 66527500640313)) (node (node (lf 103364831690892) (lf 125353386082382) (lf 103364831690892) (lf 103364831690892)) (node (lf 101717040758936) (lf 112155823816780) (lf 101717040758936) (lf 101717040758936)) (node (lf 1859779) (lf 999883789738131478) (lf 1859779) (lf 1859779)) (lf 3408159)) (node (node (lf 2751782949) (lf 8855464070661142249516) (lf 2751782949) (lf 2751782949)) (node (lf 13624729795) (lf 1022408384273760268) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 999902482107170848) (lf 1958125) (lf 1958125)) (lf 3539279)))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 139649654702126) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 9530269710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 96768029491236) (lf 7315693613) (lf 7315693613))) (node (node (lf 13758505101) (lf 819749699241558060) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 100063611830326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364581849158054887438) (lf 6051171644292049518604) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2023651) (lf 118759872987196) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 13691314252) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 14630469716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 103363622961166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020088513050675347516)) (node (node (lf 3422855203) (lf 125353252028516) (lf 3422855203) (lf 3422855203)) (node (lf 1548349) (lf 117653516222542) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798886) (lf 7969849206241004863510) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211569))) (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 33538393350181) (lf 1080959576134516782) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028805) (lf 1022408385884373028) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 8560081975002093977638) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731789) (lf 837765197128482862) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328744) (lf 126456320278586) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080978823225868432) (lf 7010609501709550452748) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566549) (lf 999917877820325958) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877013) (lf 15301640197) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091735) (lf 14630518874) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 6051252713483388846100) (lf 1794139) (lf 1794139)) (lf 17114833137)) (node (node (lf 99517413499043) (lf 117659287601196) (lf 99517413499043) (lf 99517413499043)) (node (lf 16980091061) (lf 8053850196) (lf 16980091061) (lf 16980091061)) (node (lf 62129454227497) (lf 7969714100451206758426) (lf 62129454227497) (lf 62129454227497)) (lf 3359035))) (node (node (node (lf 1384583) (lf 3424627) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 1044959919931719728) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510992464) (lf 7969849220534656024624) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 981883683739484212) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 102261024522298) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 999881590177972238) (lf 46734814781461) (lf 46734814781461)) (lf 8523800631)) (node (node (lf 10805797013) (lf 17046757502) (lf 10805797013) (lf 10805797013)) (node (lf 66524279136309) (lf 138553766936676) (lf 66524279136309) (lf 66524279136309)) (node (lf 139652943790294) (lf 103364025614356) (lf 139652943790294) (lf 139652943790294)) (lf 3293449)) (node (node (lf 127004935774371) (lf 1080958476085739564) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200551866543) (lf 1035947769116541018) (lf 140200551866543) (lf 140200551866543)) (node (lf 893027) (lf 6936714450018637217824) (lf 893027) (lf 893027)) (lf 3211591))) (node (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155307) (lf 9372080995515052818484) (lf 105015240155307) (lf 105015240155307)) (node (lf 12249124497688531386380) (lf 972881979761164350) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974965) (lf 107764488110136) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 1035927978779656246) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 126457528238156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 999887087736193038) (lf 119311441748167) (lf 119311441748167)) (lf 113643491687329514818043960)) (node (node (lf 2214813711) (lf 138547525812302) (lf 2214813711) (lf 2214813711)) (node (lf 94905178124558541550665770) (lf 963882476215369804) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 64328477483077) (lf 7969714098252183502870) (lf 64328477483077) (lf 64328477483077)) (lf 3260709)) (node (node (lf 3288670245) (lf 8412526041208705155118) (lf 3288670245) (lf 3288670245)) (node (lf 1613893) (lf 1022425976460066828) (lf 1613893) (lf 1613893)) (node (lf 1958115) (lf 7674728328156437577760) (lf 1958115) (lf 1958115)) (lf 3375445))))) (node (node (node (node (node (lf 548871) (lf 3408215) (lf 548871) (lf 548871)) (node (lf 7046897705) (lf 102266258800686) (lf 7046897705) (lf 7046897705)) (node (lf 97926681079912863791333380) (lf 1022401787338113038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056395) (lf 114359947362336) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 131404458762415) (lf 117659958689846) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724033677) (lf 15235416144) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 999917876880801848) (lf 974931) (lf 974931))) (node (node (lf 12147957909) (lf 918836587491065914) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447589) (lf 688206) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 7969732108252646506510) (lf 119311441649815) (lf 119311441649815)) (lf 1007707)) (node (node (lf 1812127759) (lf 131950321729620) (lf 1812127759) (lf 1812127759)) (node (lf 105016045559987) (lf 112158239785036) (lf 105016045559987) (lf 105016045559987)) (node (lf 134705812644005) (lf 7010510428015306260502) (lf 134705812644005) (lf 134705812644005)) (lf 3375405))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 95663954706478) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 15234924564) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16980517101) (lf 999900283352317988) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301985295) (lf 94567060324396) (lf 5301985295) (lf 5301985295)) (node (lf 26941189365777) (lf 100063611977782) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412365) (lf 7969633027961332547596) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 999913479236878398) (lf 2056371) (lf 2056371))) (node (node (lf 3825410069) (lf 688135) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 983124) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 999903580410855438) (lf 66526963769431) (lf 66526963769431)) (lf 1720444884832141422)) (node (node (lf 12013854883) (lf 1135039056553410672) (lf 12013854883) (lf 12013854883)) (node (lf 1423171021246464044) (lf 1135033558256894030) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9076870068535266394278) (lf 108861718052886) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375413))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 112162266251316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399367) (lf 1044959919126413348) (lf 14027399367) (lf 14027399367)) (node (lf 8523735119) (lf 103365233573926) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 95666438078510) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 918836583800078394) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 81373390077966) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 127557308317776) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959644179) (lf 15436144742) (lf 3959644179) (lf 3959644179)) (node (lf 105015642841239) (lf 138553095848026) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696388194831515674) (lf 6493992585651732906004) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2064624)) (node (node (lf 6641602578041397330052) (lf 131952938975276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341815) (lf 126451891093588) (lf 4228341815) (lf 4228341815)) (node (lf 108807751488355205353373736) (lf 7010591495007622332442) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522875))) (node (node (node (lf 1646725) (lf 3375481) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 1026919677798547508) (lf 1433647) (lf 1433647)) (node (lf 6107521091) (lf 12348842040) (lf 6107521091) (lf 6107521091)) (node (lf 16175194321) (lf 999913478297354288) (lf 16175194321) (lf 16175194321))) (node (node (lf 3422740499) (lf 1080962875676033076) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 981886981401952314) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 7674539167076483022862) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17114783959)) (node (node (lf 12684845197) (lf 1026932874152804428) (lf 12684845197) (lf 12684845197)) (node (lf 11511308765289616048152) (lf 139653412798566) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 193520556769312) (lf 5903651740395191353366) (lf 193520556769312) (lf 193520556769312)) (lf 3178773)) (node (node (lf 127005875364007) (lf 1026915279752036396) (lf 127005875364007) (lf 127005875364007)) (node (lf 139650796044462) (lf 1035953266674679908) (lf 139650796044462) (lf 139650796044462)) (node (lf 1007727) (lf 96767761055776) (lf 1007727) (lf 1007727)) (lf 3391821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 117659421818926) (lf 15637749927) (lf 15637749927)) (node (lf 918844288368394372) (lf 1022413881966198798) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941613) (lf 14899478560) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 126456051843126) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707800064226900869260) (lf 14496325720) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 7969849227131725791292) (lf 679987) (lf 679987))) (node (node (lf 84023517546404981246148614) (lf 102263641767994) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 15301640270) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 7674638246268285353998) (lf 122609976533143) (lf 122609976533143)) (lf 2056411)) (node (node (lf 1288063580436119566) (lf 1135024762768031830) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 105015911211163) (lf 8855464088253328293964) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229092) (lf 7010591492808599076886) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522861))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 95665565368366) (lf 11745452195) (lf 11745452195)) (node (lf 1035945575395639430) (lf 1044959918186889238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676941) (lf 999902482375606308) (lf 15906676941) (lf 15906676941))) (node (node (lf 95667176464518) (lf 1035922481221517356) (lf 95667176464518) (lf 95667176464518)) (node (lf 11215841098488869093392) (lf 112162668904506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192781) (lf 6493992581253686394892) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056518695862450) (lf 7674737355146901635140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5973155865) (lf 14630469637) (lf 5973155865) (lf 5973155865)) (node (lf 93694038668630720082395158) (lf 14362083414) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103971162662587912732344344) (lf 999913476015652878) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 14093884496544902529086)) (node (node (lf 29140078338083) (lf 7527082324569524437036) (lf 29140078338083) (lf 29140078338083)) (node (lf 12685107381) (lf 1035945568885194836) (lf 12685107381) (lf 12685107381)) (node (lf 62129454243941) (lf 999917874599100438) (lf 62129454243941) (lf 62129454243941)) (lf 3408183))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 119858847760436) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270277) (lf 1022431475763118118) (lf 14564270277) (lf 14564270277)) (node (lf 17114734831) (lf 999917875672842278) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 12080685108) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 102260219166778) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 6789077437138304417806) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 15571075176) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 983047) (lf 12550627475) (lf 12550627475)) (node (lf 7010591510958326464662) (lf 16107044960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331868874) (lf 6789149498030877360148) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3514795)) (node (node (lf 8412526040113757855876) (lf 918828887218683948) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341883) (lf 1026938370838528086) (lf 8523341883) (lf 8523341883)) (node (lf 1080992019110461640) (lf 7969849208440028119066) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3350935))) (node (node (node (lf 1384601) (lf 3473785) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 1144013269855010868) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504387) (lf 1044959920468590648) (lf 14698504387) (lf 14698504387)) (node (lf 16175177937) (lf 127555160834096) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161191059) (lf 12214919222) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 1080966173204283450) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 6493974567954688507918) (lf 65426915254343) (lf 65426915254343)) (lf 16577650871)) (node (node (lf 846764701211852940) (lf 9060384846) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 101717040857256) (lf 16912449656) (lf 101717040857256) (lf 101717040857256)) (node (lf 843875) (lf 7674539171474529533974) (lf 843875) (lf 843875)) (lf 3293461)) (node (node (lf 8486322024707362447494) (lf 8855419034664868462636) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13356277955) (lf 1022399588180606988) (lf 13356277955) (lf 13356277955)) (node (lf 811051) (lf 101165807632416) (lf 811051) (lf 811051)) (lf 3408207)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 131953073193006) (lf 12416589993) (lf 12416589993)) (node (lf 1026932878649892996) (lf 936826794463068174) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584194605) (lf 6789194542823244169252) (lf 7584194605) (lf 7584194605))) (node (node (lf 11610988683) (lf 8926461959) (lf 11610988683) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 139650191573046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 15571116136) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007267) (lf 999907981544439868) (lf 2007267) (lf 2007267))) (node (node (lf 963853893275631750) (lf 102263507845178) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424759972) (lf 16912449614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 7674674275065304383502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020088513050675347516)) (node (node (lf 6509830161) (lf 1035953267547095140) (lf 6509830161) (lf 6509830161)) (node (lf 9224227824150619963546) (lf 9298194953222417596492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 103364159832086) (lf 1892455) (lf 1892455)) (lf 3457327))) (node (node (node (lf 565253) (lf 3539301) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 1080959575597514798) (lf 12550758539) (lf 12550758539)) (node (lf 7047028807) (lf 1022431475360464928) (lf 7047028807) (lf 7047028807)) (node (lf 15906480301) (lf 118758262374436) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731791) (lf 94567060668460) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833321) (lf 119859250413626) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579089) (lf 6789149493632830849036) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131093) (lf 118760409858116) (lf 8121131093) (lf 8121131093))) (node (node (lf 14563877015) (lf 786437) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 14362280022) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311374549144) (lf 1044957168870948878) (lf 119311374549144) (lf 119311374549144)) (lf 17114718399)) (node (node (lf 88255274378863047984037892) (lf 112161729380396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091067) (lf 119854821228628) (lf 16980091067) (lf 16980091067)) (node (lf 66527500754985) (lf 6789122479731647971354) (lf 66527500754985) (lf 66527500754985)) (lf 3227961))) (node (node (node (lf 79791760605869320014184452) (lf 3539313) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 131953475846196) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143177) (lf 15235153968) (lf 15638143177) (lf 15638143177)) (node (lf 17114718383) (lf 999900284157624368) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 98961281417223) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 1135009369000886330) (lf 12282405043) (lf 12282405043)) (node (lf 981902380672499858) (lf 7674521152677973508110) (lf 981902380672499858) (lf 981902380672499858)) (lf 8121147447)) (node (node (lf 14698373275) (lf 16912449543) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651826838) (lf 126459138850916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 96766955749396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211529)) (node (node (lf 88859811084653856798556166) (lf 918828890037256236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523341871) (lf 119854821277786) (lf 8523341871) (lf 8523341871)) (node (lf 1080992019110232232) (lf 999917874867535898) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3293509))) (node (node (node (lf 1812045835) (lf 3375485) (lf 1812045835) (lf 1812045835)) (node (lf 91277957880799342247591950) (lf 9371972909123995729972) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 42336231399437) (lf 15235252284) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789224625) (lf 999902483717783608) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013756563) (lf 100064484294710) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 119860458373196) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 7674566188674247294990) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 13872496543863466164312)) (node (node (lf 103364428988556) (lf 126452763508814) (lf 103364428988556) (lf 103364428988556)) (node (lf 101716906541208) (lf 1026932871938031692) (lf 101716906541208) (lf 101716906541208)) (node (lf 1859747) (lf 6789122477532624715798) (lf 1859747) (lf 1859747)) (lf 3490079)) (node (node (lf 3288670247) (lf 1080958476622889004) (lf 3288670247) (lf 3288670247)) (node (lf 14161600707) (lf 1022413881831981068) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 7969849211738563002400) (lf 1941731) (lf 1941731)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 918829986730311726) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 15234875406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501005) (lf 8560081973902582349860) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758734477) (lf 837764097751072812) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715618958) (lf 100063611879478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920481182758551566) (lf 6493893502061884063756) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023635) (lf 999917877149237308) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 1089614) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 786516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 999902480899211278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980549821)) (node (node (lf 11208532131) (lf 1135032459349426276) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504365) (lf 119852807913550) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563297027211302) (lf 104463671476246) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244337))) (node (node (node (lf 1613957) (lf 3342697) (lf 1613957) (lf 1613957)) (node (lf 26941055082509) (lf 100067638165556) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973352521) (lf 1022413883442593828) (lf 5973352521) (lf 5973352521)) (node (lf 7584210991) (lf 7010591501604692099110) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 11678031918) (lf 3288473613) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 131953878499386) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131955422757008) (lf 118756651761676) (lf 131955422757008) (lf 131955422757008)) (node (lf 8389566517) (lf 14899789894) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 15301910628) (lf 12416458905) (lf 12416458905)) (node (lf 135802505339063) (lf 125358956118106) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558312547387064394) (lf 6789122476433113088020) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 17047716080)) (node (node (lf 125905692565667) (lf 119858310889516) (lf 125905692565667) (lf 125905692565667)) (node (lf 16980091053) (lf 1035953265466703956) (lf 16980091053) (lf 16980091053)) (node (lf 66527500738633) (lf 87971265249306) (lf 66527500738633) (lf 66527500738633)) (lf 3391803))) (node (node (node (lf 1646727) (lf 3473779) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 9371864822732938641460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107537483) (lf 855785090914435128) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488510992432) (lf 8560145030894435418160) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 981883683873701940) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 102262635135034) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 5903651735997144842254) (lf 48933972254741) (lf 48933972254741)) (lf 7986798679)) (node (node (lf 10805797005) (lf 112159112151116) (lf 10805797005) (lf 10805797005)) (node (lf 66524279119913) (lf 139653278580836) (lf 66524279119913) (lf 66524279119913)) (node (lf 17047478490) (lf 999902481301864468) (lf 17047478490) (lf 17047478490)) (lf 3326217)) (node (node (lf 100617059377319) (lf 1144008871808450604) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551833775) (lf 1080983765390327898) (lf 140200551833775) (lf 140200551833775)) (node (lf 1007725) (lf 7969732118148251156512) (lf 1007725) (lf 1007725)) (lf 3227975))) (node (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 102266795671606) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124496039062568972) (lf 1044959920871243838) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958563) (lf 999907981276004408) (lf 958563) (lf 958563))) (node (node (lf 46732801155093) (lf 1080963975053443126) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 131955086458956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 6493992582353198022670) (lf 119311441748119) (lf 119311441748119)) (lf 13872496543862660726840)) (node (node (lf 4228128795) (lf 139646433083397) (lf 4228128795) (lf 4228128795)) (node (lf 94905178124558541550665754) (lf 981896874993287244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731139018789) (lf 87970996813846) (lf 57731139018789) (lf 57731139018789)) (lf 3309861)) (node (node (lf 3825541157) (lf 100067235512366) (lf 3825541157) (lf 3825541157)) (node (lf 55531042021443) (lf 1022431474018287628) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958091) (lf 7969876233336327274528) (lf 1958091) (lf 1958091)) (lf 3424597))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 112161863598126) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115941660810297348) (lf 1022407284896333838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056363) (lf 999913477223612448) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 119858981978166) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 13959651408) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 14899675192) (lf 974899) (lf 974899))) (node (node (lf 810731505810817156) (lf 918836583665713159) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 14362001486) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 7674593210272011567118) (lf 135804250415255) (lf 135804250415255)) (lf 1007675)) (node (node (lf 4228079639) (lf 9060679764) (lf 4228079639) (lf 4228079639)) (node (lf 105016045559979) (lf 1135019264605585484) (lf 105016045559979) (lf 105016045559979)) (node (lf 128108474179749) (lf 91269531746326) (lf 128108474179749) (lf 128108474179749)) (lf 3391789))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 1135002771931119662) (lf 11611234467) (lf 11611234467)) (node (lf 1035937878814244998) (lf 1022431474689376278) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177933) (lf 7010609514903689986084) (lf 16175177933) (lf 16175177933))) (node (node (lf 96216999387275) (lf 94567060373548) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688749) (lf 8486529194683838267446) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 6051198665889813790732) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 118760007204926) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 1106004) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930775) (lf 16912449620) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769429) (lf 107761669537806) (lf 66526963769429) (lf 66526963769429)) (lf 14093884496544902529086)) (node (node (lf 12013887651) (lf 1144052852273938439) (lf 12013887651) (lf 12013887651)) (node (lf 1423205656064114740) (lf 1144052852273938510) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9076843046387410583718) (lf 114359276273686) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565))) (node (node (node (lf 1171591) (lf 3506539) (lf 1171591) (lf 1171591)) (node (lf 97318390292645) (lf 12080234548) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270279) (lf 1022413883576811558) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 104464745218086) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 819754097153851444) (lf 9731956877) (lf 9731956877)) (node (lf 3691421747) (lf 918836585008037946) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 5682272792713718054926) (lf 6107603027) (lf 6107603027)) (node (lf 16980549813) (lf 1044957173300133968) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107127827) (lf 16107217008) (lf 6107127827) (lf 6107127827)) (node (lf 100617327796375) (lf 139652607492186) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 7231862348601457147924) (lf 122610245066907) (lf 122610245066907)) (lf 3227907)) (node (node (lf 8412490009117514285188) (lf 11543707692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705591) (lf 131949449314388) (lf 69823216705591) (lf 69823216705591)) (node (lf 132506789404901) (lf 999900282681229338) (lf 132506789404901) (lf 132506789404901)) (lf 3244349))) (node (node (node (lf 1253521) (lf 3408249) (lf 1253521) (lf 1253521)) (node (lf 26941189349415) (lf 1035926877187506228) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980291) (lf 15235219512) (lf 13758980291) (lf 13758980291)) (node (lf 16175194289) (lf 118759067680816) (lf 16175194289) (lf 16175194289))) (node (node (lf 10134659219) (lf 98964972961844) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 9298140900131284402234) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308436063486509076) (lf 7969687072256372719630) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17114783927)) (node (node (lf 10805747853) (lf 1035940073407561804) (lf 10805747853) (lf 10805747853)) (node (lf 101717107974313) (lf 16107110512) (lf 101717107974313) (lf 101717107974313)) (node (lf 193520556703776) (lf 6789095455934860443670) (lf 193520556703776) (lf 193520556703776)) (lf 3195157)) (node (node (lf 6715398561535624495238) (lf 1035922479140995116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139650796011694) (lf 1135032458745413732) (lf 139650796011694) (lf 139650796011694)) (node (lf 909387) (lf 999895885037305888) (lf 909387) (lf 909387)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 119858445107246) (lf 11879653541) (lf 11879653541)) (node (lf 8412634141899923931268) (lf 1022418280012775438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584194661) (lf 127554087092256) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105872015) (lf 131953610063926) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062963875027697804) (lf 15235481688) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 111830139851395718072385586) (lf 104466221613116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118209782161559) (lf 1026922978548154426) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025301) (lf 15435874382) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068439) (lf 999895883829346318) (lf 135804653068439) (lf 135804653068439)) (lf 2056379)) (node (node (lf 1288063580033433614) (lf 119855693889626) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 102816351084699) (lf 1026932873280389196) (lf 102816351084699) (lf 102816351084699)) (node (lf 8707908163813707907236) (lf 101165136543766) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359023))) (node (node (node (lf 106501) (lf 3424613) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 1135002771931168814) (lf 12550791339) (lf 12550791339)) (node (lf 1646665) (lf 1022431474957811738) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 7969849213937586257956) (lf 15906676909) (lf 15906676909))) (node (node (lf 95667109314694) (lf 1080958477495304236) (lf 95667109314694) (lf 95667109314694)) (node (lf 11216124826914660876304) (lf 12482887738) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192777) (lf 6789140486433576091660) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 8560181070686570725444) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 14630821978) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 125358687682646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048106303450790821912) (lf 118756785979406) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 17114783967)) (node (node (lf 55528894308389) (lf 100067101294636) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021045) (lf 117655797940308) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755045) (lf 14899396630) (lf 66527500755045) (lf 66527500755045)) (lf 3424567))) (node (node (node (lf 204817) (lf 3441009) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 12080382004) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 15235072038) (lf 15638012101) (lf 15638012101)) (node (lf 16175194287) (lf 6936804530807277813808) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 12080021511) (lf 10805715085) (lf 10805715085)) (node (lf 3959840803) (lf 102261024473146) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 6936651389728249266190) (lf 14430134419) (lf 14430134419)) (lf 8523817079)) (node (node (lf 14698111123) (lf 1106040) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651925158) (lf 983136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868826) (lf 91269397528596) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3547567)) (node (node (lf 1368103) (lf 918828888426643500) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 1035945570093285462) (lf 4228309039) (lf 4228309039)) (node (lf 1080992019110461608) (lf 104463939911706) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3547567))) (node (node (node (lf 1646745) (lf 3506553) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 963869284357554228) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504331) (lf 1022431477239513148) (lf 14698504331) (lf 14698504331)) (node (lf 16175177905) (lf 1044957171152650288) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403111059) (lf 918834388467810358) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579221) (lf 13690847308) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 6789122473134578204686) (lf 48934106488855) (lf 48934106488855)) (lf 66528440295481)) (node (node (lf 87971266199692) (lf 125353251864654) (lf 87971266199692) (lf 87971266199692)) (node (lf 101717040857240) (lf 17046683768) (lf 101717040857240) (lf 101717040857240)) (node (lf 1876195) (lf 7969687076654419230742) (lf 1876195) (lf 1876195)) (lf 3326229)) (node (node (lf 8486322024707295297670) (lf 1080958476085887020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713411) (lf 1022401787203895308) (lf 13624713411) (lf 13624713411)) (node (lf 614443) (lf 999900283083882528) (lf 614443) (lf 614443)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 11677925422) (lf 15637815465) (lf 15637815465)) (node (lf 1630279) (lf 1022431474152505358) (lf 1630279) (lf 1630279)) (node (lf 8389501029) (lf 6936768495413189017636) (lf 8389501029) (lf 8389501029))) (node (node (lf 13758472331) (lf 783720902088310828) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 918834387595395126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920481182758551622) (lf 127558584352872) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007251) (lf 114361826410556) (lf 2007251) (lf 2007251))) (node (node (lf 963870386017198214) (lf 1135009369605242938) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9002857885867424759956) (lf 17046683726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 101164599672846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1711436586065756220)) (node (node (lf 10805772432) (lf 1035953267681312868) (lf 10805772432) (lf 10805772432)) (node (lf 9224218816401005428890) (lf 1080976068808933452) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731273252903) (lf 999902481436082198) (lf 57731273252903) (lf 57731273252903)) (lf 3506479))) (node (node (node (lf 1155205) (lf 3359079) (lf 1155205) (lf 1155205)) (node (lf 6862972516324592599178) (lf 95665565466670) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416069) (lf 15235022880) (lf 5436416069) (lf 5436416069)) (node (lf 7584211047) (lf 14899511332) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 810743599498428462) (lf 3288473615) (lf 3288473615)) (node (lf 132503030833297) (lf 12483035194) (lf 132503030833297) (lf 132503030833297)) (node (lf 131955422757064) (lf 96766418878476) (lf 131955422757064) (lf 131955422757064)) (node (lf 8121131061) (lf 14899773508) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780629) (lf 1089632) (lf 10805780629) (lf 10805780629)) (node (lf 101717107957911) (lf 138552827412566) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311374549144) (lf 5903633724897170210836) (lf 119311374549144) (lf 119311374549144)) (lf 17114587327)) (node (node (lf 88255274414891845003001860) (lf 11543363628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 125351037239380) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642341) (lf 6936696432321592819738) (lf 66528037642341) (lf 66528037642341)) (lf 3277113))) (node (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 12080578612) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 122057602654256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1974385) (lf 7010609521500759752752) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 98965106835508) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 1144016568389845050) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369477) (lf 7969669057857863204878) (lf 48933972369477) (lf 48933972369477)) (lf 8523800679)) (node (node (lf 120409073868947) (lf 16912539772) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653868811560468630) (lf 131956697071716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612375) (lf 101165002326036) (lf 140202699612375) (lf 140202699612375)) (lf 3227913)) (node (node (lf 88859811120682653817520134) (lf 94563637772332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911309487) (lf 8855464095949909688410) (lf 105015911309487) (lf 105015911309487)) (node (lf 1080992018976014504) (lf 14899429402) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342661))) (node (node (node (lf 2885787659) (lf 3391869) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 9371981916323250487348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 936853182742134846) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174948529) (lf 7969849224932702535736) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161240211) (lf 981884783251111990) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 13690994764) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 7969714093854136991758) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 13872496543863466164280)) (node (node (lf 103364831641740) (lf 126452897726542) (lf 103364831641740) (lf 103364831641740)) (node (lf 1531963) (lf 1080976068271784012) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 6936696430122569564182) (lf 1876069) (lf 1876069)) (lf 3522847)) (node (node (lf 3825541159) (lf 98967723868206) (lf 3825541159) (lf 3825541159)) (node (lf 14161633475) (lf 1022420478901846028) (lf 14161633475) (lf 14161633475)) (node (lf 1941707) (lf 104464342564896) (lf 1941707) (lf 1941707)) (lf 3260753)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 918829987132964910) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821732469624815622) (lf 1044959917650018318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 7231952429390097743908) (lf 8389500973) (lf 8389500973))) (node (node (lf 7527046280383705464964) (lf 11543814188) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 8412679167994082541622) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758518798) (lf 6789041407241773760524) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2023603) (lf 14899707964) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 1105998) (lf 2214797335) (lf 2214797335)) (node (lf 1499191) (lf 15301640276) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7674701296663068655630) (lf 1777753) (lf 1777753)) (lf 16980484285)) (node (node (lf 11476967587) (lf 1135033558861054054) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860085) (lf 6443139150) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108608413863) (lf 999903580947726358) (lf 128108608413863) (lf 128108608413863)) (lf 3260721))) (node (node (node (lf 122887) (lf 3359083) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 8412535051706494795828) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047094345) (lf 936838889090973732) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 7231952430489609371686) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 95666571952174) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328720) (lf 12483231802) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 131955422724240) (lf 14899314700) (lf 131955422724240) (lf 131955422724240)) (node (lf 7852564565) (lf 118761215164496) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563942553) (lf 15301640199) (lf 14563942553) (lf 14563942553)) (node (lf 101717107859607) (lf 126458467762266) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558312547387064346) (lf 6936696429023057936404) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 2081020)) (node (node (lf 125906229436579) (lf 11543511084) (lf 125906229436579) (lf 125906229436579)) (node (lf 1135011022429913260) (lf 1080989262411497556) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66527500738601) (lf 999887088541499418) (lf 66527500738601) (lf 66527500738601)) (lf 3440955))) (node (node (node (lf 1187973) (lf 3506547) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486540) (lf 963869282075787316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214723) (lf 882806688678707256) (lf 5302214723) (lf 5302214723)) (node (lf 13577312605488510795824) (lf 107763951239216) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 1026919680013271092) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 8412679170193105797178) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623812) (lf 6789095451536813932558) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986798647)) (node (node (lf 12684894363) (lf 112159246368844) (lf 12684894363) (lf 12684894363)) (node (lf 66524279119897) (lf 131956831289446) (lf 66524279119897) (lf 66524279119897)) (node (lf 17047478486) (lf 999913476418306068) (lf 17047478486) (lf 17047478486)) (lf 3195149)) (node (node (lf 100617059360931) (lf 963864884029325356) (lf 100617059360931) (lf 100617059360931)) (node (lf 105015844192430) (lf 1035953265466703968) (lf 105015844192430) (lf 105015844192430)) (node (lf 893003) (lf 90170691190816) (lf 893003) (lf 893003)) (lf 3293511))) (node (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155303) (lf 112162400469046) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082885) (lf 15235317828) (lf 114912724082885) (lf 114912724082885)) (node (lf 958547) (lf 114361557975096) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 1135007170581987382) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 13691191372) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110881991) (lf 6789140487533087719438) (lf 122610110881991) (lf 122610110881991)) (lf 13872496542763149099064)) (node (node (lf 2214780943) (lf 139646433083399) (lf 2214780943) (lf 2214780943)) (node (lf 94905178124558541550600218) (lf 112156629172300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076773038304280644) (lf 999887088273063958) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162407)) (node (node (lf 7046766629) (lf 819750794927980590) (lf 7046766629) (lf 7046766629)) (node (lf 55531042054213) (lf 15234859020) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958059) (lf 107762877497376) (lf 1958059) (lf 1958059)) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p29381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c6e78d868e8f1f22143c7501d83e63142806c27d05060e62049c055201a024a721c05f00c60ae2709c03b007a384c721857d1c7d406e32585a490232044442881f0ac540667b08478a02f0b741a7501590a620c2809c3d314f91d5e431875700a940068008054a02320bc435887aa01f09fc0f4477190e21dc242cc87910b21a3a406c80d13620e7c4d5480d87420e8c52047598eb201523cdc80d0ecf21cc3b3475f8ebe1e6c157500da00e1d52805c13502251ebe43587aea0131b0442dc86b10b61a3a7b8c6dd09e23dc42cc500790e61d7a802c09904bd400e3fd84e08eb31d6408088490ed540063ab88630fe93ffe0a080729ffb2d6c30f89c09ff7087c1d0837e9ff30ac47fbc64f05353fd676f86bb0bbe1c4a2a2c37f1fce15127f9c4cb07ea10927ecc70d0aa2153c2fe8fd89fe33f342a9860b09a613441158fef844e00aa7f6c0d7032e01bc25f4ee787623b9a7f5c2e505c63e4a7f4c705059a052c780853f1fcf1f143e7881a9fcb1c1c1e388269e273c4c4084fcb8dc23f2a7c0c0d5032d201e4358806907f17c432d8f81107d3f8e2f88841092d1fc641487f09fc31f3c3e2483990a620e27b6c5f11eda1f027b4c707078e3da2441c707059a0f141bd472791061eec38187270d0e0dea7efc8210ac93f7678b88749fb7197415082969fb31a7439c4fd7899214f27eac707029615027e9c07105851f963f28fd190f220823f5c875110a1faa36bc6d70c7e1c927e7c0cb01553f3630086a70aa53f2e08583349f9310642cc4fc78b9e3f1610a83749f8714341ab4fc1889e01ca7dfc70f1dae0e5c76c82e305ca3e5a7dec6250e853d567aa80549daf1c3c3048233046a3b5a3dac8630f69210642088790fd91ee640e87b89f771324279459f8b3e174a7dcc6390e49211642285f09f2b1c3c35582e305ca3e542aa4fb78e1e153c35583989f6b1aec534474b8e9621da3a8c7511f6721d438a4fb1845e182a7d7cf930c153eb6387822f07b619541c8869f0e713ea631a8fa89f5708a41d88fa9813a097a7d3c88510211cae381872a9f4b19143954f0b8e1e3c2a413c6db0e511d363a688269eaf01547ab83648a6703bc08c45318a4213ca15fc53100de14ca15dc2bf00d20aea6c2c10b079e07446c2451b8dda0d5a28ac51b0d3a14527d1c6470e061b6c1e887269f431c0c36b863f0e4d16762b6859c9f3f0834103858c9f3b15c42ba81e89ec711ec7b187e30d123e6e3a8883f0be120663a688189e0b187425ec703097a1c4c43a87511022220c78244bd88c21914381867b0cfe1c9425e853c9f3321e44094f9788de3e56236802a9f2711ac233802a9f231c9425ec4bd10253e3e3568f8d81120fdc07b802a9f170ecc319825a9f1315cc2ba802a9f0f21f43f3c8530fcd3e1632e8f8390ee21e44264f81910a212a7bfc6351e793df638187269ef718b43054f798ade1b14315858c9eef08bc14d4f758ade18bc79e4f73813a09723cccf5d11051d3e3a7879886df0dbc2f84f719072214c4044f6f8be2205c7b6c85310893dae04e82609ed30b341bd4f6784420b341c14f65898a13c2392c7030e493d8e29e847b1ec3204444287e29ebf20447aec88510e91e5642987949eb702bc056801f00ce04527acc0e7020d0d8e1b180551eaf1edc7aac8490eb13d4e17086ad01e60d427a8c3ed084d0c7601d8207033a0722189c3130d320c727a7c4cb0a9d03ae07680eb0d593d3616b83909e97044c37681149e930b541a84ed38dd63b4a7a3c69f0d56144a7a2c039027201ca2d0c5710b42182a7a1c19d038d3d060268f409ddb0e847764f4187e6109279fc443088a122279ec70f0452182a79dc04b041601ca79cc20106c13cde2a4860a9e6b089431a8f3388d2182a3cdc8730f353cc622284be9e5f013422480729e5b094c1614f2b8ae21c2c37186ac9e53056c0af831a9e4f059c0b5831a9e47081c7914f25827a065a791c04b033a07aa3ecc8710fb13c861c1818f0f7b1ef443c87728e371c043dd87c30ea21d3443a88190a7e150433f85df0e3506361e480a503191cb638186db07a61cb278fcf1d0e3621d43a887bb10ae0dec2f6868e9e3b176c2f0868f06f63c6e42d886b0f7d211e3f485f10e9a211a78cc4c50a4213c278bc8850f753c5638182cd0db60e0c77d87269e27221440f44bd8e96221a25bc4b700d612f276aced50aa93bce2b586c10c363bca788c2d706353c3e04681ab04c13c3629085628b1715bc2c54f0b87260e5434c85f90e413c2637686ac9e0f1c3423485529e0b1c0c32284610e4a1a1429e4f038e1218c423487210d2e154a780c14b07053bfe76d881e9dfb1af430f83a30e293bde23484909ddb1c0c77b875110ea3bb43de874b110e1ca4395867b0bb21c52776c37d0d023bb277dc8871df321e43de4ef78e061eec441837d0d0e1ca277ac2c906f53bce0d885829de310047494eef894a158a776c37f0bc21c52775c44f0ba93ba6381881110261d443a58875110e1c4c2ec87249dcf08a41ca4ee382960884771853e9dcb149c1ad86f89dc71a341c14ee185ba0f9a1b7c87910810db61b7806d06d93b7e38284c70a793b76382814b06fd3b6e44288829db3154c35583969daf154c76ac4d109a600aa769c5710ca607942d44ed187e610b2767c6e70e71173e033806d058517362e680710b9d) (ReplayFast.packedGroup 6 0x42662d586f4881718b4205858aa0db18ac8365079880241e284bc081015142563a58866a12704cc0895091828214e2847c6b30b5e1bda846c229072d3f7e3b88fdea11720bc40a5089875a0e5a750c6b10a4e1dc443386f89b47368c0c58ea0a10f0a6c14e822d03d54216278880710291e863d08754a107416c4445081845e0e4283fc3cd0f8a411a83ec081015d41ee2d78fd78c323f5a83cd02f1e3941de0e18314a0eb221c839cf991e3941c67af8714a0df187c38a47719f321d2c439410d821a1dc43a4506d8d8a162a835c081015541a61648382a0cf3c4c2b250658afe418e26f88011065418630e8712a0bf3d7c38b50518c3a414482ecf5f0e25416e164885aa0b3033405650578a4e158a82ac17b0acd414e3a68562a0a31324827c45d0a79413610781cc8ba3085c2e8504588c214f2817c4df201f1ff440a500d81de044a7fdc6b50a4e1bd27fac45d0a813fc63aa87a1055d3fa6265854c9faf10042bf4fc98a4a1bd27b8c22107053dae2b7858b0b1e1a4c364820f0c16091c0e24f67842e17527b1c80709e1032e06580ac9eb708744214f2d87da10a2790c5af0de93c7e29186f49e3b117476f40938e0a3d8a017c02f01253c563868ff08a8b1c1c2a24f018e0e3c82771c3c91dc53b663808f1e9dab011c8224e918ade40ba442c56d1ee121e61e28fe890e71c047fa48718e1a3b522eec5dd1e3921ae36e8fc890d31c3c76c48638e0e3c02430c3c71e29217e387900c90bb1c1c74848578096403a429c7071ff521463828fd6909301247ad48458c6a3daa41bc3c31ecd209e3818826905b0344796437f8e0e0dfa2bfc56b0afd03fe01880fe8b3315b42cc41b5806606d20dbc033036d06ce01981b2880b00d42024403806a100a203c035080d023e017808e812300bc048410d808204320eac04303a9075e02181d683a7010c0e941018062040220ec0450839107e022841e8837011420d47298e061ca22cdc56d0b351e1e43c8786905321e4416475b910a1d6a401c885106d1fde44288028f5722143d5477b90921dea3cfc8490f3d1f7642487f68e8f218c3a347d390c61f4a3c0c8630f011da643187688f9f218c3ee47b38f9e1eca3c6c7cf0f191dde3e78776901720a44054801905220023f4c8290fd11dd641487749087214c422483d90a62142417c86b10d11e9e43587a68ffb21ac3fe47d790d620ba3e6c7cd0fad20763e6883c8ff31f343fc47e18f9a1f82169c81d05a520ee40e883a8f9720743e547a1903a1e823c1c81d0f051df640e877c8fa321cc3e8477f90e21dfa347c8610d1d1e8e42f868e8ebb2174347475b90ae1a3a2f8c8430be10b4e3d182d280ab1d7402a47558eb601523a9c75500a91d263a98054801b1d2400647478e8e0032825c4010c321afc23e808d04c241260d585828f8b1f143e7888f1ef9411e1e6814b06fa1a34381837f0bde1a1c2f48f7d110e204e43c88130a853e963818fa486f71c1c1bd43838e0e0e0a1bec70706f90e0638383808e271c0438947198e021c622a0c7050a8114f6382853c8a7f1c1429f45438e0a150a2c0c56b0b01160e2b58582a073013481c5037808e40da805c04920153f3e0238fcea03715c480d4fab8c6a3eaa7f9c04d1fe53b9e3878ee69ff308947fc4f4b80923d2a7cfc56f1f3d3d6601c8f589ea301347a84f8b84523e2a299c0490a653d3e3868f4e9e9b1c3c7a64f43840e3d0a0f3c04b03cd07a602581e883d7012c0f541ef809607ba214c04d085110b6026842c884f01342134425809a1092215c04d08553b460268ed08e731c2c39c4ecf8e163b3a0f6c04b03d9071e01d81c68aa31c342a8454f8e1a153a1ccc70f0731155638685548a9b1c342a645538e1a154a0d4c57503510fe62b983f8815f011c05745a98ae216a208ac049022904660248118822f012408b40ad808e02b2054c047015102ae02380aa813f00dc04f41078072041a089c049022516362b7858c8b2315bc2c845a78ae2169a2d2c5710b49168e2b885a2838b00ec0e241cd807607320e4c03b0391072e01d81ca881f00f4207440d807a1032209c03d0825104601e8410882b00f420a43918e1e0e421c9c70f07250e563878394872f1c3c1cb4efd8e023bf22c7c56f0b1d164e2b785928e431c24390503b808e40ea573c70115cd407e314901e9f9b1c347e64f9d80963e72420c8410be1411605480832087021430547bb8f76221443286f4a083180c11a82330d5a40fe26684cf005540f600f84d4a077033481b503987e6109a81bc085015540d611783d7053540ce023804b05312b9e382870715cd40c630d81b1048540be2ba860303920972816c45b094a12726efcdff0afa377a815c2290762057412f4fd18092012c1ab4dbd9b7a35f40c28cf88ea31c043a846df8ada190c36f902a8e4f0f2c39348779fa221da815c1d10b351c9e32387010e4d0d8e09283629f671ae430b87011f6540a635c86170e2b1c0438a5027845209723c5c8530f153d762308ede9deb08a41304e3d83a238f238bc7010e2d3a461108ef484e7073c15082728e4f1c547ae87269d173a2c74847ef90a61fba745c57d1d154096008800f0a9205623a8c7510f75408e248891889f713ec3565021807200ec16b83ad063520c617c87a99062214c3d4501f806e00ec158822504b91e26417886b0f11)) (q (ReplayFast.packedGroup 6 0x494e4018874a4a321f441e865a9f2b15542378f94a49f132c2894fbf8a8e3efa926c45b092d492e2db86f4a493222441786f4a48f486c2c05245a4361bd2921c6f521361662920c2db01d60c6a91fcf7d0bd20dea26cc7a7105e216c17d84d90df148f6417884ea4771ba42d1523985ba0e423aec8430eb948de80a8816a46b11f43f48832a467084c0e65231889e1052917c2c70eb548b64118562a4571c2c373922985aa1ab2913c4ad0cb5489610f837aa44706740f35221838618bc12d48299052213290fc5b70b02486c37b521d8b6e15fa90dc82910cd486606b8196a42f3b6c7be521585b6040c18b521384c6097c0dd822b005548460848f48a41f3b6c392520d8d7a482e1cf8714a413132c783512b8c5e44aa8a1c70f2285481e35d871283670bd40d9520581e603c43565203845a07843298296892717cc2fe848c8917124c2fb848a8017002c202520185b20b7c1b551ff85c608cc1cb51d781fe0d843dc876c8eff121425c41d38efe475c0e951fd8bf2182424751fb8d92164a8fcc6510e7147de0368536a3eb0364260518f80da463a4f5c9eb0a4e14944ef49eb93d214844f551f38c6a454a8f8c13f0a6d47be0388069097d3e163088f84a3db036425f91eb80e20b028f4c6eb0ca607942d251e78bee182412d44878c661206363872086ab1204243860a869b0d5434f834ca3cb20e43ae51c3818e470a8f1c0f50d59478606e8100a3bf06840e44311842600940758311068316140e4400781fe001c047433786820cdc3564347868e1ab28eec60b010602aa8edc77d0ed9476603384b8a3af099405451d58ce212fa8e9c079018e02aa8e8c6a90d360d4a8e7c6830d1647367be8efb06f5472e10781c89f0b3e1438951c98422071a8e3c0d51e493f0601e8fc0a38b1c3c384880d901a29644e4839d1581470e03c809ea383132c28b51bf901621ba8dec9c707422afa8ddc5d91ef946e678d885ca36f1d6c4324de3816e02d46f14ced818602e46764d47806200d40198d469ccf04e418d4de58676045a2e2c755107617125e5cde51cce15847314a79a36e29e43618bcaa36f1ad435b8a6ca36b425438b51b3a07e145a796c4431e5946c64178888a35f06640d951ad849e071a8d5c411091146a601e80370919469e36d913ca34b187c38c51a384520e52165c699072d06b616581ad05f9463616e918ca34304c408b519f819202b2679c18519e5467616e8350a30314848c08530a33708bc8a351998d621c5a8cbc6bb20dd465616e83d90725464e2908564a32318642c1518f80ce0b028c6c3d7231708bc1cc518987ea13528c3c45d08f914be7aa852e901f1b3c394452f901e14ba8c2c1e506ad460e0778114a30315943fb881ea2ff1a142f3853ca2fb0b1c198517b843a09da569c22907620e42565cad3094a2b2a8bcc5ff07313b761108edca2ef0f3455e5169903620647f0888d22d145d622a85d6a2e706c43608580a2e30f4c413516f858e216a8b6c14b229945ae1ea8728a2d30f3439587290bd21a1c1c1516387aa458a8b3c56b10b545961cf885ca2c7191c39551618d761c5a8afc6d110b5457616f81e8a2b70f241108862a2b3089412f5157844a0a6a8aac6c90d59454e112860a8f43063c13c80c3086607d4157811f0f4145460a58380a29f06c417c514d898e14fa8a5c65507b61ce22c1c4010b0545260e1831aa28f0eb47a65145875a449a8a1c2d720823d328a0c4610c92128289fc45d1fa941de3649076a27b1c4c3cc8728a27741041cb51398dd21ab289bc6c90b1544d62f5853ca267187c3895131821644be29184f2a25b04bc089512b83861632894c6e90b49449e16b83929eb719247ad5125846a0e52891c14b070617bc7ea51218d7a1c5a88fc21f0742220a88ec82f0df109de052864904ed446e0bc817d1b3544662ed8712a22f046429980f1072544563ad8874a22701c40368538a2233d7c7ea510f8daa3a82886c0a50c9240b2885d0a909e5442608586e10a63131429851078d624182882c10b1f75440e304825ea20311840528649093943fe09a8116a1fb16ac2c64f8f8e6a1cc47c78f3ca1f704fc29c90f980d6065a87bcf5f0a8143d609e8372a1e713bc75e50f180ce1302877c2d7062d42361d8908ca1db36b40bf8d30a1d704c408950d58c8a3e9425290d5205943a63b38752a1cf070c3178592a1cb1aec8308f5f1e39438e0aa8fbea1c311a485e50df82aa3c1a86ec21f05920e0286dc63321b30ef439050d784520e4286ac1830acd434e16b86aca1a31aec290871710ee1592867c635013a124a866c7fd105e216c27082ef0df1400680084b0a19720644468728a193185c35c8712a18f0ed478550c5810602ba861c2291e993ba62638ee8a18311a42a650bba176159285fc3f1081942f631a809d091d42de361885a9dd31aec3b88ee90a7a221c85b50bb9042207c3a58edb0e26176439250b99db614f485bc5e70e4942d62d584170b4542be40c853e8b4f168c2d385f30ca63e7c85781e6a1671e6438a50b183420712857c19d0b1942b61f68424a0a74184252905310fd42ae0bc84f28fff186429086bf098a100426f84790fce1ffa854c80b0f45429e32886e30b52168c10685d6814f08c4053829aa14b08340f350a38d764182850c403213f1f3402a509d90d61bd484dc80310c9) (ReplayFast.packedGroup 6 0x4592912c2c9073a4892966c5b725994cf61ad86d50ded44ee387913a8127117404946058c0a4d5a936c61124d94b8e21892e28f3707e43cd407f827201fa8ebc12523ad427636e909ca2631b8489850418e1e4102771c7071dc51f1636d87c4a4fb0edc93e51cf8bc6473a83cc6bf20f13a462fa8e90a67719449ac531d8dca4cf296fc3bd263946be09292dea2ab15bc8aa41f383e646ba969c13925a506ce0fe81b2a11f1b4484752958c5a4a5298cc0d1267512061dd8480a5d70ebc98c434184260d02097c12f25d54876307921ca6b718ac94a486b8c8221aa8d6c20f2359378e05c8de299db03146764de58266379242bc20910ad20de3838836905b08544165223840e488a944c443251147e637191f8a1cf1b248734f5188863d427a1c03b1e851f161e387c51ed14d6637190a4a6af478c0448158a6ab05fc68c535387b248e2993c2db264d4d467c98feb029a0e5a936d0b324d94d3e0a1908c8203049c0804fef813a15bc2348f150922182c0a7815308123fba8acc2b122b14d367f088810e2d49f636481c3108a49f4115822700560b6c081831aa6974bdc2d153499fce0e029a3c5d90bc247329a2c6eb0b514d0e052864907aa3df444587950fde4d0613c85ef09414cfe22a8538a67b19448fc850d0b513f0e76981e51f853ffe10a8ffea677083c12782c2a673083c0e2533790b21eb419753358c621c82999c07100d6093c8d68021013d44de0e29137038d0a46118829120854cc6066906aa65f18a433c4005806a1f4c3ab800508054cb62f985ff04b54cae06680a8a6530224043860aa64f0b64015415782ae00aa869c70f21a54c968468f3d02a205347c4532388b611e2990c5270df21a1426f429d888a109a14ac29d0bfe0a5298fc56d0c6e3e6a949c62b25254c76569863326371a6439053199e9a1b1c2fc8720a62f223c39553158aa2154c265855ea62706f40d4531185ba4202987c0c920d5368e26585570a9934a66d18d28a61b1b74291909c811708ac045530b9a623b0424a8ebaa613192c2d14885883216bc44251e1823a47827a5cf4b25b61ab2983c50d02290cee099833b02254c16311858ca3c703dc8f1530380da01a40cb424b8496182a980c44700e51216225848508194bfe39b855ca5fb007c0554263819a02aa12cc2590bf2098a97dc14106e54a360e2928d03914be62248424a50f4a1c3ed515585aa455297bc3ed0886103297ac0bf08ee0242979c0cf032d4bc606480aaa5df481408a434b868a0d2c35652ed826a0452975c0e702294ba610c83748a6f114429b52e780220064039430d801e005c0394301861a0c0435652e580ce01ac29c52e3808a0fa485043038432174a03fc10706060c3c356407d80fa01fc30552e18a024b82941c20725051d660188758a5c304d48c147d188620fa420d8403090f1f443ed42878772121a13ec27d050e182a96fc0df05ea03fa95cc1f725714b7609a850102291d563aa87b906c11e6e02184350b2e1d543c181d68a5b00a4012841100de041a080c1010f3614b296dc50901e604528f8c0ef201543e609f90f923e106de0f98199036d4b6610c82110b194b5e25f84b925ab189c24850ad888642b2969c30f06e94b4636386c503914b3e0408f88a027404c56183c51529404e1e69012982f02d460b4c358cb230d286cc6330d2a4362966c5b117794ae61928360988b16c45aa4b978ae2311495c8401172e40762d68b92988b16dc2d78b9108022f0a61dcc3b203a31128d7c2f7235d4b2e33985cc98b707d47f840c7818e316a964c03b006e0982963c075011d399e1b68e6706e530ee0ff81f918752ff605d80c317f9001e3ab87530ec21d9c0034bad975a2eba962c7cb0ea94b0e185929e98b701e40544c47988e316c0fa8c50988f080c0fc8c46a58305042238538a57f210c3e08380a57b01a40338374a57701bc0388374a57315bc2b88bc717832f042d68bc4a56f2e145c185af17014ad62d68b60a5672924528840114894a7e2b78575253d2f8e63386f3191d2f865f08bdf0b6e2f8a5f0c5af0b622f823d2cf170f493fc60608ff0975b15bc2b88bad0b5e2eaa958c4550ba54abe39b8742a55b30dc955cc850ac2323a954c56f0aea084c0e450658c32100483252a7899214fa952c56f0ae6104294dc03925354a8e2258410a543034c25c529f8422072294ec6c10afa0be294dc0e900f63e2294cc4530cea4a5e06c84bea52b0ef4949c6c50e414a460a9814f005544ae364912a8b3f11242cf528f8be617e414d528d8c5e162a945c1350a0a111c29a459f841a167a944c3ed0821144690281128a17142c28886aca50f1d9c07f5285a40a04621a3cf4b068e044a7acc12f1eb14a0e0ce81c4a5030b8c1198390a14b16a485285a2a4ff164c109858a943b12b42558a1ca4fb18b42048592a4f718d4130521d8d66487293cc0d101b2123293bc0c9212d49d623485509f2b1aac7ca52738c1208cc11a8870a4e313242a1511da23a2222937c3d91d9d49b636d8f7ca4d708440e652698a4e3f7a933c8650df121ae2b6886aa4cb04c408a52638d56151c930ced70731497e3898f5f208949767899056a4b71c4c84a86f4a0ab12ac230863b0c221c4c43e887510fe1fbc7d3874d093a41542a052598aae1ce292bd23d0cb5427631d856d0b62427292ac133022d))) (q (q (ReplayFast.packedGroup 6 0x453292ec4ab24ba3d72a4ec3b52621526e09f8196a9330ed41149352a92f0a840d58258a92b06aca49c225108952469178864a91f0f6c840522f8daa48baa46c2d5020a0da418b548b8ca2168aa44c6d3236e3c7a8a9c63321b2454aa43c44d0829211e32488472645418e29386b5285216dc83190150d0a21b437a5413898e504a408c4a510223c72a42c03d0076164a9f6c56f29094ee69dc93eca90b434c16b84cd22764fb40a881bf207d4f0e3728512a0c71ad4200906328513c4e7898f1ca18708a438590c30e6a4f0a83cc4c720f1424695d9090a90747c49aa548189a63c1aa3fc22522ae4e848e9819d04b951f6313947b88d2123aa3cc155075a05caa3bc111099e03e2a3ac1cf203551ce2e391e8a2bf15b48af54718a463c7ca10d46309bd45260e191fb28424522a37c64f07cd1fd607f87690fe93f160998fc4889f44ac339844ea8db3d7c864427f84fe1804356427f85b209faa35d3270d5950462629410a8d318b424654678afa1012a32c037007205ba844c2d72111518e2d583fb0b15518622d8842a8bf0614699545d8c92210aa2dc6f509ae4872a2cc5ab23d1515e025804d0b51515636a82c709b1514e1d890e2a8a306741a9544f833a07a22cdc6370b621b442cd544d875a438a927c6e5249d512e1ec93d6a8930fec9d454478c5e163aa19c2c728655116018803509c9510e3fa87d3080951062d886d10ded50fe316858ea2f30b741ec917924dd4e5e1ec9396a87b052c9ea54118ada5042a1dc231045a00aaa1cc4a7264550de07d84e0a86b186c2bf480189be20043d1543398ca1362a18c4cb0d5941de3208f9a889f0edc36490e72256070c8a4907725b2113c12c80991e8950be0148409271550b6170802a9e3f1ad478f53b58d6a4ed2a06c6b5281950ae31d9418a853100490e54278822122aa12c1e5069d4e1e8f493871da5508e3188480997b3afc23b8cbca8430fec07d84e49e3f1b4c78f541f80de01b42eb541d8c2a06c42db921f0b021a1c418541b8c1e16dc32d5419894e196a414c63b0b6e183c20084a7243a1fa6414865a88fb183c26386b508ba10049df921d028620cc3f4880108fa505e272808d01f605d29a4d349279150563df85430bd6216a634cc6924cd504ea0293c8a8231b7442d540f839e0d641a7540d8ada1b449c8536f85b24dba9eec4c70c7a0884383861327924f74341868b2809502e32886e30b49502610d8842a80f03a408354058e0e205440d885b1fc217b41c144d98d6a1362a01c44d0819500693e93c2a7e349f49f853dd88ba4f729b7c22726dd4ffe2fb860904c14fbe1f893eea78715bc31790e727864fba9fed1d302e54fee11681e103514e4e9c98158a7f300ec01b8258a7ef05640748176a7eb19541ee8ecea7e719442d253eda3f64fb42c653f1a1ce44ac8aa83f127d944be369912ea7df439c89593ed889e1032013c02702b14fae8f18158a2931b248a453e984b2058418953e788024f1a799c6271e6545be36a916ea7cb04cc97453e38dd2406a9f0c0a51a310ae6036806705714f7e068809ea7bb3dbc9e453db8c42210a9ecc161061609621f7c3ef08e134766cb817f1a394d566f793551b214f5e1d590c2a7ab131c2308542a72b07449ca53d380d2019c1b953d187b64f3e11783949f2b49cc7ca8396a79b153c2a886ab0c120e5a8c5c3db23154f2626393c8a79740543f3904aa43f183c90f53c988ba150a9e3c60f0b6e4874414865ca78b1d6c41553c387de182a9e0c3ef08254efe35f860f0b6e131c200845d0afe48dc2a153bd87f612229ddc63d0cb9365668d8df102fe36529dcc1bf00554c461eb931098af185431e821d18ae210a9dbd38b27321032221c3ef08190fb62c6859108860fb4316840ca76b1b4c29186f8a76716ac0d5858ca76304ec08353af809a108c01553ad841607a29d5c4191d754ea6251848a9007200c42551858dd64612634cc6918ca1d6a73dce831aae137473d53a7898e150a9d2c0d905854e8e1fb84d49f6f3edc3048550a7430a5c7e7829ea73f402c28e539d804602aa9cdd2831dd549fe93f85d50b154e669c58071089e07142c65397a47217fc76753958da218dc2d8859b21361bda631cc632722219a9c9c02309a94e4638284c710b13e7e7cf8eeb8b1a3bac2c9538f86e60c629c6c6b526194e2e2c9927f0389167641c859ca7133e6c4255387843211242eb53858f2a1ec2139c64b0cf209cc80d538383ca4d741ab834f004e4e060998114a6ff079437591e9069e16ac1ac86f6a6d716ac32e4f97a0fa02bc0418396953b1b3c36d8a9c85b7185c35c858084ff1aac16d8f970aa907669be822705b206ec0d483dd04fe07648f3936b0a9a1a5c733537da6ee4a442a7855109a64dee237802aa6f3078c0d4537789a211b42a6537588d2027431a84909eff11a47bf50f788ba43dc86453739cce0c529b8c02907ea4cea9b7c1bb03514db616b908ca6d74dac355854ca6d715442a6869709a20c540dd9290a6d31c547ee8882a6cf18a4114825aa57f1c1c95f5365843a40c29b1c5af0dbd3f6e32991e903ca16ac7ed5361845248e29afc2250c52182a2a2c14b0e561ca42f485e70d0a15129aeced325f247a293dc6c10b6e4cf28e5c63524f6472c12f5359874608741538efd20621e3444050b3a1663df29abd20d1fba) (ReplayFast.packedGroup 6 0x1cec5a6859b161502860ee873b169a02845088fdb156e0b7456983b5137e0aec8ca8f0b054e18540a18b3b0e0a28445858f97014a11849ea8c0b2a053f6e508873b169a1ad41e48fdb057e2cb42918b0b014a348483e8849015a37346cd80c902f237d27edcb0b0b362cec2eed2590bfa368a2cdc3c9029650f49ee881b15ee3f84a11915b0592293a050c1dd0e76527455b80a1165a131429186d3261a3b4c8f484170bb90286383865527ea1b9c0ee873b169a1ad492c8b0b16761184a1e84c70c7624e449b88170fde166c3688b4b03ca3b4c7e1841708461284a1680a104620a7a2cdc817107a206440a89370b360b1416f82e10f46457c2ed8b4b1da653347ed459b902a20bc40b883926fe2d2c2cd940f28815486324845b1f3552e63868c8f297234baa8fc64f0e1a189ca5754f7874253dc8cb551d87b22adaa8dc81728bb1184a2e5519898e45a2a8bc939126e5132a8ac5ff04bd544e311858aaa2318a412e41df83be0d3aa87c6ab285a11b42aa51bba3761c4aa71c40907f14dee9bb937b0a994fc60a9846f0aa94b060ef93a0a4c3191439241dd83ba1cfa908c5bf23ad46fe10291d6a2ab18a412f50778ada41da5efc5ff1f5124d62d791728e4f0e8410f861f0e4d07765a881dd126a1b9c1ec893705ba3f440aa9260926b07741ec82dd15a61e4e35a8b3b161626fc30f94be889f145c960851c854b16dc5ef41dd8d6a113c0ee83c107ba2adc5a88a11054a217452742a587ba28445a883c122aa2cb429184c504421c1c49c8935126e1b9c385831f0d6a2c2c0528649054a26fc9f88b490ad6185c4428b4b0ca231c43c9887b0be209e48308459039e2bdc9a28635013a42b424842a58c9202943698523098a08841d0935f10fa21ec43a8795100e20bc78b827704f244bc27893b51e3e0dec1528121059e1e6a8aac3dd1422088438386e70e161ad426591551692185c908887d161619248df5211a0c2531c57b51bf8ad6210c22c8da283bb113c90894e303b931c63698523098a201c41784f1216a3c7a2eec5ab237e13c20eec2bf0d6a2adc5a88b2d149e131429186d3073e0b2463881dd14220f242ee935698e32adc52782c916a20e7c38389bf077e31c49af5211889e538c15f86e70d6a2adc5a88b2d098a148c3698b0b242221ec8308af708d24d7c4df9375217a112c95294c514224164a86c3c9014a34829afc3a1232d113e373870b0d6a4d7c22783c107ba2adc49b893916a22cec508885d149e4fc4a86485d873e2172a86cb511692432443a8fa720bf3d745854c7198e24452227c6b5089e417aa85c14b0e363b7282fcab716a22cec527916d073e417aa84cf5f229946fe8df8f1ea61b1ad45a68b2d16964c34585444fa6be113c3a2546d8826115a227c6e705aa3f443148ab716a22cec227916d28da2d22a83cf1722a154160b8817700f60562a81cf5b102d540610f83c9054e09da9afcab7137e2d4459d83a1232e21d47d3916c9dbb0f2476e4e9185ba15260aa908c83bb1b9c38682250caa4fd41ee87451ff218a480f82b1008e474c14b825d03ba077c748935f052211b42a49037207600ac064932f062205baa7fc55727e950b616f942ca06718cc38682250c9e0ac48a9903304b6097ca7f831d23a60a62a7fd0d90c661c3436281bd0d5a0b84a7e41d98aae0edc11282b1203e40cc0ec52318c520f7411282b11ff2474c12f4415a46210542258678a9fb1824236846f259200aaa7dc6c50b1953e637286aca9db53b43008da2a9ef3f7442953b9a90a4ee2a72d4e50e7153cea7986991f793c2e0aa8f0b0e6e4f32a7ac4cb0aae1552a79d4f30d2e3ef2a79c155072e53c63048552a9db1c3426586ed29d953be01d8039063553b63639228a9d71c842fb8da2a9d3195492c54e7a8aa1efa92cc6e524b153963268744a9c7155c3a2864d1d9d160e1ac84010d6a1f5c3fe85831fae06ac379831301f6139a83ad0750e5150261cc869f0e714d2e325934a9f7b3ef4390504b8fce40542b586192812412a7c8cf911e3945263179148a697171c9a5858aa46b186420086250e12193c1589153044a11648f3825f0356023491a8582a2d3052c8b4853ea9c3206478e54df90b653767cc91348d1f1c0c34754db8c8e3df2a1dcfcd2876154aa6cc6eb2035485e90b8874a9af1d2c38b54d58e1a193c79a540d8dda08a47d5809d108a199c339867723960c742d2848b00523d44208855d089a144a91fc7bf247d1a3e8e7868f10b63f8491fc889247d4d367d0940d110d473e2f691ce90bb4d3442e54d38c9e3ec2a68c64f26bd533e28b8515099a109aa66c231275d532e38586551f6153260aa9144a98f11a46d151eb80d647aaa62c70b0caa3cd2a61c54d0d3a1ce2a60c4d910f552fe82e8f5ca97b12cc20854bb82aa3b5aa5cd0c51e6552de2e38678a96b029469854b382aa0f648a25211905e201c2919210a9630edca5354af88d23c1c7e6943b89a2134ca1d860aa353019401e803700be4b5c8d45211a76a0d6490884f2a95b3f9c8a654ab85ae0eb4a47541790ea3e9c43d87fd10fa1f9c26393c90802050ca0b91869bef348c6ce817f1bed52a636483ad0dca4fb2a53c2b1294b08947d45325876e0b5c1149325108a06ec9a854a382964f22a50c1ab0d8a43f29b0c3b326c1419e8338f5ca14b4ebc852549fa0ce)) (q (ReplayFast.packedGroup 6 0x539c44155298f26549c39a8ab7059a1e4c1e08c63137e18a4a93870b127224dc05086b507be089415894a704b62bdc0d5861d20c2483443e8a4f202a50048c88b48aa4f1e4c05083e2aa4b4d1c8595217898e485a7b4c8750bd23c5c7b451398ae244e291dc6532475548e374858aaa3b192c37485c70b45545e1668382aa071b54291910490c70b343828862a87b1d441bd511f87421d4488f5217a87a176c2f192170e2553ce35a8401111d53b60a18836a41b1c0435a835b073e48349b4887b0bda515272dc6110e021ad4389911510fa21ec80a882f1cb52f7e5ef8feea90304642999480a9bf189c8d454cd8c9631c2a5ad3af0b5150ce36a835b286552263088712a8e306c490f51158ad64454864545b8a721462801c4592005162e2c592f70b4d4f169e29428a273132c89c53f388d24cd49dfc6970a99473e1ad83c7059a1b3c383923f239e515299bc3c7059a154c0a194710e514c6e22284b8a16b116c32d90b5092d44d643d887510b63e9c89a48098ada4c6a2cec59d10114c6e2d8934ea49f474c998848ea443050c783512f8442548278dc22524413c2e2ab924e9cef3f949f388890bc6216a72dc6b50b6e516a631c21f07424d7c7ee837a911f16dc922921c8f271e4c78d888f18af14ec1bb8c57076a3c2a447cb3b098e1c140508a890daa1ad46318b531cb6223c15f8b2d0a4631ec4138889100e20bc42d912f06464ed272dcb3b18c62d4c05083d31511223e59d8c6316a63c6c3c980a115121b544478c630e862d4c26387051e361e4c0508a890daa24e449b86b5269a2d2c374940d149e0db41ad8c5d266e4e440e78867203616ac99e488f876a0b141639081149e2844a11888f15ed318e78d879301421cec98d82bf165a148c6318a89076a39dc72d4c63965a148c15f80a115121b5435a82c505ae293c1b6835b18c64ed273bd48f079e284272dca891cb60b5c73b4e5b969a523c5698a11137e0aec1538e5aa6372d349f98f1b01422a241e78a11045e2d343c983b526360e54315863102862d249df8af6a6370ed41e78a112636523a9f9c0a115121e4c49b89390dca3c6ca068a4f058e0d6c1b684c70e0a1b5435a8c5d27224cdc43381cf267a51042d593f316955016383821f27b7116c9ed4f1b8f263c6c3a18625156e02845448b53078e501273bca4f06da0d6c73b507b8d6a41eaa38cefb070550163c980a115121204527836d21530d6c73c4f1b956e028454486d50d6a0f1478d8b3b215253a492c8557161628442fe80a529ea41f469250a98e0e0afc8548b2c9e370f141668707098e218e0a594050a8617bc2f58f1b10c550f6380885910b6221c43d91ba8f271cfc3c98b2d01422a242628b51287a2cec3b89463900a44c2a1ed43d156e1e4c59684c501422a2489887f710ca02845449517276a0d6c527543d8f262cb415f8b510e0242a60508a89059a148c26286d50d6a0f148988c7b21511e4e5a8870101422a2436a86b50dca539458585571676131c7ae8815103221fca028ab70f261c4c9eb85db22de293aa02c3c5059a052ca025415a07e4ebc28c933f0b45503e3678fb8a81b1b1c1d79142a7cf1c14392888929be221a9a7c6b5098a5222986c60f054e45cc3c4c789206147362629470a10704541a647a9836245cc3d482fca007050c2aa47a58592087c0d883810f4a0bf27c8c3cd2449138e29184c50d6a1ff44178f9109c53f6e1e58647044247327c8d4631e3d077635a84c50a461d6c80140a1814241fc0ee42ed8b6e183c36786b5111622247ed9015105e160417686f6911f191c7c841dda106131c44780a10d9e07745a68ab7076a0b749888a1122d6221c7cc929316924c342ef861b0a864d3c4df530d81421c0c36786b5098e07744478ab7076a4c44508916b1112221c7cc8f1d15ee4a4c5a4856b10b6189439086970d221204527882f1116405429d8723261a2d2c3258c71165a50344df821d27bb5174585530d8b5e423c1768580a107223c050872303ba315e59d8ab7076a53ca447cc570142223c83fc6570e461d0a447cb4d03ba0284367907f1692223c57b86190ad6028436787030d6a2c2c22d864524c2222c80a88431fae08842d585af142247a45a5488f8c4a120452782c921060e6c1de888f043e26fa841c6250902293c1648f030e42050c3488697079a1ca44438ef90706489411089bf2066284283fd35b252626fc1cd83bb043e293c164888f879a0dec7f0888f0e51416e42d88150a79403e270900f0a793f6e2db856b0d9e1c0c35a888b11124054417945b10b53db6304829a98af2cec0ee84c701421b3c35a8703079a315c1cd83bb208e41fc52787bf0bc6416a62bc7230e063ef494986c71692293c2b590830e51166e78b882a81432d4c0ee86b501420f041ee951d14221c1c110859b057e2cb426286d31eda2cec39d8b4d1fb6293c164930d02860e0c3e087bf10b615ac2f58b4926b61cdc4df82bb054e315a986ca110a462c2c39b94b50aa211bc0574fdb8c7a508c14383bb15ee26fc94982a727ce2d227b6c6d3098a1ad40a58c0b0592293ca118af727ba1cec5a64c0b82961c1c8ad94052829166e05083dd142254741108707078207742cd8b3b0aae132ca768da30e7643047a78a4f08b22c2c5a68af7096e050c83e82c90c9202942538613070630547b6459b8d6a) (ReplayFast.packedGroup 6 0x220a913c62b0d8a149c35a87fd105e46da2c5c39b266a162c57a85ab244d4f6e38386b51682149c7f28b3d10b61d6c43d87fb10ca252426f8ffb168a4f161fd85ab20d92526389871720c244cc308839f1292251c5ab8a55138a49f457e5395839e0cd292bd2571ff54d3635a88010b6e2bf299ec35b13ed48d636a86f906b629544f28a50a36b1b541ad839f236a1be2917c101168e218e26386b50daa218a8f2c95912b62d745818a5b24fa272a3b7c7cd0ede03fa431c3c510c5473e3ad88670ff646dea108ffaa2cf2d744008b0298d30d6c6344fe58ad646dc4f24ee582021c1c18f83bd0776296ca9589ca9cef155c26593f10c9a49641bb83df044a0ac4055829898bb08841bd4bbd8c7612aca0d49eba43606d21f0c2b1265d04067f289eb0d6619f435783e123ca222c0808707266a4a4c4e08af9043e48bc58649eb93d6479436381010e463ef24f5c3c7110e3be41f082cd0daa040444491e5177a22343a6882f0f2627ac29386f906b626ac526821f0706050c7818a451dde291a62bc9c5244a29525dec9b9244a29221f0d1e5050e0f825d4cbb30a4a2ea21f0d1e50c6604041f086af0e410f865de853b063e0db4444882f0f5e221c1e387230daa0b3438383771cee315c8b3934d27220d6c99e856b18ba0cbc9da85ab165e2d541f081cf04a1315e41787af078e1b54166870714922c7c62b835b267a15ac847832f0b56216c59081cf09924f8c58c4e77a3ca04049494bbd911220bc36a8bbd163629341ad86f90a4e2cea62bca49163e49ec5914bbd8daa479431981010e421a5c73b86912526473c8f28889105e222c08083c70e461b541668743272a2ef47728c56977b29145289235177a27da9cac82f0f5e1b545248b1f06b64cf4847832f0b5651d459044eb905e1ebc36a8331065e1be437b908f09d6073c2d58b3f22522caa9a3c6c90c5e5214499906124fa2bd299bc2b10cf12ec62928bb0a49b1a24827524b8956197a91fc4ad0c26197a917c64527b539de2f78e76a41b129492651e18c9652da8ddc86710ca1d2c76d91ba8b0720bc2c151cf813a11a487093750896104401483f12396086c99b51cd85423ea2823c61d28c12ef62b58619177939de22c933693d71b5435a89ea977b1c1c32382211085160e29385830df12eae35b933c96eb1c1c10f8615108527ae1668707098e39da4f2c6b324951f1625584ad16e906d635986190b0104061cd81010f8a27ac0da89e514b106d61cd83c7059a1b5491f882f0f5e1e9c7ed91cd06b61adc99e82fb05f20cc419781f9036a1db48f041b5833206d22a2d0471df615124f5c39b0f8a04048e749e7844a193c158829693cb0edc4e447c58daa1ac47b4463f8b6221aa080c3bb0f8a040435b863e8f8b040435b839b043e1f1432283bb148d18fe1de89aa82031c8c0808742836b1e0c3be81d5211e06d2080c39b078e0b3436a923f0f5e48341ad832f039e20bc99e86f9020214943d382f9035616ac8e6862529f618fc1de89e513d6423c9f189e68c7f087c0d887c5175618fc9f18bbca41b0eec8e68a4882030e6c36a83c7059a1a3c91f882f0f5e1e9c8e6835b267a0bec37c833101ba11042758100a39b47348f2c7230e7d473e10f87c50c8a2c528e6c3bb0736473c1de839b1356087c3e28645148d459e5268a51098e459a513c647144d3da616683c7268e1c547b49524a2fb089414c42518dd2194c2d24247848e09443054a278c8a289a8bdc0e927611b7e2b691e50dbd172e2e586e90c9610842d148018ad6100440050c3854e45ea839c0a51a49028605087931511417e35a91cc9f2b02948a04c6b86b645f2596d50320e620123c9d20d165a0ed49068b2d075a1ad45a88f9515ee418443d87930e7e1cdc3808b2d07360284527836d06b631aca2a4f95a41a1e4c39f83db14221cdc39a874516a22cb41c483870e1e417c7ca8b3aa0bf3ccc23486a70aa92cb6906879318ae2cec82f922f07b61cc439d8a11169a4f748618b2d149d430e57b84c70e0a1b5405086b506b60b1c9ca8b4b21862d24362862b0b1616ac99e907310cd430e35a856b27892cb69ee8af720be48bc39d8b4d241a1e4c1ed8a110e621cdc62b8b3b127224dc363847d169218ac86193ed137e0aec15f8b2d054e148c73453dda0be48bc39d8b4d18ae2cec26387050d6a5242917d05f18ae2cec5a984c70e0a1b543c983c10d6a1ca483a888915ee508c99a8a4f0d8a45bc2b58b48a0bf315c3c9873f0e8a1cd4906879307b6284459d8b51098e1c1449c893701421ad47ca8af70c3a4184a0b887b10ea2d2440386232a062cb4a548a4f06da0d6c632922e9f2b131c38286d50d6a3e549ee87130bb6216c40a905ea7bb1c1489a4f958c4e1c149068939126e1ad434582c7149e4c944df861f043a44cc9ee887c98af483462b920d127224dc3c9873f0e6e05547ca54138c464ee636493b8a41b483455b87070f260f04050952d2a522cec263920d2a4e1cec5a68ab7059a1c1c36a879307821ad40a5941315ee524694994231692293c2b5949124f554a690695270e762d343c98737156e1c1c1e080a12a5254b61cd83bd077626fc527952b86da539c9125529a7e64a4c57b8b4910522c2a906cb510e8a2adc16687930782318c4df952907360edc9068a4ea9cf50cc3df520d86b61c1c90685e10bb6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4439f546387ce2b4aa30c143211151562649044a85f0b6c80890c8a82f20942b153db81ba1d629bccf79250616929a6c9cb0362296a9a5c3bb252548f61cf8a5a8a8b0f342a249358c3624d291ac70f29a5479621d9466a3c353fc9ae4f358e1a3cd28e7c62d285d3cce3868f32a36b188c8f051398e1a44e28c8c6bf2321454e38491529faf1afc7eb517385be4de2866c61b22e521a61da8155072e1a6491e88689f1f1c3c7c7508f8d6e43324f5c5af13d6423a418c61b22e606c441851678c3616bc8b9921b211d44d630c9256a2631e9c41782f929421bea88fc69d0a9943c62fe854ca0bf0d6c52d504b88a212e22edc4c7226a1c542ed85df10b6205476f4fe38dc6522a2f6c8151036216c7f085ed070131a605294b89253187c88f48098b56160a3c9c62509010fb65b8942316050cd603790f08663488c1f641dd83ba131426383311656202426183350d6a1e4c15f852712522bcc8298b069253430439b8928901320243c9852706620afc0ee84c5063e0db4525835b1d05315e0d181ee92530f1475348098f26149c19881dd098a0cd436a8b370e76508c1dd8b3315e64a4ca798b2e83bb218c19882bf191a1ad40ee8863236a1b5438382cd222a0cc442d885910f62014830913322622cbc494892b14962bcc93e89ba83bb218c19881dd057e32320eec33103ba2cdc35a86d5059a1c1c42c946283bb0cd439d88630662315c3c982bf0e8a077464686b50daa0b34383885910ce417c91a41dd8daa0b3438386c70776508c35a929309020a1c64685f310b24d3c0ee88670b564d3407d93b516ae0d644048313062e3f8c5aa4c5790c60cc435a86d5059a1c1c5998b371fca2cbc362862b0f260afc646904a90c7149c050433582020cc419a84c516710cd663483310d6a040436a82cd0e0e2ce4581852322ce0cd44318b70866b0cd4311810106622ce429186b5236a418462b8a5a98d34d2c0808331066a473c1668c690c4e11cc35a86d50e0e2dc488a91b516ba296c8f286c926be1f9443d534b82020cc459c51cf8a462ce2634c6b50daa0c7ca118b3906da296c2918c68a0bf1b14315904b8a4e1ad442c91ce9fc73d0c34f85a49e8f011402084f498af21ec36487e58ffa20bc82f433582021c1c16686d50d6a2dac1988b390a4613147f28b5d10c61cf2198c335063e42a43f282cd06621e4c35a8527236a193492c837718ae0f7a73bd0391b452c3e30b90c9105221f457d93db161d315e32692590782318c29385570c9a496426586b52182315c0ec8a4520a6291a62bc9b520a626da414cf4721911f9619887ab8e221d12288c62b2909111e031803b007201841b983128663144419a90a90aae1b9426586b50daa0b3418f87e50c9a1cec92c879314b20f04293835b0df2219c4328ef90f56489419783311392073c08485170a3a111c29c80671ced1f9628887450f260cd48548557099643042ee8da31e9e0f042fb8459096e050c3f2882918ae12b47614c57863e0db438389c514aa315c1ce94e690532bf457784ab1d851f96293831f06da1ad4166870726b60ef491a886d10ce20f477c83830bc217a43f2904b14a22d5c1ad87c51cfd1f9657e8aef15f216dc2c14511866a42a44149417066a42a42ab86e509961c1c18f873b0f262724860821f160218843f28b5b0ade188c364934b0a222d8c58a84170ada1904252845b1fc51f962938b15094a495c3f285629053155c37284cb0e1a50844a9895716d243049be8b010aea0b643568b150d9220a45ad54218d8e0eeca755417866a42a41bb831f282e1934a0dd25903b20f7aa0bc2870e89495e200925697bf4fe43868bdea82b029469150a9a1521cfaa00c5c70b1d4f6e20093daa7bb21f49edc7e724ad218e4319292a68f16bc83d9323a4363fea854c7430c4a04041bb831f09020f8c52d836d078a42a2431c3c510c53d1e2d78f46a4af1294991523d8bee1c82917c83d0b05426e3078ee58b6e279491e85829cb718dc2d8925690c70e6c772458ba44e20522c1c63b0956196a275c6370cb50cd635a909b245e162c3c98527236a193443186e50daa0b34383831f126624bc52693dd141e0f0c63189bd076e4d1c59e91152192185c72d887b0b062cfc3d7882f09d62bd47fd83590b5616940e79223066a21141898109044e08ac082810328294d1e35a934722564f6c43d53dda45e218c35a909b0b161e4c29391b5149a24bc499864d0e161b5416683c518c626f411283b72962500457a8b3d0c3a41842c1887aa13748bc2c5886321354f6e2d5882f1ff5494e22d8840a1371cec5a247978ca21694a4581cf082e09e424f87f10f2d3d1e84a8ffa9cb7432492993629293426c7fd48478802129422d8221108d162e43186b50daa0b345a0858b0f26149c9ed8b451cb625247a3887ea7b71e4c29388630daa4f6c59e93dd167e16c4a0d4f478e9a505a288c70b0dca1ab428e8f47026a14429eec527245e218c37286d5063e19449ee85ab28373fec4178823282f158c2558b08a7bb18ac36294fb0b4a548c103819d28464a540e253db8f26149c35a86d5063e16dca79888f15ea136ca118a4d06da0d6c6ab8e831d1204ec99f458b90c62d0436a82cd0f264f6c2f6856d0bb6178c59f8745245e218c38382cd0daa1ad42938fe5167a1b9418f86c50c56489c3df884f0b16) (ReplayFast.packedGroup 6 0x185c5b786af0d2227445b3863b20aa12ac903887d10fe1fbc41e874d0b06158c2d585ad0a3e27cc05283c90442127c3cb841717b63c2c5e749f393e6285c34c869107ba53fc9c18bce93e728cc8f48bda93a325c4005861716ce26ce255920710ee3c324b8c6c716d921ce38382cd02161b84885481d82163c023e3c6c716da2c9400586af16ce185c57f8b13080241847c394388edf16b4275400b8d92002c5ac45c18db63da2167cfa71e2e3b8a005c00b0d922c7a005d2cd00161b3c1678611240e21d476d8fb8859f1dbc3648a13259a002c16786af2266428c36486cf1dd21a54a9242cf8d5e002c36792cd0142149c43d882f0df23fec10287fd0b6621fc3a688751db60b3c364859521761c942b181290c8a030c21f85c1103a25c402a476f80161b3c96680a11dd2149c16786c90d5e1a44323876f23763df47fd888b110e22342d587950e961d3485192072266178430686110ac6128c1398b8d13e643845eb476f87aa002e00580a088cb112410985d680171b240058b3d08ca2c322a4c611240d1196966876f0a4e1abc82986c9059e54a42a4800b0f8e155c15f8af90aae149c32886990d2e1a4478387371d4e0f24439882318e211949c18a3090e7149c75386990d2215940c18d2f29e64e0c83e47c78a4e1944357869115a22b8c829855715922b7c638882310f6158c89984a321c226ca3b7c6c9259a002c59e85270d5e1a5c586905321822be2005c527259a002c7ef446595be077454f400b898e149c96686c90d8e0ba4357846521464584903839b0bbe1dc429e8791104220542b187fd0946137c27083fb0246002c3b7874488cb149c96682e90d5e21d47d384648edf18342f08ffd15f22c34a53809d142612341e48609239a09da2a4c76f259a152443a86af103e1fec1bb852705d2131c27085650ac6048c005476f8f8e54a22a4cfa70a4e4b3416795290ca21b2436386950a923b7c29392cd0d920ba43578b3d08cb131c3b88873229a3c7429e882110f611942b187fd09be138421b80df02461dbc2024549a59a1a4416795290ca21b2435789d118e221ec2a449d18d922cbc2aac5570aa9152685191330a9124fe293887b10ea1ff44178f1707061a3434382d109c23fec8df86f892774f247af90a28f371a6434894248ed346149458ed28b6b205c3f79140859f028416786c916ba460436492cd16aa190c368852705d21abc3b48ab903ba0f2c7be91bb127e24ec2da888c8ed31b24966918116aa1b4477486430d5e1da4443874b214644cc59e85498d321a5c2a447699efa2cf41e094c88b6700c401a84e68a93152486f89d0874b542490342cf8142460496686c905d2149c3b481dd074a2d5449f893b16ae1b44321864d24b6428c9038af90bbe0b3c2d98b3d0aae0afc586826518d116ce36885271d421dc441088670b663fea167c6970d92193449d822103ba149c96686af0d221ce486083c1167a2c342638fdf1d421dc40528c0b025206543c887ed10ce09e425082cf0f363fea92dc6d10d9224ec49f81dd0a4e0ba4357887b10fe20bc2dac74d1ff61be42d9c5b50b663dfe2b285630252030c3aa43a58a4e4b3436486af07491da629392cd0d921abc3b483a50a4e4b3436486c70d2a2ae45ab864d1dbf3f7c2b28b3d10421d2c851920715f23dfc7fe47698ed21b2455c87c78d92549c59e47698a4e4b3436482e90d5e43943b8882120ae030c0c9800b1dbe0e9692d8b54801743942639161226621cc1d288150f8e1ff43b487d309c2137c07f843700153b7e263887b10ea1ff47d384df208a3b7c21b84b108ca510aa93d4c90e6e155634c8697075a05541cb86090aa946068c080a0a46b189c91a54f3a9e62ae2a91c3cd157146063648a132302548ca9395298d922d72a93c6af259a149c92d86d10d921a5477486d7110e1d2c85191332a4b27045ab8b3d29aa2be28c0d1812a471b245aa550383ba2aea8c0c6c92302284aa7dc501057d460632a92cd0d921b1c35786952302219c3a5877121461c4c59e8af91e6a3ff28c0c6c9127624fca7d83dd0caa0c7c3688527259a0ba435786990d223fec37c85b30b6a0d641a88109230204a41b087b7032a3d528c0cfdf23022cf492c8b2ea9f71b245098a8b03ba52ac55c54f383ba2a2a92dc6d10c2216c492d54eb85723e02966c6c90d8e2d6a5e1cb430b6e2cf25dfcbbf178e16bc5e14bc1a59a2f02a73cb23163e16dc59247ff894a116c3ff42ed85da503aa4bcf1d246e464285dc6bb0a4e1b3c85d46618c2216dc16d94970cc1417630e86850cf6417482750058c5240129f5d32927d5537e06a82c2a9a7129478654bb895618442b188770e2552de3678724a95316ac86654a183460d4aa48c67f0e25522e23494f4a8e319e4312873ea8cf1fbc250505f898e137a23ec46929bd0fb659490a9158625644ad946716e221a45a384c7076a4a4c5ae86b30ad61c1423e83ed14b645bc40a8f5d162d11f68548ac312b2256ca338b7110d22d1c26383b520be050c9498b5d0d6615ac38293c908fa20545b5916f0c4a120452d505fa1522b0ca338b71076a47fc36a929316ba1acca459089072e417c52d86990e4218943198b6b28e2272aa45d46716e242a456183b525262d7418f85f9045212044e581cb06da417c52d81b11c4521a6a5d8868a8eb21d47d38f5ca8cf)) (q (ReplayFast.packedGroup 6 0x28ac2308a3b04420d941b785f116fe278c42687d7013a196ca24921c93e3200c0ea800b0b6e185c5e989f10c762e7c4ef887d107a160c32e865b14560a9c25190e113c5277e234880303aa002c30b87cf0d5e40a41d08da3163a16dc2c1884f0fae20bc90e8bc507f64dd44ef4b9f801607544018bd313e228ec2db86170e021f3c5bf8a1f09ea2e0c2c182210da2212c83b909b08b214946d18b7a9477185c51d884d0e96441a4f8c80303aa002c2db861717ba11cc5cf8a2313e212b431e925097bb2dcc0ea800b0b6e1f3c3578469173e2f74427882f178a368c5cd4bdd83aa002c2db88030c2e288c31e865d0cb60a9c25190e113ad2f5e264814b0a852f5631a8f7297a725c455848538742214c5e8cfdd20512f3e2b58baf109628ea572c4e90a4a0afc6988ae5109241f46d681791ba918662b5861924a640b23cec3c9029611843b9879d0f82205c5e7479d83260294324846107920884383856b0f2a1fbc3ce89e904ee09e4880860f03ea12a47f84773829611840c687731f323be45e7c5430d1a3dc2564c6d3083219045644bc7871a49ca4b8c7cf2a4e25c2571cae3137125c658d86c7164e1f3ca55800b0ad6185c50590c910fa21d47d38b050e0a1184a2e89710a812f163698fc8947718ec51d45b5814a16d47ae45998da2190c2cc49e98ad627a25ddc62922b12ebe383912e90531b444144b8d9fae405443685271ff61a148324aed833e08da575c617297d2a7e54f8fd692c71824244481d903a2c0c27ac1d509ea241e0508af089eb2bc43578aeb03aa149c00587c710f61ff42d9887f0e9a21d47d3865109ea0ba43488c710aca158c0ca819315da000c2de85b70b7e241c8008f5d15e9241e4b1916d120d000e29387c710f61ff42d9887f0e9a20bc43e90150c2e3fec2bf82db0dfe1a1436a83ff03fa13847bf800323ad2bb60058aeb0f8e185c38084f515da47e457781d516ea29fc0ee8aac96eb0f0443e81d5001615ac17486af0d2e0c7c9fa8aad140e08843248843200624fa576c55715e52bae3638b0095cb382c8cf8d3089eb1b1c27a8b0095c716dc31e82a71f0913d640e8b0309ea2bc400586170d5e52fc57744f595e207540058ae507b22bac5798a7f021613143698523219221f443d9015100e20bc57184f50b56105c7f14aeb8aaa2bd2572d4c915e92b8e7eb8f1f15e52b7e1e583d114f92b463638b36959316bc9214aa5a8522a7e80890a2947716dca0c4a37848a02f41214a318b7a1bcc2b18565018612c2516cfa7217127d62cf835293e721d4323920e93e3441c5b949e98c363d6a169c6c716290036169800c93a31b5c44388478e9643223aac64b27c6168c0e78846855b0554a78908885571b1c5b182ad14310aa615582a90ea925c610d946090e70f041ea919b141521ae367940f23622792423c4172685207639187ce90071b1c59341d583aa1f3e363873e8f8f185c90347b587920dfa3b4c3a11ed10c3e72c8d1b04da3912184c21f079a0dfa156c00b0d5e1a648f485ab0afe1e6c3b48309061e3a3426e8d5883b3076492c41d5969e25c459287b516260ab400586170e0215ac34b87cf152207542ab94ff2182285c4238afe83ab25c458987b5169e2c943e78a9103aa19340058617057e2cd42908803142e0294a5c87c690072cd426285210d321a441ee938316c2481c20c86dd1ec621ea3e7cb4f12e22c943da82ad06ee0754326800b0ad61abc18f822312522cd4a0d89c68f6b1ed45a142ad96262afc3da8b430aaa2afc3da8b43164a2d3c0058b35055a1f1e3ff8afe8f6b2c4c4b8800b0c2e1abca5f8b248f3b0884a2e4797a0e23d723c7c06b00de065a2dcc4c50b711e06263840109c91b2606f82d11ee116ee7458e268b73148426f459d8d2e1a449cf851289ef167427b449f8a422f4a0eac1d50e461b1c39e445f8c1e100422e8f1d095a40621b2c56b07422dd443e9028865b18e439541d583aa2c4a111c4c50a4221ca0eac00b12e2185c3578223178e0754a5f8bdc83ab07541118aed055a1f1a111c1d5001625c430b87c716de1abc34b822315ba0cb457589b310d62b82196c617297e2b92156c69721bd088e4b887c70d5e1a5c5a7905521be2d0a0eac00b12e2185c3578b25297e1e3c36489710f8e2dbc357869503aa2a3c51d8bdd298a24a44fa41d5964a1e3c36489710f8e2dbc0ea8a37154a0f141668bd50d2a531463189f083ab18ec00586170ad60ba435784ab1366481c43e887b10ea21fc41e87af1e2e1d3432f85830ace16ec2d685b9032a064c54887ef0e020f141668929055a1e743da87cf0f020d940ea8383108605ec22f841f093d075616683c50bde088c24e81d502fe0cb23c7c9710f8e2dbc40187970f1e2eea3cbc221001625c430b87010ad61e5c34b8b6f0f8e25c400586170d92200c5a18469103a2a944d98da3154121ae2ab90c0903b488441b8fe11102481a401c2210792029436487c716de1a5c5e38a8f059a200c5ee84691e0e368c0a1881d17a1200e26388788f2f546c7ae46c9969e002c4b886170f8e2dbc36486af0d321a444e88bc720aa2ed43c78a2d07ba53fc9c18baf178a2f0443588030b051e3e255863b00161b243578691014a0f24110878f0b561e5c5e0478f879241545da86170b06213c42587d70f1e15fc86183fb26ea27a24e8c00b12e2) (ReplayFast.packedGroup 6 0x452ca74874506021b540ee8abb1ff616ac557901b24ae0a247998aac86031f3c2ab800b03b2075405087c710fa1f9c30b80030d2e0b6e5409257218229fa13ac7cf0aae002c0ec81d501421f1c43e87e71052185c34b8275140227fc92b90c109e909d63e781d903aa0774a938a04828b037c0018145001607640ea80a10f8e21d47d3887b05d21abc13a82ab9eba166213ac1d903aa2a1c0ee8ab4828b1f3ca55800b03b2075405087c710f60ba43578a0f15d6166206fc6c714321f3c00181d903aa1b1ca55809b95820774549400383aa076405086c701be0514001809b04ea2cdc3e7864d057e07540ec852700161abc4148b2b141a2cc45839053014a52e427a42758d8e1d1204dc0df028a000c0ea81d900161a64348809b10524e0c598409b81be051456880038d8e1d1400187cf0d8e193492c8b4480071f3c0ea81d90a4e002c17486af0d321a5c34a86930d22185c3e3887d10f621fc80a87ef0ffa20bc3a682730b6609d432891f91f8649642b281950326000c2d585bf1fc6169420b84210a1a13fc7a48b09141e24c4497835906020da479d9053014a19243ab932109ea12843b0857d0136118c0488cb084eb002c0ea81d910521f3c363869129ca155c59f427387fe16f42bf414584e609d43e783dd07b20f0406f831f0e6e2c2400581d503b21f1c43d882f0ffa149c17486af0d2e28245578221127e05148608aef08022a7c990921109cd09ce00581d504ea07643e3887f0e9a037c29382e90d5e158c25180030b56002c30b81d903aa1f1c43e87e724ae1e5441487cf07ba0f641e086c70d221d141558ab515ea2cfc3138a0f0c92088413942ab8f9e1cdc005861703b21f1c43e87e724ae1c041ec869721822dd213ac7cf07ba0f6406f800b0d8e1a5c1698737168a28645608649014a1c1c110861921822c0206fc1d90f9e075400586c705d21abc06f82750c2e4324a5f859910f509d61ee83d9162a131c7ae88150ffa51144aa8a190f3a2b0206fc0df03b2075429385f120ce3d747d3881f20ae030c40d8777102e1e5426386af06ca1ff4270812300162bac26f83fd07fe0b6c3689445105e1f5c29d831f05d20aac32485b5014a011420f87db0fbe1f643b387b90e9203fc2df80dd0dfe063c0fe8f39257216042f0827485571f3c363869116c62864a7286990d223f0c2ac40df83b2075429385f120ce3d7440b87ef098e1abc1b287fd09c2048c230800b15d6137c1fe83ff05b61b443eb82e901be03fc3b2876d0fb21f2c20f85b5029605ec0be83a70942176415545f186ca07640ea800b05d21abc16985998a4e131c3fe84df07fe138483c90c924d21dc443a812310423e9c82b914d0186037c07f876b0fba12c42db800286cb076400586c7102a21ec7ae914d0f8e050c0a5914515a90b6e0ec84c70a760754293831f0f9e002c36382e90d5e1a6434887fd105e137ca228ffb0df20ffc2d585af0b7e0d641a8836515d63d747d3881f05b63f8c8fc850d0ab10d9634c869103aa1abc0ec8527105e1be41ac835100163fec2d785ab0e0a15ac263885b0ffa138407089e50f9e1b1c174836517422e9408781111fc64c1c8fc43658a4e131c270812520f21dc441087f514610b6e4d08f7e83b3200c00581d9219221d47d3897115623f542308b0483b31abc40182db0be207645418b1b160a21d416d8bd31006002c30b856b06ca282c5d78af086cb0b6c0ea8803163a1f3c00586af0d321a441ee94ff270619845bd8b830a4a2b2216dcb1b05b61f3c34b873721810b6e16d8b230f9e1b1c34894e50aae075458e85990f9e1b1c34894e50aae2c6434a87cf0c9a3ccc1b286c70d2253942ab81d500161abc34c87d127062c145648b208fa3076454143658f9e1b1c34894e50aae2c740ea90c5163214945e983650f9e1b1c34894e50aae0afc6908a0b014a2c121b2c3c91415076618f81d5163a25c43e786c70d22076458d83df29ca155c15f8bd314160f0c5828b190a4a042ca8688491b35076658e8b05163625c455887cf0caa075440182db00161abc34a8b23078a0d9442989b9298a2bc40ec8661a0a616662928b1886cb0b6c59187cf0caa075440186af0d2e050c7838af120a624a429289b903b22c6216dc2db163a200c0ea800b0b6e185c4b890c910fa20f42c18acc85b7200c0ea8b1d001616dc30b82db219221f441e858310ea3c5c7d387cf06ca195434a869302963f5487b85ef08b22dcc29f91f30742275a16dcb1d06ca200c0ea800b0b6e185c35785990cc22e744f08583109e21343eb874b076e0b6c83081ab29262df2330cb1d0f9e0d9432a880303aa002c2db86170d2a198479a89d713be3e0c2c14661963a200c0ea800b0b6e185c35785f110fa20f42c18b048be341845784599963a0d9440181d5001616dc30b87cf0d5e087c1d0902926d221f443d883d105e160c5e28b9d153253fc5cd453f82964544346853e86cb2c74357800b03aa25c440189f106ca16dc30b87cf0be2432443e887b202a20e441e882f243a2f14330865b095a287c27a8b830fa216622f8c847001607542f88802908f1abc00581d512e2200c4f8836515c6288a330c63d144517c62db8635076e0274864887d202a20f490e82db0cc20fec0d584a327fe12321b2c5b70c2e0d942c1884710990d9631d85b70c2e1c042b58bb315b6))) (q (q (ReplayFast.packedGroup 6 0x3b8e098918280f70124077807a9dbf1a6c3538ebd8092013428c4be1969e15bc2b88be09d27039c7c44e8d8ce2173203dc5750ae600dc03d428184120a047ce4e8b80ea02f40474e5990ce1bd268dc2f701fd094e30085f504a6346a722c5710ae60a7271ec0d90cee12fa6acc131032d349606a8137032d346e24491c299632cf40d889bc981b02d40608c0c98d324f4866889e841b08344f845ad8b5e16b45b34c39808e012c14f4c358cba3e0c2314c33876a2b0a5eec5710aea08240f54bd380de01c41b94bb388964a925d2c7210e7d2e7e0a0837300e214e25cec21527492e560ec8b6e952b2b0c1e18a948b3743342cd9224971b1afc5c64b83843227c25bfcb7116eb48f45614b73838e0c1412f4b0fa19a2b963eb887b1df92b8e22a84e695b708247ce4ad582623e02568c06b00d2139a566c4610a812b2634d86a90ae215d41a8885723a1155630085f50aa92a7e2ba857325223f3254cc44d254928ee2b78575049a083c0e34a39987230d46194a31988615f463f4a2b81de4b3a511c2f305ea38aa243c4870809287e163832e94074b94500c451097d27fe10e930c93e3114c27349e3800653bc8a149e18c9e40d24efc4510a71275e0508b4e9343283c15389bc930302844c049718d9e1ad44318a2d24cd252643186f8927f50b478449299d8634cc24a8ebc9247132c860488f8dca132c3ed488580b2017429c48479f321d2c827867f20c120763688f20900f1914a5b48038ca21b8ca2b480182fe38043fac4951c091f7e24a8cd88fbb1b449a347db8092013428e47d18dda0b7c35647cf879a45ac77d8f708f97248c49380728f73039c89647b5809a4c023b6c11328b51d9e30485f923511d961e983d514051d4631987208d8f055477346938d7e2002330cfcb270a09e22f8ce931ab6137474d41bf837606fa165c633076608a41658720890f121c20f45d98152425c89245bf82f634922dec6d91ef916ce34087148b4f000c386860108de51aa13fc0030e1a132c2ab86e504fe53d22cccfcd0e1a153c2a9846d08de157ca1686e70d5915fe26390b68aab025c24844f58ea20e02278c2210f69139e2b8856f0ba512861dd8fbc88cb428c808919088c7184438a44218006488c0f3820b06290b8e171823307311076233923487db082c73343a780060c6c18b821121e90d9638f90fd0cb90cc61e78e3c80f701ec0154323a196150216dc70d28610b4e001803b00720c62155c003242a040c8e48f1083b30fb454a41d58006018c01d803900c24e3a0dfc1bf01c9066e23285a881cb3d0c2d484650b490036a818a8c8017171c2d383310b49000e17486af0016075400181d90da6131429182ab0e0a003430b90c9222a21f443d8875202a1ff4403882f1f4e09cc26f84e10df21bd41fe80e1024a16bc7ae84c509e24a1c20e400d83aa002c36382d3001a16dc5b4400d85a60aac0ea81d90006002c36386af05d2131429186d30dea21943fb8f4710da40544338f990ad61c149a7895116d24414307888f1f7616041fe80e5033600349ea8b14801b05240a5800c85a7076415581d50f9e002c00186910d8e193458a8523098a3d74169881518e22d8a155c2db03aa076400187cf00161b1c34882ab162a19443e38c7110f50aae0ea81d90142000c00586af05d20a2400181d503b21b1c00585230d5e0aaa16dc1d503b2000c00586af05d20b6c14480a085b71b1c1918b4505b607540ec87cf0d8e549c04d42db800607540ec80a109d20afc357800b0a462b243e786c70d321a5c3488365055652cca668ac11046534c16d862708d23c1c92787372706543450c43658f9e000c0ea81d901421abc005852315921b1c34b869127ea2b940528a39299a208ca6990c105b50c8e0ea81d90142002c0ea81d90006148c36986c721362da216dc6c7103a2e52169c64111090aae5b18ac916290a2626286d30a461c0430b87c7222a21f443d887f202a1ff4403882f0e9a09cc2d98f4709e63c7c9da85bf06463dfa06fc1dd155d000e15582890f9e0b4ca45855701be099400186c70d2253940aa83de85a70aac00581d503b20b4c05082db03ba1f1c43e87e70c2e0d9440e83a724ae2aba1d3c2890aaa1f3a1b2c00b03aa076416980a105b61b5458742ab8556075400581d901420b4c3e3887b105e1abc43182db0daa1bd42d589e51052037c3e7869116122d0443e87ef0f2a2cfc1e78fe32036105c0e7836485b70aac14480030f9e0b6c2ab8a8685b70aac00581d503b2028416987c710fa1f9c30b80030d2e0b6c54342ab801607540ec80a105a61f1c43a8fa710f60ba435782aa85a7000c16986c715250b4e00581d503b2037c05083a700061b1c169809a874f1b542d7894926c50b4e16981d503b2218c14480df0f9e1b1c3578b630aaa1b545a28f5d0b6a205420b882f21323f8a180c5b70b5e2d7a144c7cf0512549c18043658c9202949a0430196562b4400590c910ea3e9c43d81d903aa0ba435782ab01410a2600181d904ea07520a2c145151d09d613a8ab2828b077455e40df800607640ea814501be09d60ee8a8481bf051406f81d903aa028413a800b03b21f1c43a8fa710f6075417486af05562caa13ac1450f9e549c55941458016037c0ec81d501421f1c43d882f10fa1f9c414861700061f3c36386950d2205142ab82750caa) (ReplayFast.packedGroup 6 0xdcc01c803b11560eec18948ab8802018c0308373119a00ec01e81b11c3e22a61ad88ea85070ecc1bc8061007a019414082830a7222a44318eb5080224f2454c03b007a266c45988e7080206c4719483b9dfa1c541d088c885f30d6c16382f8821b0104086482da19a486c5d541d585ae07523eac99f115a2c3c47047ab9dde3bfc403479b876a254a3c4c56b201117567ea85ef0a7d170e0c28d7e888f094c22345499bb20bdc6f445359b7233cc6bc44298c2226ca06dcddf1c1d01ee4ac806100be018c03287cb01b615244a585d50022003c0ac806100be00dc00a803d00ca4fd41ee94ff23c240948c1807b0a6a10a443192d70916170c4b0895d12ce106469445c3806e00f42e1477b8dca47022e1ccbd1d6915264a580db076615242e185d591d6077448045c38766260439d901f0baa170c4a945d592a61ad42ea91072266228a2eac98110c621fc3a68565032251922e1c05f07ba218c80f8655001e00ec01e86270baa163c05585c28bab00dc01e8783240e21fc3a693a90ac5170e3138037007a19c43398f6d091915264a383b30142036c1d9805f006e005401e806300ca1dec40a887b0a92170c2ea85d70aee0de43cd8ed323c23cc44c884c71e3a14f44b5845928d1170e06d83b30ef621ec2a4806100ca14e429385c30b6e3b2a2e1c05f006e00ec01e80650f3647a42e1860d0c26163c4b284bf0915170e2e1877d86f224f22e1c06300ca267c4ce86d11cb6170c256896a8ef70ecc417877d0ef61e242db87ab0f371e6c0ee890f06f2245a3cdc8f906f223fa3c4cffb0daa23aa3bec6d10b623fea3bdc5270d6a1dec3be85ab0b6e47a44ca8379133d1df61ee93f5178a1bfc1ac894300c601948f48ed303ca175c1a683790a1a26323bdc06300ca0f749fa85270d6a184490394bb10fe1d342b184ad0ef62f1437f835912ea47a476981e50f36175c1a694850a1a18b44b0477b80c601942d585b723d226542e1896681b7036c1d9c06500c2018c02f87ca83e70ecc0f940db8efa0ed44a9877d076a25643bd865507b608bc0078013002a018c03287892812036c2ab807b084a1d149d0829b03d619cc7f140db92b20f6c8cd877b01b51e261d8839b07b6466c3bd81550286018c03083730f1254248b047898e0223dc46d898f115250cc43d91968efb25641ed919b0ef608bc1ca81550efa036e06d89d68f07185c30f88aa81b723ac49788cd01b6252a3bec77d03e6254a3bec9530caa017c031873b058641ac14d407b80be01ea3bdc06100be018c03287cb0dce0b74988918d27ea0f6c387806100be0044007803b007a018ca4e83ad02be0dd41a892e113ae1d1405589e10cde19cc33b858f0d964ab47a547798ad63e6c3c290308b8700ec01e862d0b851cf6866839d0f11170e2ea858e8a231bb400182d505b50de6362851085070eec1294281877a07ca129c00305aa53ba0f9c2250c664b220ebc04b008e18242fe829e836706cc8ed91ae83a7286c0dbc3cd1409036e1ad910e8163315405b8c1c80f7003c05540538c0217d424840518a321562027c0bb016a013c5fe8beb00a22fb4998817917dd014605d804f17ea2ff42e88c01016a2fac1408bf31c8a2fec2cb8053008e28ac0284053976615bc2b8803b00f62652028c04f01762fd405a8beb05022fcc5fe85d1180239145fd85970c061aa42b88bef00a62fdc1cb8abb06f201445fc407b8afa2fc2029c04f01762fd405a8beb05022fcc5fe85d1180239145fd8597176615bc2b88a3b17e215f45aa405185064162027cbf5018602c45d983fb00a62e4c129804700f20a046378c4d009e01446178c0d02fa31e2028c5750ade46b46208bb307f618042fa929b184607cc11c8489013d013e0618053176615d45fa856f235a31045c98281189a0664023803700f23e2406d83fb04a6013c05887790ef61dac03d8c2700a230f203dcc6f006e305c68d8c2280a30144058832b03a5014e2ba8bf5016a15c4629805310ae30440db807b02fa30120dbcc110302300a029c0b518a6014c7228c1317662fd42e88c1f0aea15bc8d68c070afa02c46048597036e08542ba856f235a17ec30186a90d2a19dc4168b9d0582399c86c829f07ba1cf20dbcc19183e15bc2b88c0f0de62f92029c0b518a639146098bb317ea174460f85750ade46b4603857d006e02c42b8845100a6300c5ee8c090b2e265c7ff8ac9181e0ca4553405388a22ecc05a8c531c8a304c1f48bf50ba2307c2ba856f235a301c2be80370162012409a8fff00e6303c1048c090b2e014c3ea91e508e64a82029c19900a601443c1877d1076075c0db835b0b852f760258bdd1ffe2b22629c0791f9e2fd2606c2830151174622985d088370fa420d4bf597ea474c6064b7383e2080c10281ff16e6314a63fc56f0ae23a32623c56f0aea07c40fd81c9188530f6054828318f12ece63f8a99176530ee2b78575188e46b461d4b738c0615bc2fa8575187a2dcc94f4c1780923a4a3d4c6c10f512ece63f8bb3182d2fd606080bb17e9305e79a92ab176d2ee67848c80976f275c58e4b938186305a5c8cbb90b5e2eda2d6c56f172216b457c4b918ade15c45c88b930b6e2e2a7a2c6770e893cd679a8c369e7308647a24f3598fe1e3c9524f21876e071a33ac11d27b517462b785710cea1742784cc8f09de30aa780c3a10e29)) (q (ReplayFast.packedGroup 6 0x22f449e88cd113e27fc4a3437185ba0d5a17dc6c1229d0af603d805f0076018c11c82a703620af470e42a983aa2562141d1351ec23d72129c4611ede3d720eac94b0d9e0a0c445883d00f6017c03181d505820aa41bc847d0c8e00ec4a3893d0c1e16dc32e82a7113e094c9fc8f8b119a24041cd83b2850745ac23e4281907a00ec01e94850b2218349b541d583aa254c1b8828100c200e401b803b00c60a0c1cd823b047e111c65388cd06ea0bcc657428386f224f4140847d00c2017c031806512961b3c17d88cd06ea06c41d98901076a0a0a1b8c28106e20e6c1548379088e0ee411c807b00c200e401d80631c8624f41ba81b11c2a0bcc6a243b986e20e6c455437183aa0dc44a943b385923f6a1b8c37108fa0a0410e86470e0618941bc823900f600dc01d803d1c86233449e861b03621de46568e1908b211d4811437185520bee1dd84468503075414089530c4a0bec1d9889e85f711f411083cb0502111c01c8037119a252c16486cf29b6221c77c8383028605d2140c1d50502254a154c1d512a50a061de889e84a701ec02f806307720b049fc41d588fa0a0415481d5075a094a0eac4d906e218e417d82a703a9119601d803d287d07563088037007a122c251865f03aa213217dc3710cae13641548529113d0aa614084d905521192140c4d905520dc42c7867505f61c9c153828111d10bee33a858f09b20aa403d88bb05f622e233ac58f09b20aa403d803d0cea230445d88b9112e0b3436d83c7242e4dd4461467591d6136415483710c7200dc01d83d1050249b4150839b04b2227a2c7c4d906e2195c294858f113d0aa635786bb0d720aa44c1458f86e211f415388eb050313641b886110c7200dc01e8fa30502222a294c07b00be00dc01d80630c6a08a4160825c89b311f41ea891900c2017c031806509b2221c3a590a30f951366196837087674b24114890086e30dc41d943ab8c4613621b8c94706e223ac1d586bb08cb01ec4a588bd12021b3c39383cb113e536c4438ef922ca23341db82528757119412983ab07361aec03d894b117a227c36786470c3e0f5485944659296233429490a31dfa227c232822925920e6c8b045298d9e01ec4f988bc86e3251c03d83711179136601d803d280111f603d88bc86e30dc47d188870e96428c23e891888cb189c31488a286e30dc436d86bb00f622f449788cd07a20b1c90b4463800640821b8c37100061b6c35d807b007200ec45e890107a2536c78888870736535a1b8c2cd078e1b6c35d9217125d0bee36d8768855300ec01e862d0b250a0641e93a90cbd07ce77e90111de507563a5877c825b010433a407b876604b403d81f3129607543ae89d110ea3b6c40382810b5647a44ba428180f607cc4a581d50d9e1d7443a8edb0e520f0443d882f10fa405409686b113a215ac14082390e221c0ca1a86f70dea0d6426b885b058a4dfc16987d483ab07cc140807b12960aa40ea88e926be21d476d880711e10756154812d050201ec0f9894b0d9e08bc0ea88c71dfa06c443e8465202a23bc49a90cd11f616dc2b8865311fa3ccc77488f6855301ec4a58101115e07cc4a5807b0d9e04b42b587030502233477e83a306b60b1ca60412d850201ec0f9894b0d621b3c3818061007a018c231879b10f620bc09683710552260c47c88df06b60e8c17d86f8855304b43cd88751db601ec4a5803b007a0aa42c786230a5223343cd887b105e118c03d81f312961ac436784d911521be226cc1f305020e8c231806300c204b41b8879b10f601ec4a586b10d9e1c0c01e88eb05f71e9c1ad82c709b20bec26e8c5e8a53503c4c242a98f3621ec41781f312961ac403d86cf0b561bdc23188a9119a04b63cd887b105e21f441e846303e60a0430f807b12961ac4367803b007a0ba400181d5107647ec2c886230c5a16ac37b86f5025a244448286390cb6129c484412d825a00b408088f5112223f429486390552197241dc98311f20774487479b83e60a0430f894b0d621c541cd844703e60a043becefd1199118e03d875d10ea3b6c36b875d10ea3b6c231877d28e6250a3bec94b00f61d7443a8edb100e25ba3aec1f30502187c4a586b10e2a0e6c98882531075118e03d894b281e251a161c6230b1d0a0644f901f128e089403d81f312961ac401b803b007a18e4308828104ba4b24150839b08c621f441e865d0b5616dc2c7893c85030ecc0f9894b0c6a18bc49e8aa5123107ce4a981f30502227a0f9c95303e62464456892f0c6201ec0f9877d12961b3c16186c10c3615ac01b803d0f36087c164849108b21c0c030805f00c601943e5891d098e19143ae479b83e61df44a582c30f36018c03082e906ea06c402f806505070a0c3e5479b8f362402161c2c312d2508c47348ad8c6200dc01e8ef685870b0c455c44711990b0e48c82c328460ed446442c380c2017c0318065119a1f2c03d88ab05a60d6416148ab82020b5447542c38d6601ec36788630df2219476d880712390a0e03080390076019429c88631a9238a41798e2083e7254c1bc893d12960ecc200806300c20a0c1b9805f115623ac0ee81f304720b0c456835b119a22be0ea8900915b00dc01d803d1c3e32e411e8e5083e701ec2008037007607740f98639278e227c15082250c6609720f9c91103e622ba455d01f113e0ecc03180610506) (ReplayFast.packedGroup 6 0x3e94443874b0a26189c8d54513934a43244cc43b982860574870815528f6189c4d2899912260ee445844bb809a011c02487df1b4911d623a8cf888cb11942074491923624e4248840e88fb1a4434b851888cb011c024847c881f0ab400e805d12e611944bd849b12be103c02c80570a26065c25d451392e610044b644bb808e01246ff8d2702fe368224dc463003a017423486312355119624d88870e961f1c4b643b9879a214a156c46308ca0ab41dc88d70d7a126c443874b20c23bf44af90e11149126e026917122c61b5c4bb88f31da622fa1dcc49b12720ab42328463008e01241dc855f08fa013425584bb11a62394a8e88d911c61aec36b88870e9644cc87088988977246c2658047009218b4a3d8f0721c205540b2815d1b2a0e8c1cf889c893724e4248c0470092129423ecda71a5611d602c8057009a11d2156c2ad1272016402b804d008e012448f84a51b4e34ac23ac19710010ab6156846508c611d4485895f079a11a498a896d21c2050ca7b88a488eb0ab4232846308ea016402b8197009a011c23e8e010fea33e223ec56f0a22132c023804912363c1c870814308fa060c0c08cd888fb3e94443874b08fa243444e861f240d11f67d288870e961914776889b114e21842f09206855b247c23183b90abe132c156446588ca4d2c4ab446588ca4a4c4ab446588ca247c4ab83b51206234436283cd1f4a221c77c922521b622d2232c91f12ae118c23284758abe0ee2232c4cb0c561b144038889105e013400d804900b6234423285190dda436c0e2858d0b562eac47644658a3e006c02d86b708ca16ac7bc935b03891196367924924c1118e2ae843e888f016402b8196887f0ee448f44039a5a05fc6d443b9809a011c49443459e3a48dc7eb4157801e08cc0ab427d84fa032a0d9c3450d5906660cc81b28633000c18c43b38a0243fa1d5d2bd032d0d860648f24866f04cc96d83370226045c287920485a7003c7a98fae85871244247844b019a12fa15ec23f1d150aa62be84dd14c90a0609282f506c109be376855d0a2509ae1a6915d06a109a635886bd1f69099e21b843f1d5d097630786d30a4a3b92054c6d30a4a279203dc63b107a1fbc25390b480cb003c3528feb1f61018e21c840280c3218c4eb852115c1017e25684a7159d00f63e18fe1103222042a185df0e3100ee319803984b2097c0cf81c8806f0d4442b8352805b1aec83893a6802b4a8c2484011806a11dc21b90a0801f0044007807b117a240400a82d3058a0b5401683c311d500560088901002a1a1c1d9802c802b003c223839b057a005435c86170e2a21ec417835912960af400a86b900c2017c03180650df2218c3e5402d801e111c1cd8011120201ec45e8221057a00545e8837a802b0044480800f007a0054873893c802b003c01d803d002a47ec49e4015913e005415e83a108fa0af40078003127a252c31186b1128e1c5431e82a7050221f200ac2bd001e00ec01e860d23f61e0a008c463001f00544a9800f123200dc44f807b117a233400885ab08ca00b49ac893c802300444a3847d001e233400a863d12a6246435e8611006e227c1d182a7186900de03d805f00c600441608037007618d43b3825c8027344472e82711c75003e48e847d0022004c00784a51325003e00880150026268c30e88cd0d7a1c04324805f00ca11cc25d82a9001e01ec05480610072018c13380a51982305417a90611a2a21f443a9047175e0b041b589111a1a0f641348d1e84cf004402f806508e612ec007807b015200ec0528d0280270af430988cd0e021af438984a70c26192422d805f00ca004423984bb0552003c03d80a9119a004c031887d10ea1fbc41e865f0cb616ac135849b182a105ca908fe304ce07a4683426b894e184c03d8039002600ec031826f04d609b4a908c4b18ee308461f81e706720bd463041d5854e4d92016c947002323340ea895900c601841ba807b00be004c01d803d00ca0af438086bd117a252c00885ab005a24f431183ab0b261f2c0f489430d221a6436882c311d60de41a789010782459443187ba85871b4401c803d058e0d6c36f81d11c7e136c6a6402d929600442d5857707722404339866b005a227c5728c68805b00dc01d90268023004423a890080230b0c49e85290c9a01ec03080110026018c01689432036168c0f383d924de0b749838350805b01ec45e801300c616540f48379005914a603d88bd0026018c37186e703d2250c016c8eb06b600b223ac2c3127a0ee630b807b117a4d5c1d9c07b079222f2161c03b007a0b0a1bcc6e707b2405a15ec01512a500b60e88e12802b0054154837900f6017c01b803b00c61cec22382c104b2018c03285d700f622f449e88cd113e252c4a385b7057900561dd8015076a24041d9807b005a22f21d9c8ad077100561d983b505520de400a80650e761c74853842500ca2404154806306f21cec2eb940b0ca2017c01b803d097e122c23a91390686496223ac2a90e760de423a847d127a251c48e891909b3183c5e7402d86f224dc49e892f123a00b4449879c88eb0de403d802d118a22544cd8915169e25e43ce898e87670aa41bc807b0026018c03281e70766502c39d85d687670aa439d839b06f20ef41d943b986f2018402f806300ca252c49e8943126e1f2c3ee89188767252c49e830100f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c01f8cca8f8b388c0ff8e888a93152417982f51bb50a966898181199904960648d58810f0f7c0438158823b35bc0c08dcc8177195c3e282a5169d02e60928123023a35d205ac985131a060c0c08cc6816702d405980bf01723262059cca9016633d205ac0bb018602d465149e382fe343a4f0c129023e34e24cacde319da3432152c5b105491f164ca85b70f89200e4018651005601f4994816e920b24144da49db854e285a4ecc23120860a62253c4ad094e2c2a4a9c657143a254c51040b7816e33d2485c90b129626d2485c657054e242c48249d187761d124d9c5611d89269601f8cd2861b0c340ac4007847e001a4d1c17f1b6108f611e89c0810f021c14c499f8a1a04624cec3c71435266e39b873e9333093c9ef499786aa027a4b8c4c712e123fe26388fe932b2d9c25684ab16f1264e374851893233b4c9ae90ad00524e2a4c7ccf11b6e06146bb498d9ad636e40bf8ce2930b26140c4817d030e33224c2c53502f605e466841b389fa06ca2e1c9490b8605e466d49499b7e170c67d42419292342c64e824119f9000621b8000930716ac7f149818bc64f9a330c1d108321982421c61f043a1c0423086491302210c40b887d208a19fc89949818d1219f492f497b89924214a2a45b38742087c30f85b306f5196e309883d0fce11e49e2865a92f3000c2b886eb2451019635480648f631c14256845d0cbe21347cc924d06dd198605286491f9619843d885ef28cd25de9fa874292eb067c0e240078062001a4b9c0c9273a1092224c04d08923ce23bfc0d308961dfa229c45323a925be902926491ef1ad447b45c382f6170a4b6c41910b220147b2496b834a07aa4b4c1091b7a05e40bf8ce892cf12944ed494b895a252a4b2c04900960d324b0c81f0ac9257e0a594ad22a125760d081ca92b3087ca8b46bf8d7e1b0c53a4953946a129c512494b894e276202fc05f15962ba202fc05f158e12ac562494990ae340411e8ca085530bdc15449478bf217cc61c49439ae605fc675493f80e247da2e2c57d08761712146c28d2076182a49ec5df0cfe14f22e0c6bd073e170249bc2d9038d24be2bf8814923f132c42945a788da169a43bc56710ee1c6248ec45b2711246e35a89489233218ca4f49179e26415a48acd5d05ea38b2489c35b0daa1be2040c653045e0f5c0f2918d2742020414f49119e86243479144eb8c2612b4275490f9dfa272a3c4c2c90f1124362e395129213089c9894215842a084412c484b942228245de89091096286c76d940e921328442db825d141a282c5c68909140e531c507490992122842485c4a71411242692e8a088bc7179c2f1905a878f2b7c4fe83c71409241657e82a7140d2406025819d117523fe85788fa8e57538447d472991f61ca4395881922fd23f616a831491f722344078fa5162523e61dd8a5481f7138437c80fb06b20c5a47bc527236d081e103944e91eb01f404f46fb8d66491c37d48f39e2e1f8a205c2a72775036606c9299081612fa478c46707f10dae108836a91df03ac9d847eba20e1fac88648eb955a0e7c522400f801e305a474c00f153d09fe007827e8b4f003c2d347b5801e1ed2473c00f127d1666007859891cb003c5e34869801e21a2471c00f2149238600794b491bf003ca1648db801e4dea46cc00f2a1d234e007940c919b003ca1d48c9801e547a463c00f27d9231600794ae9187003ca2948c1801e513245fc00f264922f600793ae9177003c9be48b9801e4d4245ac00f24f922ce00793269163003c7f748af801e438a456c00f252122ae00792629153003c90948a7801e3efa452c00f2275228e00791b2913f003c81f489d801e3e3a44dc00f2081225e0078f8c912b003c76b4893801e3c52448c00f1f25223e0078f8890e3003c4384861801e3cea42fc00f1e5d00ae007802a80e7003c039485d996e398c23b8e5e90af08fc11d8c9a88e31934a374089811211c2429c70b29f109f6117870f27420a7c14b8081010a19bc42f86a904f9181613290590c0920ee353869d0d461a5c9424831833a093c8d691370c464c62144c6b50511002e325800a8bb71c042ed457f8e0a15fa1d5c13d0755200616b89e28ee70f243b947f58d7e2baa155c02505551f7e35d94be8f2f1aec3cb47a98c361ea20abc08702ad06de1ea81b68e7b087c39e47dd8c3e3c023e8c5750fa109ce35a82728f031afc3c045a3873a168a3eac0031e51106e218841a8ef7155c3bd441d8ae610723e5c2e128ed1f1e001948c8f77000c87747a58006434a3cdc00324291e0e001922a862b000c18a431b80060c6a18bc003062d1b2e00186ca8efb155c447434180060d023bcc3c918151da6010947e8ecf1b4472d462d8c5a2f7a3aec6b728391c9e35a93208dbf000c79346a590c62ea233ac6c1106118161ea90728b471b043d245958d7a21722c9c5f729f91646382945c8b1f0edc9ec458d8d6e45ba294c6b3243d144e1db93e889771804302449b806a4b8a008cb97176500260019240800b184ca1c400188ee00143b08091000200240084491a5b60d1a23ac3dd0caa455a232c357069e03cc9c0446382f63362207c3b525250ab6156895a8773100475842ad9272103c156846308ca12ac248846909364c541dc84bb0a26011c23a45139272103c2328463055a12ac248849b08d212ec00e805d0302) (ReplayFast.packedGroup 6 0xb244e887cf137640cc5064c0b8abe4fca604cc070abe3b22603c5250a422c92602c9b907422ac22d9cef90e9616ca601ce9b1be2158474b4beb97d63832600c12f08c52ff603791d88b8b07fc2e24bfb844e00aa5f5cec30ac23b2254cc55f0a9d2a5652683a31379280e5a88ab7073e293a4d1c665134505160a28b6694032d9c547835b14a904065ca8ab5150e04045a149ff879a27420a2c145164527469128efb101d2606263898086e30b741a8814106da4af495d886106e126966d7945f1bad268e336860a932f034c4cb499d8312062c6b849699442009c07789fe9293359c66f817f1b69250e22a84510cf124f649e818102fe348a49ecd9d0306336221ac435030205e46e744359ae205f46ce426784ce10d2483c3c90b2923be36786b722e20d6c88e48d995020d6c52348cd8d6e1ad4535480396462d5c2008afc8fb73f8498b4797898e403a32cc2b5056e01ca2dfcf5d162113f677d8fa089831c6449e87168977131c8178f5c88cf28b440f440b879a1caa1e3c6170f2d0d1e1a3848e8027195c009829f077a0f1a142c40b03060a12205c5bf1ba10a7e32b87448413195451d822f04120a7a1e3c5cf25ca3f4c29c434788ce509a142c17d19d509ee13d82850c150d0e4838b4e85cf0f1c54a899c8367069c01541a58816250c4a44087a7e22362009d2e50026195c3a185710ade173434d85fb2936021c39c8a030a020d0c4f18c7d030230b2043c0130d4e15bc34d865713a21d141de83b525ca1d0c2b885cd07821cdc3ed808702ca2a6450089e312d2322a043d2e517660fec32b808708a2130429c8555026a04ec44740878ae2195c2b785cd0cb1004e32b80130e1a132c4e887430dca368c3be85dd0aae4b942fe8f4f117640dc466814f02aa1f4442981a5010d004e87d86570e8606cc97286e50e1627445fd88cd0e8a23bc1da83bd0e3e0b9c0b2906b23c6288401384bb27d6200c247873328064edc5f58bed09fa04d41a3801313463812173c6570e8a1c7c4e887430e162334477816f134a474c05a8135267e0b9a5d4c8df06a106ce32b87430dca1c2c39b8735119a1d141da871f27d62ea4372870b03652696972870b29f61ccc4d280b497f7195c5014001817e0002232c6ab08c9170e68e8df28817050c2e142818c2a102a0fec1fd05010aae1d682aa94771b9c51d4bf988ce538a13fc77d04fd0b4e4b282d297ef18ac89848c7875a231a44ec38b11390d9636283648eab1ba43aa48b18d663f92317c62f1161238e37488e2918b1c3446248e18dd2238245fc635117d22e630488b897eb132c2ab854e83a7074c0db83c915852fce226813b0a712a6654c805285cf3b0c1738e6a919b1c743a24325864e0c946c347e99eda23322c0c7e90b012e3e7618cbf08ee3ada32ccc8918b2196464b412382462e3a5f8c5f30bf20a5a5f7d28321620d3a5f6cd331c1a05fc6d743639ab6355c1788d4a806300c41b14313862607325d4cba91c192e3e80e8b8e97d7115493f85cc97cb278c3e2c7c51c212f7e1468ed4953f0894552412182422a7a5eec8b3063516264ba85890c1524de116893697a3151c9c94ae9a6e213524b4cae9095a25a2330c3cf0cc12f3e1f884d4932b04bc05a45db8d76176a090c1211aa20bc46a240b7932a02da5e3c24f288d2ebe5d78d6d19ca062c6e54baf978e2ebc66a4bc7831206146cc4bc5937e0e8c527477989921de2574ca4515f22ab42cd89b492d32d2452789bf0b362ada231cae912d2118c6de4baf830e347a253c4a715de12ac57b4ba99bae05e46d74b9d9afa062c67c4b97900a42aa5c9ca41149228f40ee8a56810f0f7c0438299045a22ea043c3df0532021c30191e2926f0f7c11b82df294112262fa860109110c4e18b893706252e3604d8b26911f1aa4353888e964322cc18b400d801a2c825c5c6d30da22cc25bcca4714964e345244121953e0bdc1798e14808301040904443889a110a575c2d906312b969fd8ae495d325a46b84435886a3b12572d17307bd25ae0948f56841308244b54255849209543054ae1a57a1e0c9e94adf8bee440a567c5f32a291bfe35b88591cb1048e2db85b1171502e609180b88b431c2ca058fe31e82168237ec6fd0cf61bfa057c085015d2b2e16f82d2958b2b144e34ac9833e072a563c84b14252b164d790a91361276e4ed89c6861b4b9c1864aa7874626d2552c65505312a7e70b8e4f05ea354a51dc3d9233928e653f84ad1511254e51e83a3135d092e12b824a9217282415389b6886b10ec21a8eac80270a5405d89531216004a2a4c5491a7634f41788d3e946b291c05289f6836748140d9900a94572c042568b50944b08441ba4a21804228824f9d28d23be27ca4d2d03723b9048602289a4817302e469b81211a79278e4f18c4516b1268e69581831d491f164d18d348687195c2b885cd1471009e011802685cf196476641a5834a0d0c17340c5818a379a133c43304cd14d63e281fd040a38e2195c3270656390205ac0b50a692886012815892c717e44b14a1d8dce09aa447c0f9111d278e2db92b4807f010401f4995818226524c2d1f90caa4fd484345358a6a261466e818b1ac902de05b899493c305e40c08dd08247048c4f040c593c6362a05bc0c5016d27fe994802a93e715d435649e5847627024c6c3dd0699010e0a8802a807f)) (q (ReplayFast.packedGroup 6 0x148426e8863080230945e68c490a3101565d985710ade02849568c37191e391464083e9008a04ac027843b006a0fec2ba89f30cee315410180550f9a101c51881cb04220ba45f1896a883f15bc6478bb3083e218c2008be721ca23a45ec441f976615c42b78bb901424ab461b8c8f1c8a32041f480450256013c21d803513e619dc62a820300aa1f843e684070af613a429785af083d15ee5dc8bb30ae215bc05092ad186e323c7228c8107d210ec022804f025600d44f9867718aa080c02a87cd080e15ec24f8bad20a223a435241238ae215bc05092ad186e323c7228c81008a04ac0278bb3087600d434d86a70b5a2f040918a690cee1374431851918aa30942e282031eb2310c17492c312d52ee664a869398fe1a4a4c4cedf09ce013402580490ae232546278c8117722622624c4811eb12f062b78571256d2efe2b8856f0b9a2ecc6478c95184a13744f9497792ee0aea354c6a90ade15d45df81ca93e715bc2b88bc113e52efe108831693e715bc2b88bbe833331d462a8c67189e310c6128c310476066236fcc6717661aa42b78317184a4aa451192b285532ecc354856f0aea46b40b386df18860aa461241f980de3e020fbc1f7040a07e462441f798da07dc62849e58c0617d412d8bb307f615bc63a8c55192a310c51889e492d72ecc01a8c3712d6319a350cbb307f61a6c35386a10ade15d434a8f2113e51a4e9568bb307f612242b7869284232ecc1fd85f50aea084489b4903920623441cf8956996f30dc618817918552e462fd85f5266d1f3e12587ce81432d3c0508b908ab70afc2ad49118006012c48888b3062926665fe8998928325044a785af128926262cb898889cf017402d84e6995b1bb460385091e912bb63738f4881bf037c5894aeb95da2bac11b4ca98e1a3cda653c55d2412157a057c0af0c1525264a48ca719de06146ba4ca782f605e46664c2198420d42651cd6902fe33825d8d4bd1761004e00982be994319342ae4c9d8dda0d4a213cf3f084d326e4ba8f7b039932662878b94992f31dc5224ba98dda2ea263ec3d114150cae5b68a5906b62a4a192c32b064a363a478cb4f18fa293a287c6cf0db62a420d9c0490a12143c28688f103661ab2135c6ed04d524be4978e9c93b7276c5b348a38a2a013445145178d221a5c28b450393fa4cf450b44fb8a0613ea645c0dd021910f621e8e03087237ea21ec43d086e37f2249c409092531be86c8c6e9913089c44f4c7d86b62a2263ccabf06b629f25bdcb7b094e2d3263bcaff06b629fa46cc8d9162531be1148633159e2b7c3054c699d3a13bc6cb40398c6a00e2630ca97094a2a6a122c1b10c360912403c8071eb92586516896098bb087c3839076925f3a642b08df28fb724bc7ae43cb87961f6c62e4c5fa45e1f02620cc4116e1244e35b891298b3423c4444c5393422d02626d22714e91606307858098972924592835b15050a9e1538a0a988b0d5c1a892bb10c12a865268a8706b62d0a36cc6d91541310650c83d1152530fe30f8f5a987b18744da4aa18db62a8213acb1904ea2cd261cca87163607745a14ac7942a2b1c50b4807903222344034c358c561b144c8431985aa0c62617caf103ba29fa613c6b10de92a863678aa095bb1aec3588adc971b2e345b64c238e0e0b2436191b88f33201c3cc91988dff0b2437f45ed87e602222a1c5ed0a8515fe444888729ba15fa610d3ad06ad303e2db90cc97a311bc23681d7005501ee309807a8bdb1c1c2f64bc98b5606ac9824bb58dc20b3442d4915922a39d25d8c46925a908f611e8e5693c3303c4f08df896f7129c5bd4b898006301c9424b7b9622129457e49e39156154a24fcb7b0a4e127a07bc0f717a10c064f18b5706022d9a5bdcbb1179129a65da8a6894df2b742928ad894d32dec2938b88933b26746918d9d030a373a4cec99d19d2061c66c4a6394c6149c2908a6e94c7298c2928a6898332cdc559839f149530166028b26823b04746dd8df5030e35ea013c7bb004e2c823afc75f1832366c0c28d209833061c0c48cd68b77085412c830b06e908f62dd8e27047a32ea5cecb9d19dd273e4e78c191be930765828521160d30664e78dbb031233da3afcce71b9a062c6b742bd847e1d7c15e4c178bee17f433c40d781ae3c92607c9e1181d305616a831695ef2bdc7534c1384f60f924f7cd3102f637524f0c9ef13c235ca608cacf265d26662fc85ff0cf1152617485491332093c0109338976b14942908b84973b36d40c48dea93df05f40bc8d9e84ab05ec0bc8cce81a3034412a88f4823b446c08e49cf939e37340bd8d20939f05f40c18ce6927b24f45ce8df69297273c4a589ee8d4b1a945da403ba5260a1c01d4c0d981a34ba607cdbf030e35fa606cd2b0ac233e2605c63128f5302623484b681b3036425b434d83ca0d32603c00324512bde69781831c111ae635d86b90d7a29924e8c44b088a0fe23e7c60b00fa2bb2349cb49163a100457b455b976e1a4c2ad87cf163227447644693915e1a4a3c4c7070f112a666038b1913a3149c59a47ab8a4e1eaa349c7430d26274459c8b2b1566546458c49d18d261f3e2ad8c071d911a4e39f8fbd00064a4c3e78ac31672296c5948b6f16ba1c1c60382c9098a1b4c3498c0b16051f3e39f8fbd0d2e2a640a180030d2230245598b351632292c1e686cf04ea) (ReplayFast.packedGroup 6 0x191c132916307aa02944458887111a1e543f78ef90eea44345228e9114820f941108279055243840e781430c0a063c1c1855f02120b1428d417988c205e40a18541103221fc8838a5682f3295c52788470fda44344fb84a51042159c3d6905d1e0a296c30e86b1220e497c43a868d1f4e44fc5668a4102fa05e48c683db147a4e5401a48a394aa227652486bb291221d47d38f5d148d223e23183891b291c567ac85f502dd1ae630e86b90e2921e6231893d071a0c32438c99b0e6e3ef2389c6e30b510b36166822110f219fc0a582cf1ee221d43e187131032177c7ea48138872402a3c8c27708c2204c3c848538ae605b241fc6bb107d21263808c3e907f11843cb48318c9a49ba3ded08d1dc23b9a154cca724e9063611083c9031a1ef4834401180220aa2405c61328551fe62e3901b25064c123f4c5210f951f8640794cd11111f6608c80f10dbd02be86280ae8fa7087c164839d12bd1f3e367880f23623fea0f8c6d103e11f362b585b7107d1f2e40c874d10164a9c2b281791f751ec663d8737192103e607580f886cb06ac1b247a5a02a303a352c6a51415120e1158bfa88ff120c23f83e089df13bc73e4783956a0e844de47638c3e30f23a4c699069d1cb620c897a8dff000c9b9400d801a2d8236fc7b924aa0c5a1f5c62907d51ab663e8a828d53126c81d8ff88d4f30e455a46a5940a27f40ee8a168d430eb43dd40e78056228c07387ca805b052c35d82c9073e1c5401688750bde541a34dcaad185e2bfa149cc691d290a3682c8293051900060008ca88d2b000465646938002326a057c001015d13ee00084fa836700040d940d1800203421a5c001069518be0008c128c1700045c446038002268a300c001180d17ee00087ce8beb00044b4427b800209ea2f2c001132d178e00092ee8ba300045ef4589800216222e2c00115c1092e000824a8b5b0004565457f80022762146c001051915ee000896e8aeb000448f4573800223d2248c00109210cde000833685a700041694571800248d2123c001048d15be00088528a23000428845558002239a16dc00105b514be00093ea8a170004a6a44f780024ca2273c0012995137600094c489630004799449b80025342148c0010521122600087a480fb000403e44778002478a03fc00100fd11960008f4a88a30004285443980024812004c0010011109e00091f2883f00043c1431180020c421aac00106a9106e000889c880f000476a40eb800203aa202c0011ea50fae0008f3c87c3000430543d180021ab21e5c22120d10af64e788490239037e06f8a80855315fc39642858232045c00f8067015509f632783e084bf283c1e88a868427008c014846d10e108469e992fd2125003e346800e841b060c6c641ff87aa285a0fdd3550f8a1bcc0fbd0ed1c1507c62b685b10dfd06661a4917d07c906261e98a9282d7357c26e8eb2825b04b41428dbf031233ea096c2851bf104ae1e68ab0824725945d440dd8c8e0f2a05ec9e31f6d021e355808681631c3431740a18d3a119203cc6b1119901d694787e880c71adc5fb40538006231a022c6130f6100d6327827c805f4f9c008c5e50bc5003e36e84f68003000402e80590a722624000c0010022003c09f85fb0bea14e47c08942802300bc64a8be1001e04fc5d983fb0ade14e42288489190a16b400884ad094a2e8a017c00f027e4cfa000c00f17660fec000848900a6059c0ae816b008a00d2000c8e9001e17d434a8001192a00bc0b4815b02ce1c8461887450cae34945ff8c7518aa2dcc02a402f91d2000464a8bb3191e10e46128bbf09ba2f040178bff08ee321433b8c5516e602f40968c2b009e003a017cc8f177e325400785fb0bea05740b5802f0cf227943548095111e013e09892188003323c0078bb30c0615bc2fa85710d2a173432b800102d2056c0b3872118ea30c45ff807500c6321423b80bf25ea1d843b187d30ff24b2c0278c5504be218c11f89d480c731d42b8856f0b9a195c2e889f118aa07c402ac0bd057900062d58c8f176615bc2fa8571184a1374093805517fe31fc9658c8518aa11dc0008b81188e07ec240942f170d0156007816b0dbe2b44792800e809f2ecc21c856f17022e145be8b8700c612c4359861707d6497a022c5d1170627c41068213033100d664a8bb307f6014c2448473191e003c30085f50ae215cc6128bbf09ba049c2138c810cee048c058807925e100be007816b055231d2007cc37001e15bc2b88941001e139c0248047185a05fc60f400f986e013c0078bb307f615bc2b882bf25ca444c2748ae3192a028402a80730f6a11446408c85192601141f494fb1856047c01a8489005d00d60228bb3192a10ec01a83fb094a11dc20d8bff0fb21d2410181ff187631544188c42805f2ecc64a843b186e013c1fd85fb0ade17d42ba85ad0cf204ac89b933301ba08e45c88bff25862b6c0fb802e82572ecc21d803507f628c4621840503fe427a06ec56f0d424ccc0bb405597662b8c64a843b006a15c42ba811b0276050409a8c2518ce30ac06e8205021a0c7c19481eb189d003e5d983fb00aa014c23985710ade2ee405092ad186e323c027812b1c8a320409184dd184a4a6c2aa800f196d048e5d989f3093619dc1018c5480ab15c42b78bb901424ab43498bb30d361a9c2fa8c8f1c8a048c20f90d900aa))) (q (q (ReplayFast.packedGroup 6 0x10fc0eb82d7075a12fc33686770cca19c41b986ff0d4211fc89b822926da05848aa447f80b2015c0cb82ad003a011c024805b00ba1214206847f28f221e20ebc4bf0e76255c25f82ad0cee015c02e81d71f5612e20ebc4bf087e18d40c888ed0e76075c4a780b50daa05543178933058e18b42ed89268c6b0ab425f873b03ae128c31a805900ae05540cb80b48c6b18bc31688a10c3e21dc49c462f91ba235c45b8843113118b61d188a0897f015c25f82ac83f7016c02c8373008e01240fd894e83af0f6c0eb44e78096011c54f44bf80ba12fa21fc6e707b218b20ebc1d7128e139a156c43f055918b616e8fd0887f10fc39b805900ae065c02380491279186643185211315125624a8e608c0b192c9a240b5808e012405a899b034916f630e93dd240d14de31d924a8a1705cc8bd8176892b343c24a8e64893b171ca0540d381a6027a030c06114dd10ce5488a7f1506418c545442fa7de439a14fc00311660f42115c63507c208ac644428994962a141ad8b3484f324fc97d42738c7a48fa0dbc6c32821015602a8a02823f1e244444055823e20341cd805512ae112c08f805516d228ac25b873f036e155c15f8c19164e148475f41b780aa12dc08f8b6914563b0a0b5cf0b1d821dec97b8f5902d5063632684b080ab01540a1862d09460a7c08f8a59059225544a889570cae203411c839b162a10cc580809d0a160a2450c80b104420f2432480a51ee206345ad87c103262c9c80a87950fde04345b6849d0bbe09ca02ac11f101a0e6c02a8b8d24621cfa02ac62d0736203408f8957053e06dc5fe921916022c5452c82c912aa254432b87071432416411083c909ba1924052910d0c321fcc3f78b5b0e9e222c13b827903ea01542de8b6d17ea2ff44068239183214dc2928cf7194a064c7f8842f254116f650c864916fe0f942de8fa10c0a02d460c8b630a1a5472219c29f023e2964164880d073610cc58a462d823e203414f90e116022c54252873f0c9a18a41cd870d0c5a286405780a5079234b439b8d1e8c5b1934314822517760ac48e9825b22fa455c4cd89008867255c3868143029e137450c849b0866164a26ed10d07921fb477c8f70853f047c56041b788d218d404e90e108960a24449411f89ba23ac30e81b716ea047c1cf829f157a193440686290e022abc50184a50c5a1934406862912060e6c3178bbb056210cc8e98ff70e6e22ea317caaf0e1a281405780a51a5634cc5fe85570002146c90c8c008c5b2abc22d8903101a086c30482251126281483e86491406443405287ed18360dba26ec1b716ea047c1cf829f157a193440694c709ba30645028aaf140602945588521057e52e20dbc11f073e1af455781b711d6280c830887d10ea21fc3f78edb0e9a43520dbc11f073e2abc3918903101a0e6c2348635013a43843178abd0a160a24502889320fa18b40db94148c5f2034481839b0cae112a316c3e50e1a11a431a862f2949184611282b11776474c7fb4433844e2eec32791d3055110a64ca8170855318a4158917d033a096a144c669159d047e501811f0552296c326880d0182293452c88d108522914a6380b114962944524828914ad10a608f8a4714b220341cd861d08b6129452b910710fa1f9c3f7847b011a2eec88689f68553291c08f80c1149a1c3452c880d07361c8c3228a03055227dc285849b177623ac22c808d0c3a129423d87e30fce3b6c43e87250cf6418208fc0c1149a290452c88d1101a0e6c52a8611023e48f431c82691492291c1e68fa51116221c80a883d0e96428c5229375013a43841fd84a30cbe0a8431682592092294208fc11f1496280c52a8a59018229342658557218223ac25684b71d85047e5018a5514b229242148a468183291c5208a59101a0e6c230811f086605e452294a71faa27dc40b881b0f2a1fbc3bb8fe1018110ce4518a58831f1ee40ba411f88c2132452088cb119e203411c839b029649c440b881b0f2a1fbc3bb889d14aa05e452294a713ee08841e48649014a1e443b991010f423e52086c0a50c9209dc62d82788183052c11083c90ee6192488080a504ee3e548ad8837018210cc13c818f05a207d408f88cb0219112e8709375089602748f792970c5a00e2363c14b227e3f9c4ac456796b229441ad8a8a8a5b2ad44ff89bc8a3705c497981748a0f02bc2bf80aa80231b0c26386db058e0042277cb3b156e54645a94493a1d646843728438891b204c28390fe88a303bc875440988a2146a12fc25f168d0e0e063903b0936470a160c21910bd09ee68c8e81092a39f20fcc4ef1d0906f658b8b0511fe2c2206cc5611d09010e1d88043045221140de86351f5603640fc8fab013a0ec40bb86771fd907e604e817703f20d1a06cc3b11f5608a442281bd013a0354083852d00de38f4245404380860356172814d2119010e04e83b10452472c45c8f75108a3eac10786350e1e0364773908d04f60b74021864d01a9036604e83b10452472c45c8f75108a3eac10786350e1e0544160802b294e09ec2049081091a1a6406c42c1829a0544021802b0cd2124a06ac3b11172027411491cb1eea21147d5820f0c6a518c17280430cd242f2021c8b9231e0b0408380d524f205b420480428553099452d8a4f070628f47d1888b110e1fbc77c83e7221a291436382a929da29021c1ca4f14b6) (ReplayFast.packedGroup 6 0x479c1fc41d781661bb4384833b07c6048c01583530d8a03542cf92b11da60f9205bc287096a1cec01c80b703ae0a62157c3bd08910a661de84490dda0ef43a8935b0d3227d423e41d78ce21cec1d592bb257a100c0eb855d17d5075e1de863321b61a4434b86c502e22fac2248303029e000428c842308a502de9f284b50ce619c439d8039077a18cc05b837321b6438434886970d321b14819841507ca0d3c18e859f23ce096c1fc8553044e075a05bcf59077a18cc38480b7088e0a64098851a85331c243198f59016e111c1de81708097012c6f740b7896a19cc338873b00720ef411c87110e120ddca4e87bd18de031c0ae8c03179602dc14c8e7f1d0615846f6429984020ea4157879f0f9100e625a8039050e0ef4158864f22a6479c5dd822523a60a649ad831c85cf4b4486d403989ce1c8c25a83bd07ce122ca11809d252a4cd402186910d2e0b9c27d90e126ea3c1c9f984b30cee4a240a7855f007201b43b644fb8aba3aaa245c4e70e460f9c96f84e70e460f9c1de82e70d36122c352916321b60a1c747888b0d8a0db45c990151cf2159c178919089cf12d439d8b94897f1bb4300448b95062ac48548b24868f4a5404e8633091647ac8f68346896b0ef425f9423096a112c5a044bf96ce436c36284b71646200c5bd88631d62521c75f44b596462d9c25a84bf157a052c8a68fa7103e2dec82b44bf964612d41de809d157a2d9c35a8863098e052c8a68919102a06443fe943702ed12d65b38b2310c612d40a1936d00862bf44088b10896b2c8c3a182872932010c54786d514022bf448d908b2791123e03891ef068d122e04e83bd1f5200ec8f791fc819b03342e84485a2d21a341e691228907078c45e44078bfe17e40668406884f00fc213447f857e2faa14fc3b52329005e00b829e8457005c115444b802e112a021c0170085119e00b871488a7005c24140e7802e039a109c0170425112600b855a817b005c05e4447802e17d221fc0170cb1021e00b808680eb005c03a443d802e2c8220dc01717b9104600b85ac82af005c0ab4065802e0192201c0171e710fc600b85a687c7005c2aa4387802e16621b9c01710d10d5600b94128677005c46f430d802e4ee2182c0170b250b3600b88da8583005c46942ad802e2322029c01700a509e600b88c48467005c46141fb802e23020fbc017117507d600b88b48163005c05841db802e22ba0ebc0171159041600b88aa81e7005c45440d9802e229a062c0171f8102d600b88a48167005c44f4073802e106a02dc0171135016600b889680af005c44a403f802e2242015c0170055009e00b8072800f005c00387370e5e122445585590017005c1d68800800f005c16b80030c9a1c2c418802700ae01649e98bd31e4a016c44d8bb7173e533c05a8017106201645e980270912016c26682d70e16000c8a5800b0822133c326862711360f844488bb727a6101c792805705d203642d493e3035213ec160844908a619cc182811b125e03140fb80070ac2100a003c0b3007e32ac6a1843d000e07d46f040d985ae000c91181db01b1016e32680270e72452c385883100b2015c02d40d9875a399a02ec01711ca12c202dd3d31e4a016c02e838d070e05ca02ec4890006017423b908880b7189c9e9840704f24f4c7928bb700b602d61aa8bea80b74f4c792838d0349016602b80272296193439c870b00b212240018627015e1a84075805d071a016c1f8810512c648640d2405d8c4e12c49d183e080b7005c16b8003046a08cc1c3802b01d60c5a02cc01700ae009c8a5864d091220c416b80030c4e1c2c44d84cd07c211ac02c800b0b96104400b88bf21120eb435081611222122c33893e280b32edc3508059299e1454035806f088a065c5f54059802e0b5c001889b02762fcc844816113be122a02bc0270c9a1ce424488310f7203cc19d86a08097036474040278e62451c3728bb7057e009c39886270c12123c5f5815d2289009e00b87310d3a12d402591470c1208d42a6914502be056c792802680971b9441882d7057e012c11a822f26560eb45db86df009b2a640fb404b8e62451a024c46907c1011e32683e0803b183c3b7401b88ce158a00bc017055a016402380492432118a00bc05900ae065c00d80170e460ab4251804d008e012400e81550a8e24f41f183c107ca3b4c49c89451f4222343a685630a3e012c49586ed1d79012e2908926803b006c00b87230ab9006e0238049088e2fb200bc01712b500661e182cc802f075c25f888500b2015c0cb873b0032005c21f805b00b2006c1ba82ad0ce2015c025804900ba12e4234801d0dce0d4c4b286ab0e6e153200ec05900ae065c023804903f61cdc49e401b8e760ab433886650cee016402b804b002e006c023804900b6017400e8885176e065c18680b5097212c411b82950e6e0f741b993550f8a07dc3798619130d0c3602c8057032e1cec00c80170efa10fa05ac05900ae006400b8197087d0076156867709ce1cec332866d0e16016402b804b0092065c00e86e7083e0b541a980b5076e016402b805b00ba0c342c7854b063617ec0bb401d80b2015c0cb82ad0cee139c338912b076e1cec332866d0e16007402d805d06e611fc30480b5061a144c2fd8bb1097111fe02b82ad0cee01747d484b8887f056405a41d78e160ab402c801b00b6)) (q (ReplayFast.packedGroup 6 0x6f40a0882b040e46445944215873e1ae2103c20700022e62103c39f1f65075e5818fa729462ca20decb03165205044e581b1292d06e658183451651048e0b88f59024506d61d89366824f131c2008781024e137a0ced0c914f5050652e8a6d14e60a0c530411b8c761f32084c1090236000c1d786250e41046e0a08b2282130504591819d16520ed408d9311163a067454e8a49164a2a0c1e9917111de23ec444851f1532157458287f10f5e191463581090a2e145499a8417241a2bc208dca0b033a2ca41da80010c4a2c6c3238b25137252dc10e872111161b1458f856b0c36046a0cec14103371cec5914141800205020ccd483009505060a0840f163d05060a08b1c82d70a9c4dc4141a0fe2c6c59489b9160a2c9435986570aee539c3078705095618ec23087cd0b0208740d8884b2956292208dc5911609018611a81510729017e0a0873b08e612dc02f8ec302362b04030873b1579018655f8061156e12b455a89171561018655b84ad0cae11cc2ab82bf096e018475f41419582046e55b8abf0d622ac4293811a8277132c9f8801682474ff4231411ba0a62aba075c0030941036e4c18aba81a31ad436d870313020c844b840b9895a1d9a05bc3cd157d01c653c8ac3162e2d9452d8b2916de2ce438382c90a4600de262856d0dba25b200fc023003e025407940018c6612040004029867223f2000c0010cae00dc0218029176e01c4371865126b64b7c1ed92af016e3e2c18e819b281501c601483bd176e00dca4c80430002195c319870926b64b7c165873707b602dc637902b018e01c480691f1066a2faa038c65700e102de8f5918f23ea3e0429c8bea80e317345f2403ba7ee05ca01bc02900022edc9ad807115622ae455f80b720c62ab401d803680e30ef49ad8bb70002195c03880b716362c7c5928a4908962c14578825d177a136458c884f141620bca7f927b150502de1de935b176e000405b80b901b612ac06840db877a000432b8b0908962bba068c3bd00024d6c3a880b701721abc31d80d1167a2f0c57a8581292a00da068c3bd26b62edc000865708962be425b85b704ba2bcc2ab816b1d8e444c8ba40b990c60ef43a8869126b62edc0008613095a418c3b38b550ca2028c58640b7976e195c5ac8b430896129c25b8b1315fe0ee43ff92f7290e3c2c59a4071877a4d6c5db80010cae18cc29d80b700e2034405c8afe81a32d641418b1280e302dc5db800100e2032e256891680e302dc5db8001007600dc020403b8a7608949ad83bd176e0004038809d294a00ec8e540b78a764d6c1de80010cae18cc05b8af10173027401b94a52926123c01d81c8816f000458f860f077a2c9432b94e70e0e2edc31984ad08ba02e405b8ac681731174112913f102e40543f381b51e1e11ea05bc63d04421f32051c56300f62092038caf500834974577403b944205cc6928174807303ac23b816c806f000432b83468053000432b874280032edc25a80390002199c325864f0c9a0ef4996820700520abc86d86ed0c9e193434b8699193a0d5c22783e506e63282014c3bd0c9a11241de8acf0132043c0cb864f0c964cb410391d30c9a0a1c3a886651eb21a64512817102861bb41a783c107ca0dcc2ae8beb037a14144944001807212d41de86330e1200ec00080290dda04440878037009e0a1c3a8935b0e7619dc4ef8f590d2e1a64051809d01320e0c020822704b606e40ce8375004e0d3c222819906e609ba020c4b900e2072402040a3877a05da020c25904b6479c04c8095044e114c01380b313a100de08781110c661c2439d867905623e0421f803725ba14342848457097e3d641de86330e124d6c0bb809d2782034201bc10f1f02032c088828717d63d64282803706e60f940e98eaa806f0ef40b881432a0a4d841e08929037900a625a83bd0e761122000c03b007212d439d8041000201c403482b5097251c2000c4b5007200ec014803721b60264020873b077a18cc3488699000602e405b8351188a028c969844902e2145c2ae80010492266205cc73b077a0dcc9b0844925fe145a05bc0410e760ef4319870907ca0894158825b28e20e0c15482e6806f12d401c873b077a2eec01b40a3a38e035ca384037877a18cc143875126b61a4434c803706a20d4c1f2831d1de900de1d5803680831cec1de9423013a4cd4a5380430d221a641f283510756085401bd2d302ed00a6014853913be11348678037050e424201bc633005214e44a182b12226032c226906d057e172c97287b513be1bb487d873b063e0ef411c871104d60f9406a822905ba0d4c01b819d11fa098408380b9008100a615f86ed21f61cec18f83bd0c6608e4388811b0f8e050409d80b70052008411382df0532048c1a982b10cee032c0ce83e5108a3de41309403008213fc5f640419a8e0ddc27480410a6a099c44780a3032a4b141d440a38a6a351c2a48d7d01b633e46a08c8b014627ea05bc13b028201bc87d92e50e760ef40bb809d09720afc04a80b3013a1bb488986330e1219e415880d1016e0f94135812308464c2205bc3730f7a17b41f3403b807212d41de86330e7619cc05b82bf22264cfc09a86ed02820a640eb803a8533089c16f945104b5075e04a809d057e1bb488980b303ae0a6434c90da87cf157428e4299877a18cc38483d106a61b141a0859f082a) (ReplayFast.packedGroup 6 0x283a071c34f04722cec5a18b3d1962038c1a98aa10202094439e873b18a50d4e59e839d059219d4128cbc30e762d02080c61b16761cec1928b41219a1f5c42785831611038e30d856b16861adc498839d043e0b24383837702022d1c12886cf064a433439e86750f5220ac41a901504020d7c3ad878d10da038c51b8ffb0dea14ac3ac43258b5616bc192434f800226f21a3c33904b60fd42d44345800a2d72024c7090c620122128c6cf073a0b247ed8a0e81eb03d416d40e58dd2122407280b283c3094491d81e111790cd603392bd21050cb616a89791da6079420480a086530ed455f4325a3d22cfa0eac78b04720e6c50b89db03aa2d6430a839b0f1620f41b2824286430cb4a0780b6862f2dbc78f8b38862b04bc0b74305905e1e9c5d593b304890bfe2078a8a81032afc548808116c10b4e36e872c84af473c12b82d306760cdc96c918527360d5a169c1df080a0b4c118802a859b061c1c0418f8da61adc164877881eb1aac16f80f5059905260a4818e85f310c41f4848685ef037c582403d8e2e1c6433f86810bc200f41c042db8dda0b6a173ce750e6e39c209dc6e526ee04ea105c2d926de06ec18a820b0dfd0b467d384c917ae17ac3ad42a5a7fa10a2106ca5316f229520bdc6551eed05065ce81411b8a05ec68941f983f236420bfc2a502fe083210ccd1902f637ba10bc00305fe0f4208dc8630d6a1b3c0f984c712e20b145168359062e1feca1b402f8d6e1b3c38184c7296e3164344868b005d03a6309845b023501fe074807e835312b44b341578dc61c2c1ee8ed303ca47a49c3898d035e507c20293068267286c7d28a0881b3198c33583e081a70c5410c86fe819b19b417380cd0dce0b5c398912701a6056c1d340d3819a1cc47a686e705ae523c0d487d9042e24f2066c70f00060b5c1e880cd01b213449e681570cda152c02340cd8cda06a4001870f01a6033409985e2819b034c39d870f0c9a035c16894e5019a2fb2168c1a90ab1034e387800305ae0f44a47864d000e06a43dd80ed025e13549d18023008e0fac10b80d305a22ff490c817285a30e340ad893c83530b5c00182d1000e15bc2ba86e5099a016c05a866d0112011a059c2d700060c541f681a902a202ca173c00317490b46001866d1749009e1b38369004d0b2e2638a2d10ca1fec35a886303ba25c47fd81f309c2081416482d123ad0ad63698c8d211d0abe36784c70b16413a148c737262a4bfa12bc2310afe0a4414d41df85be077a10ec0a5142d07fe0ff8b6e836b288c71182f71ce5033e6aa8d4f04da331204ac095036a0ad4114839705ca087400082dd21d61d047d680c71349025604a82b526da08a41cb82dd0596087412b8fab0002033c157806f072e0b743a2873f008e40dc25c892911b23a1a157d2f30439025615a8229072e0b7410e91ff05ca025401582af0e1e0fcc12584710e6a1d0a165c13d06d50ad60ae821c855f08740ae91a28557358c1798e86843b087411491550e8905262288148855315cc28540478e16011a153c42d28d90a6616f83d080cb1934032428790fe0a0e36985250f950a067ea8fe722a109be10f83a102961c6c2ea838110321a0443f87dc84d7052c8cc82678e3621d47d385d484c31ca44438ef911f62064242425b8b524be42d2425388b61c1c110910d0c922102124c707176904ee386813a813b52c404e4247878a1b1a122c6b705f108f6359881c803f0edc00f422b8d4608aa113c70b092508763878c6e842f181c203421581aa0aaa104c2590479081e1ed8208840704e42dd41f38e0a260203ac70d00e9075e2c481cc825721cc09541bd826211920dcc151005506b619281ac835f1a443a440f18226045c26780f10add06b672383251b3a0ca473c415988ee05620cec12f0f7212fc7ac41498f7205da062c2170189051e1238305274505065ce817d0306337a085c34b07bd0196a47862700c9003e330810b0832003a07ec4d30055027604e89e7063a024205fc0011395024615882252a21001659484c70aee1afc00284730282067405f8a6112fe25f45d3814b0292051c30b8ad7008627741d18efd03622c3c0f9887d10f621d41ff83fd0f161e9c7d3853d0bde09148188a370122080c3b087570e8e03f40d640bf833a2ca400280bf1eb906760008b290282050c29d855d0296272c0ce8c33024506762bb930321f607347648e3710c606c452b41418a7615745948577000a05040ce8001035e28840e5934d1c6d06be29d855d172a527458b907d1a66029450d419da29a02fe40c887f033a02fc5bf8043121e2dc20a0c53b0aba375a093c75b10ca246a05fcb71078e2c5a047c70504a501de60787d7109e0a02019c571083a08bc8c6864f07ae11ac0a692c10055001659481bd0282131c581845d000200cc11483b1011e00149e48143211a0b745ca40058802205c03b87e7279600143148be8811f06f401980011606131c0a08b9505ba42340a193c900ee2e9a019c033158501de20086c10aee205c40a8819202a1ff443f919109ca0bdc35c4033837a06e40a086c1040e15e40eb8875006600049058b988067075c43a87fb0fc606e4103857d028206bc2bc8033059206f411c86c10aee117410a8b29098e461c3c0812709be11e405f82f7088208743a99007258e023c03b9348843b00044d3420783ae)))) (q (q (q (ReplayFast.packedGroup 6 0x381a0bfc65726060004a6f90fb02fe531c25b8b7b1d8505fe5508b1b27ea218c4d08e68824f00dc017853b024d055e0318037005e155c093802f006e018c00085570dca0ba40ab40db805e018c372803705d2000406d8557024e055e58d8077137a2c244318615095615a43b38825167e20f4328880926f1049e00086b70202218c92e89190aca050c0a58823155e20bc14f89131501040608489b915622c1430a82c902960e7410f863b08c24afc34486830a85036e70682e907563a1a031c157006e00bc06d8b1900c62cac92e8b0680c700044dd8a9905d20dcc559827505920e74373875d165e040441780630dfa2e2c2d5865126f1040610f839d05921efc4119225070205f42b484ab160d036e54c8157006e1adc36986f910da219c432886f202a3be43fb810106e6036c5588001059226e4607817f073a087c58f84f30702220c36284c302860e1c54140db805e00dc3698a9902ae1adc37c886d107a21943fb886f10ce3be40808373057e131488485311e32105c06d80010d6e26c44d78707059207c409389c31da61ec41e489a881b700dc01786b70c2a05fc557909d01b6160a080c7f70da61adc1748101163601dc0008531137a05fc2078ab482ff0b241ce821f059a4892080c1010fd2042455841018e0a04020abc2e902ae0a24292835b006e2a0c0bf8a39086618ac36287e5245905fe174815705121314369852500020d6c4d78037005e0afc0bf8aa106e6520453e8707059207c41ce821f11622a3454586510dc631c49bc87bf0b560dec1c0934f030e30a20bfc6d30a4a00041ad89af0f961f4c4198c79181e0bfa0abca9902ae0afc2ac8ec882c702bc0b182bd0af61d7a0b1c1530a8e0a6411b415786e6000401b802f057e195c0ab8a9902c611a417486970d8a1c742a68e9b0e660bc40248ac91c69058e23486310dce0d64384933502c649d478382910e661aac269827906a206f415e416388d218c400082e90e12057c0b181651ac2302c16182f523de2bdc71a87350d25055e15f8657094e12dc6438ebf190614943798af3156626ec583880b0c26087c31d891c82030b24168407182fe35d4677818b1bd500de01786b705d204040ab8b23168200041b98863138a051455e839d0e0e0b240cd82bf16661b4c2628239142a2ccc588803716be30d4038423987921ec4611419ba98e155c7a794ff15fa2c440a184dd1429055e39d802e820300bc080886303350406017873b000200bc1748b23138a1f4c55e83b50202055c1bc8a3b272e4a0c7ac94fb036a35820abc2e9005e2c8c00089c50fa62af40808a8f14020b1c36a8b2318ca1f6c5884101876a4af41b683ab212252741ec85d915ed01c60ab93f4805f01c41b9802f05d22d1c207834480e3000403840e3845a4b02038c02f13962b0c1ce82c9043e2ca44af8b47005e2ca4038802f13962b0c1ce82c90e0e087c35b814302a6053c1c087c10f7e04045b280e30986457a080cac30592272c10f839d07021efc41787a70f82405443181d905d21bac080811f16ba166c2d182fb1de61bbc26d8788823f1b143fc87428203076437583c103a647a40f286530b561bf418b835903be2382071c82f202a0b2438381d90e122d942b686d1036e24d47fd8b3916ba16ac362906d162e0f8c7a8864117f250145814071805e2ca44318ac303b2272c08083c103a601c4783855301c62c0c22c86090bfa11bc40f862127422c5c0f28c5d16c901c60e983c103b20ba426580a103ca01c2080cb2910c6272c91287c30e9a038c34b84c30d3a132c59c82bf0da60b2435b89cb244a1efc383915f16ca0ba43c4885b16ba31ec64887f9255d038e7838b031dde2c5a017c6b70d9e0c841ad80e30002047c1cd802f059227fc1e68545137a203c347888709863be41be81431e0e26d412887ab136d00be19080e3000226c418e835b14fa1b3c38182e904a2218c0178ffb0a5a16ac11c862b0d8a04048368f7911121d0c94194d915760bb455982db1ea242c48898eb90b2e392a176c4e305de06da11cc5ab14fa0c9455c8ab30b5e0bb455d8abd23d21bac1a7411f8d9e09447de92930d220c9408f8a7d156626c455c82390b5e0bb42d58abb157a47a41a7c1d30fc1047e36789ff079a26ec4e0880f098a047a192c6cf064a27fc1e68ac5138226dc3e785af05da16ac4e189c523d21d544d443258d9e29f44d88ab9155e08e42d782ed0b562aec55e91e90eaa2812190c00101c60c844328edb101e0f3418e89b08643038c00086cf1236094218ec6cf10da219480a8edb22e245ac40786d714fa281455d810123d252a4a914251956227fc4dc4101901e1b5c19083cd03a62aeca39917681c70ba40718373076a4a4c03b40e38a760424017c6cf0d6e25c443181f305de00bc2f3879680ef0d3c59e8b4301c62ad459d8077168e1b3c08082511656149418e86b7248a433218ecb3b0a4a21ac5a086cf0b5e0c9459f8a0f0c961bac3238725111231c408442518d9e2cec084886310d62d0411c85ab0b5e0c9459f8a0f0eaa2c2211cd323219904065a18077168e2cf40d8836d15422a1c8b38b3f020208e42d5882c84732cac59e8b470d9e14a45a0864b22520c742ae8e2482032cec29288ee80ef2cf45a1807715422a1c36a82510362186c37d8863163501de59e8b430e7604045a0825100ee) (ReplayFast.packedGroup 6 0x157c288901280ef004403b4073802a4a4c0088a4714a2293c1b980770aae1cec5258a5504ba295a00ac0150e760f041b981f72026074c010864f01c500563a180c5002a0f045db91f906e64fcc25b800126ee3f642ee82bf085a2fac98183ab1dc64c3ca6f8985153228749858072818b0f0424085f30bee530a00ac3b5018a2edc00a83c120261544a6185dd02be14cc32a82bf20fa0132062c3b50bfa00541e090130e72496434e873b0a9e30240af847f176d00561e08709018a1a5c34e83b5002a17f405b8ecf03a5005600a815f0aa1005606284cb176e0afc1e080a10d2e1c2448081f717d6068c0f1871f0c063e7c00a84b6818b0f0406280db076a074a06dd0f11d9d03169fa83b500220eec03bc077010102de30485fd08de11b4960833b17a2134c1e840818022296a03bc3cd148101ce5578a0907862a02036c73f0dca5392034c557027500c600193d700e64db200ecb3d06e62ae200ad3770c624cd493a846902ca0054605401396820dcc55e4011800200bc4e38b4f002200741ce821f0e762d9c30a8013035600c4121878d10aa14dc589403185d200040099283005e00440188b590e7601b439987370c561c240344013800200bc4e3801100622d6439d8b670c2a007410f839d00262d3c7bc85ab1626317c4414031803a000401789c700622d0c3e98b2480631b042b5802f003a004c008806d169e155c59a8223164900761748013063e0db4008806d000200bc4e38abf0652103c5ac81b1003a00c471581b5047e352c65981610e6e431a018c02f05d22574a47873b13b500760178abf081e004400082e9003a4a0c919904d28161cec1808e6c803b00bc1948abf0002271c2078b5903620ba4009831f06da004403681b51c46352c7ac8d83064e1cdc71840138022000401789c705d22a440098abf0652103ca4e873b26a62d644ed82bb159206c470d4013805e2a4400886e700da00044e382e90e121c1c1ce821f003a18ac949873b0e6e1ccc01885ab26f241b47bc8b612506004c034c2a113b60a5414b897500d2141a009c02f00221cec5b3863703564a4c0098001138e18540368733169e0ba438482430f0a1e3498f885508b2197c0eb84a3041e4c0c5e54031805e2d9c03687330e6e00044e3821f073a01dc0188a170c7a07543e083c9244900c6362862b0dce01b400082e90e1200c47e385cf080a077c9cc938b26723de47b380c51da607941a6850d066900c6000802f138e2d9c30a86c50c5601b4174870900622d8431b865d109a1e1c12181ab1dd63e7c0348507052901de0178b670e120ba4000806d0c561b1415089db00622d8431b856d138e185410f87070dce2d3c12b8aff09d621341b7845b162500c63738ed324064e2c12b92f6803b00bc0088001138e2d3c5ac861b003a16ac86687d7109e1cec5b3858316250076000802f138e2d640d8861b043e0e741648a91002225345a78077219a1cf43d48675106a1f5c100878d109e1cec51b8b6713b600c48f484af003a2d8203bc001005e271c5ac80111522253403b92250e760c048f483c9142d01de0d8861b0d82087c1ce82c90f821efc80a878b0f4e3bcc8188a3705f60bf421d820100610046000802f05d201dc5b0801115221bac08f8b59005e2a445b08b6f0002271c04082c9073a0f3406e859b28b2285a040c02f00da020455f4011805e2dbc00089c707a6209c4438ef91f222afc1b98b4300222c9203bc02f16de01b400089c700ee02061b9855c80ef2afc05b84fd1f2101b60178b4f00da00044e38373157e0e741648b1300ee0fec04b821f12463d3c7f48aff0286116431084a5070223cc23c4077805e2d3c0368001138e0dcc55f839d00ee2c9404b89231e9e2bfc040816520da2e3c33884b6812f0afc54c8ec8810300bc57f806d26ee2d6420984011d6d01de9bb93f325262bfc2098b251de22d62036c001005e271c1748b4300ee025c55f80810d8a2d640d88e9f1c6e072c0e6926b23fe01b4a0382aa810300bc5a18077012e2afc5928001266a2bfc78e8817103220f444680db16de004439586d7010207fa06dcb4f1f5a1cec50b89db04e62d9a04bc077005e00044e3839d1d3d01de0178001138e0e6c19482c9043e0a042308b1280c7218c82f402f805e2eda01bc48d01ea4bb2017c6b705d200bc01b806301b6064409385570002025c9498077024604040a1925d229a26dc58687a5102d025e017803700c6049c06d81570002155c1748013076a05ac38e86310002155c0c886e50e121ccc39b852f086a142421c8337021e119c248856f0fa210448e98097263a00ac0d98237052a05044e791cf0efe4b2c37989b282af00bc01b8063024e00042ab865716f60ba40ab807716122bd458d863b08b6196c431941682ff4a4c0098ebe82af195c5bd86b70202245c020412781b6064403180370cae00bc1748709024e531c25b80011b462fac2fb85fd00264b941544127805e018c37280370002049c0ab82e906da195c0b5914b02120aec0bf8aa11ca905fe1b6925d11b239520abc12700c600bc01b80010dca05ac8a58157021105ae35b86a70202497406f4127805e00dc00093f5024e05ac0abc9a124ba242a093c65700024fd415d8e6a81b700bc031803705d2036c0ab81270cae05fc0cd8aa100024fd44bb89a11bcd066ea6384b716f6)) (q (ReplayFast.packedGroup 6 0x70c0834041a0b240ec13184b7008208c438686028083416481d8263096e1574118866d008d00be5db8b93073e131436184e90a42458415f887b008200bc6468248805f0e7c8b0887b10ea3e9c38082c9036e1b0c2748aa9008a1b645558651009200bc2ef861d0c2e187c4288a97151626bc0588aa2805f458443f874d1e1a21ec3fe85b907f621d47d3802f254e13d4551821f135e4dd46304049873e458443d87fd0d8616e41fd887f0e9a21d478b8fa705920dec63185ef135e21445519375152e534c54d4045873e458443d852105921c0426286c3191a216a020cb93073e458443d84c50e0213a415f8521056900be0be9192803b06d41b1401b82e605dc07b807e802b1c2c0d2812d10761cc4305401380023012008c001166d00161a481128003000400280768003004400980050002005439d89d2802b004c5db801b0e7600440028001002a27b45b3801d122d0046008802f000a0122017c005000226e4a11802f176e001400080410196271a020c005000226d2009c02f002600140008011138e26ac00d83bb023500be0028001002a26f200dc005000226e2009c0bf000b0044009800514922c94594942315e21cec5828b1d164612b43108015163611740848ab1043e1c1431d80e90126011458f823f0cb61f0440b853e802700140088a49002a04ac58d810904c22ac2002c0132846037400994230082275c000802f003601cc36686d100f6001408f8a7680f7004c4eb8041284600bc39d8a4724ba02a2039c073005e508c263925d1eba2054062873b015101ce0179423148d006e35a8863098e25c440386cf03e62584516801b02521fec43280c300c651142708ffb086e038407f82050ed623547aa40418026508c039401393ae010405d8013002a2cac57a86a70c421bb400a8b4310c62bd403d873b168202e42568b3f0ca2028c584407b802a2bd45a18b470f562c22009c0bb0082275c03983bb000600545958b431f7a005457a83770e761b9400980db20c62cf2039c01500222932020c08100f602cc02080bb176e004403980eb14b501ce008873b0dce0f6404782c1096e2dec52a807314ad023e59a80cb1665020603d80b300821cac3918011076a52741ea81ff023627da03dc08f016a01ec0088a4114ae1b3c165407b816a01ec04040d18da2246a05ac07b016a2b0c1dd811b157d02d6047807b0082188422e8fd5102e1f9c41e840b08ba1e4c5b584ad08be11e45ae83fb20da16ac4058b16811f01ec00a84ee80f72edc020862100f6023c05c873b016a205c2df40b5808201ec047873b0c4202e480a907b0169023e39d856d0c422d9c55f8637043e023c589407b81661b9c020845d098e14f440b80d10e762d9c5b0865100f62c4a06ec01114ad0346431907901961cec05acb570c56120405440b3808218845db80df016a02cc072800d0e7602e40a240b381a202d439d80df176e010431080bb01ba1b9406d80b30356525c5ac8b5701722d5206ec621166a2cc405c8b32816b010406880dd172902ce00183af05ae122402d80b30169037e0208bb701a2037407180e510c6204406f40e59522091c55f40e3972a0b5c1d7800300020054328873b291e3cac07185f90c560e5c10a80e515d1038e00182d71e560ebca4786e30ca2000400a870901c647fc05a842115d2502c10a879b0206172487a93d310a5038e97583af05ae523c0018f2b26e21cec3288001002a05340a8838d15d20c3407240dd8e461cac80983c1075e466c08d876481a300445db80dd0082295c395886301a241e41578a3e81bb0374054873b010103765db8041095a004448b8a5681b718ac0294041802229141dd80db06862bfc581873b00822bf206dc11b15fd00160028a74818b00146268a6c81772edc2748097002a1562054c01114a901dea118011009300044d5401580ee1cec5db804900222dec25b801514ae29145248a5500e7218c008906302fe294200ac049096e2dec5db8077002a000c1dd806900e621c415f8a991d4501de024801101d6293c5238a57148a02043d58a48809301240089423149e295c1b9801527e64cd478192930d222e4c524814f02a6294403b85570e8602043e785ab0b5e294c32593090906169203bc011148e293c2af8a4b0e76097452a40498022508c5278373148200044d5821f14ae11a431880150e120e6c03b8081298e292c29280a906fe220c0a18a3d24ea3c1c37387370e660afc34b827902c60122054c7bf105e1f0441c87950022508c00a8469000226ac52783731482295c523839b00ee0204a638a4b0c621c7439d88f90152540431f8a5113ee294c4c88b9280ef1c8c4079315110e050c77c830880e712042fb854d09961a742a885f90be607dc16c9423096e4ddc9a5841300022edc23f93030f1e1f54987815d29be175c2128901037e2a94039885d1cca125473780bb16ed01ce5c78904803b252c0d489cd0956274a00ac073002a031403b40158e7600741dd8001002a155c0398011148e29045278a4b11f2295c1e483c504ba27dc51e8a510c561b144c8820c80e70ed400ec07300064cd400a83c10e120dcc24080eb26965084312872f096e007420f87c701ee178c57682a516f60d845d7401d803a0f145478a8515022a44545825d151100761b9853b156e2abc009801d157e097455940c5802a) (ReplayFast.packedGroup 6 0xcc062423184fa0312117c6050189033606680c4831b063406240d981b20312023c0470189019603280c4845b5444062409d813a0312048c0910189001e00380c480bb0174062422b893a0312113c8310189088e35480c4843f51f40624217982e031210acff70189084630180c4841f24340624035806a0312106cbbb018908168da80c484074f8c062420186aa03120ffd4b9018907ce15680c483e3529c06241eda96203120f2c4b10189077e24d80c483b73fe406241d78b8e03120eac2b30189074e33980c483a319c406241cd8cde03120e5c66d0189072633580c48387193c06241c18c9a03120dfc629018906f631380c48377188c06241b9856203120bcc6790189042607a8c970c3a04245ca84bd11b1042664b80c1018a0e6c07a88470fda23640bc910d0212140c1ed861081fb140c07a853b11b203f442189ab06b6271a084c0f50746271c1ad8108818303d4060839f18f1060e07a861d11b2129443b871910fe1d342b188751db606e422d887d0fde19ec34386f10376125c24c85e90c92140c0c18a91287a1b8402f828907b653a20ddc51f082e13b47858288837323645ca86450a1e1c920d6ce09035a36aa08fc155023e156204ac3b10129018e35a8062836b08b40da414780aa051a0dbc00306590406266810082f70f6c0bd417982f20202073c6ed01cd06d601092c0823f4a0499d811f084605340dc41b38e021d2c0a0885883631b4c4318805104214c42b281ad83023a9a0bad1d302e900b60a5802d073e0b242f085df07023f9c9d341a995322eda0d1d1bd00e5066e19f821082e7031c0b941898c9e1c3c8e1817b056619bc2b9417f89822c6a067c30f019e0bcc68b8e4104da394a0bac98f04aa328a0b8d47522c105be40d8881098105ae1ed803482d3023c74f4167856e40120b1c4cf007e08aa0abcf990e9652448224147818229320a2c0232079050633e9118827740a484a823c8257195c0624129801e452a082c10521bd03c671781831bb9034e5e2807a801f034c09486e70dc62a245a580f107b628440078b0a81e31b8c0698b4b0dce2a245a780f10d621a7c3488ad3137e04ac1cd83ad20de23c4527887b22ce20bc5a49441060a188c5a6412b8dc6034c5a586e7151204a4372869f291e0e4488b8141142103c603d80d381a61b9c09d80f1025204ac3738145135d03f607e80ba828b05141cd869f291e1b9c372872f0e623aa41c991171b5a06040c58e0b24ee34c20a2c6e70dc61b943668691028a0eb454880bb151a28f477e887d10f640544178935184e2a2c2d585b1151e4c14a898f231e5a1cbc72685971d7505163978e9c8257149454840f18dca0afa069c6e5057e1a7c09587310e5e1a7c078814501a61954117948f02be2fac07093310535034e39780f1028a05340a886e70dc6051c0698157260607b40d640d38dce1b8c372869d0d3e0db45e983ad228e10ac94085f90bfe182401580c507f2033433c83030b0e034a0abc69f02061cbc5f641478e5e0ae47c080e117d5051637386e30d3e462c8a2839906da315c0d640f18dce1b9434f8691044e03c42998067231602b4096414198ae3612081c10320fa0e62094c6e70dc61b94366869f0d2204a45428b31166a1ac409d89bb02822834a47839b20de21ec3d3882f075a0a24525916728821bdc1228b2f17922cca0a0c1290dca04ec4dd8b350d621b8c59886e7150a1a440628141073641bc43e887b10724d8c5978623060a0eb452541418dce1b9454286e316620744132869f0e5e1cc41c88c57079e392209dc69f02570ec439890d682531b94008412798ca1632007c1d10c86003a091cdaf21e63b2208fc2e3279e0e541c985ff046a0b9416e88e2823723ac05e410992a602ea083c1db00a9040e11790c48203108c4c940fd93fa2a045438843135d03de6608561198501b60fb92010376479c18d858f0aa1005e38680fd002d006e386947900360c1c10b854702dd0006000806c80ab000402a40c18002030207ac001065503ce000818881db000462040eb80022e32074c001093d0396000880c80f3000403c40e38002266a070c0011e89026e000809a81bf000451340dd8002539206dc00115cd032e0008ffc818b00043a240c380022d6a05fc001139102f60008b008177000454940b98002286205ac001174102ce0008a428163000451740a980022d8a051c001158102660008b14812700045b8408f80020efa045c00114e102060008a5880ff0004593407d800229aa02cc0010d95015e39b805705c602f41cc846d08de0b94015404582ee474c2e1403b8f7205c201cc0010e7d007e000873f076e000420f801f0dce5394a25864d0e1606ec00187c70bc63d241858039049e02641258059206e11d201cc0f702e9007ea25864d083e1b9c0dd81c303820f741db87c700b2007c90c8f81032e3044022806b182a0d1c2e9401f8e16000c20f864d28960f741db86e703761f1c02c80390c52051c00f80f309a200ea02cc64d0e1618a403e85fb07ee016401580ed0a3501ee0008b5080ef00045a2407380022db2022c169026e059c373870b04b201141888001243230443a240458dce04bc0b3816904b2080c0248adf026e056c38580452432065c98190f901920724045860100562edc26883f50ab224a460e8ec880930b7ca284045826e))) (q (q (ReplayFast.packedGroup 6 0x32024d2591d9e2784142812c8087010c99580830421003654c82f704ea4eac0064045800a153c2a88f4f09a611bc93292f11349001601b81c1000a011439c91f91d9e003ca618ed10092048c13a4049808a0704a618609000a2edc01b80ef1dc6045403c8bea808b0114026815b02aa053c0a981f702be01240cf81a700d20c6c1d54049809a05740228155029e054c046821f02be4c0c0ad9377000a2edc01b81c100920d641d5813d238e3c9487a8361067201b420f841b04022a94035833d0a9642fc0d58ff304b6011c306807d0346048c044407d98e617c41498af114522e6c1298ad8809301340ae804502aa053c0a9808d043e057c0fb930302b64ddc0028bb7006e0704385843d00aa01f41f0808507821cc4024802f05cd021648a8b9314ae4fd48b980851da20a4a03ec05526ee17dc0dd81bf0a9a0c4c20986ab15ca24542f88a5714c601f4532813b14cd02360fb81c12432035c03c8069a6ee182488f806880f307945fe406988a624da026c045000a2edc01b870b17d6072c146804c808b00145db803703821c2c0778ee3025e37948c1853300de019c9fa926f26ee2fac0e584f7097206342298aeb00aa05a2002c03703821c2c92c84cb0ef64f0c077804500d6019c8068005069601641158e76808b070492c80370ef6132c9e18bb70e163564022806902aa4efc085406988d24c6c5f54045808a00dc3bd80ef0382496426593c307ba044c0378fe908de078481c4045806e1dec6ac8bb703a22faa01bc2bf25ca00dc22a933f026a04fc2ab804529ea40dc0d240458aae132c372851d0392070492c870b09ee01142a6816508da0fc481c81f703ae01e404940458996155c372854d07e240dc0aa80f0806f0afc26585570382496437292e50e1602340f290fb01220254056846f07e2110c825821702aa142c0a7806902c2027c5e3804500b200da056cda3057d025615f8fe925ca05941c482bf099611bc23683f10886412c047821703ee093403c9447012701641e8409197ea0afa046c2bf0aae132c304854c81170154047817502d902265798b3113d62cba042caf314be022c3f589f880f30e1419d81a1011e02441ef4061902a21ec8b0817e80a32fac0e5828c80870214995403180020ec4114803926a606fc1058030800308a41d88167037e02340009037008d00060468001037205ea000c001011a08a41d8935306da00bc0218b1327c2285a021c0430002023411483b126a60db4017823301c615647739281023e024c0f78bdb14660cc4551404380e60006046807904520ec49a9836d005e06fc0238233001e07040b3804301aa0254000903701c62b4c773928100c2076c35585ed11c607bc1f7805101122eda028d0eb29360142044c07102261ee41d98bfd1cf239ec7208c0d04e202c2000c09504520ec49a9836d005e06fc023823302ce010c06a8001025202b40768dc7071617b4044859d099a15ba04ac22907624d4c1b6802f037e011c119816701aa04642ac8129015a4d54a4d8197012a01bc07081d30b423b440fc827b016901e6046822907624d4c1b6802f046601e42ac8e8680f301e4046822907624d4c1b6802f01263a1a076cd19043206148758d90812709a4046822907624d4c1b6802f037e011c22c81c102ce010c06a903701c63b9c940806103b6050c47181ef0a82206443f906114fe281c1988afa80f308cc0218bb700f22c6c2938af501da414c584408d8466010c046807301260b74846814301bf2bfc592893b1685024e0498233011a01cc592816b16850236021808d017a023404986cf0762037c98880f301da41d403f40ed846601da06fc08d012608cc07a9463058a03b403b80df06da00bc36780791efa221c03f8c65272103d604680930d9e08cc1d8822905ba48e484683c1028601dc22e8322811b024c367807904660ec407d906110ea3b6c04680f50c3a041435680fc820b187436780fd1dd2097a07ec6cf2279023603c906110f620bc43e87e70c3a1c3c0ef820d26221164046802f0dee16ac11884a308f503ee119804315e2010c04986cf1dd22bd2049c09304d203ec1198b6f168e418443a8fa703b20b7484681431fe903ee0218b0281eb0b7456983c107624c443919163026503c602a85c280d301a402a40b38d621adc05940dd81e23412060c35901a1017637383dd0372017205bc68d058a1a1c07d405d844a1c340ef81c3042a06fc111817923a61da405b8341045900be060802f0782041c62580f504d223c402e8b9300aa31e48b082c910ea3c5c1bd821b031a325c46c85bd20a6135c0c18ed880bb03d4478802f020e09a40e083db0a06017415f8a9911b2029482981ff192d0176017810707b6140c0e088f1189603d42ab805d192e428c43e87ef221a2362060caa10182312c07a8b93005a31e2060c0c1020e0f6c6258aa101ea439406e8c968183041c62580f5005e23c455088d902e20e6c060810900ca037602180fc805f041c2ee810711e203d41348289153200bc00788d920a603740828c96805f312c07a8b93005e31e2083c107046a2e5464c88d914ae03d454885c1157e0f4c163826924c2221c8d381b30c3a130c86f8c96820f08d45ca88d901ea1e641cd8106846b2e5462580f5154205ae64c8ee8818b05ac0624189831203120b3c1670189007e00f80c48067) (ReplayFast.packedGroup 6 0x83c36889c28027004c01e402b805600040168037007600f61358ab08077004c5588925124207d43ce8b1e806f1ac438088631eba131c3fa877102e216d425d881510ce0e6c17c87fd016e457a016ca0504d60e844d48a0b03ea1fd4509402ba1ca1fac50540298382001438586e500061ac458d886320a600040de852f156a1ac40028b1b10c6414c00082e90d4e107c014919921921e0c0fa8b3c8053130c09580050d6224c4496886310fa21ec43a887f0f2a1ff478b874d09c2008c2b18191032a064c2548029141e0f749fa84f90a120472014c3c904421b24086827701fe0a8c8744027800a2d0c5928005157e11847ea881910fe052c137802d14ae271c86480df03ea2d62012c0050ab2025a00dc00500ed005e002855880130f741ec8005078206a400d8bb70012005c0128077149a16545074025803e0044040818f0171007e006826a802f036c0518ab514822acc059828709921b4c1418017028221bc3d182eb0df1002600283d907ba006c5db81a90dce070438580030c02002426183c1028a007c0ac802500ee26f45958b1b0f061b4ca7b85b3172e434200fc0a3156a26c45598ab115ba44cc36987e910fd00263008003037e0edc00f852f11fa00a4004835923122f3c11790e71716009c01280a31d422ac2013c077167e2cf44148b1a804b0afc0a58dd2803701cc5a18a17157e2cd413784c9138e006c167839b001a1fec43a82d521922c945ac86bb2291007654a807680330064912401b8296099c01e401982fa4372000c0bd003a2c0c0008aad000a2bd413789b50036281c00c950b059e29fc08d8875083e43242178af880372bfc00e8b03000a2bd40008aad0e1609bc4da81df08b23f5440c887f037209ac864839b02363c6c57c4001803a009c581802b2956291435e80010ec6006c012816f10ea1ecc7d380c515de073c92f8acd0d0a1a340a1918d14fe31dc50f81870665009e013802b803a2c0c0028af4804f281c01380311369009e4218aee804b006c89091a51359007639180388037291455380bc802b009400a930f004a039400a83ab029a0544002801b262204a4a47817b08a2074c10381e10ab1006e01280e5002a0eac981815b02ba003ca75801b005e0f645f78041004e090400e8a3480370094a75801b1352009400a83ab02b6009e4d5801d2506033a00dc025002a05741d594eb00360104729823f047609b465792831969006e64f823f1a11005607291ff27a24654012930303ce0714a75802f06da06440208027010202fc015919f003608ec00a401b803633fc0c28d8080571ee4098812502424bcc42b823f04da32d2013c0e5004a4f4402080d3000a2a5401389ab1086291a013c1910746271c93489b8804b0394012919527a20db4017803b02e62522012c0e5006e0094988806506da00bc0c481491bda39e40c08d8e804b03940a8814d006e4a04015800f03821ce40028559007e0b7401383710049009e072803f26a618242fc8151029a00dc940802b000a003c0e087390ab2133483e80d3238a043c970850d07f206740bb877f181a28d40138fc525d205e2013c3792506009a01fc0e502a2053401b92810056001400781c10e721564266907d238a0db40178071029240344cf8067013e06f401f8bf907c201641c7805a808327dc05c83a3135100de07283d9005e0db41ed838d029a054406981c1238a038c01b8177018e17940cc40378f724ec40289354804f059400e40258dda0404610402390c61592010c1b9044a088c04e842702c62f54118858508ee0b8408880f8803737041d58db2802f09a438b40159b8636240c28d08801b0e7c0a34005800a00342ab8037002a3b8c9878737176e2a647538d2f031636aa00ac00d006e00142ab8bb70e6e00548c1806720d62a6457b4015800a1cdc01b8557176e2a640d6400d800a015c0028557006e1cdc5db8015001a474c54c83150239005600287370aae005401b870b2606005c09291d3233e032497890370086077c0cb80230042020c037813701b2011c2068973037607345f88fe3038e07ac18c8055011e08240d48d93030e372200bc00526062edc39b872f0aae005401b81c10e162a643af857b23422b54027926500b206bc012820500ea07a200ac0050e6e2edc00a800d027a3c942e292db133900565db80050e6e155c01b8361002a2a6415e4015800a006c39b804506c2010c02086e70aae00dc0e0870b00ba46340da8017015640dc011804701b247840dd81cd17e20a9c0cd8861004e005200bc1c103aa029c2e292bd09a2005a022c5570106431414580ab01421712021c1c10e1606f40f980ae803700145db836d27a63c9400691d30aae1cbc00d40158272022a006c0050e6e00142ab80371532273a002c03703822edc0028213008a01240069179010e00540d283490086132c9e1827f0ade4fc402a805901ce08ac484829d011e24ba021c005008a00545db8037153227bc7054015806e00349fa8045176e1c2c0218bea801b0704002804500922edc01b870b001a09fca7a802f06da17dc6e3804b051a0862006c1c1000a01140249275176e00dc00681a51bca045c5fe804b002a00ba006c1c1000a01140248bb7006e1c2c00683db03f6010c017836d009500360e0804904260f7c147800d085a1b8c12d400d838201241ef828f0e26)) (q (ReplayFast.packedGroup 5 0x3a4373800500e601fc04c8f5d05a6205463880a88003000c03f8001000601ca000c001000b000c00d4001800600240088099000a00c400180a30dce218c00681c10e16002c05c83dd036a008440880008017052c8a6881b1fc2205441787fd0d6a0f242788f7107960e6c05b80808013001401880030135001600386e7001a000c002807700fe02fc38284c700120f6403988630d6a003c274800b010202647ae8461102212ec40b8815000200cc05c85b513d20be42b686d1211d003e00b822680130034001800500ee01fc051814b0fa64534040881510363e643fe882f1fc201cc00782bf002200240d8400f80e61ad443180a3000a01dc00780b922b63b741cd80b6801f01cc38583dd27ea06dc34a80c10151001e00180bb0006001403b800300fe004c00180730daa003c003802f002a20647ae8098802b21bc48d400f800601cc43184c70e0a003c0008f1d165a41e440a8011018606ec029836d005e049c0404013800603aa006c07b00072edc001800d0026005400383ad29560b5c0008f97019a129410e8d2a802b004c0068003164a0014018801502e22d0a009c01310c61ac400680030062414c0008007003200561cd80148033000c00280310026003443186b120a600040038019037a46640b8806110fa21fc4de8a4d125a24c454387fd0f4e20bc3a683d9044e0b7401985650ac615645078103032206540c984a30952029400e835906ba28ec1bc8f550a023d6494187b701ba07f407b401d90c60704002891b0dfa034439386830d0e16ac59f83fb253a21240bc820303c62cf422c8f6a8033001418f86d5005e246c750882f003a0182009c0050006003458d86b1006226e430f91331086497c0ab887514161a1434687ad1f4e52ac1ed8035159a073c0a1918d150600bc1998187065d00365828b13000600140068b0910c643943b8800110ce2a040038913148d003643186b1000a00c41ec82dd161226dc87287710c3e44cc0008821074a21ec0de856302861ff425183990c12439403193bd0001000e00180051612000c5828003001a2abc137814b21ca26dc1d2800103ea185c586400d80062c4c0018aaf003e000c0028b08800700140e0870b004a13a437280270d62000c0098b1b10c6414c000802903ba00345438a4d2332241c43a887f141e3c5c3a683dd036a008c0108019137900a60028ab480271ac400f8ab110c61fd4872877102e212ec41f8a410002219c1cd80e505e607c40688a0505f216d2001c6b109d200a4230802b00060004830911100bd000e00186b1037a07b400988631eba131c3fa87df0ee212ec40a80cb0c3e219c1fd87fd11ee) (ReplayFast.packedGroup 0 0x1c81c1000e00042748003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29381 : (runProg 6 (evenMask 217) (s29381,get4 s29381 0) p29381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h46 h47 h64 h78 h79 h96 h103 h106 h110 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29381 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),Z5217,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1729,Z6022,Z1729,Z1729⟩,⟨(R u117 Z2747 117),(R (R Z7470 u46 46) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3879,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1161,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1161,Z1161⟩,⟨Z1954,(R (R Z6638 u46 46) u110 110),Z1954,Z1954⟩,⟨(R u57 Z2918 57),(R Z7720 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4370 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1316,(R (R Z5596 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2222,Z6949,Z2222,Z2222⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z711 15),(R (R Z4562 u106 106) u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1472,(R Z5666 u106 106),Z1472,Z1472⟩,⟨Z2582,Z7204,Z2582,Z2582⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R Z5251 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1799,Z6145,Z1799,Z1799⟩,⟨(R u53 Z2763 53),Z7517,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z281,(R (R Z4140 u32 32) u96 96),Z281,Z281⟩,⟨Z1182,(R Z5478 u124 124),Z1182,Z1182⟩,⟨(R Z2003 u47 47),Z6721,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2939 121),Z7777,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1342,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1342,Z1342⟩,⟨Z2243,Z7004,Z2243,Z2243⟩,(R Z3209 u110 110)⟩,⟨⟨(R u65 Z845 65),Z4703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1509,(R Z5723 u103 103),Z1509,Z1509⟩,⟨Z2658,(R (R Z7268 u46 46) u110 110),Z2658,Z2658⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R (R Z5327 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u4 Z1838 4),Z6378,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2818 53),(R (R Z7584 u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4214 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1233 u96 96),(R (R Z5519 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2082 u112 112),Z6895,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2955 57),(R Z7834 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4448 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1377,(R (R Z5628 u32 32) u96 96),Z1377,Z1377⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7078 u46 46) u110 110),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨⟨Z901,(R (R Z5121 u32 32) u96 96),Z901,Z901⟩,⟨Z1553,(R (R Z5776 u106 106) u124 124),Z1553,Z1553⟩,⟨Z2689,Z7309,Z2689,Z2689⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3841,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1127,(R Z5372 u103 103),Z1127,Z1127⟩,⟨(R u53 Z1885 53),Z6509,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2885 u64 64),(R Z7670 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4294,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1277 121),(R Z5556 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2159 u46 46),Z6922,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z683 78),Z4478,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1415 u32 32),(R (R (R Z5644 u32 32) u96 96) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2472,(R (R Z7163 u46 46) u110 110),Z2472,Z2472⟩,Z3375⟩,⟨⟨Z956,(R Z5149 u106 106),Z956,Z956⟩,⟨(R Z1601 u96 96),(R Z5839 u112 112),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u53 Z2725 53),(R Z7420 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3721,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1744,Z6050,Z1744,Z1744⟩,⟨(R u117 Z2751 117),(R (R Z7479 u46 46) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3883,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1166,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1166,Z1166⟩,⟨(R Z1971 u110 110),(R Z6662 u47 47),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2926 57),(R (R Z7728 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,(R Z4378 u103 103),Z493,Z493⟩,⟨Z1327,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1327,Z1327⟩,⟨Z2228,Z6971,Z2228,Z2228⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z719 15),Z4604,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1476,(R Z5677 u124 124),Z1476,Z1476⟩,⟨Z2605,Z7227,Z2605,Z2605⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R Z5268 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1815,Z6213,Z1815,Z1815⟩,⟨(R u117 Z2783 117),Z7526,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4158,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1195,(R Z5500 u124 124),Z1195,Z1195⟩,⟨Z2035,Z6787,Z2035,Z2035⟩,⟨(R u121 Z2943 121),(R Z7788 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4434 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1349,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1349,Z1349⟩,⟨Z2256,Z7017,Z2256,Z2256⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z859,(R (R Z5060 u32 32) u96 96),Z859,Z859⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5753 u106 106),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2665,(R Z7280 u47 47),Z2665,Z2665⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1105,Z1105⟩,⟨(R u68 Z1854 68),Z6406,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2822 53),(R Z7602 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4258,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),Z5526,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z6902,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),(R (R (R Z7843 u46 46) u47 47) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4456 u32 32) u96 96),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1384,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1384,Z1384⟩,⟨Z2336,Z7090,Z2336,Z2336⟩,Z3325⟩,⟨⟨Z914,(R (R Z5125 u32 32) u96 96),Z914,Z914⟩,⟨(R u15 Z1567 15),(R (R Z5786 u106 106) u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2696,Z7357,Z2696,Z2696⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3860,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1131,(R (R Z5379 u106 106) u124 124),Z1131,Z1131⟩,⟨(R u117 Z1905 117),(R (R Z6519 u46 46) u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2895,(R Z7679 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z418 65),Z4314,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R Z5568 u112 112),Z1288,Z1288⟩,⟨Z2189,(R (R Z6928 u46 46) u110 110),Z2189,Z2189⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z690 78),(R Z4502 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1423,(R (R Z5648 u32 32) u96 96),Z1423,Z1423⟩,⟨(R (R Z2479 u47 47) u64 64),Z7178,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3415⟩,⟨⟨Z966,(R (R Z5154 u106 106) u124 124),Z966,Z966⟩,⟨(R u1 Z1663 1),Z5871,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),Z7434,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1762 u106 106),Z6066,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2755 53),(R Z7486 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3915,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1174,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1174,Z1174⟩,⟨(R Z1975 u110 110),(R Z6677 u47 47),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2930 121),Z7739,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z535,Z4406,Z535,Z535⟩,⟨Z1334,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1334,Z1334⟩,⟨Z2235,Z6980,Z2235,Z2235⟩,Z3158⟩,⟨⟨Z758,Z4642,Z758,Z758⟩,⟨Z1495,Z5698,Z1495,Z1495⟩,⟨Z2610,(R Z7245 u47 47),Z2610,Z2610⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z5279,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1822 4),(R (R Z6278 u46 46) u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2787 117),(R (R Z7535 u46 46) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,Z4176,Z334,Z334⟩,⟨Z1212,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1212,Z1212⟩,⟨Z2053,Z6801,Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R (R Z7804 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4439 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1364,(R (R Z5620 u32 32) u96 96),Z1364,Z1364⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z7028 u47 47),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,(R u128 Z3244 128)⟩,⟨⟨Z882,(R (R Z5102 u32 32) u96 96),Z882,Z882⟩,⟨(R u78 Z1534 78),(R Z5759 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2671,(R Z7290 u47 47),Z2671,Z2671⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1115,(R (R Z5346 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u68 Z1862 68),Z6442,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2843 117),Z7635,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4264 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1254 57),(R Z5536 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z6908,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z633 78),(R (R Z4461 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1390,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1390,Z1390⟩,⟨(R Z2345 u110 110),Z7107,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3341⟩,⟨⟨Z935,Z5132,Z935,Z935⟩,⟨Z1571,(R Z5811 u124 124),Z1571,Z1571⟩,⟨Z2715,(R Z7367 u47 47),Z2715,Z2715⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1146,Z5388,Z1146,Z1146⟩,⟨(R Z1919 u103 103),Z6549,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u128 Z2902 128),Z7688,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4326 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1299,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1299,Z1299⟩,⟨(R Z2210 u47 47),Z6936,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3062⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4531 u103 103),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1444 u124 124),(R (R Z5652 u32 32) u96 96),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7184 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3422⟩,⟨⟨Z970,(R (R Z5175 u112 112) u124 124),Z970,Z970⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2736 53),(R (R Z7449 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1782,Z6082,Z1782,Z1782⟩,⟨(R u53 Z2759 53),Z7504,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4128,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1178,(R (R Z5454 u103 103) u106 106),Z1178,Z1178⟩,⟨(R Z1999 u47 47),Z6716,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2934 121),(R Z7756 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4422 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1338,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1338,Z1338⟩,⟨Z2239,(R Z6989 u47 47),Z2239,Z2239⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u1 Z814 1),Z4680,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1499,Z5707,Z1499,Z1499⟩,⟨Z2634,Z7259,Z2634,Z2634⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3789,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,Z5305,Z1076,Z1076⟩,⟨(R u4 Z1833 4),Z6342,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2808 53),(R (R Z7562 u46 46) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4194,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),(R (R Z5515 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6831,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2951 57),(R (R Z7823 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1372,(R (R Z5624 u32 32) u96 96),Z1372,Z1372⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7042,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3263⟩,⟨⟨Z891,(R (R (R Z5117 u32 32) u96 96) u106 106),Z891,Z891⟩,⟨Z1544,(R (R Z5769 u106 106) u112 112),Z1544,Z1544⟩,⟨Z2678,Z7298,Z2678,Z2678⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3835,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1123,(R (R Z5350 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1871,(R Z6482 u47 47),Z1871,Z1871⟩,⟨Z2878,(R (R Z7648 u46 46) u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),(R Z4276 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),(R Z5542 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,(R (R Z6913 u46 46) u110 110),Z2140,Z2140⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z651 u79 79),(R (R Z4466 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1394,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1394,Z1394⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z7128,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,Z3355⟩,⟨⟨Z944,(R (R Z5141 u103 103) u112 112),Z944,Z944⟩,⟨Z1592,(R Z5825 u124 124),Z1592,Z1592⟩,⟨(R u53 Z2721 53),Z7400,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3875,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,(R Z5416 u124 124),Z1155,Z1155⟩,⟨(R Z1945 u46 46),Z6578,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2908,(R (R Z7701 u46 46) u110 110),Z2908,Z2908⟩⟩,⟨⟨Z436,Z4346,Z436,Z436⟩,⟨Z1310,(R (R Z5592 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2216,(R (R Z6942 u46 46) u110 110),Z2216,Z2216⟩,(R Z3075 u64 64)⟩,⟨⟨(R u15 Z706 15),(R (R Z4542 u103 103) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1450,(R (R Z5660 u103 103) u124 124),Z1450,Z1450⟩,⟨Z2573,Z7193,Z2573,Z2573⟩,Z3488⟩,⟨⟨(R u4 Z980 4),Z5199,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1706,Z5994,Z1706,Z1706⟩,⟨(R u117 Z2741 117),(R Z7458 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R Z5219 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1734,Z6034,Z1734,Z1734⟩,⟨(R u117 Z2748 117),Z7474,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1163,Z1163⟩,⟨Z1962,(R (R Z6657 u46 46) u110 110),Z1962,Z1962⟩,⟨(R u57 Z2920 57),(R (R Z7723 u46 46) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4372 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1317,(R (R Z5597 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2223,Z6953,Z2223,Z2223⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z713 15),(R Z4566 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1473,(R Z5667 u106 106),Z1473,Z1473⟩,⟨Z2585,(R (R Z7211 u46 46) u110 110),Z2585,Z2585⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R (R Z5258 u103 103) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1805,Z6146,Z1805,Z1805⟩,⟨(R u117 Z2780 117),(R (R Z7518 u46 46) u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4142,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1183,(R Z5485 u124 124),Z1183,Z1183⟩,⟨Z2030,Z6725,Z2030,Z2030⟩,⟨(R u121 Z2940 121),Z7782,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1344,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1344,Z1344⟩,⟨Z2245,(R (R Z7005 u46 46) u110 110),Z2245,Z2245⟩,Z3211⟩,⟨⟨(R u65 Z849 65),Z4714,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1518,(R Z5739 u103 103),Z1518,Z1518⟩,⟨Z2660,Z7273,Z2660,Z2660⟩,Z3560⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3805,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,Z5338,Z1098,Z1098⟩,⟨(R u68 Z1848 68),(R (R Z6386 u46 46) u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2819 53),Z7586,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4222,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1234 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,⟨(R u57 Z2956 57),(R (R (R Z7837 u46 46) u47 47) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z599,(R (R Z4450 u32 32) u96 96),Z599,Z599⟩,⟨Z1378,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1378,Z1378⟩,⟨(R Z2320 u46 46),(R Z7079 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u128 (R (R (R Z3315 u96 96) u112 112) u124 124) 128)⟩,⟨⟨Z908,(R (R Z5122 u32 32) u96 96),Z908,Z908⟩,⟨Z1564,(R Z5779 u106 106),Z1564,Z1564⟩,⟨Z2690,Z7332,Z2690,Z2690⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3854,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1128,(R Z5373 u106 106),Z1128,Z1128⟩,⟨(R u53 Z1887 53),Z6513,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u128 Z2890 128),(R (R Z7674 u46 46) u110 110),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u1 Z396 1),Z4296,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),Z5560,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2160,Z6923,Z2160,Z2160⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z684 78),Z4483,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1419 u32 32),(R (R Z5645 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z7167 u46 46) u47 47) u110 110),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3380⟩,⟨⟨Z958,(R (R Z5150 u106 106) u112 112),Z958,Z958⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5843 u112 112),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u53 Z2726 53),Z7428,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1750,Z6053,Z1750,Z1750⟩,⟨(R u117 Z2752 117),(R Z7480 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,Z3884,Z225,Z225⟩,⟨Z1167,(R (R Z5437 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z1972 u110 110),Z6666,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2927 57),Z7733,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4380 u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1328,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z1328,Z1328⟩,⟨Z2230,Z6972,Z2230,Z2230⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z722 15),(R Z4612 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1485,Z5693,Z1485,Z1485⟩,⟨Z2607,(R Z7235 u47 47),Z2607,Z2607⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R (R Z5270 u106 106) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1816 u103 103),(R (R Z6218 u46 46) u110 110),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2784 117),(R (R Z7527 u46 46) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4166,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1198,(R Z5507 u124 124),Z1198,Z1198⟩,⟨Z2038,(R Z6790 u47 47),Z2038,Z2038⟩,⟨(R u121 Z2944 121),(R (R (R Z7791 u46 46) u47 47) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4436 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1358,(R (R Z5617 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2259,(R (R Z7023 u46 46) u110 110),Z2259,Z2259⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z864,(R (R Z5075 u32 32) u96 96),Z864,Z864⟩,⟨Z1531,(R Z5755 u106 106),Z1531,Z1531⟩,⟨Z2666,(R (R Z7283 u46 46) u110 110),Z2666,Z2666⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3826,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,(R (R Z5343 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u68 Z1857 68),Z6425,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2833 117),(R (R Z7623 u46 46) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4261 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1244 57),Z5528,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),Z6904,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7844 u46 46) u110 110),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z615 15),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1386,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1386,Z1386⟩,⟨Z2339,(R (R Z7091 u46 46) u110 110),Z2339,Z2339⟩,Z3331⟩,⟨⟨Z915,(R (R Z5126 u32 32) u96 96),Z915,Z915⟩,⟨Z1568,(R (R Z5787 u106 106) u124 124),Z1568,Z1568⟩,⟨Z2698,Z7364,Z2698,Z2698⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3861,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1132,(R Z5380 u106 106),Z1132,Z1132⟩,⟨(R u117 Z1907 117),(R Z6521 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u128 Z2896 128),(R (R (R Z7682 u46 46) u47 47) u110 110),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4318 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1289,(R (R Z5569 u112 112) u124 124),Z1289,Z1289⟩,⟨Z2193,(R Z6929 u47 47),Z2193,Z2193⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z692 78),Z4506,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1441 u96 96),(R (R Z5649 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7179,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3417⟩,⟨⟨Z967,(R Z5162 u124 124),Z967,Z967⟩,⟨(R u1 Z1668 1),Z5954,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2731 53),Z7435,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R (R Z5241 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1763 u106 106),Z6074,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2756 53),Z7490,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z3923 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1175,(R (R Z5441 u32 32) u96 96),Z1175,Z1175⟩,⟨(R Z1976 u110 110),(R (R (R Z6690 u46 46) u47 47) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2931 121),(R (R Z7744 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4408,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1335,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z1335,Z1335⟩,⟨Z2236,Z6983,Z2236,Z2236⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u15 Z765 15),(R Z4658 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1496,(R Z5699 u124 124),Z1496,Z1496⟩,⟨Z2611,Z7252,Z2611,Z2611⟩,Z3539⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3782,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5289 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1825 4),Z6302,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2788 117),(R (R Z7542 u46 46) u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4178 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1218,(R (R Z5512 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2068,(R (R Z6802 u46 46) u110 110),Z2068,Z2068⟩,⟨(R u57 Z2948 57),(R Z7805 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4440 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1365,(R (R Z5621 u32 32) u96 96),Z1365,Z1365⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z7031 u46 46) u47 47) u110 110),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,(R u128 Z3245 128)⟩,⟨⟨Z885,Z5109,Z885,Z885⟩,⟨Z1535,(R (R Z5761 u106 106) u112 112),Z1535,Z1535⟩,⟨Z2674,Z7293,Z2674,Z2674⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1116,(R (R Z5347 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u68 Z1863 68),Z6450,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2845 117),(R (R Z7639 u46 46) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4268,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1256,(R Z5538 u103 103),Z1256,Z1256⟩,⟨(R u121 Z2128 121),Z6910,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z634 78),(R (R Z4462 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1391,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1391,Z1391⟩,⟨(R Z2346 u110 110),Z7108,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3351⟩,⟨⟨Z938,Z5134,Z938,Z938⟩,⟨(R u15 Z1572 15),(R Z5814 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2716 u124 124),(R (R Z7388 u46 46) u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3868,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1151,(R Z5402 u112 112),Z1151,Z1151⟩,⟨Z1924,(R (R Z6553 u46 46) u110 110),Z1924,Z1924⟩,⟨(R u128 Z2903 128),(R (R Z7693 u46 46) u110 110),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4328 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1300,(R (R Z5589 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2212 u47 47),Z6937,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3072⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4532 u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5653 u103 103) u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7185 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3462⟩,⟨⟨(R u4 Z973 4),Z5179,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),Z5978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),(R Z7450 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5246 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1787,(R (R Z6085 u46 46) u110 110),Z1787,Z1787⟩,⟨(R u53 Z2760 53),(R (R Z7508 u46 46) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4132,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1179,(R (R Z5461 u103 103) u124 124),Z1179,Z1179⟩,⟨Z2000,Z6717,Z2000,Z2000⟩,⟨(R u121 Z2936 121),(R (R Z7759 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,(R (R Z4424 u32 32) u96 96),Z546,Z546⟩,⟨Z1339,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1339,Z1339⟩,⟨Z2240,(R (R Z6997 u46 46) u110 110),Z2240,Z2240⟩,(R Z3183 u46 46)⟩,⟨⟨(R u1 Z819 1),(R Z4682 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1500,(R (R Z5708 u103 103) u106 106),Z1500,Z1500⟩,⟨Z2635,Z7260,Z2635,Z2635⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,(R Z5307 u124 124),Z1087,Z1087⟩,⟨(R u4 Z1834 4),Z6350,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2809 53),Z7576,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4198,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1230 u96 96),(R (R Z5516 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2079 u103 103),Z6839,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2952 57),(R Z7824 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4445 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1373,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1373,Z1373⟩,⟨Z2295,Z7068,Z2295,Z2295⟩,(R u128 Z3292 128)⟩,⟨⟨Z895,(R (R Z5118 u32 32) u96 96),Z895,Z895⟩,⟨(R u78 Z1545 78),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2679,Z7302,Z2679,Z2679⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3837,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1124,(R (R Z5351 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u53 Z1874 53),Z6486,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2880 u64 64),Z7655,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,Z4282,Z387,Z387⟩,⟨(R u121 Z1271 121),(R (R Z5544 u106 106) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,(R Z6914 u47 47),Z2145,Z2145⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z679 78),(R (R Z4468 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1398,(R (R Z5641 u32 32) u96 96),Z1398,Z1398⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z7133 u46 46) u110 110),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3357⟩,⟨⟨Z947,(R Z5144 u103 103),Z947,Z947⟩,⟨Z1594,(R Z5829 u124 124),Z1594,Z1594⟩,⟨(R u53 Z2722 53),Z7401,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3876,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1157,Z5417,Z1157,Z1157⟩,⟨(R Z1948 u46 46),Z6581,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2914 57),(R (R Z7708 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,Z4350,Z440,Z440⟩,⟨Z1311,(R (R Z5593 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2217,(R Z6943 u47 47),Z2217,Z2217⟩,Z3076⟩,⟨⟨(R u15 Z707 15),(R Z4548 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1469,(R Z5663 u106 106),Z1469,Z1469⟩,⟨Z2574,Z7197,Z2574,Z2574⟩,Z3493⟩,⟨⟨(R u4 Z982 4),Z5202,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,⟨(R u117 Z2742 117),Z7462,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),(R (R Z5222 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1735,Z6038,Z1735,Z1735⟩,⟨(R u117 Z2749 117),(R (R Z7475 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1164,(R (R Z5434 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1963,(R (R Z6658 u46 46) u110 110),Z1963,Z1963⟩,⟨(R u57 Z2921 57),(R Z7724 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4374,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1325,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1325,Z1325⟩,⟨Z2224,Z6954,Z2224,Z2224⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z716 15),(R Z4574 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1474,(R (R Z5669 u106 106) u124 124),Z1474,Z1474⟩,⟨Z2601,Z7218,Z2601,Z2601⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R (R Z5261 u103 103) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1813 u103 103),(R (R Z6154 u46 46) u110 110),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2781 117),(R Z7519 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4148 u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1185,(R (R Z5491 u112 112) u124 124),Z1185,Z1185⟩,⟨Z2032,Z6726,Z2032,Z2032⟩,⟨(R u121 Z2941 121),(R Z7784 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1346,(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),Z1346,Z1346⟩,⟨Z2248,(R Z7006 u47 47),Z2248,Z2248⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u65 Z851 65),Z4716,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5745 u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2661,(R (R Z7274 u46 46) u110 110),Z2661,Z2661⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R (R Z5340 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u68 Z1851 68),Z6394,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2820 53),(R (R Z7593 u46 46) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4242 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,(R Z5521 u103 103),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R (R Z6897 u46 46) u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2977 121),(R (R Z7838 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4452 u32 32) u96 96),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1379,(R (R Z5630 u32 32) u96 96),Z1379,Z1379⟩,⟨(R Z2321 u47 47),Z7083,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u128 (R (R (R Z3316 u96 96) u112 112) u124 124) 128)⟩,⟨⟨Z911,(R (R Z5123 u32 32) u96 96),Z911,Z911⟩,⟨(R u15 Z1565 15),(R (R Z5780 u106 106) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2692,Z7344,Z2692,Z2692⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3858,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,(R Z5376 u106 106),Z1129,Z1129⟩,⟨(R u53 Z1888 53),(R (R Z6517 u46 46) u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u128 Z2893 128),(R Z7675 u47 47),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u1 Z401 1),Z4300,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),(R Z5563 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z6926,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z686 78),Z4490,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1420 u32 32),(R (R Z5646 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7173,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3412⟩,⟨⟨Z961,(R Z5151 u106 106),Z961,Z961⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5854 u124 124),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2727 53),(R (R Z7430 u46 46) u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1760 u106 106),Z6054,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2753,(R (R (R Z7483 u46 46) u47 47) u110 110),Z2753,Z2753⟩⟩,⟨⟨Z228,Z3885,Z228,Z228⟩,⟨Z1169,(R (R Z5438 u32 32) u96 96),Z1169,Z1169⟩,⟨Z1973,(R (R Z6673 u46 46) u110 110),Z1973,Z1973⟩,⟨(R u57 Z2928 57),Z7736,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z517,(R Z4384 u106 106),Z517,Z517⟩,⟨Z1329,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1329,Z1329⟩,⟨Z2233,Z6976,Z2233,Z2233⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4614,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1487,Z5694,Z1487,Z1487⟩,⟨Z2608,Z7239,Z2608,Z2608⟩,Z3534⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨(R u117 Z1062 117),(R (R Z5274 u106 106) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1817 u103 103),Z6226,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2785 117),(R Z7528 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4170,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R (R Z5509 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2044,Z6794,Z2044,Z2044⟩,⟨(R u121 Z2945 121),Z7797,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4437 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1362,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1362,Z1362⟩,⟨Z2264,(R Z7024 u47 47),Z2264,Z2264⟩,(R Z3237 u47 47)⟩,⟨⟨Z869,Z5076,Z869,Z869⟩,⟨(R u78 Z1532 78),(R Z5756 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2667,(R Z7284 u47 47),Z2667,Z2667⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3827,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R (R Z5344 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u68 Z1859 68),Z6426,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2834 117),(R Z7624 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4262 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R (R Z5532 u103 103) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z6906,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,(R (R (R Z7849 u46 46) u47 47) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1388,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1388,Z1388⟩,⟨(R Z2342 u110 110),Z7096,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3337⟩,⟨⟨Z916,(R Z5127 u103 103),Z916,Z916⟩,⟨(R u15 Z1569 15),(R Z5804 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2713 u124 124),Z7365,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3862,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,(R Z5381 u106 106),Z1135,Z1135⟩,⟨(R u117 Z1914 117),Z6526,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 Z2899 128),(R (R Z7683 u46 46) u110 110),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4320 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1290,(R Z5581 u124 124),Z1290,Z1290⟩,⟨Z2197,Z6934,Z2197,Z2197⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z699 78),(R (R Z4516 u103 103) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R (R Z5650 u32 32) u96 96) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7182,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3418⟩,⟨⟨Z968,Z5168,Z968,Z968⟩,⟨(R u65 Z1689 65),Z5962,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2732 53),(R (R Z7440 u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z5243 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1764 u106 106),Z6077,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2757 53),Z7501,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z3963 u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1176,(R (R Z5442 u32 32) u96 96),Z1176,Z1176⟩,⟨Z1984,(R (R Z6694 u46 46) u110 110),Z1984,Z1984⟩,⟨(R u121 Z2932 121),(R Z7751 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4410 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1336,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1336,Z1336⟩,⟨Z2237,Z6986,Z2237,Z2237⟩,(R Z3180 u64 64)⟩,⟨⟨(R u15 Z767 15),Z4674,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1497,Z5700,Z1497,Z1497⟩,⟨Z2613,(R (R Z7253 u46 46) u110 110),Z2613,Z2613⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3783,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5294 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1828 4),Z6326,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2789 117),(R (R Z7557 u46 46) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4180 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1221,(R (R Z5513 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2072,Z6807,Z2072,Z2072⟩,⟨(R u57 Z2949 57),(R (R Z7808 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1367,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1367,Z1367⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7034 u47 47),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R u128 Z3246 128)⟩,⟨⟨Z887,(R (R Z5115 u32 32) u96 96),Z887,Z887⟩,⟨(R u78 Z1536 78),(R (R Z5765 u106 106) u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2675,Z7296,Z2675,Z2675⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3832,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,(R (R Z5348 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u68 Z1864 68),(R (R Z6478 u46 46) u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2847 117),(R Z7640 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4271 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1265 121),(R Z5540 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2131 u106 106),Z6911,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z635 78),(R (R Z4463 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1392,(R (R Z5638 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2347,(R (R Z7114 u46 46) u110 110),Z2347,Z2347⟩,Z3352⟩,⟨⟨Z940,(R Z5135 u124 124),Z940,Z940⟩,⟨(R u15 Z1573 15),(R (R Z5820 u112 112) u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2717 u124 124),(R Z7389 u47 47),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3873,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1152,Z5407,Z1152,Z1152⟩,⟨Z1931,(R (R Z6554 u46 46) u110 110),Z1931,Z1931⟩,⟨Z2904,(R Z7694 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z430 65),(R Z4330 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,(R (R Z5590 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2213,Z6940,Z2213,Z2213⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4534 u103 103),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5657 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7191,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3465⟩,⟨⟨(R u4 Z976 4),(R Z5187 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1700 65),Z5982,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),Z7456,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R Z5247 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1788,(R (R Z6086 u46 46) u110 110),Z1788,Z1788⟩,⟨(R u53 Z2761 53),Z7510,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4136,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1180,(R (R Z5470 u106 106) u124 124),Z1180,Z1180⟩,⟨(R Z2001 u47 47),Z6719,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2937 121),(R Z7760 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1340,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1340,Z1340⟩,⟨Z2241,(R Z6998 u47 47),Z2241,Z2241⟩,(R u128 Z3197 128)⟩,⟨⟨(R u65 Z840 65),Z4686,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1505,(R (R Z5709 u103 103) u106 106),Z1505,Z1505⟩,⟨Z2639,(R (R Z7261 u46 46) u110 110),Z2639,Z2639⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3800,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,(R (R Z5314 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u4 Z1836 4),Z6354,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2810 53),Z7579,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4202 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1231,(R (R Z5517 u32 32) u96 96),Z1231,Z1231⟩,⟨(R (R Z2080 u103 103) u112 112),(R (R Z6874 u46 46) u110 110),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2953 57),(R (R (R Z7827 u46 46) u47 47) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4446 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1374,(R (R Z5626 u32 32) u96 96),Z1374,Z1374⟩,⟨(R (R Z2316 u46 46) u47 47),Z7071,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩,⟨⟨Z897,(R (R Z5119 u32 32) u96 96),Z897,Z897⟩,⟨(R u78 Z1546 78),(R Z5774 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2680,(R (R Z7303 u46 46) u110 110),Z2680,Z2680⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3839,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,Z5362,Z1125,Z1125⟩,⟨(R u53 Z1879 53),Z6497,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2881 u64 64),Z7658,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4284,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R (R Z5548 u106 106) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z6917,Z2151,Z2151⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z680 78),(R Z4470 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1409,(R (R Z5642 u32 32) u96 96),Z1409,Z1409⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z7134 u47 47),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3359⟩,⟨⟨Z948,(R Z5147 u103 103),Z948,Z948⟩,⟨Z1597,(R Z5832 u124 124),Z1597,Z1597⟩,⟨(R u53 Z2723 53),Z7406,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3877,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1158,(R (R Z5418 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z1949 u46 46),Z6594,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2916 57),(R Z7715 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z456,Z4354,Z456,Z456⟩,⟨Z1313,(R (R Z5594 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2219,Z6947,Z2219,Z2219⟩,(R Z3077 u64 64)⟩,⟨⟨(R u15 Z708 15),(R Z4549 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1470,(R Z5664 u106 106),Z1470,Z1470⟩,⟨Z2576,(R (R Z7198 u46 46) u110 110),Z2576,Z2576⟩,Z3495⟩,⟨⟨(R u4 Z984 4),(R (R Z5209 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1720,Z6006,Z1720,Z1720⟩,⟨(R u117 Z2744 117),Z7463,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R (R Z5235 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨(R u117 Z2750 117),(R Z7476 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3882,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,(R (R Z5435 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1966,(R (R Z6659 u46 46) u110 110),Z1966,Z1966⟩,⟨(R u57 Z2922 57),(R (R (R Z7727 u46 46) u47 47) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4375,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1326,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1326,Z1326⟩,⟨Z2225,Z6965,Z2225,Z2225⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z717 15),(R (R Z4580 u106 106) u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1475,(R Z5670 u106 106),Z1475,Z1475⟩,⟨Z2602,(R (R Z7223 u46 46) u110 110),Z2602,Z2602⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z5266 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1814 u103 103),Z6210,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2782 117),Z7522,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z310,(R Z4152 u106 106),Z310,Z310⟩,⟨Z1186,Z5494,Z1186,Z1186⟩,⟨Z2033,Z6734,Z2033,Z2033⟩,⟨(R u121 Z2942 121),(R (R Z7787 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1347,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1347,Z1347⟩,⟨Z2254,(R (R Z7012 u46 46) u110 110),Z2254,Z2254⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z854 65),Z4731,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z5752 u103 103),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2663,(R (R Z7279 u46 46) u110 110),Z2663,Z2663⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3808,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1103,Z1103⟩,⟨(R u68 Z1853 68),Z6402,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2821 53),(R (R Z7601 u46 46) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4254,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R Z5525 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6901,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2979 121),(R Z7840 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4454 u32 32) u96 96),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1381,(R (R Z5631 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2334,Z7087,Z2334,Z2334⟩,Z3321⟩,⟨⟨Z913,(R (R (R Z5124 u32 32) u96 96) u124 124),Z913,Z913⟩,⟨Z1566,(R (R Z5783 u106 106) u124 124),Z1566,Z1566⟩,⟨Z2693,(R Z7350 u47 47),Z2693,Z2693⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3859,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1130,(R Z5377 u106 106),Z1130,Z1130⟩,⟨(R u117 Z1903 117),(R (R Z6518 u46 46) u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u128 Z2894 128),(R (R Z7678 u46 46) u110 110),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4302 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1282,Z5564,Z1282,Z1282⟩,⟨(R Z2162 u46 46),Z6927,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z689 78),Z4494,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1422,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1422,Z1422⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7177,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3413⟩,⟨⟨Z964,(R Z5152 u106 106),Z964,Z964⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5860 u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u53 Z2728 53),(R Z7431 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1761,Z6058,Z1761,Z1761⟩,⟨(R u53 Z2754 53),(R (R Z7484 u46 46) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3886,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1172,(R (R Z5439 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z1974 u110 110),(R (R Z6674 u46 46) u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2929 57),(R (R Z7737 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z529,Z4398,Z529,Z529⟩,⟨Z1330,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1330,Z1330⟩,⟨Z2234,(R Z6979 u47 47),Z2234,Z2234⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4638 u124 124),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1490,(R Z5695 u124 124),Z1490,Z1490⟩,⟨Z2609,(R (R Z7244 u46 46) u110 110),Z2609,Z2609⟩,Z3536⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5275 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1818,Z6270,Z1818,Z1818⟩,⟨(R u117 Z2786 117),Z7534,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4174,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),(R (R (R Z5510 u32 32) u96 96) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2047,Z6795,Z2047,Z2047⟩,⟨Z2946,Z7801,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4438 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1363,(R (R Z5619 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2266,(R (R Z7027 u46 46) u110 110),Z2266,Z2266⟩,(R u128 Z3243 128)⟩,⟨⟨Z879,(R (R Z5089 u32 32) u96 96),Z879,Z879⟩,⟨Z1533,(R (R Z5758 u106 106) u124 124),Z1533,Z1533⟩,⟨Z2668,(R (R (R Z7287 u46 46) u47 47) u110 110),Z2668,Z2668⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1114,Z1114⟩,⟨(R u68 Z1860 68),(R (R Z6434 u46 46) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2836 117),Z7633,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4263 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1253 57),(R (R Z5535 u103 103) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),Z6907,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1389,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1389,Z1389⟩,⟨(R Z2344 u110 110),(R (R Z7103 u46 46) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3339⟩,⟨⟨Z917,(R Z5131 u112 112),Z917,Z917⟩,⟨(R u15 Z1570 15),(R Z5808 u124 124),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2714 u124 124),(R (R Z7366 u46 46) u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3863,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,(R Z5387 u124 124),Z1137,Z1137⟩,⟨(R u117 Z1917 117),Z6546,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u128 Z2900 128),(R Z7685 u47 47),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4322,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1291,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1291,Z1291⟩,⟨Z2198,Z6935,Z2198,Z2198⟩,Z3061⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4530 u103 103),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5651 u32 32) u96 96) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7183,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3420⟩,⟨⟨Z969,(R Z5174 u112 112),Z969,Z969⟩,⟨(R u65 Z1692 65),Z5966,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2735 53),(R Z7441 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1765,Z6078,Z1765,Z1765⟩,⟨(R u53 Z2758 53),Z7502,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4122,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1177,(R Z5451 u124 124),Z1177,Z1177⟩,⟨(R Z1998 u47 47),(R Z6702 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2933 121),(R (R Z7755 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4414,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1337,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1337,Z1337⟩,⟨Z2238,(R (R Z6988 u46 46) u110 110),Z2238,Z2238⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4676,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1498,(R Z5702 u124 124),Z1498,Z1498⟩,⟨Z2623,(R Z7254 u47 47),Z2623,Z2623⟩,Z3542⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R (R Z5295 u112 112) u124 124),Z1070,Z1070⟩,⟨(R u4 Z1831 4),(R (R Z6334 u46 46) u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2807 53),(R (R (R Z7561 u46 46) u47 47) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4192,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1224,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1224,Z1224⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R Z6825 u46 46) u110 110),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2950 57),(R (R (R Z7812 u46 46) u47 47) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1370,(R (R Z5623 u32 32) u96 96),Z1370,Z1370⟩,⟨(R (R Z2293 u112 112) u124 124),Z7038,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R u128 Z3247 128)⟩,⟨⟨Z888,(R (R (R Z5116 u32 32) u96 96) u103 103),Z888,Z888⟩,⟨(R u78 Z1543 78),(R (R Z5768 u106 106) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2677,Z7297,Z2677,Z2677⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3833,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1121,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1121,Z1121⟩,⟨Z1865,(R Z6481 u47 47),Z1865,Z1865⟩,⟨Z2859,Z7643,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),(R Z4272 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),(R Z5541 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2138,Z6912,Z2138,Z2138⟩,(R u57 Z3010 57)⟩,⟨⟨Z644,(R (R Z4464 u32 32) u96 96),Z644,Z644⟩,⟨Z1393,(R (R Z5639 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2439,(R (R Z7124 u46 46) u110 110),Z2439,Z2439⟩,Z3353⟩,⟨⟨Z941,(R (R Z5138 u103 103) u106 106),Z941,Z941⟩,⟨Z1590,Z5824,Z1590,Z1590⟩,⟨(R Z2718 u124 124),(R (R (R Z7392 u46 46) u47 47) u110 110),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3874,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1153,Z5411,Z1153,Z1153⟩,⟨Z1937,Z6577,Z1937,Z1937⟩,⟨(R u128 Z2905 128),Z7700,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4338,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1305,Z1305⟩,⟨(R Z2215 u47 47),Z6941,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4536 u103 103),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1447,(R Z5659 u103 103),Z1447,Z1447⟩,⟨Z2560,Z7192,Z2560,Z2560⟩,Z3467⟩,⟨⟨(R u4 Z978 4),(R (R Z5195 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1703 65),Z5990,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2740 117),(R (R Z7457 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R Z5248 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1789,Z6094,Z1789,Z1789⟩,⟨(R u53 Z2762 53),Z7514,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z277,(R (R Z4138 u32 32) u96 96),Z277,Z277⟩,⟨Z1181,Z5475,Z1181,Z1181⟩,⟨(R Z2002 u47 47),Z6720,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2938 121),(R (R (R Z7763 u46 46) u47 47) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1341,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1341,Z1341⟩,⟨Z2242,Z7003,Z2242,Z2242⟩,(R u128 Z3199 128)⟩,⟨⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1507,(R (R (R Z5710 u103 103) u106 106) u112 112),Z1507,Z1507⟩,⟨Z2649,(R Z7262 u47 47),Z2649,Z2649⟩,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,Z5321,Z1090,Z1090⟩,⟨(R u4 Z1837 4),Z6377,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),Z7580,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4212 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1232 u96 96),(R (R (R Z5518 u32 32) u96 96) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R (R Z6878 u46 46) u47 47) u110 110),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2954 57),(R (R Z7833 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4447 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1375,(R (R Z5627 u32 32) u96 96),Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u47 47),Z7072,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R u128 (R (R (R Z3313 u96 96) u112 112) u124 124) 128)⟩,⟨⟨Z899,(R (R (R Z5120 u32 32) u96 96) u112 112),Z899,Z899⟩,⟨(R Z1548 u96 96),(R Z5775 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2681,(R Z7304 u47 47),Z2681,Z2681⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3840,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1126,(R Z5364 u103 103),Z1126,Z1126⟩,⟨(R u53 Z1883 53),Z6501,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2883 u64 64),(R (R Z7663 u46 46) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4290,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5553,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2157 u46 46),Z6921,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z681 78),(R Z4472 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1410,(R (R Z5643 u32 32) u96 96),Z1410,Z1410⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z7160 u47 47),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,Z3373⟩,⟨⟨Z954,(R Z5148 u106 106),Z954,Z954⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5838 u112 112),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u53 Z2724 53),(R (R Z7407 u46 46) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3878,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1160,(R (R Z5431 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1951,(R (R Z6614 u46 46) u110 110),Z1951,Z1951⟩,⟨(R u57 Z2917 57),(R (R Z7719 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4362,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1315,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1315,Z1315⟩,⟨Z2220,Z6948,Z2220,Z2220⟩,(R Z3078 u64 64)⟩,⟨⟨(R u15 Z710 15),(R Z4551 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1471,(R (R Z5665 u106 106) u112 112),Z1471,Z1471⟩,⟨Z2581,(R Z7199 u47 47),Z2581,Z2581⟩,Z3498⟩,⟨⟨(R u4 Z986 4),(R Z5211 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1726,(R (R Z6014 u46 46) u110 110),Z1726,Z1726⟩,⟨(R u117 Z2745 117),(R (R Z7464 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29381 ok29381)
