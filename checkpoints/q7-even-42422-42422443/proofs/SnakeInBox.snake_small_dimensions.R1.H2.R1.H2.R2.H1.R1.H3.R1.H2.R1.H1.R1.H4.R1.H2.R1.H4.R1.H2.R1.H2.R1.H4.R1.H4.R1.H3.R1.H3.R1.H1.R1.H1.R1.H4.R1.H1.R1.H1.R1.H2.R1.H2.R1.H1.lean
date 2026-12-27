import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 7674701301061115166742) (lf 90117)) (node (lf 3825541159) (lf 1026938369496236060) (lf 3825541159) (lf 3825541159)) (node (lf 1663171) (lf 1144013269855305780) (lf 1663171) (lf 1663171)) (node (lf 138554371768492) (lf 936838890701586468) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1138699) (lf 94566926155820) (lf 891816092124102704) (lf 1138699)) (node (lf 26941189349415) (lf 837756397747126302) (lf 26941189349415) (lf 26941189349415)) (node (lf 51133264076869) (lf 16912449656) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800679) (lf 1044959922884509788) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 123154228576332) (lf 990899682778251332) (lf 14161191059)) (node (lf 134702322458773) (lf 837764094328520748) (lf 134702322458773) (lf 134702322458773)) (node (lf 16913268957) (lf 139646433361996) (lf 16913268957) (lf 16913268957)) (node (lf 3383707) (lf 990868890144440332) (lf 3383707) (lf 3383707))) (node (node (lf 2080563215) (lf 94563637493788) (lf 2080563215) (lf 2080563215)) (node (lf 4765294659) (lf 927837188266770478) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 9298194966416557129828) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375425) (lf 7969669061156398088212) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1153049058022850582) (lf 1335431)) (node (lf 15637815465) (lf 1144039658134208540) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139599) (lf 15301640268) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718383) (lf 1022424879364341808) (lf 17114718383) (lf 17114718383))) (node (node (lf 80999653353768227677749252) (lf 963865986829303854) (lf 891809489551409200) (lf 80999653353768227677749252)) (node (lf 105015105904783) (lf 1035914782559600670) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441748167) (lf 927843785873408058) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 846758103201513484) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 125353251864660) (lf 882809986878046270) (lf 98966046916740)) (node (lf 12416516248) (lf 1008900882047959084) (lf 12416516248) (lf 12416516248)) (node (lf 53332690051161) (lf 9371972923417646891086) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178773) (lf 8117243010447808053262) (lf 3178773) (lf 3178773))) (node (node (lf 237593) (lf 98961147199516) (lf 237593) (lf 237593)) (node (lf 125907571876035) (lf 1144009971320356910) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454227529) (lf 1022413881831981068) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408207) (lf 7231952420594004721684) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1613957) (lf 102263507337244) (lf 8117423166527531106340) (lf 1613957)) (node (lf 12550758563) (lf 8412490003615593103390) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656582) (lf 15033172052) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 679987) (lf 124807724630084) (lf 679987) (lf 679987))) (node (node (lf 96217938927759) (lf 98964972961844) (lf 882808893406216248) (lf 96217938927759)) (node (lf 97318524526761) (lf 1035914783767707678) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106603545) (lf 1135009369001164858) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153060609204256956) (lf 7010555458514021908492) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1253401) (lf 1144031962157006934) (lf 936856480941473860) (lf 1253401)) (node (lf 139100906021045) (lf 8412526041208705155118) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589619408) (lf 1035951066443415636) (lf 140752589619408) (lf 140752589619408)) (node (lf 3244321) (lf 1153018271159943182) (lf 3244321) (lf 3244321))) (node (node (lf 55528894308389) (lf 983068) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 837768492375031860) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 936826794463068174) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 8117450179329202356244) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79791760605869320014184452) (lf 927828393717252126) (lf 936839988267057190) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 6862999530218191224862) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573321) (lf 15033303136) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121131093) (lf 140752723673156) (lf 8121131093) (lf 8121131093))) (node (node (lf 401425) (lf 16912523388) (lf 891813887597920312) (lf 401425)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 1144031961552699468) (lf 1810643) (lf 1810643)) (node (lf 140754603065534) (lf 140750105968652) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 14564139161) (lf 1144052852743716988) (lf 8117540284307098763344) (lf 14564139161)) (node (lf 69823216705583) (lf 837765193840148526) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644037) (lf 1026938370838528086) (lf 134705812644037) (lf 134705812644037)) (node (lf 3506477) (lf 1153029266276384782) (lf 3506477) (lf 3506477))) (node (node (lf 1368103) (lf 138546787221532) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 1144013269855010868) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 124804502634516) (lf 1663147) (lf 1663147)) (node (lf 3359079) (lf 846773497035620374) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548871) (lf 3539315) (lf 7674737329858134196246) (lf 548871)) (node (lf 7046766629) (lf 1135024762163740700) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 117660227125306) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 124807187578918) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155211) (lf 94566926385196) (lf 103365904941104) (lf 1155211)) (node (lf 34637904994319) (lf 1026907583170576414) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974726248130400632900) (lf 102260219150394) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783959) (lf 5460875833932270125068) (lf 17114783959) (lf 17114783959))) (node (node (lf 1466515) (lf 138547391594572) (lf 140750777450566) (lf 1466515)) (node (lf 9002839869819446395028) (lf 1035922479140929580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701903) (lf 1008919572671791182) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 1153049057351761932) (lf 3260681) (lf 3260681))) (node (node (lf 6375596047) (lf 94566053412892) (lf 6375596047) (lf 6375596047)) (node (lf 13624729795) (lf 1035923578652622894) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1135032458745413732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195205) (lf 6789140490831622602772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3539325) (lf 7674638258362913259556) (lf 1597579)) (node (lf 3959791659) (lf 1144040757645852700) (lf 3959791659) (lf 3959791659)) (node (lf 52232104534031) (lf 16912449612) (lf 52232104534031) (lf 52232104534031)) (node (lf 13577312605488510992432) (lf 1022438073504071728) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 774698310208405636) (lf 95666438078510) (lf 8560226095687728234544) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 1144001175227105310) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 102262635135034) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065690716) (lf 7674512144379207122956) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10256524826167014998022) (lf 8926462036) (lf 8117540274411494113342) (lf 10256524826167014998022)) (node (lf 11585104751532957909034) (lf 9371972904725949218860) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510338129) (lf 9371981930616901648462) (lf 6510338129) (lf 6510338129)) (node (lf 3293461) (lf 7674584203072756809742) (lf 3293461) (lf 3293461))) (node (node (lf 10625756948515482959888) (lf 1035926877187244060) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 125357748953220) (lf 12080218164) (lf 125357748953220) (lf 125357748953220)) (node (lf 66528037642313) (lf 1022425976460066828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211601) (lf 1153022669609173012) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 5637373959) (lf 140748494979108) (lf 581639)) (node (lf 26941055131661) (lf 9297933719155262193694) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071970524325265550) (lf 983124) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007251) (lf 124809066807384) (lf 2007251) (lf 2007251))) (node (node (lf 7600770206283894702214) (lf 13825515598) (lf 103366441812024) (lf 7600770206283894702214)) (node (lf 97318457409680) (lf 1144001175227334686) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426865689) (lf 1026933971449659468) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089087) (lf 846777894411108364) (lf 2089087) (lf 2089087))) (node (node (lf 5972893719) (lf 1035953267547095140) (lf 140750642462788) (lf 5972893719)) (node (lf 1135011022429913260) (lf 11677564974) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876195) (lf 1135032458745249876) (lf 1876195) (lf 1876195)) (node (lf 3195173) (lf 8117396132835138928654) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414891845003001860) (lf 102260219002908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 837768494790950964) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 1022399588717477908) (lf 811051) (lf 811051)) (node (lf 3318163) (lf 8117504222524730900500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646727) (lf 86870344990750) (lf 1153049059096592422) (lf 1646727)) (node (lf 130304812916909) (lf 10603823134) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912791167120) (lf 126459138850916) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389566517) (lf 1044959921408114758) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456911) (lf 17046757502) (lf 1153035866164822072) (lf 11879456911)) (node (lf 11363716797751741530132) (lf 11543347244) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810525) (lf 1135030259721961548) (lf 1810525) (lf 1810525)) (node (lf 17249059068) (lf 1153025967607234572) (lf 17249059068) (lf 17249059068))) (node (node (lf 12550660235) (lf 86867055984668) (lf 8560280156475442823248) (lf 12550660235)) (node (lf 140200551866527) (lf 837765196256067630) (lf 140200551866527) (lf 140200551866527)) (node (lf 130307497435301) (lf 117655798153302) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309873) (lf 8117504219226196017166) (lf 3309873) (lf 3309873))) (node (node (lf 10847144907794660253702) (lf 113257214492700) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012103) (lf 8412724202890844700724) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 124807187447830) (lf 8389533805) (lf 8389533805)) (node (lf 3342697) (lf 8560081966206000955414) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 8560226081394077073430) (lf 286739)) (node (lf 11342766245) (lf 123152819290140) (lf 11342766245) (lf 11342766245)) (node (lf 100344237589254090412032012) (lf 12483166266) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 1022435873809694758) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 810743599498428462) (lf 7969849220534656024624) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1134993975838081054) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 102262635069498) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 7305550241306580729868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46731190542357) (lf 1008919575154917454) (lf 990910677894529112) (lf 46731190542357)) (node (lf 8120639541) (lf 8265069181109560524844) (lf 8120639541) (lf 8120639541)) (node (lf 52232641437727) (lf 8412679181188222074958) (lf 52232641437727) (lf 52232641437727)) (node (lf 3195149) (lf 666610816484802574) (lf 3195149) (lf 3195149))) (node (node (lf 10671546511) (lf 95662612267036) (lf 10671546511) (lf 10671546511)) (node (lf 55531042021443) (lf 963865985285799982) (lf 55531042021443) (lf 55531042021443)) (node (lf 8781695141208057757862) (lf 1135033558257041510) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227975) (lf 846773496901402644) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7010591500505180471332) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 138546787581980) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465358) (lf 123159127523406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974965) (lf 1022421581366280248) (lf 974965) (lf 974965))) (node (node (lf 94567664820356) (lf 837768495663366196) (lf 8560262124484747264048) (lf 94567664820356)) (node (lf 1450033) (lf 963857189729648670) (lf 1450033) (lf 1450033)) (node (lf 972895731106496662) (lf 963872582892437562) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304224719037) (lf 846759202713157644) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118207768879251) (lf 139646903238740) (lf 8560280146579838173246) (lf 118207768879251)) (node (lf 105016045559987) (lf 1144008871808794668) (lf 105016045559987) (lf 105016045559987)) (node (lf 12986944728738600517712) (lf 1144027563506466894) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227927) (lf 8117315068041846112270) (lf 3227927) (lf 3227927))) (node (node (lf 3422871587) (lf 622620) (lf 3422871587) (lf 3422871587)) (node (lf 47834057990211) (lf 123157382692916) (lf 47834057990211) (lf 47834057990211)) (node (lf 128108541542568) (lf 124803965763596) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375445) (lf 990895282047385620) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1630343) (lf 126450682527749) (lf 8117360117232259432486) (lf 1630343)) (node (lf 11068532859376786292772) (lf 7895990176750040891422) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523155985) (lf 125358687682646) (lf 44535523155985) (lf 44535523155985)) (node (lf 2023603) (lf 17181728956) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 15301910628) (lf 855785090578890808) (lf 1187857)) (node (lf 3959857203) (lf 783720898263105580) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509769) (lf 1144027563506122828) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884496544365527102) (lf 8560117989505461846028) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 466969) (lf 126452763590758) (lf 936857580453101638) (lf 466969)) (node (lf 138551150149804) (lf 123156980039726) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876069) (lf 1144040757645852756) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 103363623239694) (lf 3162407) (lf 3162407))) (node (node (lf 99517413531813) (lf 1144016568389681180) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 98964100186164) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 1022418280415428628) (lf 1941731) (lf 1941731)) (node (lf 3490145) (lf 990873288190951444) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646725) (lf 1134993976576671774) (lf 7674674293757002055728) (lf 1646725)) (node (lf 130304812884109) (lf 123155906297886) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 139653278580836) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 1044959922079203408) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027202705) (lf 102263641767994) (lf 990893079400251448) (lf 14027202705)) (node (lf 103915996995749) (lf 123156845821996) (lf 103915996995749) (lf 103915996995749)) (node (lf 68725987057741) (lf 125352379449420) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249042656) (lf 7674737324360576057356) (lf 17249042656) (lf 17249042656))) (node (node (lf 1532043) (lf 1035914782559158300) (lf 1153049061915164752) (lf 1532043)) (node (lf 139650796044446) (lf 1008901980485681198) (lf 139650796044446) (lf 139650796044446)) (node (lf 8707908163813707907236) (lf 8486529217773582450784) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277113) (lf 990869989656068110) (lf 3277113) (lf 3277113))) (node (node (lf 783718705347707014) (lf 123151745450012) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 8486529193584326639668) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 124804636852246) (lf 7315693645) (lf 7315693645)) (node (lf 3285391) (lf 7969822184643240591382) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1153040261929697302) (lf 1335429)) (node (lf 11879653541) (lf 1035953265466703900) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114897932) (lf 13825065036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 124807187660848) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 95666437718062) (lf 1153025970023153712) (lf 1155085)) (node (lf 105015240155303) (lf 927828392710619166) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106488855) (lf 7896134307331279798330) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496542763149099064) (lf 639588119208902668) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 83418980840614172431630340) (lf 1144027564110495822) (lf 1044956072446328924) (lf 83418980840614172431630340)) (node (lf 101716906541208) (lf 94566053740588) (lf 101716906541208) (lf 101716906541208)) (node (lf 12913288357932668993566) (lf 8412724217184495861838) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3211535) (lf 6789077437138304417806) (lf 3211535) (lf 3211535))) (node (node (lf 253981) (lf 1035923578652311580) (lf 253981) (lf 253981)) (node (lf 97926090784102505085681668) (lf 1026916380069101614) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 1022395190134030348) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391821) (lf 792714904586289172) (lf 3391821) (lf 3391821)))) (node (node (node (lf 565253) (lf 94566925828124) (lf 8560118002699601379364) (lf 565253)) (node (lf 12550774955) (lf 94568603549726) (lf 12550774955) (lf 12550774955)) (node (lf 114912858267791) (lf 13825409102) (lf 114912858267791) (lf 114912858267791)) (node (lf 974947) (lf 1022438074040942648) (lf 974947) (lf 974947))) (node (node (lf 81605370651179753903570950) (lf 1008905281503756340) (lf 1044931877553291312) (lf 81605370651179753903570950)) (node (lf 7583703085) (lf 8486529181489698734110) (lf 7583703085) (lf 7583703085)) (node (lf 1108003719927611542) (lf 1026922977138868282) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664527037) (lf 7674584201973245181964) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7895918115861830975622) (lf 1026938371845161046) (lf 1153049060707205182) (lf 7895918115861830975622)) (node (lf 12819325107) (lf 7600869301964008489006) (lf 12819325107) (lf 12819325107)) (node (lf 141302345441489) (lf 117655261069396) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391773) (lf 7674638246268285353998) (lf 3391773) (lf 3391773))) (node (node (lf 12013854883) (lf 15033171996) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 138550545711156) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108407095464) (lf 1022413881966198798) (lf 128108407095464) (lf 128108407095464)) (node (lf 3359063) (lf 7674701299961603538964) (lf 3359063) (lf 3359063)))) (node (node (node (lf 598033) (lf 139646903238684) (lf 855787294433984550) (lf 598033)) (node (lf 103915728511147) (lf 783713204634501150) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843418129) (lf 138552827412566) (lf 62127843418129) (lf 62127843418129)) (node (lf 1108019663920054450) (lf 1022435875822960708) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957263) (lf 1106032) (lf 8117450199120411656248) (lf 5435957263)) (node (lf 12148170915) (lf 8264925065921484406828) (lf 12148170915) (lf 12148170915)) (node (lf 123159866687640) (lf 138546787287116) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304358887615) (lf 972880883000999948) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416393367) (lf 139646903238768) (lf 990900775981645894) (lf 12416393367)) (node (lf 8523341883) (lf 11677925422) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 138546787582036) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244331) (lf 1153025967741452302) (lf 3244331) (lf 3244331))) (node (node (lf 8412490009117514285188) (lf 123151745384476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 963869282075836468) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 1022425976996937748) (lf 1958091) (lf 1958091)) (node (lf 3424613) (lf 1153049057888632852) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384601) (lf 783720902222528556) (lf 8560118009296671146032) (lf 1384601)) (node (lf 8707709976289488486540) (lf 10604183582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 139653412798566) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 1022438076188426328) (lf 2023543) (lf 2023543))) (node (node (lf 10109185075051545919507) (lf 102263507845178) (lf 1153049060304551992) (lf 10109185075051545919507)) (node (lf 134702591025317) (lf 11543707692) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995575837) (lf 126451891093580) (lf 51132995575837) (lf 51132995575837)) (node (lf 3416479) (lf 936825694615896076) (lf 3416479) (lf 3416479))) (node (node (lf 6241361933) (lf 1144001175226662940) (lf 1153049062452035672) (lf 6241361933)) (node (lf 516145) (lf 1144009971320061998) (lf 516145) (lf 516145)) (node (lf 57731273252903) (lf 1135030259722158176) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 1153049057485979662) (lf 3473723) (lf 3473723))) (node (node (lf 1035923583015338118) (lf 8053751836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 1035926877858742324) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 124807187562532) (lf 7315497005) (lf 7315497005)) (node (lf 3457393) (lf 891816090379272214) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 8560145016600784257046) (lf 155653)) (node (lf 7046766631) (lf 1035945568885194780) (lf 7046766631) (lf 7046766631)) (node (lf 1663115) (lf 12482871354) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 1044959919126413348) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 1008900883457245228) (lf 936852088397889584) (lf 1006739467)) (node (lf 26941189349391) (lf 8264979101420431556638) (lf 26941189349391) (lf 26941189349391)) (node (lf 51133264076821) (lf 17046683768) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800663) (lf 127558583386206) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237139) (lf 125353251864652) (lf 140750643232836) (lf 1237139)) (node (lf 6936804533563976614036) (lf 8264979109117012951084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690001999) (lf 138546787582028) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178761) (lf 8560280119092047478796) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 1008900880973791260) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 927837188803641390) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 9371981942711529554020) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473729) (lf 8117243013746342936596) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597575) (lf 3441021) (lf 7674593222366639472676) (lf 1597575)) (node (lf 15637881001) (lf 126451354222620) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784583) (lf 15435874380) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040714415) (lf 936845486160740400) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000833945388945089052676) (lf 1035923580733145134) (lf 8560181059691454447664) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 86868935475230) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748119) (lf 9371873833230728282170) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347548) (lf 7010429357724455305228) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 98966248267908) (lf 125351037140999) (lf 8117504245614475083838) (lf 98966248267908)) (node (lf 101716906541208) (lf 9298167914032467279916) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510338141) (lf 1035941171509903438) (lf 6510338141) (lf 6510338141)) (node (lf 3195157) (lf 675618015739559950) (lf 3195157) (lf 3195157))) (node (node (lf 794653) (lf 98961684070428) (lf 794653) (lf 794653)) (node (lf 109964384813188) (lf 1135002771931463726) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454227497) (lf 1022418279878557708) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457359) (lf 7969822183543728963604) (lf 3457359) (lf 3457359)))) (node (node (node (lf 122887) (lf 113254932381703) (lf 7674728330355460833316) (lf 122887)) (node (lf 12550758539) (lf 8486276979910565527582) (lf 12550758539) (lf 12550758539)) (node (lf 936862535504150670) (lf 15301640276) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 111830139851395718072385586) (lf 124807858847814) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113810124955787) (lf 98964099989511) (lf 936852088934760504) (lf 113810124955787)) (node (lf 797232803100295312) (lf 9298194927933650157598) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769431) (lf 1144016568390189114) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609204125884) (lf 7674638245168773726220) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1677910037) (lf 1026943867054456839) (lf 8560226106682844512324) (lf 1677910037)) (node (lf 139100906021037) (lf 810743597954924590) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214430691536) (lf 1035953265466703956) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3277089) (lf 846777894545326094) (lf 3277089) (lf 3277089))) (node (node (lf 55528894341157) (lf 16912449564) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 7896044232040197341236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 1022431474152505358) (lf 909411) (lf 909411)) (node (lf 3162463) (lf 1153029266679037972) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1187975) (lf 86870478979102) (lf 1153035864956862502) (lf 1187975)) (node (lf 97318390243469) (lf 8264952079822667284510) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573265) (lf 15033368672) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121131061) (lf 1022431477910601798) (lf 8121131061) (lf 8121131061))) (node (node (lf 663569) (lf 16912449543) (lf 8117504242315940200504) (lf 663569)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 1026943867054456908) (lf 1810635) (lf 1810635)) (node (lf 140204243271870) (lf 7674701295563557027852) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 972878684850667668) (lf 10603446300) (lf 972891875030270032) (lf 972878684850667668)) (node (lf 69823216705567) (lf 7896044228741662457902) (lf 69823216705567) (lf 69823216705567)) (node (lf 134705812644005) (lf 1035945569556414550) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522861) (lf 7969885230639977381902) (lf 3522861) (lf 3522861))) (node (node (lf 10846892702916925472774) (lf 139646433067036) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 8412679166894570913844) (lf 13490512069) (lf 13490512069)) (node (lf 1071986468854513834) (lf 1044959918052671508) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3408231) (lf 7010555464011580047382) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 891795195900248086) (lf 155659)) (node (lf 3825606697) (lf 1144031961552699420) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140365) (lf 123157785346106) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 1022424878693253158) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 94567060602924) (lf 1044938479454978096) (lf 11476770955)) (node (lf 34637770743823) (lf 1035914782559535134) (lf 34637770743823) (lf 34637770743823)) (node (lf 102762974726248130400632852) (lf 1008908577555447866) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781975) (lf 6493893502061884063756) (lf 16577781975) (lf 16577781975))) (node (node (lf 1728659) (lf 139646903238732) (lf 972891881338503248) (lf 1728659)) (node (lf 9002857884217955877012) (lf 94565516804140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332689936415) (lf 113257751412814) (lf 53332689936415) (lf 53332689936415)) (node (lf 3293449) (lf 5534689832924518449166) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 1135001672419213340) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 95665028497454) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1144039658134372452) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227973) (lf 7010501419716539875348) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3359103) (lf 8560081973902582349860) (lf 1335443)) (node (lf 3020251147) (lf 8053981212) (lf 3020251147) (lf 3020251147)) (node (lf 52232104501263) (lf 17046683724) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510795824) (lf 1044959919931719728) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 79174300680324) (lf 1135002772535476270) (lf 1153035865627951152) (lf 79174300680324)) (node (lf 8781505959783715651726) (lf 8265105202209998159902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118211661586583) (lf 1144016568389894202) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 666609716973174796) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 84023517438318590189256710) (lf 8053751815) (lf 8560262132181328658494) (lf 84023517438318590189256710)) (node (lf 1414197357364863026) (lf 94566053969964) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 6510321753) (lf 113257751642190) (lf 6510321753) (lf 6510321753)) (node (lf 3326229) (lf 1153011674090078222) (lf 3326229) (lf 3326229))) (node (node (lf 1335331) (lf 98964099989532) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 113261777895476) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 1022431474018287628) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244369) (lf 855787293226024980) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1171591) (lf 117653515763719) (lf 1153049058962374692) (lf 1171591)) (node (lf 24741897609229) (lf 95668115193886) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 16912449620) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 15235252318) (lf 2007219) (lf 2007219))) (node (node (lf 7600842263877932630150) (lf 13825531982) (lf 140750106329144) (lf 7600842263877932630150)) (node (lf 97318457376912) (lf 1134993975838441502) (lf 97318457376912) (lf 97318457376912)) (node (lf 103971162662587912732344344) (lf 1035941170838618188) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902529118) (lf 7010591487311040937996) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 204821) (lf 125351842578439) (lf 1153049061109858372) (lf 204821)) (node (lf 138551150198964) (lf 113261375242286) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892579) (lf 1144039658134208596) (lf 1892579) (lf 1892579)) (node (lf 3227941) (lf 828740403070435342) (lf 3227941) (lf 3227941))) (node (node (lf 99517413499043) (lf 1008908577555300380) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 98961684267060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 1022407285298987028) (lf 614443) (lf 614443)) (node (lf 3342687) (lf 8560226080294565445652) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1187973) (lf 86870479208478) (lf 846777896827027504) (lf 1187973)) (node (lf 103915460010125) (lf 113260301500446) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159329751184) (lf 15301738596) (lf 123159329751184) (lf 123159329751184)) (node (lf 7852564565) (lf 140752723689542) (lf 7852564565) (lf 7852564565))) (node (node (lf 14026940559) (lf 102263641702458) (lf 8117540271112959230008) (lf 14026940559)) (node (lf 103916265447603) (lf 113261241024556) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332555767885) (lf 1144037459110920268) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304291885280) (lf 8117450174931155845132) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1302667) (lf 963857187447488540) (lf 1153042464845299792) (lf 1302667)) (node (lf 140200551768223) (lf 927837185985052718) (lf 140200551768223) (lf 140200551768223)) (node (lf 134705543946405) (lf 1135024762163953750) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375413) (lf 1153035863346249742) (lf 3375413) (lf 3375413))) (node (node (lf 96218610196643) (lf 113257751363612) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027399365) (lf 8486511179185817124916) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 1022424877619511318) (lf 7584194637) (lf 7584194637)) (node (lf 3359083) (lf 1153018271696814102) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 1153035863883120662) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 123153356161052) (lf 11879653543) (lf 11879653543)) (node (lf 100344827885064449117683724) (lf 12483231802) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 1044959919260631078) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 11677319173) (lf 8117423173124600873008) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 927828390294700062) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232775721031) (lf 1135009369000869946) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164312) (lf 7674485122781442850828) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801187861) (lf 113258624057422) (lf 118759873036376) (lf 46732801187861)) (node (lf 8120639529) (lf 927836089292013612) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 8486466157483194499150) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244301) (lf 1153002877996924942) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 927837185984806940) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 963865985822670894) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 1144040757646000230) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 7010555462912068419604) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106501) (lf 3473791) (lf 7231952429390097743908) (lf 106501)) (node (lf 90067113590792198824411146) (lf 139646433427484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912858300615) (lf 125358150811726) (lf 114912858300615) (lf 114912858300615)) (node (lf 958563) (lf 1022424879901212728) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 98964972601396) (lf 1153040263674527792) (lf 1171471)) (node (lf 3288719405) (lf 9298122870339612098590) (lf 3288719405) (lf 3288719405)) (node (lf 1108004270019068054) (lf 9371909862027747311674) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224653533) (lf 8117243009348296425484) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118208171548823) (lf 139647037456468) (lf 1153042463637340222) (lf 118208171548823)) (node (lf 12819341499) (lf 98967723868206) (lf 12819341499) (lf 12819341499)) (node (lf 123709890961617) (lf 1008923970718318676) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277079) (lf 1153012773601722382) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 13825064988) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 126455917625396) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 1044959917515800588) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424597) (lf 103364025892884) (lf 3424597) (lf 3424597)))) (node (node (node (lf 204807) (lf 126450682527751) (lf 8560081975002093977638) (lf 204807)) (node (lf 11068532859376786292748) (lf 8412499010814847860766) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62128917192783) (lf 126458199326806) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 1022424880303865918) (lf 1859795) (lf 1859795))) (node (node (lf 1140973581) (lf 15435874309) (lf 8560145035292481929272) (lf 1140973581)) (node (lf 3959840803) (lf 7600842279266732589100) (lf 3959840803) (lf 3959840803)) (node (lf 123709622509721) (lf 123151745450060) (lf 123709622509721) (lf 123709622509721)) (node (lf 115457101795695841518534718) (lf 1153022669072302092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 729113) (lf 8053981189) (lf 1153035867104346182) (lf 729113)) (node (lf 1564735) (lf 125356003328046) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 8053981268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 140750105985038) (lf 3227943) (lf 3227943))) (node (node (lf 125906229469349) (lf 113254932774940) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 1144013269854945332) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 124807187431444) (lf 1941707) (lf 1941707)) (node (lf 3514795) (lf 8560280123490093989908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253521) (lf 1144001175697211422) (lf 7969822198936891752496) (lf 1253521)) (node (lf 6936768500368374268044) (lf 125354929586206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761491) (lf 15435956326) (lf 1761491) (lf 1761491)) (node (lf 16980549813) (lf 140751447810128) (lf 16980549813) (lf 16980549813))) (node (node (lf 936845489248256140) (lf 1008908580172857402) (lf 8560280143281303289912) (lf 936845489248256140)) (node (lf 103916265447589) (lf 125355869110316) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332555702301) (lf 1135032458745249868) (lf 53332555702301) (lf 53332555702301)) (node (lf 3162371) (lf 8117459182130410602508) (lf 3162371) (lf 3162371))) (node (node (lf 102265185779850) (lf 86868935032860) (lf 990910671586295896) (lf 102265185779850)) (node (lf 139650795946142) (lf 95665028431918) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003056068993060733092) (lf 1026943867859796064) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 1153042460416114702) (lf 3359035) (lf 3359035))) (node (node (lf 8486285992611741450374) (lf 125351037141020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 1026919678603984948) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 140752723296278) (lf 7315693613) (lf 7315693613)) (node (lf 3375473) (lf 8117396137233185439766) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 990874387702579222) (lf 1597573)) (node (lf 12416524453) (lf 125351842578460) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 688204) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 855780692867924016) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217674763) (lf 95666571935790) (lf 7674728336952530599984) (lf 42334217674763)) (node (lf 97318524477583) (lf 9298086841542593069086) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641372183) (lf 8265069188806141919290) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024123) (lf 5534689831825006821388) (lf 1024123) (lf 1024123))) (node (node (lf 810731505810817156) (lf 117653516222469) (lf 140752253845596) (lf 810731505810817156)) (node (lf 12416614568) (lf 1144008871808499756) (lf 12416614568) (lf 12416614568)) (node (lf 12913288357932668928030) (lf 1008919574282502222) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244303) (lf 846759202847375374) (lf 3244303) (lf 3244303))) (node (node (lf 6509813789) (lf 95665028186140) (lf 6509813789) (lf 6509813789)) (node (lf 97926681079912863791333380) (lf 9371972905825460846638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 1022398488668962828) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440973) (lf 1153018271562596372) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1155205) (lf 95666437472284) (lf 1153022670682914852) (lf 1155205)) (node (lf 11745452195) (lf 774706002963824670) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967695) (lf 138552290541646) (lf 131405666967695) (lf 131405666967695)) (node (lf 974931) (lf 1044959920468590648) (lf 974931) (lf 974931))) (node (node (lf 81605370723237347941498886) (lf 1008905281637974068) (lf 140749300285488) (lf 81605370723237347941498886)) (node (lf 7583703081) (lf 1026907583976079390) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 1026922977675739194) (lf 1777753) (lf 1777753)) (node (lf 139104664395965) (lf 7674593209172499939340) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 963853893275631750) (lf 1035945571099918422) (lf 7674737355146901635140) (lf 963853893275631750)) (node (lf 12819325099) (lf 810743596075876398) (lf 12819325099) (lf 12819325099)) (node (lf 123709823844560) (lf 117655797940308) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490077) (lf 8117360104038119899150) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 15301640220) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 139650057355316) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 124807187382286) (lf 909421) (lf 909421)) (node (lf 3424599) (lf 8117423157731438084116) (lf 3424599) (lf 3424599)))) (node (node (node (lf 335897) (lf 10604290078) (lf 140750106181670) (lf 335897)) (node (lf 103915460059301) (lf 9297942726354516951070) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192777) (lf 139652339056726) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 1022438074846249028) (lf 2007157) (lf 2007157))) (node (node (lf 139277) (lf 983045) (lf 7674737348549831868472) (lf 139277)) (node (lf 12148170899) (lf 783720900679024684) (lf 12148170899) (lf 12148170899)) (node (lf 119311374549144) (lf 139646433132620) (lf 119311374549144) (lf 119311374549144)) (node (lf 140754603131118) (lf 990895281510514700) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 14563877015) (lf 139647037456496) (lf 8560280150977884684358) (lf 14563877015)) (node (lf 4228243487) (lf 138550143057966) (lf 4228243487) (lf 4228243487)) (node (lf 134706081112293) (lf 139646433427540) (lf 134706081112293) (lf 134706081112293)) (node (lf 3375405) (lf 7305793436785970806798) (lf 3375405) (lf 3375405))) (node (node (lf 8412526037914533249156) (lf 125351037075484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1008905279020630068) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 1022431474555158548) (lf 1958059) (lf 1958059)) (node (lf 3457381) (lf 747680007824130070) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646745) (lf 810742499852582956) (lf 1153022671488221232) (lf 1646745)) (node (lf 8707709974640019669132) (lf 138549069316126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 983152) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 124809066037336) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 936853188714823742) (lf 10134659219)) (node (lf 134702591025301) (lf 138550008840236) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718556701) (lf 1135033558256894028) (lf 68725718556701) (lf 68725718556701)) (node (lf 3449251) (lf 1153035863212032012) (lf 3449251) (lf 3449251))) (node (node (lf 51129237020685) (lf 11543085084) (lf 140752253075548) (lf 51129237020685)) (node (lf 466993) (lf 927837186387722286) (lf 466993) (lf 466993)) (node (lf 108203214782563847118798918) (lf 9372081019704308629600) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 6789077440436839301140) (lf 3506491) (lf 3506491))) (node (node (lf 1384489) (lf 138546787287068) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 1035926878395613236) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 1022421580024102948) (lf 16980484325) (lf 16980484325)) (node (lf 3482023) (lf 972880883672088598) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155655) (lf 3424627) (lf 1153025968278323222) (lf 155655)) (node (lf 3288670245) (lf 117655261069340) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 113262180548666) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211047) (lf 140752723410980) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 1008900883591462956) (lf 972880885416919088) (lf 2885787659)) (node (lf 34637904994343) (lf 8412553054010376405022) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972254741) (lf 139654889193596) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 17181728862) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 8926396492) (lf 972886383780364358) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 837764096744439852) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 139646433427532) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211529) (lf 1153042460281896972) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 1026915279751708700) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 9371873826633658515502) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 1135032458745348196) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522881) (lf 675621314274443284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 3473789) (lf 6789194542823244169252) (lf 1204363)) (node (lf 1400875) (lf 126451891093532) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 917580) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 1022431476434206768) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000834017446539126980612) (lf 95666438012974) (lf 1153030368069730352) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 86869472346142) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804250415303) (lf 1026922976333430842) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065756268) (lf 7231790286609372577804) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237015) (lf 8926396500) (lf 936853182406590526) (lf 1237015)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 1035941172046774350) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 8559964868217642598414) (lf 3227925) (lf 3227925))) (node (node (lf 794649) (lf 1008905279020367900) (lf 794649) (lf 794649)) (node (lf 1026930679425286276) (lf 1144009971320422446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 124807187365900) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490127) (lf 8117396136133673811988) (lf 3490127) (lf 3490127)))) (node (node (node (lf 188423) (lf 5637373957) (lf 1153035864822644772) (lf 188423)) (node (lf 6862972516324592599178) (lf 774706004842872862) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071971074416656526) (lf 15435874388) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023669) (lf 124808529936464) (lf 2023669) (lf 2023669))) (node (node (lf 113811198828687) (lf 12483338298) (lf 972880885953790008) (lf 113811198828687)) (node (lf 97318457409704) (lf 86869472575518) (lf 97318457409704) (lf 97318457409704)) (node (lf 66526963769429) (lf 963883575726948428) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153060608667254972) (lf 8117360102938608271372) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 204823) (lf 1026943869403299936) (lf 1153035866970128452) (lf 204823)) (node (lf 139100905971885) (lf 810743598491795502) (lf 139100905971885) (lf 139100905971885)) (node (lf 827491) (lf 125351842578516) (lf 827491) (lf 827491)) (node (lf 3326241) (lf 7305739393590442262542) (lf 3326241) (lf 3326241))) (node (node (lf 88253503491431971867082756) (lf 17046683676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 8412553066105004310580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 1044959917650018318) (lf 909387) (lf 909387)) (node (lf 3244383) (lf 8117459186528457113620) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1253511) (lf 963857190736281630) (lf 1153040263003439142) (lf 1253511)) (node (lf 130304007577765) (lf 9297969747952281223198) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329751240) (lf 138553498501216) (lf 123159329751240) (lf 123159329751240)) (node (lf 8389566565) (lf 1022435875957178438) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436219409) (lf 17046741118) (lf 936849883871707192) (lf 5436219409)) (node (lf 64324987297813) (lf 9371756731943835041836) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728715) (lf 123152819290188) (lf 1728715) (lf 1728715)) (node (lf 141304359002337) (lf 8117423153333391573004) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12550660243) (lf 86866519113756) (lf 1153040265822011472) (lf 12550660243)) (node (lf 105015911243935) (lf 8412553062806469427246) (lf 105015911243935) (lf 105015911243935)) (node (lf 128108474179749) (lf 1035945570093285462) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359023) (lf 8117459183229922230286) (lf 3359023) (lf 3359023))) (node (node (lf 88859811084653856798556166) (lf 113255335444508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 963869283820683316) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 140752723279892) (lf 1941613) (lf 1941613)) (node (lf 3424615) (lf 8117360108436166410262) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286731) (lf 3375481) (lf 8117504223624242528278) (lf 286731)) (node (lf 7046832169) (lf 1026943867054456860) (lf 7046832169) (lf 7046832169)) (node (lf 51132458639373) (lf 125356808634426) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735143) (lf 1022425978204897318) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 94566926450732) (lf 140750106263600) (lf 13624254603)) (node (lf 34637770711055) (lf 86868935409694) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726246480931749908) (lf 1026922976333365306) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139654554501334) (lf 7010402336126691033100) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1220629) (lf 113258623828046) (lf 114361826525264) (lf 1220629)) (node (lf 9002857885867424645268) (lf 94566053675052) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701855) (lf 1144027563506171982) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326217) (lf 7674512145478718750734) (lf 3326217) (lf 3326217))) (node (node (lf 52228882882575) (lf 1144008871808172060) (lf 52228882882575) (lf 52228882882575)) (node (lf 8338874188302428700867) (lf 95665565368366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 1135033558256975974) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260741) (lf 7231862348601457147924) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1153018272636338212) (lf 1597587)) (node (lf 3959808043) (lf 138546787516444) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465414) (lf 13825114190) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488242360368) (lf 140752723509296) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 774698310208405636) (lf 1144009971790233646) (lf 8117540266714912718896) (lf 774698310208405636)) (node (lf 8781505959783715618958) (lf 8486466131094915432478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116066455) (lf 8412679170193105797178) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585663037532) (lf 8559955859918876213260) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10256777027746147745798) (lf 138547391594580) (lf 1153040264614051902) (lf 10256777027746147745798)) (node (lf 1414197357364863018) (lf 1135001672419770412) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 6510321745) (lf 1135020364117442638) (lf 6510321745) (lf 6510321745)) (node (lf 3162391) (lf 846767998940528654) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 1144013269854748700) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 12080283700) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751488355205487591464) (lf 1022435872064864268) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260753) (lf 936852086518841364) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1237127) (lf 117656804573212) (lf 6789194543922755797030) (lf 1237127)) (node (lf 26941055082509) (lf 783713201681711134) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 17046683732) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 127558584074344) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581174406) (lf 1089620) (lf 7969849224932702535736) (lf 7600842271574581174406)) (node (lf 97318323159184) (lf 95669054717996) (lf 97318323159184) (lf 97318323159184)) (node (lf 103972048106303450790821912) (lf 113257751363660) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093884496544902529086) (lf 7674674273965792755724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825410069) (lf 125353252028516) (lf 7969930297422576746566) (lf 3825410069)) (node (lf 138551150198956) (lf 11677630510) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859779) (lf 126451354222676) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 1153022669206519822) (lf 3309861) (lf 3309861))) (node (node (lf 125905692565667) (lf 1026922976333217820) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 963869282075770932) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 1022408384810631188) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3375457) (lf 1153035863748902932) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253509) (lf 86870479274014) (lf 7010591507102250238000) (lf 1253509)) (node (lf 130304812884133) (lf 10603888670) (lf 130304812884133) (lf 130304812884133)) (node (lf 1008921229322158224) (lf 15301804132) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7852564533) (lf 1022435876628267088) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879456909) (lf 927843786880041018) (lf 972878680890736696) (lf 11879456909)) (node (lf 101716973740197) (lf 11543412780) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725987057749) (lf 1035953265466703948) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304291885280) (lf 882782499087351820) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1532063) (lf 1008893184392282140) (lf 1044949469739335760) (lf 1532063)) (node (lf 105015844126878) (lf 95663149383726) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074085041039229124) (lf 1135024762164019286) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 972855591146553358) (lf 3424565) (lf 3424565))) (node (node (lf 127005338443943) (lf 1135020364117164060) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 1008905280094470196) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 1022425977131155478) (lf 7584194605) (lf 7584194605)) (node (lf 3391851) (lf 846777895082197014) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 972859989193064470) (lf 1138821)) (node (lf 12416524455) (lf 1135030259721961500) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 138550948364346) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 140752723427366) (lf 8523735087) (lf 8523735087))) (node (node (lf 1400971) (lf 11678031918) (lf 855780692532379696) (lf 1400971)) (node (lf 105015240155307) (lf 7896134291938117009438) (lf 105015240155307) (lf 105015240155307)) (node (lf 65427317923927) (lf 1144016568389828666) (lf 65427317923927) (lf 65427317923927)) (node (lf 13872496543863466164280) (lf 7969633027961332547596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 83417800140907063963435012) (lf 1135020364721520718) (lf 140751985410136) (lf 83417800140907063963435012)) (node (lf 8120639513) (lf 9371873825534146887724) (lf 8120639513) (lf 8120639513)) (node (lf 69825364353055) (lf 963883578008715342) (lf 69825364353055) (lf 69825364353055)) (node (lf 3293453) (lf 6124994650483552600078) (lf 3293453) (lf 3293453))) (node (node (lf 12819095695) (lf 95663149137948) (lf 12819095695) (lf 12819095695)) (node (lf 55531042054213) (lf 9371909855430677545006) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 138546787582064) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 7674638249566820237332) (lf 3342663) (lf 3342663)))) (node (node (node (lf 172037) (lf 3506559) (lf 7674674287159932289060) (lf 172037)) (node (lf 11745468587) (lf 1144052852273938460) (lf 11745468587) (lf 11745468587)) (node (lf 114912858300559) (lf 126457662455886) (lf 114912858300559) (lf 114912858300559)) (node (lf 958547) (lf 972878681226281016) (lf 958547) (lf 958547))) (node (node (lf 43433863667727) (lf 98964972666932) (lf 990888681353740336) (lf 43433863667727)) (node (lf 62125695688749) (lf 9298167906335885885470) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076770979996205891734) (lf 8412724206189379584058) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224653501) (lf 1153003977374351372) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118208171532435) (lf 1008923973335646294) (lf 1044939574134685758) (lf 118208171532435)) (node (lf 12685107379) (lf 6862999539014284247086) (lf 12685107379) (lf 12685107379)) (node (lf 141302345474265) (lf 1026938369496236116) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293463) (lf 846773496498749454) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 688156) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 12080513076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1049465172316979368) (lf 140752723214348) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473749) (lf 1044938477575929876) (lf 3473749) (lf 3473749)))) (node (node (node (lf 598023) (lf 8926396444) (lf 1153018272770555942) (lf 598023)) (node (lf 11068532857727317475340) (lf 8486285987109820284958) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62127843434513) (lf 14362214486) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859763) (lf 1022425980218163268) (lf 1859763) (lf 1859763))) (node (node (lf 139279) (lf 15435874311) (lf 1153025970560024632) (lf 139279)) (node (lf 3959840787) (lf 783720898799976492) (lf 3959840787) (lf 3959840787)) (node (lf 123159866687688) (lf 125351037141068) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304358953199) (lf 855787292689154060) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5973155865) (lf 8053981191) (lf 972886377472131142) (lf 5973155865)) (node (lf 4228341807) (lf 126455514972206) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280644) (lf 138546787516500) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260711) (lf 7231979438893234110478) (lf 3260711) (lf 3260711))) (node (node (lf 125906229502117) (lf 5637767196) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 927840487338524724) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 1022421578950361108) (lf 1941675) (lf 1941675)) (node (lf 3375461) (lf 1153042460818767892) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384593) (lf 1144001175831429150) (lf 8117396151526836600880) (lf 1384593)) (node (lf 8707709976289488486564) (lf 126454441230366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 15436021862) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 140752723771472) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 1026922978548154426) (lf 1153042463234687032) (lf 1204243)) (node (lf 103916265447573) (lf 126455380754476) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057693) (lf 1144039658134208588) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195139) (lf 1153030365653811212) (lf 3195139) (lf 3195139))) (node (node (lf 1946329101) (lf 86869471903772) (lf 1153042465382170712) (lf 1946329101)) (node (lf 4228325425) (lf 95665565302830) (lf 4228325425) (lf 4228325425)) (node (lf 9003074083391570215076) (lf 1035951067114553440) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 1044913185855619086) (lf 3391803) (lf 3391803))) (node (node (lf 1035920284480454790) (lf 126450682986524) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638143177) (lf 1026919679140855860) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 1022408385884373028) (lf 8389501005) (lf 8389501005)) (node (lf 3408241) (lf 828744801116946454) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1044917583902130198) (lf 1138823)) (node (lf 15637749925) (lf 125352379449372) (lf 15637749925) (lf 15637749925)) (node (lf 44535523139655) (lf 14362001484) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 1022421580829409328) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217707533) (lf 927837189676056622) (lf 8560172052492199690288) (lf 42334217707533)) (node (lf 105015240155279) (lf 963857187447930910) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151174) (lf 8412643141396086767674) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 6493920523659648335884) (lf 1040507) (lf 1040507))) (node (node (lf 83572884127876) (lf 117653516222471) (lf 17181409374) (lf 83572884127876)) (node (lf 12416614552) (lf 963864885774172204) (lf 12416614552) (lf 12416614552)) (node (lf 105785658228184424395685918) (lf 9298167932724164952142) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260687) (lf 7305586271203111387150) (lf 3260687) (lf 3260687))) (node (node (lf 6509813777) (lf 95665565057052) (lf 6509813777) (lf 6509813777)) (node (lf 97926681115941660810297348) (lf 95665565597742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243913) (lf 1022407284762116108) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457357) (lf 846777894947979284) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1220741) (lf 1089564) (lf 140750106165284) (lf 1220741)) (node (lf 12550791339) (lf 7895981169550786134046) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 139651802185806) (lf 113813078204559) (lf 113813078204559)) (node (lf 974899) (lf 140752723574840) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590043142) (lf 1026919680013271092) (lf 1153049059767681072) (lf 81605370723245044590043142)) (node (lf 7583703057) (lf 1026907584512950302) (lf 7583703057) (lf 7583703057)) (node (lf 53332287348821) (lf 9371972912422530613306) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104127525053) (lf 6789194529629104635916) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 963857191877664902) (lf 117656804786262) (lf 891820484667686980) (lf 963857191877664902)) (node (lf 855787295844221098) (lf 7896017207143898185774) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140752589652184) (lf 1135024762163740756) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178785) (lf 792711606051405838) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 15435874332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 837768491838160948) (lf 127007486173379) (lf 127007486173379)) (node (lf 893027) (lf 1022424877082640398) (lf 893027) (lf 893027)) (node (lf 3178841) (lf 8560145015501272629268) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598041) (lf 10604306462) (lf 8117423167627042734118) (lf 598041)) (node (lf 95119232770189) (lf 9371729702649489375262) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 125359358771296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389599349) (lf 124807723860036) (lf 8389599349) (lf 8389599349))) (node (node (lf 3288473613) (lf 1089656) (lf 7969885253729721565240) (lf 3288473613)) (node (lf 12550824099) (lf 783720901215895596) (lf 12550824099) (lf 12550824099)) (node (lf 1008925627905540248) (lf 117655797940300) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153061708850118846) (lf 103363489021964) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12416393365) (lf 138547391594616) (lf 140750776680518) (lf 12416393365)) (node (lf 8523341871) (lf 139649654702126) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132933) (lf 8486529212276024311894) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440941) (lf 7674728318260832927758) (lf 3440941) (lf 3440941))) (node (node (lf 8412526040113556504708) (lf 7516815388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 1026919677798547508) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 1022435872601735188) (lf 1859787) (lf 1859787)) (node (lf 3506533) (lf 1153012774138593302) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646761) (lf 11543814188) (lf 855787295105073200) (lf 1646761)) (node (lf 8707709976289488437388) (lf 139648580960286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972369477) (lf 16912449648) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 1044959922616074328) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220755) (lf 113258623778892) (lf 972881985733853246) (lf 1220755)) (node (lf 103915996881045) (lf 139649520484396) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725718491165) (lf 8053981260) (lf 68725718491165) (lf 68725718491165)) (node (lf 3514795) (lf 8117540246923703418892) (lf 3514795) (lf 3514795))) (node (node (lf 1279072873654419468) (lf 837764092583575580) (lf 1153049062720471132) (lf 1279072873654419468)) (node (lf 175926021652528) (lf 7896134300734210031662) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563847118798886) (lf 1035953266137808996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 846759203250028564) (lf 3522875) (lf 3522875))) (node (node (lf 2751782949) (lf 139646433132572) (lf 2751782949) (lf 2751782949)) (node (lf 1695947) (lf 98964100481076) (lf 1695947) (lf 1695947)) (node (lf 15906676909) (lf 1022424878559035428) (lf 15906676909) (lf 15906676909)) (node (lf 3506545) (lf 103364160110614) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 286727) (lf 3473779) (lf 1153029266813255702) (lf 286727)) (node (lf 3825541157) (lf 117655797940252) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140421) (lf 12482936890) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523751535) (lf 1022418281623388198) (lf 8523751535) (lf 8523751535))) (node (node (lf 9597722763) (lf 1026915281966759980) (lf 990895283926433840) (lf 9597722763)) (node (lf 26941189316623) (lf 837756399626174494) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995510293) (lf 927843783054819386) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783975) (lf 140753059471464) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 8926462028) (lf 108864268386374) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1008900880974053420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690001951) (lf 963883575726997582) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227913) (lf 140746884366348) (lf 3227913) (lf 3227913))) (node (node (lf 4228112399) (lf 94565516541980) (lf 4228112399) (lf 4228112399)) (node (lf 14161584323) (lf 963865983540953134) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 1144039658134306916) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 1153003977911222292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3506557) (lf 846773497975144484) (lf 1335435)) (node (lf 3154485291) (lf 1135033558256893980) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784527) (lf 983116) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 936845487771353136) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000834017453136398098436) (lf 95666572230702) (lf 936845485825196080) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 1134993975838146590) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 102262098264122) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756252) (lf 7305577262904345001996) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 47830433718291) (lf 9060614228) (lf 1153035866567475262) (lf 47830433718291)) (node (lf 34638576115755) (lf 1026915280557473836) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338137) (lf 9298194954321929224270) (lf 6510338137) (lf 6510338137)) (node (lf 3277077) (lf 1153003977508569102) (lf 3277077) (lf 3277077))) (node (node (lf 794641) (lf 1026919677798285340) (lf 794641) (lf 794641)) (node (lf 125357547602052) (lf 102266661453876) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500738601) (lf 1022424876948422668) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178833) (lf 8560117993903508357140) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 8926167068) (lf 1153040262869221412) (lf 319495)) (node (lf 1417261) (lf 774706005379743774) (lf 1417261) (lf 1417261)) (node (lf 1071971074416623758) (lf 917588) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007267) (lf 118759873077336) (lf 2007267) (lf 2007267))) (node (node (lf 6420178585566483398790) (lf 12482723847) (lf 990895284463304760) (lf 6420178585566483398790)) (node (lf 797232803100295312) (lf 1134993975838375966) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526426865737) (lf 1008919572671742028) (lf 66526426865737) (lf 66526426865737)) (node (lf 1139544861982818492) (lf 1153018271025725452) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 3825410071) (lf 1144037459580928096) (lf 1153042464039993412) (lf 3825410071)) (node (lf 103916332548268) (lf 102266258800686) (lf 103916332548268) (lf 103916332548268)) (node (lf 843875) (lf 125352379449428) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 7674674275065304383502) (lf 3178789) (lf 3178789))) (node (node (lf 88255274378863047984037892) (lf 102259682131996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 8486340042399976734772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 140752723230734) (lf 909355) (lf 909355)) (node (lf 3277151) (lf 1153030366190682132) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1384583) (lf 1035914784774340638) (lf 140748629196838) (lf 1384583)) (node (lf 103915728511117) (lf 102265185058846) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 139653010145376) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389566549) (lf 124807858077766) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956877) (lf 17046683655) (lf 8560226100085774745656) (lf 9731956877)) (node (lf 11363716797751741530148) (lf 102266124582956) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14765670602) (lf 123153356161100) (lf 14765670602) (lf 14765670602)) (node (lf 141304291885280) (lf 855760901323079692) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1302675) (lf 927828389891653660) (lf 990906273539784784) (lf 1302675)) (node (lf 140200551866543) (lf 837765195719196718) (lf 140200551866543) (lf 140200551866543)) (node (lf 134706081079493) (lf 9298194958719975735382) (lf 134706081079493) (lf 134706081079493)) (node (lf 3457327) (lf 1153030365788028942) (lf 3457327) (lf 3457327))) (node (node (lf 10847144904496058220550) (lf 1008919572671741980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 9371909858729212428340) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 1022408384944848918) (lf 7584194661) (lf 7584194661)) (node (lf 3457383) (lf 792716004097916950) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3408249) (lf 936831192174034966) (lf 548875)) (node (lf 7046897705) (lf 1035951066443415580) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947140) (lf 126456320278586) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 936839988602601510) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171595) (lf 1135001673023848492) (lf 7674701315354766327856) (lf 1171595)) (node (lf 91277957943850287122169894) (lf 86869472280606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400518164) (lf 102262098198586) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440295513) (lf 7231763265011608305676) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46731190509587) (lf 963883579015348302) (lf 140751448539216) (lf 46731190509587)) (node (lf 1515577) (lf 1144008871808434220) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 8265105228598277226574) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178765) (lf 8117234003248553295886) (lf 3178765) (lf 3178765))) (node (node (lf 52231030431767) (lf 11677319196) (lf 52231030431767) (lf 52231030431767)) (node (lf 1613893) (lf 1144009971320127534) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1144040757645934694) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 6789194534027151147028) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3408255) (lf 846777896021721124) (lf 1597603)) (node (lf 3959775267) (lf 139646433361948) (lf 3959775267) (lf 3959775267)) (node (lf 100949364581849158054887438) (lf 117661569302606) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312604388730732592) (lf 124807187726392) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 94567463469188) (lf 12080685108) (lf 972874282844225584) (lf 94567463469188)) (node (lf 8781505959233624260750) (lf 963857189192777758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108004270019068102) (lf 963872582355566650) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224719069) (lf 1153002877862707212) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10256777031044749778950) (lf 138546787287047) (lf 990896377935134782) (lf 10256777031044749778950)) (node (lf 11585104751532957909034) (lf 1144008871808729132) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510288977) (lf 1135020364117508174) (lf 6510288977) (lf 6510288977)) (node (lf 3211543) (lf 7674593210272011567118) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 12482723868) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 117659824472116) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108541542600) (lf 1022438071088152588) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342673) (lf 972880883537870868) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 125353251864604) (lf 846773498109362214) (lf 1368199)) (node (lf 11068262641749675245580) (lf 783713202218582046) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 62127843434573) (lf 123159664394326) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 17181409379) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574514024582) (lf 14362386518) (lf 8117423177522647384120) (lf 7600842271574514024582)) (node (lf 1466419) (lf 6862972516317008347180) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584074776) (lf 1135020364117164108) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14093884496544902398014) (lf 8117396131735627300876) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972893717) (lf 125352379449351) (lf 8117504250012521594950) (lf 5972893717)) (node (lf 1135011022429913260) (lf 117659421818926) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859747) (lf 126451891093588) (lf 1859747) (lf 1859747)) (node (lf 3326245) (lf 855787292823371790) (lf 3326245) (lf 3326245))) (node (node (lf 125906229436579) (lf 102262634922012) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 1008905279020564532) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 1022413882368851988) (lf 1958125) (lf 1958125)) (node (lf 3473761) (lf 8117540251321749930004) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1384581) (lf 1134993976442454046) (lf 7231952435987167510576) (lf 1384581)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329702032) (lf 138553766936676) (lf 123159329702032) (lf 123159329702032)) (node (lf 7852433461) (lf 124808529166416) (lf 7852433461) (lf 7852433461))) (node (node (lf 14026940557) (lf 102263507550266) (lf 1153040264211398712) (lf 14026940557)) (node (lf 101716973740181) (lf 117659287601196) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555767837) (lf 125351842578508) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249059040) (lf 1153029266142167052) (lf 17249059040) (lf 17249059040))) (node (node (lf 1532051) (lf 1026907583170199580) (lf 140751447769168) (lf 1532051)) (node (lf 139650796044462) (lf 963865983540887598) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229092) (lf 1144031961552978006) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 1153040261392826382) (lf 3473717) (lf 3473717))) (node (node (lf 127005338427555) (lf 117653516222492) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 9298167918430513791028) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 1022435872735952918) (lf 8389501029) (lf 8389501029)) (node (lf 3457387) (lf 7305739397988488773654) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 8560262110191096102934) (lf 1204357)) (node (lf 15637749927) (lf 1144037459110920220) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939107644646129676) (lf 139650460008506) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449731119) (lf 1022418282294476848) (lf 7449731119) (lf 7449731119))) (node (node (lf 1663115) (lf 11677319175) (lf 8560145030894435418160) (lf 1663115)) (node (lf 97318524510351) (lf 927828392173748254) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775720983) (lf 927843783457488954) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466033208) (lf 8117206980551277395980) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83418980732527781374738436) (lf 1144027563976278094) (lf 120958896291932) (lf 83418980732527781374738436)) (node (lf 11511308765289616048152) (lf 94565516869676) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12913153249393488019486) (lf 9298122896727891165262) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162383) (lf 6493929531958414721038) (lf 3162383) (lf 3162383))) (node (node (lf 104464276177038) (lf 1008901980485435420) (lf 104464276177038) (lf 104464276177038)) (node (lf 55531042086981) (lf 1008901981559586862) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 139646433427568) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375437) (lf 8117360107336654782484) (lf 3375437) (lf 3375437)))) (node (node (node (lf 303109) (lf 3539327) (lf 8117396144929766834212) (lf 303109)) (node (lf 11611234467) (lf 6420241643651337650206) (lf 11611234467) (lf 11611234467)) (node (lf 131405666967751) (lf 13825343566) (lf 131405666967751) (lf 131405666967751)) (node (lf 958515) (lf 1022435875017654328) (lf 958515) (lf 958515))) (node (node (lf 81604190059559036492267526) (lf 98961684070407) (lf 1153042462697816112) (lf 81604190059559036492267526)) (node (lf 7583703087) (lf 9371954882630858309662) (lf 7583703087) (lf 7583703087)) (node (lf 1108004270018969750) (lf 8486529196882861523002) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224522429) (lf 6789140486433576091660) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 711652314142883974) (lf 1026938369496236039) (lf 140750239809598) (lf 711652314142883974)) (node (lf 12685107371) (lf 810743595539005486) (lf 12685107371) (lf 12685107371)) (node (lf 141302345474257) (lf 1035945568885194836) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326231) (lf 7010555459613533536270) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 14362001436) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 12080578612) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541313192) (lf 1022398488803180558) (lf 128108541313192) (lf 128108541313192)) (node (lf 3490133) (lf 140750106034196) (lf 3490133) (lf 3490133)))) (node (node (node (lf 204805) (lf 8926461980) (lf 8560118003799113007142) (lf 204805)) (node (lf 11068532859376786243596) (lf 783713204097630238) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62128917192781) (lf 14362280022) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 1022431477776384068) (lf 1728691) (lf 1728691))) (node (node (lf 3288473615) (lf 1089648) (lf 7969876246530466807864) (lf 3288473615)) (node (lf 12550840499) (lf 7895990184446622285868) (lf 12550840499) (lf 12550840499)) (node (lf 1008925627905540248) (lf 8053751884) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358953151) (lf 936852085981970444) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10268893333) (lf 138547391594608) (lf 1153040265150922822) (lf 10268893333)) (node (lf 4228341791) (lf 11677859886) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280612) (lf 139646433362004) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 8117423154432903200782) (lf 3309863) (lf 3309863))) (node (node (lf 6641602578041397330052) (lf 117653516156956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 9371873829932193398836) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 1022424877485293588) (lf 1958115) (lf 1958115)) (node (lf 3391845) (lf 140747421237268) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1646737) (lf 783720902088310828) (lf 828759094768107568) (lf 1646737)) (node (lf 8707655931444491223180) (lf 10604118046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 138553901154406) (lf 14430134419) (lf 14430134419)) (node (lf 138554908639412) (lf 140751448006736) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1543675923) (lf 102263507779642) (lf 140749837156408) (lf 1543675923)) (node (lf 101716973625493) (lf 11543642156) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718556749) (lf 126451354222668) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227907) (lf 8117504218126684389388) (lf 3227907) (lf 3227907))) (node (node (lf 6241361941) (lf 1134993975837704220) (lf 140751984640088) (lf 6241361941)) (node (lf 516153) (lf 1135002771931103278) (lf 516153) (lf 516153)) (node (lf 1892455) (lf 123153356292192) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 140747018584078) (lf 3440955) (lf 3440955))) (node (node (lf 1035923583082487942) (lf 7516880924) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663051) (lf 9371972909123995729972) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 1022413883442593828) (lf 8389500973) (lf 8389500973)) (node (lf 3441009) (lf 855787293360242710) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 140747555454998) (lf 1204359)) (node (lf 12416589993) (lf 1135032458745249820) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784587) (lf 15033172044) (lf 52232238784587) (lf 52232238784587)) (node (lf 17114718415) (lf 855780694478536752) (lf 17114718415) (lf 17114718415))) (node (node (lf 42334217805837) (lf 95666437783598) (lf 1153029268558086192) (lf 42334217805837)) (node (lf 131403519221903) (lf 1008893184392724510) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511405016791359471638) (lf 927843785336537146) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007675) (lf 6789068428839538032652) (lf 1007675) (lf 1007675))) (node (node (lf 810731505810817156) (lf 123154228576340) (lf 140753059151976) (lf 810731505810817156)) (node (lf 101716906541208) (lf 9371909854331165917228) (lf 101716906541208) (lf 101716906541208)) (node (lf 1843297) (lf 9371954909019137376334) (lf 1843297) (lf 1843297)) (node (lf 3424531) (lf 7969669057857863204878) (lf 3424531) (lf 3424531))) (node (node (lf 794655) (lf 12080021532) (lf 794655) (lf 794655)) (node (lf 97926681115943860034904068) (lf 1135002771931398190) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642341) (lf 1022408384273760268) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490125) (lf 7010591491709087449108) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1351813) (lf 1105948) (lf 7674701308757696561188) (lf 1351813)) (node (lf 11745452171) (lf 8264916051025648255006) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 14362001492) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 124807321976894) (lf 811059) (lf 811059))) (node (node (lf 96216999387275) (lf 98964972896308) (lf 855787295641944120) (lf 96216999387275)) (node (lf 91882494582086001678942224) (lf 9298185920734395400222) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 102262635364410) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153060609204256988) (lf 846773496364531724) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 963857191810515078) (lf 117656804851798) (lf 8560181070686570725444) (lf 963857191810515078)) (node (lf 103916399665325) (lf 8264952088618760306734) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589652176) (lf 1144031961552699476) (lf 140752589652176) (lf 140752589652176)) (node (lf 3211553) (lf 8560081961807954444302) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 917532) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 7600896326860307644468) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 1022425976594284558) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 1153025968144105492) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598057) (lf 86870478913566) (lf 891803991993270310) (lf 598057)) (node (lf 103915460059277) (lf 98966650126366) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553901350691461298454544) (lf 126458870415456) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121131109) (lf 1044959921273897028) (lf 8121131109) (lf 8121131109))) (node (node (lf 5435957261) (lf 16912449541) (lf 8117459206319666413624) (lf 5435957261)) (node (lf 837768498751226002) (lf 9297942734051098345516) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123159866572952) (lf 1135024762163740748) (lf 123159866572952) (lf 123159866572952)) (node (lf 140754603131070) (lf 1044938477039058956) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 14563877013) (lf 139647037456504) (lf 1153049061244076102) (lf 14563877013)) (node (lf 8523341855) (lf 837765193303277614) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132901) (lf 1026938370301657174) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457325) (lf 882783598598979598) (lf 3457325) (lf 3457325))) (node (node (lf 8412526040113757855876) (lf 8053686300) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 98964100251700) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 1022438071625023508) (lf 1859755) (lf 1859755)) (node (lf 3539301) (lf 6789194535126662774806) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7379454317793767374980) (lf 94566926090284) (lf 882808892869345328) (lf 7379454317793767374980)) (node (lf 1433647) (lf 837756397210255390) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 17046683760) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 140752723837016) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 8926167116) (lf 140750240579646) (lf 12013707411)) (node (lf 134702859460757) (lf 837764093791649836) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980386013) (lf 138546787516492) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 1153040261258608652) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 94563100622876) (lf 140753058463838) (lf 1302559)) (node (lf 1597507) (lf 8486430111093989425198) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 1035953266674679908) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3350935) (lf 7674521155976508391444) (lf 3350935) (lf 3350935))) (node (node (lf 3288670247) (lf 1008923970718318620) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 1144013269855240244) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 936838889090973732) (lf 16980484269) (lf 16980484269)) (node (lf 3539313) (lf 140750106050582) (lf 3539313) (lf 3539313)))))))
set_option maxRecDepth 524288 in
private def p30501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc0eb41df807e077a0edc03f03b5077601f81dc874701041d143a780820e9a1d2c04107490ea602083a8a32b1a6c8ca45718a9215c22bac5490ae9487e027921ea5533fac0c290ba8de71bcc00952a786f643e2048c0c70122024c2f14b9fa0d218948314b2d98fa0adc5ad4adf965a0adc15c8ade965b2e7c1598b2c87170f1c2a6838b0cb111de23a8477006120d6865837b21191e9634e861308621b4c41a87a4a35b10cc8d652a581260322951c05109614a862a785df03b609da94fc3f9089a10c293bc37b21ed359e34086831acd0ffe01483ff24ed4a7677281751f753f460b083189d573f440bb81791d553f467e881751e012ad655a8199033e285255acab5034625da94dd1830fa91a9634d86a4a53319942f791e88ebf1fec3af46a78d361a9a8c9c22d2325478e12c85e28d4b1a94366d1e30d991e8e3fd87a2a52f20a437f837ca44f1a6c91386a48943128432c47db83864a5a173c2d105cd1dbe17387db0ff61dba94bc66d0a8a17cc15982270aae09443ec88130eb94a563b387788ecb20b43b25293838637e2948c1fd1c2549f6030927d014d4a3e8d58780a34b13ac8d2528d8a024672945c7fb0fb54a26306857a8e0f202c38380608e8b1ebc0d4877f0e89498e22f926300c14996030926503894a1e33285ef0a8a0c240df85570d4a4a163ec881310454a0e14c81f2a503129c0cb527f8f7a1cb640c872c900720844018642a4e349c4398472390361c8a93ec7110e0949ee07b812aa4f3056c09b5277878e1122936d26d190949d61688bb8900b204c4028642a4e71cf438bc8190e2d49c64058740a4df0d6460a471190361c42936c36116b549ae388881b0e5d49a61c78488a4cf01840e392658e921c12931c70710161eaa3a5c80b0e954986075807ea30b46141be525f82c201fa92ec2050389488e30f83fd23ff1b8c415c64f09cd1aa62fb86a88fd7188491147e7845208bc0e247bb90261eea2e6c5cd0c4e47fc3f5477d8f0e1df23b9c7fb0fcd1b36415877306531a74366863d0651496e2e984e6a4b346ac40e525783c2495631482b1054d494e078846f24a301f4166524fa41e178a926c6810c1a1b2a925c0e9019149261d9857aa48f165c3145245843e0c8a921c09f072e105a384c70900c149061b386e0a47f161c2da523d8c0e1b2a3f7c7ef0b9948ee27f86c32473192427352378d121b6a91ac3b322b9207e23c80308df31be440f5233889e18aa918c23d0bc548be0628444a45b08f41b38621067a1f4632886e28da31a7436846fd8c261b4226cc6fd0fa11356081813e8593135403d84d8858b0b2403a82c4a4571a6c35452298fe618aa25bc1eb055d12c625b864f09611a8e34e86a3244f47c4912c69d0d021834366457f8a8e15fa5efc66717bd1ab633386aca4470d9c36e5221842e08442b7521f8a96153c0f947018e021fac2e6521d8d56173440e882d0fd5486e3cf87d30ec1486604b816f080200c290bc3430bfe09d290ac2b90c51484e2cb857ca4231f94418520f8a9a153c018520d8d06143c365520b904a1e763fd879ca41317b422783f9013e1052903c629240b207c41087f4a407460c3f952018bda47bc314876523ff20b43f951fd889611128fdc60723f31a7436651f78a9219c42fd856e9dd33efc0ba8ee8a3eb08f415551f38a9217f413751f1a3c620aa3f2c8130fc947be11382b5051d0c7618e85cca3db1f84380881d23d717a48f4c69b0d4947962eb85cf23c91b2e34e86caa3cf112c31351e58ce215ba8f1c82d10391d9e3fd8766a3c307c430e81f4a3bf013c0f8861d2375477603087710e131fc438451db87060f12186c03f042206cc0ed43038606192c18651d9809e084c14c81f0815300ec13380a8a3af1c8c40d873e81ff040407f8658a3ab0b5c19e51d38b0e0fa48e445898a9616242f151d1836607628e7c213042209d2137c2390bc500060078001090e0e62056c03b04de02b28e4c04f23914736027821500fd472e1b6862106e1046e07e815d023547260fa802f078d471e02883e900fd47162a586870cb1470e13591bca38303f417b811aa37f0ccc0b951bd807602a23a4c81b0e9146e602791b8a377084402781b303e946e60fa801900fd46de027821303ed1e3e40c878ea36b17ec33886c08f370fcc03f45bd8b7a1aac40e87010ee6200419485c90c8516f62de85c10c860ca440288130eed1bee07d812084ab13e41cb866b013e15142ac87d90df61d743cd82550b96105a8d9c07309ad46c63118448a35f059c0b58030a35b10041e251ab905a1dca235c7cd0a611196232807708d509562fc8254a3531a741b08615045a1b448cc832ca34f0b5c18551a5897a14c22b6c5490ad9468e2ea86c6a3431a741b1878584520cb237fc6ff0f091f368c187cca33f1aa42e08328a33b11cc8cdc3fd09cd465633485f70d491dd634e91950e0220748c787750df220bc36786d10c6216ec352518f865618dc8c75199905e465e4108774a32b1a743b9882b065618f43674255813e09528c9c2d1065146462268530a31f0cb42e086a4a31b0fbc2db47a78e2e20643d347ed8b9a20bc18ec8210fd90c6e18e80790635462e261867f2313198c1888696a30f0acc30a835d06fa1b348c2c781230720b441548358dfa20d28c0c47309cd16c60398079059916be2d7807d0b61) (ReplayFast.packedGroup 6 0xa429c9c07b0641463e1f1918ea7231f24418538f84c607629c6c15f02454e2e8f8922aa71347c435353878e461cba9c2c61b0bc54e0e07380b0a703044c174537f8cba1a9a2acc5f10ab14df6168832aa6f701cc165537982261232149c1e105254dde2fa922aa6eb17fc3605373837e155a9b8c61b0d160f042c6536f87ea16e2336c1c30cda155a9b6c63d0da54dae33386a6a6d319cc3605367846a09e29b2c23505554d8e33a8658a6c308d42f14b278bde17dc593535f8c420d9c3714559872e15629aec1d506154d6e19a8658a59719d496553598d5647c436753578d16196298ec61b26394d5633a856ca6a712fc244535182ae04da9a7c1d50add4d362ca858ea6971c2c40e534980fa01e426f5347816a185c94f53458bc209e29a1c15b02794d062ca856ea49f05c40b7833b249d4cfe039846ea67b0b5c183533b8d121b8a98dc5152635405680a81811ed94ce68d58784a66f09b42f153358bba4c8a999c1d5266317f42ba532f80e6137a996c3410d8d4cae31185e2a65311c4244532786660dc2992c23906794c8e16b8658a64317bc33286aaa63f08e48ea530f8cf64c3a98ec3c108814c6e1af86fca6330e1c1d153178d0e186436d53158bee47a2989d1f10d954c468cc86cea61f0d7c367530d8b2a0eac2c6530b8b2a4c2625d8692a60f47c48f45305836e075a981c7b7104d4c061c183c2a5ff47a492c832aa5fb186434383e707ea163211fc2170b7102fe11f80bf05554bee10b81f0a5f317ec33886bea5ef197c2aa52f5900e1a4c979c7b910194bc61878304a58b17ec96252ef811e031a976c6f9101d48761fc921ca5d713ec4df52e98cce311a973c10325cb056409b52e382c21372970c16109bd4b7e11185b2a5bb0bcc18d52db8cbe166434a52d9844616da96bc7050eae078a96ac2ab055a08ec0fa52d382ba047a968c23d06794b3e3c28af6a59b1664900c5f124014b2e0ea8304a327464c8bf52c9872e451a37ac6f50e314b1e096872d0ded4b16338856ca58719c42fd92c189fe1afa95fc08f24954af604780c8a577188491b52b98c421b8295bc555256b12243db87dca56713c4958c5f50d5529de53b8199137d4ab611692aca55f0ff427f84e6a55b1aac950d25906594a2630f9236a50f176436d521d8d3608b490e5283811e033a93ec21903bd49ee11085b2a4bb040c09b52498cc213143495201872e15528f7c22d065d470611085b6a37f03a406644438bb2110a8cfd0650af2455a8c9d0f70d2245da8c7c383078d461e30f86da8de71bcc37b482d897e1a4a410c03324f9206e34d92868b7b1a6c2de48198d36467a048c04b0121204e2a492a087ff00741ff4811856a4802405c69b231d202634e9186900f1a1492442558bf20952400c69f23251fee022927a8ff3151c94447f1809e4a0a3f3c0370fcd1e1634f87848fdf00dc92e46a98d361aa23f4c60b23dd12de11d84b68fc305748e047d7811246fa196c69f065915562a28554822b00d408a457b8a8e15ea0e3c037038d072601b81c8838b00dc0e2439b80720e6a1ccc03907310e7601c839c814b00cc05240a180660282051c0330145029e01980a6825b0114096412b808a04aa097c045025d04a60228128823300d408c40b7808602da05dc043017502e602180b8817b010c05e41e5808e07920f3c04703cd078e02381e2873f00e41cf41e9808e07a208bc035022d0ede02483b6876b01241da46cf8d3a1b3a2bec5470af91ce641087388f3320843cc47d390421f5a385c82d0e151ee641687e08f5b20b43dc478d8fe21e323aac7f10ea91c763f8871c8f271fc43d647918fe21e4a009c80b00251e2e405878a8ea7202c3a9473190161cc2392c80b0e491e1e40587908ec71e1c3b147b78fa61eda3cfc7d30f3d1cee3e9873a8fb31fec3f747cb8ff61fe207cc81301f11f2640988108edb204c3b647b390261eca3e1c8130fb11dfe3bf87ca8f831dfc3f447af8efe1f023cac77f0f5d1e263bf87948ed31f243b447578f921d5a3a6c7c90e991bd640d86f48eb3206c3c446f390321bca3a8c8190f851c7e40c87508c872024321470d900e190a385c8010c8508ce3ac823281f31c7c07c40618e1a0182382c70b00c11c0e38280608def1c0c03040138dee004a37ac6f500254aae1cb85f10cd6105c04c827b037e1562909c6050a8e484a37ec69d0df90cbe34f832e86571a7c19546ab8d361aaa369c69d0da5155e2a285568ab315142ac51ad80a246b2952c04b254949e60269278a497012c92552418c4249028efc21123bd478602791e0815303b405452218a9248828edc05123b5485e11c921689ab013426a520d8c2648328e8c21123a1046e01e811aa3a7085c8e940ad81de02b28e1c089238507c602781f083e7013c0f941f5809e07d20fcc04f03f10f1e02883c6879701441e543c580a20f121e1c05107850f2602883c883ef013c0fb41d9807e0762057c03b015d02ae01d80aa837b153c0de438d8a9a0e32090c03d0241047601e811c8197012c06540cf8096033a2c9c54b0b251bee01e86fa8273013409c413b809a04ea09fc04d027d04f6026813c819b012c06640c78096031a064c04b019102c601d80b0823f00f408f4137809a04da091c03d024515be2a4856e8ae715242b945918a9616422c7c54b0b1d16362a5858c83af)) (q (ReplayFast.packedGroup 6 0x1f4e3e987f4a4ef4ebc41852678b3e155c8e4d17f0d29467e2cf8554a2ff1f4c4075157a5164dca87bd18323f11ffe3b187fea1df13d491550678f9618a2832c4730cb1418e2fe934ea093480c313504789da1ab223bc46508de03ac2244131805600940988476820b041c0828658a033021c07380aa955b1874153482182b6129c09c4769890a03dc08c474581c61d1422e471382b2085418f45838066037c37b445b8b0612941e340a782ea029a223c175022d110e33a8574857f110c22342998c321b8a0f2c7050ed20afa0d2c35d06aa305a052c713034a01ec03e80a521760c8493b41a78a5e45da052c1a500fa01ec03b8713033e029416582cd0c42264c19086e121ee0a64833820114de29e422d84c307e245da0d2c713014a4c5c28f81a522de14bc8bb882109ba45fca06807900e6058485d82cb059a43dc310820f0dc20a6422d41a58e26147c0d294132175069638981a7034a029498b82b705760ae493b92d9223a45fc18d82e105e6412401b81e520ce08548e481f522ba06ac02483d5274a1fba0f2c047035a1fbc93381e50e8d2086a0485b68e27029438988210a52149c80c837b0a3e2ab423750198a3e4ffc9719164955b147c03a807309ba0c8487748218e2601ec03e940100fa01ec38983f106420dec8774713814a208428184530a161c4c80c899314dd1c4e410841b014a4c5c28f83c90e2611b407880eb214a10ac7a047139042114c20d80a50a3e42ac8a981a3034e149c2158f6b01d2419406582cb058a4fe404081fb0442086410982471df602848b8904520c6411c3894821814a147c4108457155a40648ab90ab0a4e45949bd84dca2af147ca09940ea03301dc03e82cb2156149c1f890b2955b208422b80a51326505403d813d28220fc41f983e5155a149c8594aad8c421b844c993170532149c8bc901922ae067c8cf8aaca823067c293941122c950564108457014a147ca0794130a4e0b248b2541381e211baa07c51f2156149c23791b321652086052851f1042067c294852727f2504ca0a84dd00e6503c03985b104ce11bc8875415a1664594076846ea82718843708993262e5044859916505320fcc1f28a8b233e45e2a08c99300f604f431083f107ce42ac8a9901320ca126c2238a94a7f34fe4a08807700fa0fc416590aaa823137403c80730596503e23790aaa7f342cc9fc9164a81301e426e4aad89362ab29fcc0ed059601f42374821834e20849fc537b80f24dea9fbc1290022078a410c8210a3e067c0d185290a4e4fdc9e38f6b27e23dba9fbcefb1dfe4fc607891b787e211ba410c51f20ca0b144108db50a523b8477d826904b24fc421a861f0bc520860d18820a08f1d2c3a981ad27ed20860749065059601f405293170a3e06942948527208e2082832c621053a1b82410d1c108da0f248b2917122a6137402483d502c216c48748247041e2082823c03301d24c5c30f86e1053a46dc16282cb048e01f403c81fb0442086405384dd208e1c4c8329179035a1d2c02381c70b421c1a9fcc0a50a3e149c16490b2973f0fa41e449938c420dac37040a5814a0ae415e82bb056e4aec98b93f9132606940d193ff042a088c10d8b9f281250368b7940b8c4a45faa04c0470a5245c482281ad1332499e01b859d0b2e499aa03c71f03c550161fa85b693274fe405282b725764a240d193ff280a264c8b754058a52149c8b2940382c20c82a00c32127fd264e2298992a7ff0dec874852924ed4ff623984aea7f701f403a846ca7f3147c9448464a1df149c87740a5a512147c23292bb25124c5c0525279820649e29fbc1c70b2e079a9fac0fb0239481e2f49206814b0294387d0bb0a5242aa052c1a7034606940cf82c5048e0294165807d00f207ec11082190426116c2949171208a418c01b8047221e099c3878efb019600a404083c50142454c38993f387aa1c1a22dc247034e068c0d2916f20ce115c22d8047104244741338f06814b01dc03980ed01d21c3c8b78f071eee114c22b8083014a02e2387c4910a52149c77d8f6b22ca020c05087130e1e1cc438b80b90856454c1e284a7005a404c3fd811d1f994fc6078846d27df01f416553ed8bd24fae33491e8a7d317fc33986c6a7cf088c9b753e5829e03dc24c812ca7c710e406541e58e3e07929f0c3c308c613729efc1b703b54f7629984d6a7b7087401580ff06024f662b181daa7af08440f853d588720f22394c53309bd1c5602e805900be07143a687290e2a4f4e08a800b01414f46253813aa79f03f408e45658aca0e92052d3c501494f3638e87c6a797022405553c98d1612ca9e3c0830172028c9e2c7110e314e1e08a9387025502ee04180baa78715841d253c1810e039c0644329a30646ac19453bf8d3e18e43ec877910660ca231cc6390c7e4ef68fc93bba3320cba9dcc0ef01554ede10c81daa40f481c35553b5843607629d9c66709da1a9a9d8c3dd0a5e038c93153af8f921a52885d1130a52442a9d6c5bb23f11c2e385880ca75718f419753a982ba0bd41914f8d806a00e401b8f8ca74f05741854e119cca38442bc8e7ca74b1d3438253a380f601f4190539780ea4e5a9d0c47309654e7e0ac8320a73b17dc33391e8a7374e6c600866f1ab54e6e330866317c14e663bf873688ef11dc25952118d02489490887f8a72f01cc1905395845a) (ReplayFast.packedGroup 6 0x177480c84449b9f373c73685271cdd373e29785291cf53736399812a9b5f152c6f18ddb1b9e37343128dd91b5b108c2bc8d229b47283c7434d9b80ea01cc1914d6380f601f41914d5d8a92152c6ae8d650b3e358a6b9c5e72091283e2a4854b141d341e21184931a0d204e40986470bfe38a49604d4f8a92152c6a98d479a8e165c6a74bfd825649fc2654beb81fa0482507d1d9289625162cd859f143124ae2cb8bfc91770c444e04813868a0c6c40948b98a92153c79948139256204c45c8a0f128a0d142a588bb0d6e38f49c68d7317d60c446d181751ba135ce2a48d72941f15242a58a0f0b32283245dcd9b117605e46d686911b4522ee71c86911cf122e64a29443102624ac1a285ff1b6636bca2a8e3b06223a1c45d88b9134a516635b894ea8ab087c9d483231bc601ec0b081751cfa50cc72f848513e136be2ef85490a9e09dc7998dde928b510c409892b068a099c18d89449aeb35cc6ba8d709ae716642cd8d728ed746ac3b549458a963c4c6ef86b71b5e25142cc8d758b3e35d24a2c54917d228344a2831102ee24bc6e849a9935216644d35449828a04aaa23c78d0e65204e1a2944728920fc42ff8812a8a30dec7104813902611baa24c92b28aa510ca24945128af1adc7435455925615242a594490b5e39f2a29c159289d34d62a4854b1a6e166469a54518a563a02a27c64d0ca612caa26ce871c7b39fc3488e3ca88f24aca23854b0a9216bca248e86a88f24ac35b9443288e5126a2481a3289715242a58a230b32286aa24c5490a96166c2cf81a31431511e740852d1ce151162a5854f03e9510e2a4854b0b5d510610e8276a56f17c41cb92b6a87f39842428e7ea86715242a683a4902701ac03a80ef01e2204a9e8c5490a964b7c93d8f12925724ac35b923f0a92152c2d791d91d0d48fe0d18c62925f00f449751d98a92152c512ca1d1456165c51251d38a92152c4fac9f713ea165c4f94d518a92152c6a58d570b2e3542831c82f1ee7465c1954e298d6e24aa6efce3b06f638aa6d7ce3906f638a26cdcd9b1b5e05d49c68dde9b3705e40bb938d1b353dbe507859714213d66077846e9e9b058403f821f043609da795c16b1e553cce10d81da9e57059c9074f139c7a0dec7164df19cce39ec24c8df09b8f0654224494f9d0205dc0bc8de31b6624be07e8089241d24ae2ee865309cd248e417919726f9230e1fa9432916f19c436347138c0e19ec8fc45618cea418a266c3e91eb1001602280051e4d0ee62e785d505550c061e98381090a0edc26687910f7d041e0dc82de80ab17f42b6405382b64f42004c15b094e371a002c10700923d9c49184a71ede0ee41808f13000a3d841c189430cea15844618f78800b0c0478980491ece248c2538f6f1eee124408380471e66121400288b70a4e24ac2a8830d1e560b8c3898f4c800b12142488009000a014c02a82e10ce6046449787270e561e343d78399099613c428f85011ee50c061dc80491ece248c2538f6f020e011c79986fb06020bec33a8f2b1e9a250c7b0894f1ef23d6610b923e929f1a442a9894e92870e0c1d243b980923d9c49184a71ede3ddc2488107008e3ccc1dc83e907ca0f8c8dd8f791ed63d8479585250aa624ac2428f130df619d42a0894292570024029805509960e743c687be9247011c79980491ece474c7bc8f591ede248c03d807d07c604ec7b080fb1e261214495869106423d32491cf591ede01247b380471e66474c7bc89230276055c0ac8f131e9a1a4449584851ec20e0c1d14923820e00b407d8f13118619d41d28f61090a24ac49186910aa63d3417c8f2a9187041c0238f330e263d34348892b118612141718f611e5615ae2b583a49eb301247b3815b1b8f0f9c26d4107808e3ccc0248f671b8e041c0ad84a707ce04ec01681050b160f1a49bc58b03e912ae1fe8444820f01247b38dc723b212ac49b80491ece371c8ec80471e66162c08284ab020e04ec7a6837b1eb23d040f7937a895712ac2568658a3b3011c799943f03723d649cf8f4c9eb30dec1bb8f4123b23d62a1fc213042a463e7a0837b1e99041e0ac871302760b6c0838658926f3dbc0238f3300923d9c8c78f612376474c79585731ef2154c4918937097e253aa1ec21503e950ee0d981d6a8730a34827433d85ba090419e52fb8b264bec2c654378aea08742b6543582da04da8cfc65f233d207e2f08241103e139a2aac3970aa9077e10d81dea867056c26f48078a8e201aa18c6f1251150be98a9205242950b6355942ba5da1a4aa14c57b0d260eac25d84aea5eb18242a3859b25e9509e3dc881ca84b20943e58626a84701cc09b5307a60e47e2a10c3c10d1612baa0fc5fd04f1507698386caa837167c349541990621f24349541787fa11028bfd17f0d25505634992f30af5504e8fc85c7065d11fe3b687c9100a0ba423f8696a8231a54a07c7c90fed503615c8250a8130c4417354018d16163290ac5ed24291f7634884888aab1554207879f0fb94ffe1f783a8a7f3181c1ac93bea51f4a3c1be53af85720df29d2c229065d4dce2ca82b10c514126303867b0b3e41248fc52f1906620c494587c90aae1a540df92f0901717a43039373245613ec5b091e90c620d648fc882f232e202a833d06710654dce2f4922b09f606640b68a4ea69f0b5c8d3830502ba047296cc5e92455))) (q (q (ReplayFast.packedGroup 6 0x41fc1cc8f9100b60b840ed855106010e6607f906b041e422c10390270402413c0fd802b1c320e62080c0ff20d6083c8458207204e080482781fb005638640808399876e4f6a080c0ff20d6080482781fb005604040fa4301890a0e049f294470739040607f906b040e409c107908b0402413c01581fb020216149ec8e1905f7042449b410181fe41ac107908b03f60b6c18386750b7103fe0818fe103f600b407f908106360b8416d830102023e4417d830b0aca41fca56805b8702017c02d83990ed212142a887270f1a0e7217dc1011f220c0418d82e101fe42040818fe103f600b433a94a720fe0e64a56410186020c6c16d81fb0056386408082fb28f6196482783b78b0a07d21ccc49900be016c3b484850e421c9c395878f0f1a1ebc1cc84ca860300ac07f83b703f6422c101904f03ea1a2c2bb831b0206082481382f71f2242047f094ab20fe0c04a56d40321090c0602d8499060212142d58d38a95707ec19094a9805a133603d83a2876f07ec8458203209e07d48f0858c85f3161c0fa40ff83f600ac70c83b7210a0be407f8f9106360b8416d830b099a422c101904f03ea162c49bc10b0cb113360818fe100be016c07a802d0aca41fc24287690e421cac39687af099a51240cf84ca899b040c7f0831f892e422207fc1fb005638640ae80ff063e51ec49b904e85f30c6c32486451c320be433a902703fa082482784cd21150ede0fd94028733017c0fd8381076a0edc1cc8577089a16d41f99082a94f0fbc1d254a587d20f1aa51c1d700aa076aa50c16107ea136aa4fc0c91e695276204949b81563afaa4cc181292f040c7f05495890a0e8c83f549387060f8c1d1549182960614a41548f8d12519aa46c3d10769522e041948981a602e2a43c3e7078552160c090191e69520e07b945aa903040c09d547f80ea0c8441a48758a724232439c87510e601fa370c61f0dc151f61118322a8f708040fe906b05ee409aa3cc0fd28b94fce02493f2a8ef005c00f807e836f06dc16f547581fe047217cc2f905da196269ac7111a6951ce20680a285df0fcc29b846e823f047c17782fb0cb151c60c29448a8df186c2c752d385ea4b4a046c2f50235022e045808d0bc551b62138189017115961f78564a8770a3405b4211842250ea6ddc0351b7551ae0ca92ee886b10d421d85e2a8d30fc429c846ea8cf187c371546586aa2002a31c36b03e1518632e91e8a7d30d6411483289b8f0d149f4443d8c3e371c370429f887a10fc2f14297852e0a7c2f1545f80ee02aa12bc4990255093e12785c104ad51760af811ca36701dc8d941c983fa06b40e4545b82ee475e0d491d7022d1e6e078879aa8ab0fcc234545385f6046aa25cec906ee3b529fac27504f603b405540a781b6029a9e9ce7d0a4e3a0a7b7c08f241d28367b78a0ca74f177c9d34de99bd238ba6e1c0d51b854e9e13d92c104f1474e24291d29a87166c6a15291828603dc0944d4f87e2137a67bc54b19ee353c1cb8cfd1c87165c67c4cf78b3e166467b83971a992fd62a4854b17e22fd42cd8bf29b93372472f83d71ce137466e892911c0537760a9814b1bb936ee3848727022d204e0738087018d12d640985df0bfe12d46dd827b043209e26ddc4b50ee301d49e544b5896a1dc403193cb00ca007c2ff86471026177c32a85490a9e09ec8ec81da8ee315242ff8647102612d42ef86550a9e390c3b8807301da4f4a3b8c5ff10264e9c2ef93b700fe4f2c0a085ff102612d42a685490c8e4e9c1d294430bbe4edc32a854f04f6076c170830701fa057c907808f1c5e39347208da51c9236ec1f0820f0072036c34880430e121dc418b53b7807e00ec13d53a7a88612d42ff86471026177c32a85490a9e01a403b807b00fa390c9d393b727a709ec0ed93cf060d4ede131892f0caa191c18289a99c9a38bc6f489a8a74f4f2c9e78e4a9c87177c32a85490a9e191c13c8275125e390a6efca0f1bbd4e4e717837b1c314b062a4854f276d49960af84dea3b3047418351cf9bea12e27a6c3ed0749390e18381da9beb055c9fa4bfb86d61b8a495c92b17f537a66e982e31bf112d625a8d078a96152411193930b6926ae2428d06935315242a589a91355376618d93a70641374610482031be9372e01c80371bf937261ef83db1cad36b60d692649ac303bc9e54d5f82ba4f3a6aec0db01c636aa69ac72327a512d62ff88130bbe37446d68275043e12d40ae8320896b19542a4854d0c8e0c2c6b1832302c205641d2864d0ca612d42a48d351bb2378c6e48dd71bba372c24c85531aba35842cd8d5e9a6b194c32684b51c9a390c6f48e411c9212642428d351a7536b66e885ff0c8e204c36086c70bae177445c82f71b5a14dc7a680ef08ca02ac04384489b5b22e417b88131b5a098c7a6ce4b141e3932725cda502ea374a6d6c21b1ba2204c2a5854f03ea175c2ee84411c8a38242a58e4d1c32392c72186251b5938f600e8063015536be2eb85dd088236bc6f04dd18bfe191c40986c10d8e177c71e8dd11e9a09d4824c2f711713d362ff88130c8e1b1c3608e3d1ba23cce0ae8e7b843e0c8271ec0510bbe152c2a6853707ca0f1c7ac827b04f200fc10d80f11e9a514c03f4dd18a9615346e893a3078938e68e781f49ba3204c6e88e4d141e374c0ba8da51c5303b49e54dd18bfe204c2ef82790bae) (ReplayFast.packedGroup 6 0x182c14845658a8e1814380445b8c921b1a21ac5fb116d10ce8ea867323450ede014802d02e50e7e34284bf25e90e7632e941c87370e6c4f884f713b10e6e27e84fb19a50e667b69163084a455218fc1c3204d0bbe38487bf099d017e1d19493070a110202dd49700b6017c03e849100f20bbc26d908486030f0ca3783c685df0c7c02d41e98106034c051419d87025232080c4232919016e022805b01ea00b40a2810b021203f47c880350202420c071819d0e121ccc0f4410181fa3e440a280f5004a0e7418094490e5e1c8c08b810105de41fa080c05f00f201f408042ef80be01f41cd425d80720f5c384419d879a0f7c1e8908b210238641eb83dd20fe42149e1845b0cb1017e07e810300bd02b61f284390785017e02f908b015a42141f083991f22016c07a8fe1008a0974177907f090a36ec18f81170e561ebc390872d07c21fec0ce84ca85df09747f0805f211602b484283991f2203d418f82ef022e1c84396839d0ff50bbe1f082ef063e011401a805b01ea0fac84180e3258d0bbe016949484bb3f8412e9089015a42141cc80f5092e04b212ec04500be422c056908507c20e647c8803500b60094399870901c60c0484140ad8732017c8458f91006a016c07a80ad2106038c1ef825d020605d47f08ebf008a52141cf425d80be422c056908307be0e647c89497006a016c84480e30a5201140c281db8e121d0c0d440ad815a42041f3805f004a007c00b802d03b603ac21c807f07860f140658161094a1874835858f05460ddc83e41db9f2202b484083e70732017c845801f002e3cd40ed807f10ea3cd406a80431f220584835815b1fc20424085802d2112009418083e7006a016c07a8e190592124425294710cb21cbc39987230e1204541ed82e320fe15ac81341db81aa5264012830107ce03d401681db0a3e14cc8eb90870746121c83f41db83b63f840778ebf010601cc06a9499005a4224012830107ce03d412e841b07861244177947084bb02e438d8731236612443fd41db80e60f9c01684a727c102b6a4b80251f22076c841830107e20e6407a801f002e00ac70c839d076e034406d80d500fe3afc0948f3502c21cbc8358723022a0b841719027015a075c12e843507e211a21dbc39d1f22017c84583d500920e6401a805b01ea0e7e37b872d02510c060ba93b91d7d076e180807b00e6076c83f839b805a0e8a0edcf91006a012402f908b07aa016c1cc80e30e061d6401281da86033e4401a804900be422c1ea805b0732038c3818759004a0c04a3b83ed20fe076e1c0949d0736012402d805f21160f541cc8f91006a038c384872701ea009401585510aa6409c0ed82e1022a05d4a4d43018092016c02f908b07aa0e647c8803501c61bdc39693f30e8201dc26f81031fc20e7c0cc83010ff50e7e28f81a9073b061484443999f22050ca4b42ef8e5a1cf40d4827d8a3e137a07fc3f30bfa16e202fcf9100be03fc07a81031fc2050c08b87210e5a050c1db40ff9f2200b407f9085090a41fc139c3ef074503fe02f80ff204e3e44a4b814301ea09cc08a82e105c641ac0b0947c84e7159439041e9a8e2422202fcf9103d2044401a805b01ea0094016817502ee3afc843810304fa3f84022805f290a525484283a320fe4ee484183d70e121ccca24849129420b2429a883483d303fc8138f91004a07a40818fe102ea05dc75f908704e6421413e82ef07ba4ee484142ef8286011401a805b01ea1c24393811905c20b8c18d906a84fb03449e54273828603d413983b702c21cbc835872305c60462139d47709be14d4a3f425784e6175413e41e9a92e017e1fa9085029e0fbc83f83e921020e041f99083079a01dc07a80250932017c3c7872d291a095c20d8425073103fe07f94968203121424390850e52421a07fcf9100b603d4012802d0286040484083e901fe41fc17783d7210642242c183b70e6a1d5c1ce8f3508720f1406585770b0e09fc0f4904e873b050c1ec908501ea00b41eb908321120fa42c183b70e5e116c012802b1c320e7c75f80ad073a10cc21b85e304ba042c08481d726c607621cec017238e0fa4016839c873f020c1cf4583830a0f5c8418059028603ac0778f351d7e05d4041839f0e7e1c6439781a90172140ca38439f82ea0164388872301460e4c22342ef820242047c88143008a00d402d82ef073e034437b85658e5a0eda1cfc143008a00d402d8017005a471c1db8733073e1c221dbc0f521120614094439f87d2038c06a90831e6a10e41cec3c309a611b2177c101210203fc83f8f91005642141ce83b703ae15942af8551090a050c022803500b60094177839f0eb21c0c0558ebf04f2037c069823521064f8c79a42ef804a02ac75f840d0812421c84182ef211915962428143008a00d402d80f501a21bdc6dd872d02ea3afca428128876f0e747c880ff20fe050c022803500b6009417081d50ed21c9c38480d1237a036c75f439d81fe41fc7c8814301ea00ac0ed82e10ed21c84396831f02590e660bf949e820304041e780ff20fd04067c88143006a03fc83f81010603126c84441018702011402d80f5025a1ccc3c88709076a034420d80e328aa420a07fc02d0ac9017e0a1804500b600941f990830b06517c75f405b805607ec02f81031fc203fc8358207041e409c845810107d20fd41f79081210a)) (q (ReplayFast.packedGroup 6 0x3ef48338f9ea98717b45108a33135a167c336518d8c1618a223cc479231a1ba2a5fc1cf006152f61c283a286cb0d94a42447988f20d04374479580c21e5422e546d89f2027c76244798b0a05b423c8350a53b524c2b9525b935a0c445194ea3a53a05dc0bc8ea2974319fc25f869688f30ccc18d90dd174208f435b85fb0ce211e25d0c373058a41b4570cba115c22cba86ed4cd190516162c290dd0dca531a86ec585190a0d4c86e92d10c96195c27f925b0d8d495e02883bf0061484e03e84daa1bb05b4a6545858b0a4374a3694bd067e08e40b694c30c420d4c6408c7d18de19842f3859f05321b8c63b86790c0a52ec40a87730f96495c90954978b36525aa5ed4bd297d52b68e882a7055e0864a5654bf82da530aa36d0dd19091ee63dc87f2a1470a9c152862325793cfe79f842b21454e6e16680f10a7543ae2d890eb09b5479611082cc97430ae41598ba0a0e70ddc83950dd8dca0d049cd83430d6e1ad4358835302da532c63f8c83047a533419a817102de239486e94771906532c1a991e528da17741fe84e50cb2492c346804f03de00c2a36d46d09cd479662d867f2996188c30e91e518f14376239919d09ce17642ee924b0cb2078434592f318f13fc68768ff1093643726c1c59b1b0543ae03b9250a1b343ac7d2848521b141ce1bc90728b0b1614a5f54cd86222eeaa64c04d0096065aa53d4930ada0fa4a1b458582da1612a4fc0f105992b8615b8ae0a3cb18142cd84bf073e1a4ca538b148b0b16148c6c4ff0869161637285fb0ce20d4c35b83410686532c11e847988f2193c9578171231a5334925807700fa161416680c925a9463632785d909cd11e611e8343068217ec338854908f201dc03e949f059a009c16e865909ca178c311861d01920a948ef918d23c911e611e8343068217ec3388549299a187419a865908f25322a66c5490bc60ff4201840124960e8c1088574a4970a9c92582ae8b0b08442c2856ea99729f41ad8b5ca9930e8ca1bd4370b6e15b2a4fd49f00fa0fbc0eb856ea97f52fca63c16d0dd248b4a6154bf86a61ba40b694bf2442530aa62c4bf21d54bce33e86050b3615f49798694a97f05b4a5f94c394f60d6c5ad54c18bda094aa5fc6e9297b0d4c57d8c7d05720a649af8c770cf21a24a5a54bb8d2a52e61888bb8a44308e42fe82990c424d7c32294b7054e46ec910856f231b46342ba54b78bfa09842b7857507de4702a5ac60519022bec62c86610b3617b425f8629281f503c34954b386420c22a58c1d323760a9ca57c2af295b03a416654ab98fa320463b8c59073f19841cf54a7a81e4852a4fc575286e075aa4ec67b0d0634ea917c623245d526e7709499811202baa4bd215292b1c043f951d98b3e179c945875f0f96467c12984090c5d455e2cf865f0bce350c38982b11066455c13a51a785ae476407e91a7276a0c1a8ecc2d7269e076403c821b23b15246603835918994dce30e82a726e6163aa42c23d23a9520e15b8d42827303ec09c547f8b3e1c6297fd299103a46ac8c186650bde4bfc196863d0b8e47e2a3ec5ef0cca155a38cc60b0e3151ee2018030a8ef11e420084e6a8df00fc037803d00da0c8418152fb8062014497d546d8ca6178aa2fc5e70b3e4a2c3e5919f080e189aa2dc59f24ef49dc38954558cbe19946ac50679ac6088c2dc4d438c0e179c389859f20cd1dae0e18d430ed64f629e1c81d0b8e4f0a923c2b7248d48ee27f86c50ba648eaa08d4110c5108de013823727e94e969c8871290034fac92c88009a870b449d249378b3e350a3f6c69d0fd9207e0a5893682bb0514a41411f82ba047a121c243103d4ec60a993b0871701441c5504f80e64f3a1e9c3d3209d1cd633387348e5317a439447198bd21c621cec67b07394d462919490826301b4098463981f64d422e1c5c30c7120463058810a5f7186497d545381b251b2223c14b088d4f1e06993c6a5b719f496d53478a164d1a131c0ed04c54ca60ad932888670d0421942f9842e0be2a23c3ed07454e9e344935ea33f179c8cf538f8ba24e9a403c60f100d02ee06980ba964f08649c749438bd22c9a3fdc1430ff51fe634087f88fe3084c3f847e1807a1f82002c04300090f8e1f1894285331a1c14c53338cea4cca980c3e3260146b61f291aca3bf06cc8ef51db87c6476a8e8c03f23a1502631180c5055d4bee34392fa8fdb151c3f69224a7cb0adc9eb53e3830206147a553e1856e4a5c9f647af85b61eba9edc1751f394f663319408a7af0d549479464a78746ac1975369868a4da22e0c5bb0b824ef29b1c3f509bd497e10f925e8b2318742c842638432098c1665355844216e2994c4a90275475e0ae91d6a5eb0f7407286f6a58f03bc05851d7a8a651d28e3c62325dd46ce0eb935503b1468e2e98444a2ab087c9bd8320a09f124c29284cea04f03b40584f6d81d24bba3d3c0d30106109c294946d0f4e11726ddc5db0bc2112249bc48728b50a8615085e2916f03ac065479b84421e6a43ac097012a178a3dfc17f02e51ebe16c80308f1b1cfc0d4476983664f5a3acc2d128ca1dac174474382de00c236ec62106d61b72048c29701d2024239ac4f726511cae1fc840e8e530ae498a8727a40a18aa38cc2b70c51161e2a6854b0ca61934257858387ca0f12156c7170e5a02e40058128854b0ab42ed82a48ad7) (ReplayFast.packedGroup 6 0x1caa979c62307fa178a96dc2d1270149d61cb919ea4b713e467a47638b3e1d8a880c025023941fe3118440905b19fc41647df80f216e23b1c5ed0aae1f7c3e187630fee09445ffc5c70c51238e3af825291bf51dc8d7476f8bda070c2cf8bff0aae18f43b748118bce167c31347d3889e189a3b2c6090b3e179c1cb844f0ebb467c1a4c7d30c4d016e148805b0692305c37487650d6e2bf44e2875d18551d86114878505721de43af817929811d7615c82290cc213e476d875d0eb61d843e491ab0f3e482461e919d18b619fc25f869706ee1e123b2cafd057208a427f8c2b0bda10d4638859f072e467c3ef87c30ec61fdca60862f081644649ff91008adf16c473d434985221ba41a494cd063615bc35b8bbb138a044c61584f917d63e922b7cbbb063627140898a6486930a4468086e885a707547a8802927e90a4602d86e520fe15bc1488c7d06920c6c6cb82d3058a2b7c8354291990231f460a829105a718841b582990dc619e43448c7715f60ae4a5a42918cc22b7c92d8b5b045a182c93a8c770c321a1c57d88e311be44ac3bc8783102a0cbc1be863d05a60c4c18a92db1022485434981e70fe6131c38f87650dee035414852db8b2a167c2c7858d165a31ba895c60b0ece1f2c3f4912b242949d62cd860515f6485479bcf370fe92cb63b48675253915be372856f19011a1634288048adf1b9463e805b0dca41fc2b78c150d3e365c93a8b2d0c4208d41b582990dc619e43448c770cc2151c302859b25e652ec0f08815101e0a9c3e58803056218a423885eb19bd2cb6372805b20fe15bc6cb8c1524b62d6c93a927c8adf1b942b78b2d190149563b387cb051e18a4895c1e126992cb63728b2d0c4208d41b582990dc61a248758c7d0cc244ac63b8c6f0c0a49541ba928f9e3230a2895c5af18de167c62c94ab097e30ec89580c50a72065c00482bea4ab18142cf85e725b64bcc40a81e10f96495293ec22d056e4a3c1974b2d8dca31f492d8b2d16b608b4305832d0ef21f2c61485eb1e3218a463792678b2a158292dc35516b5492e30c86870b1d48ce25f848aa1b308943ec4a6597d63e7223fc66108fd09be532826f21b1469e3439466870f0e1c7a850eb846a435e2a485fd26660e147a8507f8dca29ec37281991385419e11d903183de06f27d8c03f0076095a2b7c6e51829110e22283f70fb11016202862a84e7110c139856e9f47465c1964fa1870e09ca7a8d33304e615827a6c5eb0bce33ca79bd1970f093c6e33a935c9e330e5c1d24edb813e17e41294ecb9f6205d476d45859d7e05d47c841df8bf21f6202dc58503be1b9402d903106ce2cb2532d0d90906121c86b4a27958e0adc52d40cf873e289a02dc6e5019e016c1b38f8b1b2e0c6c5328beb245a0a6413392210b5e3b2a532c0cf00b60d9c7c586e51e990c0e1818ffd03123c6a181c18503023d42137cfa109023e8a132d3e31fea062478c405ba0621b64067833306722994a37805b22aa4dec9e78303060e07440e582650c8e0b2c13780632431016e19983690dca29ec02d8f3694cb40c419983690dca2fac6cb831b1f3a270c089819914c940c683f80ce9d973b2c8699067206141fe7c586e517d60c6c6cb8f9f1386044c5dc506782ea3e7a818ca2d1462166c5134f8b867e4c7a7a6c31b1b2e41b279bd089030a06247f08f35026e01cca354e1f8c1248ca70dc59b0c51365ea5c8c80819f1b940678d97245a2b7a6cbc6e51b2e0da44e1819914f5365e067922d019e262e162907c88530c4483540cf8dca05b406784290332262c15c8a2c88532b1c15c8a48819f10a40b7817102da1b941a88333066e365c29a90952122033c9af8689027e3f8c0c284971565033e84a8299019e523c26a8fe3030a29ea6cbc29905ae0b142d8862126be4f3c3228f4c958736546c285991b1911e62cf8d9088530cdc19986e502da05c4911847908522b7c310935f05561a2495e807700e603ac26d853a88f30b14310935f24961a2410990eb273510a61998299244605c40b683370dca425406786211b2d033e70f8e1b019e3cdc0c48ac714922b2c52d8a9b158610a423c4f4d9cf60c24a5894ac9b2f0aac84993831d8205e44e14479844e17b4305949683bf077c37484791a0313fc6e34bff8bce499a23cc4ff17d60d0c86e831b086a51dc23c4b2f811602aa594d3f5011209ea572c22105950e962f3859f074a467a23ccae5218d0e963e9862883bf077c3744385870a178a0efc4ff03bd09561c283a683bf161423c8c7f04aa077c2d883a505ae19cc0b7934f023a08641908306874b0e9457e4ae59f3a121c24190c11e9a43121d2d0dd0b6249141588123218e3e741be81770f064a2ca61425589fe077c5728673234e00bc01583a7269e06fc57e83a5145e361c12a8d00874b0ae41d2907f210e0474240815f21092b965f58ae5074a0ae45ff8a2f063643740898f9c874b421c7c88487090641fc84283ed28ee0e92572cb29165e2b94598898d0b3e044c1888fb520ce3e720efc6b70682077c2d8924502460ccca638d97144226b492d81c324fa40c26cbc5b10246491486e90cf02ee3e7a0efc33317d6531c9f38bff145e361c6cb811303860c447c581df1f3d4f9e5f582b921263e4c0bb8483144228cc92d90910b3e41b49f39096a98f2ca45978ae5166226342cf81130622)))) (q (q (q (ReplayFast.packedGroup 6 0xa3e33385e923d220943b387cb103a46ac41486ff051e4a2c4e084fb0f0a0c5c14c8b5915f231d431086e30cf21a2462b8c2708e216f41688bb721d60ba463643178cce17a48f4882510521bfc3b387cb051e2d641b58384851f17a411682b71002182c9ca8719051e0df4315804301aa080c46d8151062e0f7c8ee41a180b607240d086670bd247a441287cb10461f241c8835506a6199c2f491e910461f243b687b3064a1a8414c8b55137a188427d92db0dc62ecc32286510d12314c23884bf0de620b4245830f0b3e0434183830918d207541a643918c0a48820d8c69308fa467a0d0c05b0cce07242f491e9103a46ac41187c9104a1f2c3b98755034206c49ec8785159a28e41b587e905322bd20d8c6670bd247a440e91ab0f0a25ea0d0c6670bd247a441187c9104a1dcc0d08299072213ec9ec85770c4208d437186890cce17a48f4881d2356208c3e487b3104a1f2c3b9928b26fa0cac469864121ae52d40d88c6924ea308a2bbc57716a90e468f98621275d068636c81a106d608d433385e923d220748d5882525164df452f8a6921ae49d453941a18cce17a48f488230f9220748d5882523e64f643e5832d26fa0cac2e385cb166618f416a81a10c5216542cf856116a5068644b889305760af40d0837b07221a549338b528aef15dc302859b0cfa15ec522869307564bd29ecc4fb0cce17a495651f3a3e6263a3aac05b0cce07242f491e9103a46ac3aa8785033225ea3aac05b0392501c14c87550c424f623aac6670bd247a440e91ab27c6263c5aa84fb0ea9501e0bf83250db20db49ecc199275f08d433385e923d2208c3e4876d104a1dcc94583250d424ebc4de854b136249d44dd85fd21ae178c1a5899f08064f640df93f4a75f18142cd867d0af620b434983ab136e4bd625d9296a443166ca5583750c5106c61498047036147ce333912b8bd247a470dc81d23564f8a5e3c04f00a2164a5d7c5e104ed1d5633385e923d2208c3e486050b3652ac1bd92068627078c3aa873283631f242f4869b0a8e18142cd867d29560a4c4028693240e189c18983150362501c97a4b2d8c0a386a469cbaf11a62eca522cb55169e234e2cd882c839307244698c1091ab29141598a5691a707242bec16d14ed07260e48c1302da15f453c468f86ee424a2bec19913810e160cc8a7885d3165c90041c980b6072417442938c0a166c33e857c83930c442f4866703920e14a67882510461dcc3e587c905261fa49d74685839e419a149c7cb0ece17a415b860b0e3218ac2ca859b0896182c3428c0f0c3e12ac0598292870b17a41c2882528c10e16945868f18060e145d3468f8f961d9c2f482b70c1651fc38c862b0b2a166c2258bc70c320a4c05984ab0d0b300c2278c0488b34a2c93a41c98bd2199c3429461104a208c3b987cb0f92072422c87e905321a3c0cc89bc8fd318142cd867d0af64854349882d075612ec94b8aee88b30d9c1b494b1149507263e587670ebe0c5418983110bd20adc305947f0e3218ac2d4859b08b20a648f981c888b31f2c38c85950bd2182c15b862b04fe1d9c3af83530dae1b640e4912b0b1e16345798b2d15c5072615b85e911a623546118af508b2089c3f4870304a21d240e4468586220c3c2f49461104a208c94587670ee61f2c3e4868524423e2c14c8bb2a44317a436b86d906ce488415b860b28fe1c6431594b90b2a112c2c7858d05261da4a4980b30956534ca5d522186ce4884599927505ae0cfc9658b52a97730842278c32a9732ecc63482d7067e4b2a342c6670c0a166c33e857b0e321a4c41683ab09761a147c58baf252f1a249fe46858dae0d9c9fe8b4e85d3016c1748667298e52ac3428667298e52ac94b93af981e4ebc14c54b18332263a9d7cb4706d64c7e5338199135d4a5e60182b70cce17a427b929685d317a433382e928c2208c41487c90dfe1bcca5593af06a60a6498f8b55274e314a9d7d3af06fa0adca5d42e98bd2199ca30882310521f2437f94ab05d24884a58835306b6530a910cc2329722d22174c6670bd2518441187c929562094945927505d20d4c14c9221263f0d4c14c91f386b61a3e0b68a7485d317a4a308825251649d427b866710461f24a5588290dfe1db43d9879d29ae18f433c935f29621a3c34c84f7047217a43338b5516a618648f990d707fa2ccc5a582e9089e4c7a347c67926be18ec33385950d1e12241c792210c32163c3b494d4a9af52ac34a85952962488430c86870b1e16349af8769292653565a994d38bfa15c2910cb5518d2488491654d18c424ceaa67c6670d564c5427b8afea99b13dca65c4fb138d531e2f4880f0df25182a61c29902da2a2a910c36724414a5e94b86aaa9772b3457a94b98d0e4d7a5e3ccb70ac22f1aa5ac03500721232149c6190d0e0a642c78353052552c615b837ca957166c33e8694870b49d46068b470a923d4499985fd0c4208d41c24685981e0d4c14c42918a8e1a1202dc29100b6320aa4bc36f2125503e227872aa7ff0bec0b953e787fa48ba9f1c355045a0cb29cdc67d0af54b6e18892da8a3b1d4428e53818a8e183c3ec535d839a15c202dc29100b631fa8d6c68b23594d4e1118560905b19844164ba1a81e4852379c66117410e5623893528723179c2a2869f25161f648cf822f04620e541c886f2a69b18243e9531f890a) (ReplayFast.packedGroup 6 0x1dec5d9831b01360d1c0b68c1f013e06647698a630162044c03981231f5122163bd8bb30636026c1a886b71372307c04f84f929323b3a3bdc09b0ef60d0428088850d921bac44b82c913fe313c25f9175073613e467448978ef62214a03867b01360d042808661233a225c5838b23162217d491848978ef6026c1a085010cc2221433d919d280e3194a678c30910b026c3bd8341110a225c0b68a3e912f26e41648501183e2f3c4c1488581361dec1a0850102da221444b8ab6910b2214578489788e61a2499a9180910b026c3bd83410cc219146338c1f26be225a3bdc77b110a26e460588f315e1260e04f94bb29323bf2442d4b901360d3444286b715e226e41648c67183e313c4c9809f097e2d4477f82b3204e42ca442c09b069a307c4dc8c0b189e2bc416484f9097e45d404f809b0d6a0b246338c4f131612fc73c91291dfa1b64045477b81360d34a5c877b0d6e302c4428af1137223ce60f8c610452181c15c93e90eb63b6a442c9b915e2307c04f8c6724d20b145cb94991d8d1dee04d834d0ce652e48ce918128ee52640b3816b0ba622144c1877b11e6322c581827309f2027c65a83a7072e3baa3bdd49915e20d64248817f0452307c27c85f9013e0914780877b164b4e6428b498393960d644c1488581360d3433994b9230217740b5947708e6307c4dc8c0b1dca220c4428b250f5e539e34486589dcb13e4a4c849102fe027c7808ee50a334e6428c4ee5a9321dec4c58c668ef705fc772878503261dec759873b0ff605f24c1c9cb13062764a7389e6a7ff52d48e59236942b1a248c085dd08064ffa4ffc2c90a0228544ff839b16412ade55b8199142d53b69f4875aa9d71adc77f4a3f9306066451f54cf8c26533aa74c3110cf62022a73c2290bf20912866d073219953161648c4f179e5312a72c041007a09ba139d21d04e5526e3308c1f18ba0e5c2448c650f66208c95842f185e2196299cc3eb0881317e37886de8137026c0b694b8972f0ae45cb4bcf873633a427c8a1482af0c6c5d990ca8137302c57881570d92026c16494bb0dde445204ed2c70955026e0ab83590d9208a460f85f9048a124437790ff06de0dc413f817f223a065428b949b1ea61f1c04d809d0e3a02da538c473032612ca122c61307f24efa0abc15718ce0914605898b86a619841ab835514e22bc45a89269189e0a6425f8c5f17423182122cc0b15e2307ca7282c518c22d4415c8bcf0c16423470c8bb11e3231742fd8245189e0b2425f9084848b19cc239868913160db436c93390cb20b640b584e3048a178aa72d4e50592313c25f90fd06d652e2a72d26929714ce63638ad98ba646024c5cad91315055e60f933906a6055c63386f12969055e1648c65189e13dc0ab5339983e302c632866109ee4ac440e933915e1055e25f8501222104e60ab8138a9c70d74a6f50f586362ecc87a489798ca2d444dc809f112d43663ce928b0a8a17c486c92aaa6c31c4c94d927499cb03141524bcf86224d825b8cbcf19ca48cc5b84b21897e45d256ccad916422e5e1598b96a9c33f548ba8485228d501e1af94068c871a7432154df8c2a47e2a6ed1830e25536e30385e9260d53662cf919f09021a4a87bd0f71039535e27d86a688ff0d6433d869d06220b442e1847f0b931ddc2e446438b86190c402877d0b9320c4a0945c38b92170aa6ac197011e032aa69c61506ba4e248fc54cf8bee4c1aa63c3ed09bd530e26f94bf896612c423a83c4a463184c9834e358c4248c2401cc4f0d3e2ecc18d866108e212fc33f86f31c6a203c40182d1176152ee25f8c4ea97326e40cc8a70a96b1a2436f53ef80ee4fba08dd0f502363f52a58cfd502ea3c12a34d3e326fa2cfaa33d11d1ea606347ff540782da29c29ecd3e314e249a45a853d7866e178a9d7c357065929961a1831b14c92b6615c82b715b14bd697a8aeea5970daca334f1b9e36475c965537386864c929b0c2b327ad4bd651c926915991dbe188876e8fbf4d8c1fa87dea5a30d9c96852eb8c321632970c5ff096a4d8296dc2b723194ad61f683a8a4d31a245224ba18c0a166c33e8ba0a4430adc910526789d6131433092750b3e4774945863b102a1a4a919c31127c94886305862aa43b010401f857484e752fc13951f38d1212ba8eec661072e4ad493a4bfba8d20fc49974bb386222ec2522c62117f51a6633087b30f921a6434b85950c7649a42b648e39ac64b8246dc4712465234e3e486f2912f17dc98a82b3044e238c41247dda4020e5c3ee4893897e20b40e4c1c909111fa615882788eab089c1598eda8117022c05744c7898e13240ed463f87c20bba2dec5bd15f918f63d786588b7b4ccc63845778b9218fc1974565889614ea23ec1ef26e50e463479074864f0f7c3834291872e1caa0e4c595071e15b20d0c3d905dd016e02d81a10d421ba20d0c05b039206841488c7a862f0fe43ec4291864a199c350829125d61a9c41187b30eda1f245ab862114ee0dac14c86e318e626fc32286510d124b6c62a8bb508e212fc379882d09160c3c2ca8599021a31ac183856106990a4633392eb1c361a9a147c5f50c2e48720d0c05b03920684147835706aa199c2f491e9103a208c1a982990bd2199c34d8a7916b231d431086e30c9e1a2462b847105220c9c2b283f709ce309c29b83f927ce30e2174c4230af5)) (q (ReplayFast.packedGroup 6 0x36262cd85971b11092e1258416a9ff0b248bb54fd8c3e1102a7dc44129f30f9c1e354f7856e387aa7ad205244153ce188837ca9e33ddc0c0901ea9df0c443318694a9b30ff49b452c989f24b22a68c2b91c3d469622685032349533e282868324795316062922f236211841e354c38cf61b2aa5dc23b25e552e61cb914aa94f03141fe91af077646c2a4dd49b18090f061e094a6a9374dc46044dad83fa36b29fbc7310ea64fdaa41c083016d51ee1339026a8d3138432c545581d20b2a86ac37921a9507e25282bea65708f4995541ba8fa4a1499054138f961de2980d3010b2126962a489a4a80f199ca6b540586ba520a098c06502613c6e3418f1a8ab319ac2ac470d8d021c3244bc667112d480633592009e9b17a47a6466d8cd651522f9c5f30cd92fb63728beca5e3197c978540180ea16e29ffc5991b0d4fd6a6a80e9032d4a1e2f8935e97db13fc41586bf17da1914943482b8b9e174c41586da88cf0fc423352eb8d0e4baa4d6c9ad09f22f4a9ecc6db23961b7a9abc07b26ad4ef604f8efe97e7166c2cc8bf2893f0124022849ea4934924990521d8bf64872679ccff0b3e33ca9d6c09f1dc14d7e1cb935ea73301cc2334a638c36298a924c59924914e1e23983fd233a5084299931ca65f01dc9975369818a46c29afc44d0e554d5e0398468a69f18143135249a5da4922082c105026d07262fd8671098a19843d987c903914cd61c78595258907260e492488e17151438592aca1eb03dc9c34e1f8bd6387a408c60908a62042588c68b21e9298e5888a62a6230ff4605530d88a618aa985c4570bd618aa97dc6070c4d250e407880d0df2460c4a14bfd82922ff218bc5f5062d4b862a285f125a31a7c30a822d0fb11b0e33986c2a59b1a7c11485ed0fb14ab632f941aa5431f242e44cc988a6115c66446fd8a121bf293ec3bd235d48e61119404a34317fc9b45191898614c2588c3c11621349e8fc92250c26349a403c59b100d45fe262809aa26714248c85129864a0d1a87ac3c10971430628484530a613c6e309850f0da53c060c984b89dcb08d41544e798d1618742c74e4797de4c2c25745658d26189c25d85649ae308e4a0f4b5188e61a2c59f8b51095d33a62cd87f8912719844494cb5844e0ad476d4c4fa542535a618c4fb255909ce33a8272983f17049834c0b8c464b8259fc54b167d2fbe30e940097db48e435f4be98cc2536255bc661072e2ada3aec59f0eb92f3e2899358976704cc26f48db8cc2236a5d8c5e90d552e5e16b830b01fa4d3a5b8c3bb07192d4616c83bf235d2cfe2399356836306c43894a6388e6298a591c105027d11f611d847c96231a2c23984b9095e16340999362960f08b43804b03a3760a9a55bc59f22fe467a0efc3f903bd299633092cc94c71a2c1e0942124f212e251fc59b0af527fe33d923c9373466438949a58a9616bc743489388e2224a4cbc3610c2a08b49de436386c646842899310900b21d40b941b18b3e151433d869d0cc220cc418928b0f9206c4402498ba67617648c047018c2e0fe438049838bb609e2245c8230f66122a4a1d3ad0d5523cea3b947b09cd200e8c191ab28251eee30985150d951d669b8930b28411c36306857e893b167c6b8432b8cfe12fc23887bb0f921274986882c82af250c355409b8e1a0cac04d875910060d0c377815690071d64375832b0a022f3c87a475986561c3404d880317661d644dc811314c9200e401832b17660c6c28094c490071c34195868918be0c6c5d98501179e0ccc863470d98161c34164832b10051c363868c0a912f13dc95848858d121b749ff470d8e1a1d6423f8c668eb30cac5d8470d8d121c344c1889706562ecc239866111e62214089875916a11c364c188970656198460f870d18ca17d44008b508e1b2fbc27b870c93070cac5d9831b0136188493492bb046a260c2ff84b525c24bcc60f898b0d6e1ac450a498b88ca430c2718435218e095420390c093071bc495d48f386562dc404d84b5167e2fb4305927d056e0b3c78c86590ce22fa2442c9a5142248cc4cb470d97de4ac440e91ab28d10cae04d88850ce617fc25a8dc7068a1b041958f8b09c24c8c36b86ee86572214339809b068a17fc36086ef1816221404d832b1b8e13a43868355183e313c6308b5108e212fc310823523ba435c62e470d8d3e0caca5c88850ce6026c1a285ff0d820b246e384e9096a198460f8c4f18c211c425f867f0bd6477472390fd18ba1b5c1b585611e362d442ca82cf25b61f2c386432b86562214339809b068a17fc37786c08657302c195889786a60d54a688b50865711cc04d8885096a19cc3448659059e0d142ff8c1f18c217ac195877925161f2c93a8c5d0ac20b4c2ca823525b62d42442c09b110a0cfc2808bcf112e0b2462784bf2221225e280833f28de225c375911a912f46740b7833f05ae05c411c92d10d124604a3b85d327ea072c90c92fb00d2013403294c2910b14045e788f30dd6221416494bb22e922166058501233a23cc3758bcf0136198444b913306de460411a94770bb2435c1d38885228e0e5c62e48f3981623cc5e78501013651dc7a88c4f08e212fca4d48f398ca2f3c33086a7103a46ac4dc819927b1225e1ac8c66910b33ac6718ce91916331c33d85ef06b248c23bac3590ee91dee8c085d9246d026e57888851372) (ReplayFast.packedGroup 6 0x1b3c2e393aa88630ac4155432f8d3a184c1fc87d90ef220cc9b6832e82233124088848d086219cc228851f0a0a16b46b4928d1a5516b636f845108621b24339851f0dce13b40888b9d199a119422b850122d515fe2cb8ac088a30444339864908a22e6468d4451822230e40ab86df0c92466c2749321104a4a2c228938718f631d42cb9201184d114663d8c2718ae1234218851314f210c430386df112e10c4341881d23062e8c8fc41118862123428a861302ae1b7c2f7869d0a8a0b84324811109ce13a4990882525161e743b98451158a05b467e8cbf072e0fe418b92010ab21cac970822f04120f7c3f384230e8e1d3c38f87c10b5a1a040f1857e88a31b2c0ab42ff86b24bfa088cc270cea09541fb85d30862184c0ab86df0bde1b2434e85450ce60b8427b8397112e1634412895312aa4a2c3ce8317240215643958417145608241ef81af08a2027c59581c521b21d2417f87030dd204447e1448d8dbe12340ab8c7b0bce1e64823932109f6284a3ccc43118f6181c40e91830da210c43cc8ba382da0d64609479988620d7c53c448d886231ec0ab848d0dbe1b2e613858d8bce13dc1cb8cb9112d123630381570cea19cc32d86490c8a1b2c4198831105e4a2c3d986f91746466c27493211a0628c41cb92010b2a165c3cc8d911ada186c238858d091a0f8c8a48537095605d480c8eec9747055c3398d2f264213ec4f546cb8d961a0c61c8ba3270e315a5d1d24d18e91e8690194e28f3316542cb93711b211b7e3398c808863320c33986450dbe35642188ba30c421b7639d86da886319cc36f8d5902ae1b745658c830cea192432284311a5e1cec8c344319b2a182c6ac8d03072e179c22783f9016a1e649a38431085e35e428883ab00b635b48f993170ef6134429985af1b220ea42cb91428f331e843cc940f09f228c236fc6df18912d96a7a92b0851f13f41474a6381e211a236fc1570cb61b7c5318c31189e17bc02d8ce71a3613dc5b24cb9a416503a627ca6300b62e72618ca630ce6147c3784b9d8ce619245cc4a6394c62a2627b84fb13bd298e6418645230e1b7c0ab86dd0cea196c36d93170c4216bc9418a63173a2a3c67c8b750b2e2a225cec5ef16cb0e5ca07879d104a1aaa531c645262e055c5318d2517061f0c2cb87f70e311b7e0ab85ef1906196c3228cfd09ee0e5c5b2882525161e7462791871a560fe420b86db14561b7c2e785db0c42027c1a98b9d165630c4955833f197d313e02d8d7719fa055c33986490a3e4d7c6958b998a02466a5b2c4f72642055a531d187262e298c69285972401298e8c38ccc8ff3386c94c46dd99061fe436e8a5380b6312236ec1570ce6191436e93170db6180c63d8c8114a62d62174c2e90c4d294e63a85e7248e1fd4520c6f925311fe633986f118f6029463141578cea055c636473b80b61bc2195d3e324b251820abc6751886354c33a815719720cac04d84ed098a54342f49047103a209c8c184d9299e43046288a6318650cae627881d230632e433d94e3065632e433a873b06be0d64529816d16c91cee33a832b189e20748c1873b19711d6632d86490eb11cee3898b988657354c33a832b112e196ca6b89da865719d40ab8cb924fa208c39d861d0c8a4e1c3fc8c510a260caa3fcc16d14e51cee33a8d53197249f440e91830cf61fe430991f906a6290439d527d997219ec33a927d1866184c627881d230654448fc4c4f9aa619d4627527d9aa632e40ab86752856314493e8823189d49f625f86450c3a2f1c33d865b0f920cac349851311a21654539858f0b1a07bc93e542b997219ec6a981570cea196c324942126e2308425d85952856225a976d3e70a6e466a65cc15719724bb404d950980b64c5a9cec3e9043a16e29c4c5e9208d4bb665c81570ce6147c6bec6f1262d1b3630a822d06c21b34a034cb98cea31c265bc05b0ce61bc25f4d2ed112d2a2605a8f788c234a0c7bc415782ae19d46a98c690c22196c63582b70bd2166c90384f717d1055e33a8b530cea542c04d81570c8a31c4310898580b61b6a0abc15706a6354c33a89bb0cb613ec63493892449055e6a986750cb6055c5448cb71f16261440e91830e2648946be49858d4e4e7427d8984996f196c65b89cd09f61a8c2f48cb89513354c33a8a89105e1be4627d407112e276a544c67b0cb648948fc85c7189e28620abc67518d2055c520cd5309f619d45208359139929061af816d12dd055e6a9867502ae544c39dcf8b02da19ec32d86a7103a460c3dd88270e76208c3e488250f3a25bc52085f715120fe404f837702fa105c242869682af055c3fcc6751865055e1af86752a1e0ff4a84823514e6354c33a865b26d20eac0ab88250ee61fe42cd8c6aaa13196c33a8d532a2a0d64542940903c2542465c5515847a3e2c1fe86230cea19cc32386010bc5544e33a951186b23032a87c67516a5542ea85865b1aa613b4262942d2a1b19d4635550b8cea31a2a16c67d0bd2166ca1655098bd20a4ca1386aaa333538c8cc93e2aa0f0da436f4d538ce619d463743a58bce167c1d24d478c12182c5c24481a40647e21d2c629074a1fdc24087c9255935166a28d530b32353249bc9371a8d35266aa8d590b3e3522a82c8250f961c62a81c6490c8a139c2ec86e2aa031b2402d4be98b3619f430286290fee1f0c3e48be91841))) (q (q (ReplayFast.packedGroup 6 0x2ddc05a8610891b092c322918705fe055c33a86731a2e12342d794b9199d16b637880a485ff311c08881570e8e17bca3082ff049619145228a6d033226d22d3c67f0766183c52042ff8b3e20943e587191699092e12582fe8a1b18243cc44c98d3e2c1a247c67d09da4922246c67507c64ad43e044898cfa50a220bc7d32401092e0038c7f02ae044412587e7000e30aa17fc0071899092e0038673190908ce30c80070c8a2612042c19b0135001e042835f000e08cc0ab85ef0c92196c12582ff233613a43518c2285ff092c00385ad010a14542898cc51512332a125c24b000e16b404285151831092e00385ad0c92021428988c31839001e088823302ae17bc3ac85ad010a143428a85130cf60b8432d8649072e13dc44b87e7104a208c40e928b0f3a1ecc3e491832402156453285a50b4e00dc17f824b091247e42e28417081e037c22f92630f56001c3a581c52486214c461884a89130d7c042424b8cb6044433d87590466055c1cb84f7112e208c3d987c905fe209494585592402169c2d2881d23061e743f385ef0b5a0214286851505c2092c01b8417081e037c22f87ab0e96498c00381c5013e210a17fc4c90d2e0534247424b8b8a0d7c8fc42338c9219cc2d680850a2a055c088875912a60d7c0d785130cb61b3c1254085810a08cc395408582ae0bfc08881570eb208cc042848926422094945848d14ca2b1453a82330c9229bc4618a6a891b08cc534408584661d64042848989f613dc4b2408582221d6430982330cf61a740ab82e12642209440e918329c60214534423382221d6433d869d02ae0b8432d82330c2612242f78ac1091a209440e918329c61eb4042816d18051eb60b694cc891b05b459544898ce605b460a85ad0a1e19cc62c81110cf6184c1ac91f910621f24419928b0eb21a740ab85450ce62a244a985f107f2156496887d9037e089463b816b02ce044433d867311c228ac5ad42338ce61924119848d091205b466f8ccf1926230c1ac8a8919f512260b6865b02ae04444ff8489191d123611981110eb219ec0ab865b0d9e123444b8825103a4a2c8c191ab14ca48042ca87b123f2171c0b6832d0f591ec63ac81570222196c367848d112e209494592010b2a2994119835902da1eb6a4d8c0e8d9f0e5c33d86070b3e467c78c87d52516460c40a91f906ea1a52246c2330ce612340b6926e891b055c3ac81110ce619240d7824b9ad634b44618d8c846704443ac8157097e092c1ac849f091a1cd4119448d82ae04443ac84bf04960d6424f8673091a33fa24fc67b15391236125848986b24bfc0ab424b82221d6433d81570ce6196c125816d192627fc647424b897e1cd455b816d198108ce32481110eb216b42828471097e19ec0ab86730cb617c41cb8233256e12242d285a70f6a1ec43db928b0f3a460c3d688170ab247e424f86f3006e171418a8417091a103a119c4e909f2466c4f641af8d9e4892042c79d251617bc2a2839707f20c5c9008559082e06bc12585a7010a07143a582329657225ca6593209623479c91748c3a6e250849c388c316212a2608881570b3219ec32d86490c8a2a22562c4bf0e692b061ac93068e6b0e5c44b93030e692a769d292ac94831664a0a4a2b8cb6192c32486452062495c72349ff8bde167c94c89438c0e19ec4128823103a1f2c3e491830c521a541ba87128fcf49d43e9d285112d1e662cf87d28eb31d643cc8c408eb3055c3a385ef0b5a1414284850d022219ec32d89ff0fce2a4c54e919d09d2250c3518759154127fe3a385ad0a1205b45158c9706b227fa515cb9d0f331e6451581570e8e17bc08885ad0cf6196c324919b09d24c8440e918329c62904527816d05fe2d82520c51306be2e1c913938717111e6651581570e8e17bc088867b0cb61e6451581570e8e17bc088867b0cb6184c983835d169928ae520874714561f9c0ab85ef022219ec32d8ac124622a4a560ca410b5a14546164a89a42248941d58831095e1f249844a418e8e28ac3f381570bde196c324919b09d21a8c5208c4507fa4c742d68a6d0a2630fa520c1110e8e28ac3f381570c92466c2749321103a460c38985ef0cb61a8c2d6853315463534a10851318a928ae3648a2b02da5242515c1570e8e4bfc515811102ae05b49f3844b1ae6329a515c7470d9205b4a4889ff82ae17bc088867b0cb64c1c3098c2c8fcf0d7c536479996f618541ae93068d9f4a6c53245ad8b5a05b43f383590f3219cc61489ff0222055c33d86cf10664a2c93a87990ce631f24ffc7990e8d1f9e3398c150f33055c94c87e702ae04443cc881d230627fc60847e782da16b23ccc67b0fcd13be27784eb13c116b62d681110f32055c3398a2b14ee20cc9459275185128ae2d681110cf61b3c339835f14f5284e3398c5892a719cc61445ad82221e6433d815712a613ec2d686cf12ab0d7c4b1495382ae0444990881d230627fc53b47e7a53220748c183590d9d1f063248645095d150e25d844b0a851e663398c4b0f821e6453647c189d204440ab85ef0cf6196c32487c1283a466c3098a928f83055c2d6930f02211e66088867b02ae196c2f7835f26b11d3e33d89ff27224ab23a3c67318951cae3398a7a8e3f47c436845cb8bde411a125c5cb04951b7e54489f909fa335a365c09f1dd516b6520882e891b037c93144518da2) (ReplayFast.packedGroup 6 0x17cc1588ce718fd17ce2f9854918e2341c6428c670b2a4a64412928b28fa06fc47485df0ba209dc497854918e2341c6428c670b2a33fc94c8825251651f40df81d90caa191c40d8bbb06960ccc62f45f391d215246388d07190a319c2ca9299104a4a2ca3e81bf03b219543238afd0be62eec18485df0bae16cc10b8d290566346c5ae4d299a0e319c67f85b31c3a3496199834c9a0f33fc633821711d2152463881d90bae177c32a854f0c8e12d457e848d0b66341c70e8df703862eec1a0830906de346e67d82a89a0f12d457e82b918fd33fe633854918e2076432a854f0c8e346c6838c85096a2bf4246830519fd341e2ca854b18f215246388665283606fc68382b118fe18149034d1b8ba213a447288e90bae17742a78e3f11be493c1b84c678a9631e42a48c7118ce345e2cc8c8298cf23944748c67190a393435b894f1389319e3508c670a3e1baa633cc6700b63132683c54918e207642ef86550ba2191c13a830515fa33fe9498bba974315242a585af174133f62a5854f042607d267dc03d0a9e153404780fd006133e6199834a8b6716cc8f242178a96153c10b81f499cf18143144ba1973a3a1a0ecc1d9274650ca5cecba10a92152c63d93ff1b1d0bde17b8e86960f0f6c1f08e588dcf152c2a7943c890b0584190807d09bd0bde70a85791cd507662a78549090a086c0ec84b511720bcc17b86ed1ca10bde3738485043622e417b8d51160e500c65b46e78a9e1524242821b03b212d468386e91d0d12166738ba1173a341c72f84850dce1ba46838e4d126224cca2c46e7973a341c72f89fd090b341c726808d1bc612142438e7d1d0214d435b86e699cf2e743778b9d00b6355a66fce871cc2154c7024b9d9a0e15247438e611c0a154c5ce8d8682cb05940b4920e999f15242a583f325bd332e73f85271d0933161fa8cc1844217025bbc5490a9e2dda65fcda70816395a65ccda51c8210247224cb7a87e3792649c1d905e609e2647c06f00d60b0a62fcdfb1c620b8c6ea4c4f8a96153425383c6986339243488e2e8187030c2224c1f8c0a18246944c019cc639542048da88b6715242a5807700ea16ca5d1c605285d2e862a58b9d0b3e165c6c94b9d8a92152c6c18d8a973318947164b898a92153c1308b7784320762223c00b088d2cae0818f6e960f016c6a84a9da65e119a544ca331802044c6ad4a6582ee05e47574a3787e24982515c65d29a5284e04d8c6293db45ac294917a92a745d4297916a9287173c8d1491f9b6a05d46f248c38cc22e82442c09b123d214e296852b22c9212e15982b91149210e1f7805e902f17d432e859b284a4ac2407d1671ee210948ac47ed80ca01a426d47eb9ed610ac8a947e78cba50b23ead16f22ba10947bb47d380ca01a426e47c18d1211cc3cc463187fa18c23dbc61329851ed630c8687178d1ec61f383f108811eb6917860f26d117de2f4865d12865182029c3e700a6129c01683c2842b3aec766821503e1094e2fb835d29be0acc1138833105e1d7c37c825302f248aa11bc5fd039a08da3ccc04d00a212e23b6c66729a51b2e27c83970d951d6627c83971f811d2e39d8aa28e571cac53b47478d6e1bc2395c16d18211b762498499203d1b4e1bc90fe8d8f17fc36346a58dde45ba33ac4eb250d19ce23988c28223072c088448f8c2a123a320c60d045217e43f6463d87ca11a231dc341290918d60ba8ed48c63187c22445c98eda1722307c3e5078d172e34185130da516fe37889928807001c2ee84030c79106623886830c85104620c85bf082117062a585490b69156644b92850ab1123e352848f0c6e4eea247d1f90c621a92228c35908a1123610e81d8874b1ad49a0862885ff460c8fd424b811200c2119c6410c7618d41ac85c1183e4f0c8f44157800e01bc01f803d00da52ca088c1cf23a2164c9ce858e810b0ae451b40078496192400385d909ce13a430c861f0222021433f82ff097e055c339865b04662adc5628c7c846712fc119880f0df24c8466785a719f508ce33f84bf105a4ab42cc8c72800f092c17f80070ce6191436e4085849619cc0ab811105fe1d1c11980850136172c41287cb091e35f4a3f8c72810b021419282330e8e09fc12586730c8a0e941b68c5e874b19cc17f82330496001c3228c5f074a31dc39d9316874b1d643a3867305fe04442468c3b0c2e08cc8bf81570cb61924322867d14820eac78040858ce619141258233182a0e9453d811105fe02144e1448d8ce6092c3ac823328610e961b48c5e8467092c3a382ff000e04440ab865b0c8a1234119860f0cea2614301872b0b3e481c1d287f90cfa303a33ac60f0e8e0bfc08881570ce631f4305928e8c1f1d1c339860f056e31f2307c233091a1d1c17f811102ae0adc3954233849608cc17f448d8f3212340ab9321104a1f2c125874705fe001c08886730c8a1ceca3f950714ed123612586450e96541c53b86730222092c3ac93170cea16bc944874704fe0bfc0ab859f091a1d94307479985fe001c02d84e904961dec3acca130e8e04440ab9299104a1f2ca3f8c548e8f1d2c3a38c5516ae092c32287eb11091d2e17f8007196d1d1e339800705fe1cec3a3824b0c8a2d6c31086da8e8f0bfc12580070222055c33986450fce1cec36d862116911cae2f7832b191e303c2cc84168c23011c6d6460f9522)) (q (ReplayFast.packedGroup 6 0x167c5fc445f8a9624ac5fa41ad835a318a1e9c5e70eb90ebe73884251cd10bde0a190f4835f0bdc49d41398bae177422241379d0e2e6473a40c3818639bc2128e6681cb37c40728493092e37b2072ce65093637ba061c4270856398a008c5dd0ca6004427340a1a78a028202cc3e7189d00460088dd70a92152ca3c8e5900b20f845ce405981ca01641d78e5680b300446eb94790272398409b80111bae07146de8e5d084e01642eb844b0bba111472c80fd0186039428f864d0ca615242a5854d024a12cc1e58a951a22243c6898e55032e117c49783d306a6132c6d3805b035e1e9a22fc7bd0e5a04ba1d7c5371cc104e600881391bad0e2e13b835085370fc4932427d811a1b020d6c5490a9635d20b2d101237904362918179028a06a2072ce5d0022375c07294790a4e3962072ce5d01ca043472c81ad0022375c6b08da7038a05946de424b80f24f3a0e2c04b19f506b62488493029a39520b2ce5d0a9615340b285871a1e0f2c2158e5482cb397420d818907164f3428b414d8a961534307410d802251e46eb40e5829a395c72e80111bae00f407e94791cb2054c061810d0f7a1c5c39680e5009a2cac9078dbd0102514a072ce5d00b200446eb80fd0c9a194c6f584b301ca51220a6ce571cba00446eb852528f23962072c9351556039467d81651b4d04e60a281379bea37aa086ce571cba00446eb83dd01e21f8406180fb1bd503c6265917f099d030e72e80111bae00f42eb85dd0a96153424887e1092637ac72a804d02720f2c061920e80b300446eb803d030a06246f58dbd009a2caa008c0111c66514402c81c502ea369a072c54f0a9a00ec125405d84260a6c90f4059802238cc0a6810d00b2038406d80d51c42369c6de881b007651ec0258b2b1bd239746f587e1030a43d202cc0111c66053401a854b0a9e0ddc1bd8e411ca638845c4947b0fe237f46d38e0b05c606b402c827f058a091c38a8610802323a4388805d01ca388409b80e104fa052c3a4872306f2394c720833301e202c48e18247096a37f41a582e10fde004408a40f181ca388472083791ca60ccc0708137029623a439187110bbe17446d380f1014234d400582e1075e0b0e13b834684fb03bc0758da71b7a03c40a0c08301410396072813780ba05d46b08da681cb03940e28da681cb0174474871101b603946de808304fa0282072c0e511d21c8c025808f0296045407a80f7241e37ac0368191026d039606d82e1117237f402e8ccf1cbe08244748711058602840058e5d248a03944748723006a05040b08159022e39645838deb0a4e1f840c284c705dd0b0e02e827d848e07f610f949e81cb011c3738e0a80bb017471086e71c1600d402380e503fe052c72b8c5f06f2394c0fe82871b7a09fc5d087070f560654a35928300ee01cc20d93b108be09f472c41fd9cae2e8462f81e5048e03c4a4c8da683cf1adc1a640f18a92153c123824d276a37f202ec05d1b7a07146d3808311d21b9c70580e5008e317c72b8711006a052c0f381751bfa07a40fe87070e821c6c161818701e2394a161c0b9089a06a2078c17f01e24b9c6f541c5a8f6390202ecc67006a1b9c70588e90e9203943a98dfd03fa317c023814b0e0e1d040d687111b4e05d4720805d048e12d40e280a705c232fc72d834b0a020ccc28f8e531cba062c0d4405d9bfa07f4074821f058609fc02e475391720bcc72040e59cae039406c80df0ea63882633c0a91c81317e1e68c6691d31b9c4748deb0e5e317c096c0f7028604b2633c5490a96319a62fc7e11cb923a64748c5f1c4123a60708e0b03fe382c02380350a92152c0a58703079a23a496f8e5e98cf4b7c6e44c5f843e4e7a5d0c5490a9618945cec5af1cbd1f86248854b0a9a125c24d8e5929f23952078c0f11b7a11b6074829d28d503c60c68e5c80b305443f080590402079c02ec0471bfa372c0d692d680b308042a4854b079a398493d8b9d1bd6017402c83cd1cbe372458383d501e214e472a846d083610e472e8dbd031a02f49fb871a973b15242a583cd11d249ec72f48e9879a2c1c1ea8c4f1ca9206e32a864717120c1c96047e181c2388406a80db0ea739046de8da70153021c05443afa09222e46eb82e102ea052c08a41e7971239020b2cdbd01a6010c0bf801102ca064c6f58e5d01ee05146eb838b0e361d4c0f387e11c150e2e041854b0a9a514ca448e57083610ac2c18e5483cf00cc0f3881b1c65079e398864d0caa152c323820103ce1c1c09783cd09220ebc1c58e549037023472047e18dce33f4a288e3282cb175c2ef8165055e33f415541659b7a394c40d808301a605fc474871b0ea600442a5854f03f2382c0b28deb01ee375c0f1820103fa38cc3f08dfc82cb36f4729881b009a394c32685d70dc6076444a816506b22d1a40dc54b0a9e09fc146881a91d3152c2a780b7287609fc40dc1f91c1517ce06a80e11b7117be2cc859718f516ce025804f055d085e314920523d507665d086e9042e12d42d98b9d042e12d45bb8afd0bde0d4c2eb85df19fa17cc5ae82af11d2152463881d90caa191c70181c3177633ec18442178a9631e42a48c710bde076410b8d171c760dd471542178bde0d4c2eb85df042e0a9c5ae85f391ca23a42f781a506b6059453e45ef9742152c63c854918e2319c2ca8d07190a17bc94c88250f96) (q (ReplayFast.packedGroup 6 0xadc7ca442f915e005c035806f05c610bc16582b720e110be036806f064507c62f588af0d3619a40f891e8850300ec0208f5d081a3a4a0f8c44f0bd6185c1fc806b00e210a42348745002a005c065801900de209440e87a30f9618ac313859503e210bc6e083ab0e024bac14081f31e5d07c622785eb002e00640378283050e1c040f88e0e8e8b20f4137896112621efc41e89590852245c457826f12c217a43348017115a242c2278b64885310a446b8745002e0adc44a474584de2384457801700d601bc165826f107a01b4191874518f60c4483d873b12491d164578669002e4fb441188290f921bfc3a288a9062252ac1be88a306a6469a3a2c8af27da20943e585e900de01b4191801700d60b2c20d826f007a00ec020871924420f7c42d93e120f63e3c8378ebd06b61bc40ba84090296147c3a24429907a239218fc8e104df09bc3a986a1002e01b4035803b007e01bc038946f0b720b2c1918257063e2234420887710f6222418882b70b3e41e218fc75304de51bc01f801700d601bc165884b0852253418f88c0885309bc03780710ea616e400b806b059651bc425908b00da0c8c2148b0684df21fc3a9806d00e209bc1a284df10b201bc03885b9002e323c0d188571076213c41c8855108e167c15984c5216122060f8924a90b3221463147db8d7e17fc1a3426f90b21d4c00b801900de01c40f8826f0b72492a137c7db00de01b4191826f11ae216c038875300de16d4441888121f1220e00b88a911f24f944604881910e23ea137c01700de1f6c036832310fe01c435b84df04de216ca72889f125222d491989248fb701bc036832310b221fc3a98017003201c41a188810d6e16e426f81f12496216c3ed94e5126e2492440c06f00da0c8c00b8343191e21fc0388753110216d442d90f9007600fc45e88831da6093481d48bd807a00ec01f80411f1e3af4837902502ea154c4274881a62e21623edc01710b6539444f8921116a1f6c4404859907a216443f81a3128d0fce1f98f5d1ebe108c7ad48878b3e16644a8487f907a2fb4472483d973221fc46e867b17b620bc8cb835d107a221c5ce88f711ea1e144444887907a237400b806b00de0b2c5cc887f007e485c44494e9174222fa41ec8dd002e01ac03782cb17321d4c43f883d007e50145f488e9242e221ca748ba111792fa643f88dd280a0d7433d8bdb105e465c5cc8753246622f447a8785110d2f6ea71887e97430d04a374b9d8cf621fc47b8997117d2e6641e88e093ff1b24374499785a2265a477c311230922c611694df1f4620ba137c06f00da0c8c01e804111f222c413788ee910720e40d1888291eb005c035806f068a0b2c7d848cd8b2a481a459c2cb04ed21fe00b8894891f0d84247487d89e2115c8b5448f845a123a41ec8cd0cce005c44a835d11ba19eca6f882f0df2535c41e4841911e1d4c44347f18c0e18a23a4d09f08123b1a367c607242919ae33292b2802f235c037806d0642005c33588dd0d9e197498a881d048e1a84364806b0c0e0ae437482cd27d241ec46287cd0fe11b3e43e88d7046a005c33588dd0cba00ec01f80410c0e17a43678277056247ac41287cb0c5216542cf857111a11b3e00b866b11ba19742fe89ff11a119ae33589070cd61b3c47088410e9221fa420c8e10ea619ac5cc88b3173a0c44037806d064600f403888f511de23dc2dc88410b3e044c7d34b9d802e11fc4664b9991c21b3ca37834510f9206e1ac8d428d9f2384335881b120e01bc03686cf05c20c8c0e1803f17320c448174b99807a00ec01f8041062240ec8198f891d6e1adc81b848702f6211a367c9070d9e51bc45746cf8d9e22bc1a088c49293460c4a446cf848e44a4466801702ae0b3c1ac81b111ad19ae470875311a2237446680170cd61b3c46b48578346215a583c8bd0b3e22fa555c03b00823c248a5840922e11f3616b81568f6f44cc3e687b6929314243db48fb8b362522467c34d28dd232629a86da90b723743f8c311115d005e00b88e48f7f13ec42c426f862209ba00bc8cd0fe2005c00a87bf10b601c4036926909b623743f888fb00b6221446784bf00de01b4190836b24d201ac00d8071148a0a6432891b9078e055c52088af11920c4428190ec948303146dd940892571a249d048fb802e00544c98172919f216c93488ce91d323d43a988fa903723443a988e08fe32334472862106ce08f4036806b00de01c495c922d053246e4153873b00d601bc1a182cc8e930d0c3a447ef8106034c05094828fc3197c52047a7878a12e23aecbe910591d4e338921c8e9308d42ff93b68e2b47c49b546e7809e012c2f085d9055d17ce2f988650a1e21822f9c5130a2a243a2c3d38d000e51d22aac5f10aa90fce1f99141084a44f21f9c42b084e44ea054c0db015217cc06a8d9900ba367c6ae83811b660fcc6d48579002215242a58da5171236742a98c68815317cc0718d610b0e02a472243f38872152c2a6858287030fcc660431387020ed2094c313025117ce07080e30be61b9c71280872771111e0fd820d041e082438a8e1681471c44391844701451d066d581751bb51c562ef85490ba2153c6fb8c931171004600885490a9a0e9a373c0e101b63682360c153028a37ba307c049008e38322f7c15302a238da2c3c0e31b85131e04d8bda88bf152c5fa845f0bde) (ReplayFast.packedGroup 6 0x3ad2454ceaf08123f32452c21d04460a2a451c5eb08ae4d3a44fc60d103122761ac892323f1133e17981d681df03bc59740dd80660374384403b8292133c93f803a8f6f14243db4899a8be20ca094c229259a1de4196400d85720acc5b9400b83fe4fdc38d80b700160034094489584320c12447c2290c0e0ae4a7694c0911b08b430582b70bd249543bc882523de222631b91ea910f17a470d922a856b0ad48c64885806600dc15c824e91073ad477f84991de922069ab853a90330d648fc882f232e1be43538637103121fe227861090f707348fb4877806600e41fc85eb089e104a437c0732795005600a8a3690d300545954403802a100a42dc015294d216600a8b5090af00548d74855802a23ca427c01524ad212e00a88de8f5f00543d74743802a1d0a423c01524bd090e00a82428f3700543cd4841802a253a41ec0151e5520ee00a924e9073005490c4829802a483a400c015239900c600a803080ff005403f47dda10642042128f348f9b2d641b08c128f7f194c3278649164518462fa8b64802f0f7400b40a381b6028a086c0db021917c601b8610852317c4148450d8bce14322d3c65f0b4d1eee04d8c408483474c0084095812a090205ac44f01690e56330839489df13b427745878d9254221e7c65f0b0d04560a18114842b03ac10a4313879e0c4a23ac47516e11e463038d468efb001c99e476f800e4c8a182c00706090c2e003830a860f001c1834677800e19da3b1c00725e11d4e32f87dc85a717f416947498cbe1d8a3a2c007172d0d8e34183628e03198c3b7468f8bda503230bc37b0d1d17e633d92768b0f19eca2d452599ee0042217c5eb281d10b6a29852924e60a0208ac0f7022906360c6814301ee126c0078dcc802f149400b44298d162f1a1ffc4fd25610fce1a08434876b19eca0c87ba863f12641cc4319a01610948074317a71247c4a674241802a09043a14309852e5152172c10328464bba163c34d06a20cd4145c0070611003e38e87910172003c1da4281831206a2137c03301a61bda10ac439019107ce1bf83a283e301dc03a85b683bf19743348bde82af0f5c1ef913e829f057c2c340f18cfe130c95640b587f218242164071811e0ffa037c289050e4172036cf3b1e620a147ab406b80d635ec2798a3480d713c427e8a1680833edc0ba8ee0807f0dec86a403d83264b9a01dc1490255006e22b844f1935006685b90271e09005e0a78497031a03c493f87fa802b005c44a80150032231200ac31f002a01041aa801b2666055c16791ef0efa20a494c88d08037006400a826f119d00663e6801584de005448480190b2a005c00a8745085222bc41e803f0082226448288fd27da17a441287cb2442114c480801b120615cc2b888ff0c8a173c4c2401b802a241400c859f120d006600a89050032005c035806f059622bc137883d00da0adc00d832312ba24b4188873b20f5006ea8293ec8033005c44c8015803210a400b8015113a244c305826f122a17d4457883d27da0adc41287cb0c56115c488805b1219006600b806b00760104037801900360b2c3a4401b88520054489801900d601c4234874500de189455593170b6d006621480151226005c44e82b700d6005c03782cb085201ac0388469215500563a28015002e00f4452844f0c1209bc45585f5115e0064037801b104a1f2c31385951101006e2fa93ea802b005c01e88a5089e182413788ab0bea22bc334806b00e210a42348015019600ec00c801b008201bc0f983c511460fcc05a81f108563be4830840d03bd07c600b803d114a113c304826f115617d4457866900d601c42148469002a032c1408f2f03bf1aac2bc9424816b09bc00b88ab00763bc42068817115100f60f885f9044e0fe43a288af04de005c01e844f12ae1a6c8ca882510524e0437f895105320d4c63d831110960df201ec06b002e01bc05a82c700e210a42348015019622bc01d803d056a0c5c12682151d2500f62fc822700d6005c03780b5058e185c1fc8071085211a4457826f007a00fc7138f952052388c172831d03be1fd4412862b23d2255a0f8c0b504de22240f8888e842b005c01e803b003200fc7548eb91d860b8c1438214816b0a2c05a8353063201ac038842908d21d1400a8017019600ec00d804105320f141f984091d32108c748431986a61d1421480170032006c0378071084e1094146829903e60f1482f40b5885e0a2c13789570bea1d14457803b0082200447b8319016a109c43483691dce10248904319802a01ac00b8429019601bc18c82cb06663ec218cc03b00823d542048e8c851710bc457806b00e210a42348015002e032c036803d00de0c5c1458f0d05c60c647a3428b885e09bc4ab85f5115e1a6c0358071085211a405a88690ea60a2414587bf0e0220749f547bf802e01ac03782cb1c451d4e13789570bea01ac038842908d21d14457803d0076200447b836910aa3b8c0ba8fb8862f09bc4ab85f5115e19a434d861700d601c421484690e8a005400b80cb007600fc0208dff20863ca475c80b5081a21a49588825103a0c5c264828b11ee0da481f442f80d601c421484690e8a005400b80cb04de006401f806f089e07c42178dff1c023ca405a886f0ea640fca31902305960a1c81447538bd60a241458e1f0e021fca217c42f002e01ac01e806f0596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d436484bb0ba617845d78d7b0cee0ff4272826f257a16746ae86d7160f060c2d3805b19fe2c1c8984d7d859214d43f686e51aa6072a6b4c07d1ad1072e0b6884b03960d2c16c828a9af717642e985610ada33e432286e2839705b442581cb069535e6164853507da35de98c94bd09cd35b603b807309b535ae1fa85b71ad301e426d4d5d80b624da6a9c1612426500a68cd3ef26f6136a5a8cd1916a135461bc90ce9a9b09a48f1459d85de1672141c6170506438a1d7c3af1b89351e29a87469507068c0cc8a829a5f3b7c0ba8fb49a5b173c2ed85d705de09da695cf9106f63e72694ceb302ea3e0a037c06f00d9061e0c38cfa960f06645834d1b9d5205e47e44ce382ea05dc7794b0783462c1a5a8cce316a1346659581770505338e595837902ee448a13dc5d10bbe09ea664ccc91a3233242278ce29a2f17442ef827892df3b7c0bc91188b4f25c44b7896b12ce169c4ba4d118ba64d124c1c5cf1305343e765817702f23a82676c369032d28962cf859b19d909be97e826e91bf237c226845313a525164a28a249a0f2c0c53c4b2387ce0f2212dc25b266d2c0e2cd8a74957b0a643108b028b132af4591426fa4964bac137858899ff05dc0bc8eac99f705d40bb8e9699ef173c13b4ce7a902065a583c379160d333e1bd8377212932fe533835914f92c1e1c88b0702ba2caa51bc2b9146d307e3038c1e97e718841554ae385722b8a5d7c5d3175d2fc65f9859f17e10a1e1438c6297eb0f6c1ea913a8fdf052c3f74b7196e2430a3f7c15117e90a0e1c886251579092612482830fdd326e79f90b8989f056ca404b2b9656313a647c5e9284a4fb223ccd8908f2360262fc219295e0b125bfc035007200cc752459da9464f7c62f40cd819a16725b8c37721f5235e02488d6957b0de41bd90d285834feca4f4183928e3dd40c58185200503360c1862516fd024e07488f50582031c066802901260f1ca7e48f781c22dc20c1cabd01c223dc0c5818320392af685c8fe9031e425a55cc3390cb1254615f83e7191d16762ce80e111ee18948928fb922464d4480048f7a26a3ef489893512005167647b909281cf039c55e859b1571055e1e881568aff16842d4859d1afd039e2cf857e810f039c043895127812f7e0228bde99272fa48614085856e0212647c61f088a0afc1fd83c6991710ac86d462f81c218ba633c2990c424b52595c37b06f23e7a523c14b148d233e4678b2b03123f9a627cf9306ee3e3a198c6d7066219621b6cc4f06d9317e2a78658989f0f5c1ef909c97f3081c107902a97eb3e3c3128fa697d30dec841426f87120f0a05dc26f0e2e02ea5efc04700863c525edc04f042601fa5e3cf4103023faa467cb2b1e2d069e46781a6893b12746314ba19c5a196247ac04b11e90db685483db21350a868e582a106d92e765ce917107aa454a5cec3df07a2457a5ccc72d25212e5e7a093c71d8d2dfe0c581831fcd2dc606d80e31d852d9606d80e301aa3a4a5a8d07106ee423a595c181030a3cf2591d07906ee425a583cfdf06ee3f8a555cf6b0302404a523c151028a3dea317c0d501c63ce224ec59b0939075e24b81d68c5b036c06a8e8a8b7718bc2dd862c91ef3b0484a8f931fc6423c06f9350842f17a432e82168903181c97d88f709010b6e16c82db0f5e213c1c64a37856e2b7250bc2b9056e2b4a508c007114a47142db49ab9efe06047864985856220d24b0c37b21d125762af85b892b316dc3da807e92af3f2c8b4916d26a2404246bc0431e39093612688d681430284a454951948a032a4a7c1592901253681081811ef1251e0c48181203924c60c481811f0924b60a281531f0124a615c82b710f124960c984d492470f9c253892182b6137248bc917124208340ff90569243245c826820320f1245e100820f0416414a193c20f064d24564ba809f148d0a1e63d845708a63332005c28700150636215818c92273a3c7448e911d3226ac74a440d87a2108c0c6417b890e10340bd89d4922317fc16644079222244c78284071ddd244e204840b228d24468a28efb081a45aa486cf41084a4292485c7d5084e108c7b349078d3e08b430594952441240e16b89af120619444838a4506aa263a484c5af07d2476ca1b490786b22712482c683136d240e481835712c5240e16b89ae88b74abc27f845a8913166c24447ab8bd61f2c3ce840f266a189a337c66f26f11ea611a82f08f17166c3ae42f18a9217f42f142ef800e0bc200ac04b0029075e1f0820f0d220bba000c40707ae037c22e87ab0f521e2c388800128e506d60da81d6920303dca3848ff800e4cb2235c4bd299e141423548fda082433c1718fba837306e40fa48fb89d645aa479c8f3139123e61688bba91ef1a043418c5291eb03a403f48f386c22d321f1c3e326720ea2474c60b0c1218145bf48e588c6118403f48e18ba6173c02580510891069e0d3916e889b115c22689e891bf28444ec844f13cd237676e81751f65235e2a98af28037006c6458453190d234606283b8919f14a429391648b6717542e785b2918b14cc23348c1905e1be4a0348bf9faa4e348ba46358c6a3eaa45ec47329cd22d61168361065922be20084028f87197c3e187c90aae1a540df830f06091016303822905720d649f4888f277e1fcc20244198cde0b4420c48ad80f64cfa455d0130812) (ReplayFast.packedGroup 6 0x46041f69479058604342328b06821b0b0c54e855728f205fc08684a703d11eee3dd8c62821b2a74161855728f205fc2488407005a043446f896083d300b420380c7199e42ac4868b96821b00b40f490bb1fd63b1c7cd890124e204324b3c03f12ce4262233c0eb08cd33de15f813909410b0e8c085dd0bc2174ca3b816d02d6059c99793cb19c61bbc45e87c10f5e06dc1614cf18952065a671c6b10de107a67628fe51e763e5c0f4926b0ff515e6805901d0af23f6a595c1771655331e29688df1a3a13f466349aba29626ac84f43d59fe63d247d290f321be43c41ea818c999f463c1bd93c71da5319e8b7940b2175155e97c92b482f7061c0bd839a86930d242ab47cd8f9a320a485cce3121528961ae8b4892a3333c83b837921a121065128840929b47ec90187f085bf15342a585dd0bae53ea13ac2b705722b5a079c0f318cd06ee0db82df037609d2485cea702f23f1247bcd1b02ea05dc77b48d78bce17b4579485181d64bba420ce4319e10006a3c80008fd70fd4a1b85ae8fab33dc8a7459d87ea470214ac189030a3c9a063c90b0fd61f52049c34d069609ac1454055839a15d2000c59d000100b653294b0800323dc9a18001262e23dc01680550dc225344a8829d058a4fbc9bd809280ab0b245f68001262e35ac0168d691ada0b3468c862125720a5492088f727b2191402a8651018e235c18180e7223d01564208054818f214495c91be805b00b40638001129b35dc69a478d866620d2146c3f10519031e01683f11ada11a2016c00111ee1e344a693171ada35eca7c8029005a031c92081729af7187ca0b494d91ee1e346b692bc8f1b23dc9a18001262e35ac000931712a223dc555894d0f1923de47b8001132635a468c9403106923de0008d6d059223dc1f8853308d234d68c3864f233523de0009317132635ac68c82c90a3e05fc1cd818711ee2aac0a581a90e7e2fb40b6834b069a0b841238d349af305b41a64d7787e214cc1464d5d82da0d2a3edc7db0695354e8a584091e1134b675a81751f0d27862f485eb13c134a62f4872723d518b6070862c99ff3aac67f8d07830a34a267fc189030a05dc7854cfb829605147c34cf788563da2649d2952729319ea20807e97bf087c7e84bc7863620d25a8c44f22d11fbe78481751fb113962728a650fdd2aae1cd8175030d25364a68bc70c4a2aaa583c4e5080e29944ea84ef13b12a4e2ed85cf04ee34b40db4a5582ea3b1a16ec2dd00611fbe3f788df155528ee77d81751f991396782916b09ca3f524d5c6252289259e1bb907a928f18143058a5491af0d341a5826128060a2a43ed0211fd6189480940d78c4a44e2005c0d70015214614e91be8fdf25dc4b2887d12d90e6e7638f090c4a3bea0c3c1871f350a3645684dc830f3f643128fcc8307096c9824147a2d642dc312917c821742dc7cd8487213d028e0cf839a80df2584855406d80de01b41469092800351e446b81830fde028c0008851011e05cc085919a800300046b687ef1ad20b340a38d53128e4bbc1b381872459251e42880a28fdf060c3f788d78a720b223f7c7ef01460654428c61f09551fbe91180a284d3421c0bc8ebe83ef065425541838a6a0b220a3c6e50591028ea3c8c4f0145032e4a38b511e49028e00082c91ada35a416686e50a7214d428f86c90162060c0a3808f257a032c0ca8d53030e016c0514187869a0b1c11e8abc830700041648d6d016235a416686e50a7214d436494a11ad6061c14c4147859214d4a3b948725d6235c00082c91ada02c46b482cd0a7214d46a986c9028e1b9428f8183030f34943f74183919e09941058a4711ee319c0c181f7146e2f7c2d4859b030e214413441478f1a051c14148d780020b246b680b11ad20b3437285390a6a1b240cb8d251aa61fbe687805b1926279422789d48f1b25c44b5896912ce0e7c4ba414780b60ae451d400b828e002a0dcd1bb03720a2a0c3cea31a0e18940c389aa881733fc7e981751e050a0e46b817902ee3a72066d089030a3f82051cb71019a23dc5b88d0f050634aca2587ef0816028c3c6495799f63c3a46bcec502ea3e5a146c28d20a100066b693cb000121061f682f0800351e400082c90a6a1b2468785a780b626d20e5d477290d00060e5854b1ad600042cecd6d279515c625a86f0800351e40e5854b0a9a53e400885490d920b2428f85350a721fb46ae8de31d0636cc7408e71108239a4211800089cb05d446f41cb9ada51e49e582c91ad21b9429a81cb07ea35ac9b782991aee4ccc67c440180b629b2137c04511ad09a60ed826506f6233a0e5c2c90fda35b437285390a6a1b2425d859d04c209a412c8d190c42178c6278d5303960fb42b8840107fa13941378b23257a35745b285a703061b5c2018cf88b4f169c02d8eab19fe2a4c4ab842322b50fb61f694bc83971b940e5459d85921b9429a859d160e139c6a98cf696a306147ba4b07859235b46be8b5107ce14e42ce94fd257a4bf49a18d7911ee14d436484bb04da096c36c95030ada35746a98b068b3b2ebc96e859c96a30b24372853509b605842ce8b5109ce33de32b864f051633e41a586e3047233da5a8c1610b3a35f49a18d79059235b429c85350d9212ec136825b0c421b6430c861f25de2d44a81856d1aba060c2d3459d9afa4d0c6bc82c90a7223dc6b48d6d0dca)) (q (ReplayFast.packedGroup 6 0x1ecc3e4880b002631ec6aa86f308e220b427c87530b2a15846c24013a41a20cc3e587a30f3a20c428783590b861a0c1fc85eb089e21dc05a8e1f0eea091497d87a500920ec415d82bd046208bc2ca80b70ac21c6c6a4801327e611c4093810f05aa03e2405cd0319b220b42ca856119e51dd61ac87cb0ece08b415b922125a210842b5439d8d061dd440585e90c0e3014287839d283a199c654480b993e329c460920c8eeb0d644058c370a1e1dd2405c6830bd2181c8fd9307105e18dc7b9448f8bd247ec247882f0df2202a5b3cc831776313427d8471022612fc2434b078cce19946524ab58572029a54fc807284e5182446c35511192a7627d888695030ae400c42138426527a53fd1151ffe125c88e432f8a1e0cba4f6c54b11a252ec4f694d894ab0adc4dcc59b042d22d61b089b91169283634d866708e24d2ca0349ed877a215a4f3c36f1dd107b60f68aac8d5b17a435649d986861b1a4d5c35920c61b423efcde102ea36c214ac5d7029a112205fd1e1017d082e10582952072081483c40d781ae42623dbc5d30bb22cba290c7b70a421f7a4bcd2d926d62a8a14ac20d052925861888a7892a700d40198ea0921b19545bb830a87d70faca5e47df8fbe42d2471c441238e0afa10ad0cd20e60dec8484029842a00a405646d38da6423243ad0fd06ee4312050c0830141214e4988f109037445c0bc8edc8ec7167c3b140558bfa01523efc52b215d06d610881b528111ede85a85272159113646f844c86b70d6c4c747a78c461ea230bc07728010aa60f782a88b03160430b435b86ba0d6c4bc46eda9c62d82235c45709d611aa262c4eb098a1eda2abc5570dd91d1e5408a85072e29fa2cec85312a515d62ba859c8c2f185c293852922c1160629185808e4f01ec9cc46eda222149c88b4617a2ce14bc8b9459da2ea149c8bd45578a46155a2bac5230ae91606295852d22c515d629591768aaf14ac88940dd800e11cc06e4553835a269204ed383013912767eb81751e0d113622689dc8917507c67b43f58cf60d6416892a123110e4630b8d5107210f6e1888baa8727012c02882be86631a0444f42e386d252d214ec333032d09661aa91ee80b30d641ae8b668037016400d8259053a12d4245429d8bae1bc491b42598a92152c37789a5093a068c507401b8036467400d83db00b21af4245847704b24bca143c3931f51060e2f3941080370f6c14e80590036122c23b8267068a4e340c192bb24d20cc20c1c6ef0aae160200dc3db00b21adc23b92bb07b60164245834511c64e34130834304ce1adc35e86bb053a0ac41fa91f7256a006c8a28fcd21d241148b8855314760b8c4d3401b850e060c00d881b19910fd61fa93630b3a4d540ad868b058615d22c7d2a5052d160620382db005a27621edd28d07b513961dd8030888f163c3d343db8de251e42238059257e51ec14e850107b6129c272448b8b624cbc92884de888f0a7402c947b091649a43769479088d122e02c8477a6f64fbc26f418383062a742298cd0888f140458383ed23010f6e2809479018e0b6c01689e685b727b4296852322dd0a769f880588303229480d81811ee1029e2f4872725b101be14e91b080b301bc6a380a705b604dc1f892651eb2004401c85490a96124402c80a91d0e36d46f98de5088e0f6c022814502ea1bdc506872d033e1fea02cc0a705b604dc1f885d70bba016423b42db814e0fd49e8418388ae2a7206ec2db167d029e03780a707ea4d8c03c815b0b6e1a2c0c185010d761af423980dd0972160443a4183814e0fd49b180790b6e1a2c0ad80650fbe01bc28086bb0d7a11cc271816b167e12e416182db0b02060c2ba439b98c6026c66942ef81d646da0dbc2ef036d0e4e0ba8ed2866b29547cd41058a5206a206ec2fb02e60cd483240a7814e0fc4997846e814f01bc9978747014e4f2c0828df518ce2aac06e8bf4820b01bc3a38392814f01bc053815b0952140435d810481bb14a485580dd22e1029e0378747265e319c9e580a6872705fc633887d092251e40c38aab17ea0bdc29482e12156238c4b040a7873621f42488185153e51e429481871556029a14ac209041e245c186902482f73bbc0ba8fc2828f3f1c0ba8ef481bb18941bc8961007a449a053c0f7008a052c4b4812b0e5e1ccc38890ab05760ae406e80a7173a0e4ca4989aa821b4a0415f40a3852a53c2037d479091604345fc817b265e028c9b1816100de4f2c016919d11bd028e0a3890d01462ad20bdc48b17f24be499792b50fbe26ac0a393cb02f524360a3818702ee24325fccbf90bba46025fcc10d066311cc3778ce3142a0cc44c54bf5942627c254fcc6301362a7a140c0d50501244632e9206885b038c21647e18cfa1f82110c221122123e647c8c16856b17b415a44058bd610125cbc3df17e9082e1058bf8925b052c49644cf8436133a172c19105c921a6327814e88eb012c43443fb87f611d21d2c67107491c2e32f870a902f181440b4859800e216254ecd1f089e33aa486c97712da13b44b448a5830a062479040d781ae449a242c07f0f5e2292086c4850219122e8ce8464890f48ac333848a85874c64a4984b8821b043480c810d058646742339479230246741f68b0725f21f7c2038147030e319c4d58523090e334a201c051094a100a086c10d03d34cbc9e5410da33a) (ReplayFast.packedGroup 6 0x2f5468a81e386b210620a4d20d10661f2c3d1850f0d06113c05a8e1f0f4a0ec415e86f5016d043e22787aa8033006427f8c7b18fe19ec02c88b117162e045c8920d083220bc5a191971b8e1e1456d40bba436482200cc0bb09fe1e4400c8b8516f22e945c7805b0eca4be45cd401989fe0adc1b0810f1b8e00640f1835519b62c3c02d8f37056a4be42cf8cf480332c546688d0d013e016c27c8018821f0adc0a4825b0bd6043c227922886c3356c6828d3100b613e42f5810f089e4be43cb82911b1502ee3c880ba85bf0d8445a88b10d06315a05dc4ff05be0d6405d83951b8e0e743898833105e465c3c28ad515a24d8427c83f9089e1eac579439d96ea101456e439586b20ca4389883305522cdc59d84f907f2113c3b287ab16810ca65a28b9308322e3205dcb8316f602ec23f8dc716710b7e1b0822d05be371c15b83290eb61fcc45a91a9072a143c70f8cdc872b2c4c3aa8ccc85bf0d8411682b706521fcc16f8e1f116a0bb666b8bd10832337216fc361116a342c5ea84191a290aee5b7840515ad02ee05d8b6a855319ec44e4295a826488212dd23317ad05269198bd28177101456940138176305400987bb052a0e743dd8295002602ec30f86c907fa0aa415d86e1230e064c327864d087a06548cd9493095614cc2308d61078e00bc0fc8c591896320425f9115069a0d2c16f825b048e353417085af03ee18b4810904b229641a48bc814907c50aee02d8c4a8553161c62542958176004c3dd82bb190a30a49f38c7d0bd6181c22580c507fa536414a949305521a346b394c528ee14dc1ca889d09020ffc5dc859503ee1fcc00382df0ae618aca3482ed13090aa6a6c8051018a4f9c6428c2918fa17ac303844b0c460ef41ca83ff0fe618ac1588857047708ec15443ffa3061c4c64043e387b217c21cad26f19090aee05d82bb089649b463e8c2916b617ac1168c850c2a31f491083290fe50b7e1a6933306950aee3dd801301760aec3468c7d0dd2150416f8d6d1ad235ac0a793cb05962aaa15dc61b09560e4c1fe844120320ef442b802b24da1ba42a0945d13cd07de23c8ac281771eec00980bb073a0aec0fb8c11090e0ffc41288230ebe1ecc3e48c090cfe0e520fbc4870c3e1b2463d8ca919222da436f873b0c221b8422581f685770aec1ceca4513260cae32792ec85770aec60e84fd18aa221c5a742bb873a0f8c2fa84fd05760cac5ab42bb8576221c5a6878b16a90f8e5a48c25153a306a1cec39d18f5095612a83e284a7197434940bb84a631fc1298c1704a6004c3dd8c5b0bd2106c4738c4d09f61ab402d8887104a2d743ce80c50c4630aca6c93e72926112c231840f084208d486b8c710e6a0e5c20b85a10b46130420880bb1ec110861a680b1275a2bf2207c47109f623e41a58bbb1c9e447408984211419094e009825318220ff4247862327ce112c62a8683188e309433384fb0bea206435385c5104a1e7420a840f013e0e5c57b87a918d5123e5ab86cd188d094e009848f18121a0c12993e708960ff431186070b7a199c5838c890f5213f455a8b008b7b4f9c22594d900a20eac30385e923d6536c41283530ee61f2c31582b119ca078438689ed181d094e26491fb106620bc3e586f923d6199c3348b0717822d8438c82530b2a158458044c986ba2d1a247c48f187e199c264857b8cf6315a247c6070bd21a0c2478ac129b201441fe86370cce19a4332857b103a48ac27484fd233651dc4258bcb19aa195c34287ac8af70d64401448f86b2123a1cacb47180e13ec25f88db072a4ab4089838f181a2e9c9998ae7196a300a1ffcbb107fe13ec64444c98c0e17a456044958cf61a0c65844878cce197465444558c0a166c149857b03c20eac5204421892a121a20ec4fb18350a3e33d9198824f184c40c40138026049c62c8c7d051e4c5c63b8c8118760e7c625428f8d921cec62541e38bd6043c3f98e1e824f004c0938c0903c6264c98b8c550bd20a3ca3088250f96314c2cd8719169d0a3e5c98a9d1a75078e36481e30e7634e20f1c6c9051e0dac14c873b1a7630bc30481e2851f1b2414788e90e76107469d81e3923634dc48e81e2883b23a468a8b7d14aa344a147c6c90c321a1c39d888d170d049e0098127051e4c5c6078c110bd2301454f8c12851f1b24147873b194d0a3e36485e9051e0dac14c8c0f0e76301454f8ca8851f1b24602873b19522d842f49461104a1f2c15b8e1f1805049e009812718f6107421089930cba2d5c6398c370a8e0a3c61244218026049c1d6c6c9075910763649317075b1cec623412785761b241d689930e76306c6228c2d024e31221d6c5e90d3623a41ce9461104a20743b991ab075a2d2c4038b54875b1f2c3b3822d06aa0adc9108577165a4e543ec842118690e765ac8c2709fa221a15dd3170d0e291430c86c9111a085e39d8b4c83c7151c34d85e90cba166c33e91eb042e209441187730f961f24149857b0c4e52ac34981ff075a115420e81550e0a1f643ab822d045e078a093c4fd089e205a07cd107220a125c7fc40138026316c62c8c551812181c61f84fb18ae19ec40c4013802603e4642410fa3560d542bb84c881f331fc61e85e9189a2d9c615860909fa4ddc2278825014e1e7415c842f071e16342de4013873a3054374817f1876143c906911d106620c41a5834d2516))) (q (q (ReplayFast.packedGroup 6 0x4c614c92690d12535403b932f297d022e934883d117a022c09881ba82bb0c4491f4131858a03b425a8b2e8027357400981930652262c194801303260644378831b0a3e1b24248817f0a6a14dc5b8873b10ea0ef40a983dd099643247a187bd084e1472009c6f10a3e0ca434486c902fe004c1b486d90696021c0ca892b119214e402d831b069204c47a180d9218504c618d8349218e3fb40ae8f9c810f048c090938d0261004e18d832924d21a2414c8013032e53549fa808700ee52fc29a82831d460dd412d43e396da2e2c2278b7a877b1cec1a443b1847217fc4c18d110bc50e7688984991ff90e5615b80a686c350e479a434986223122196c6f122d50ca60d181108603140c229919085db14bc88642e99dfa53ac76c42df8926126c7fd42d58bce0d22169c39102ee34aa15ecf9902ee42d215ac2b520e90aee75e817920e90ad60bb8f8e84b7096c7d281751d9d096e0bb81791d3d09169e58d611ada150211dc2b3163908c618d896684434f6c76441e386663a8a0e6c6830af505f6304859b05d10526354937f26ee2c32088c16d001902ee02d8cda8057016c68640138df6048c03994d4801b1eec0098bed001a1eec0098019005602ec27f919b0462042ea4c802c801b1eec01581cd00261eec00c802b0216003427f919b0cae193c088400d8f76004c00c802b021602eca4c872b09fe05ac8cd847b28ee0b14006814902fa0ae404f8ec51d7e13e435a88f116c209cca028ca482fb13fc1628b01159e13e41ae82b7292d05266548b05146e51b2006ca2511d6324457f800d1a860ad464640df81be1e52085c1e3017702ec659810b092a32c40a4931116c50526657835d056e5014a718cad106e1bfca798bc31b8e0d142b093330a6e0b4c2ed8842817702ec085d1a1029102ee98881cd092a304426491fb1a0217fc05d817d0215073602d8caa82fb20c43e487b309f213fc8cd864902fa2f2459a940511262f120bec82f0e7220c43d988330f9617ac27c8471022619bc46d817d16d21024910410b99222ef45af84bf144a537c9c891888177329c5b08ca90dda2f041ae82b711dd00ae3dd801317da006400987bb021600ac63f84ff07fa31ec33d9199039a078c27f83fd233631ec33d9199039a193c32b811116e65264162805901762e4456d84f9065a027c762877706f6234a0e6cdc7181611fc5a1410b805613fc1fe919b28ee193c3298d57124e34e4425868323322e2c062862329b24f9ca6294bb07ca118c11d81ef04420c02015c02b039a13fc8cd8dc70cae193c0858111058a09145ca8b1f15c20d5402d8761216d091616f82ba821713fc0b5919b0c9e195c08884ff1b8e0b1423d9477048a2b8402d92f904620e9c08542459b8e1a0c8cc8244822351dc1fe862329b21eb4028811110950916122825b056b17ec139425b90f2101444d424586b20e7438984bf105e127c8cb878515e508c632988690a79073601581cd07fa05240f18c0b00b60b7c5c9847f1679073601584ff233619240e687db247507365f581e3039a016a0f1cbeb09fe0d1ca4c8d0e839b13fc8cd82df0d060ff42388c0b03c612fc3038649046213e48ee824504b63f3c0898891109601540e68fa123ed096ea3b87ed288e01544254245913a2d02118c89d166d08be6b6853a83c70d64194411b97d64f2c020402b805634fc303811b17b2527444e414989fe466c91d86490fb500ae015811b89fe0ff48cd94771b8e195c327811b0c464da43d6805110ae044608890668237313416f8b6d080a2b52015c4ff07fa2fac0158623181602741a38d0e805700ac087cd5b17c248cc5c7402b8c0e1a0c16f889d1675006600987bb17da00ac00c8c108057006400987bb0056330c6558ca309fe016c97c8c950eca32f2015c7bb002600640158c090a1e4834419879d0f9613fc60185eb089e4bec2ca8e1f089e0fe42f5810f09f223c4654884b0a1a5344652887b1601043e20a809906f63aac40d808d21e100ae64b8c9911da321c6508471097e13e427f947723ba212c64e8027005617ec338843504e604841a38bbf00aa044ca238fce8033004c3dd8bed003102ee114822d15b5006600987bb021e006463f84ff1b8e51dc626805b25f252641d3811b029208a415c80bb1855052658f8b31161e2bcc25f867f156d006608784ff1b8e006463d867b06b230dc30991f9105e465c9674019821e13fc6e380190c0e078c1ac8149045217b415c888f1e6e4fe43158099083e112c75594790a75052627f8dc715de13fc6e381e304fe05fc0a48ae883c730bc1ac868323f620bc8cb878515d502ee27c80bb1db5046e6688b150d963482087c10f18fe046c0f18be508fe31ea0f1cbb503c6046e6168c3f175a0b441ac90631e35043e08784ff045e34fc6b78be700b6044c188811b09f23382117c4ff189a11c411784bf00b64be411889ad17a647745fb4231989a1a7c1688113045e12fc33f847109fe1c2c02d92f924b622fa117c4ff28ee257c544884b00b600ac97c81211a0a362c1d38758821f006412d822f0c0e05fc1ac871310660aa41188bd9179a1d9427c83f9021e2f8a118c607055209fc0a48ba8845f09fc0bf835905da315c0a4c5eb06b209141178231089e0fe430386830a1e48343d2883300861e7443b814905aa26aa12dc25b0c0e0aa45d5425b9a16) (ReplayFast.packedGroup 6 0x4401c85df0a9217442a5854f0a9a09ec2d790491c720f7c02e86f70e2e03f40e28031027202041e580e503a239240198e2e8187150410780931c9620f406181c31c9609020e1c6550a92153c246830b0385030e32685d70186345a1ecc84119dd083e4978ddd0126099c2ef85490ba2152c2a780a907b2024c107939287b32c9c813824707b237a471c844687b3087c32a85490a9e2c9c3238dd8871715242a58d4481eb366c0554093812637d407a41d19ce23a0ca298dc481eb194c32684b30126152c2a681c502720f2c072883d14de06644db409381261504326854b0a9a20f420b80f508ea04e426a93fd078a01ec92e40f58c9a175c07a80c3818611b408cc6e30dd1030e329864d096600442a4854b0a9a04e41e580e5018611ba07ac6530c9a12cc0548ddd04ce147c00880390bbe17442a5854d069a0d2c13b82e103a20bcc1c5808f288a20a41ef80f507b2017437487030d921c8c08c83cb0836377c008803901521bdc3a887df0332146a08ccdaf00b604621ecc5d70bba15242a5854d294a16d4220807725790e2e0b186530c9a12cc2a5854d02720f2c07283d9018715342a5813907961d041f580c30809024e497820f0caa105c049420fa72e4f2a101c21f2751080617a838a80bb017410782031c0d017671d82011c25010e021805d0c1d093670c80110a9236946fc824d1c990e2e2ef85d111720e2a23cc011071e17442a7821b236511be4eb8a01072e27ba0e1c27b00220e3c2a48cb91bf2276c4d081c312fd111e6fc85f11c110f663268653095e520407289b68483392472682411ba5010e02480431b7d099e00883d707b239b20b2d0492725057e0af80ed04ce0592214c5050a12243a20cc501096a4b1a13ec5d10c8e09f220bc54f0a9a05c43a1441186be32fa202c19915290fae008838f122605d46db43df808e01146f3426b84d6133a1edc06900c611ba1eacd7518c50ee600f806502390ec603480670b810dee31c828a86df19441454361810a2352191cc7b158e2b2452b830d8cf628aa176c96114bd0b4e53c867b14f90af60ba8ed081a303444ab42a78a960ff49c242858036000213fc27f11062ac213fc915151d016602c836084e322ac3fd88a880270c6c009426181d618f211bc3df07ae452a0d5c333068d004e10581ab002613fc5f5853f1ac200b2105c1a30f7506ae6ae801317d606ac0f7ce29008107a6143947b219506ae0d58cf90026259a0e3ccf912cd06ae009883482af358402041339f5a05d476b410f87721012083cf9b02ee42da079c1870ff621f2068c17902ee3a22036c83d2976216a02cc28503d1002e85f800b20f90156885852705d9004e20b8009865211e40b68beb00da343c1a586b1068e059c8c085dd0bb251dc8ce8eab00aa13442698539288e23dc009924504c2096c998935500120f6c211890a80270ca423c816d00262fac0368d0f068e46042ec85e1175e0164025819510963a8c0d982a7021d0166036832908f205b40098beb1a1e0d1c8c08baf050646741a580550a7223dc1ff9477288e134c26886b10bb217842e980f3081603443128ea326ca0162079c7eb085203ca068d2c5061a3b941b74055865211e40b6801317d601b4687834b0d620d1c8c085d90bc211cc29d827106360fac02681330322064c12d884b1d46437402a810f05560abc3cd81ef08160ec41ac8311182501b6194847917d646042ee85d90bc2174c0b68013203238f4a4c87b7109601d403980ed064601b45948237061a3b941b782d280db004c19484791ac214ec37491810bba1edc0398075064638f442581ab28ee511c07680d100ee5264123901917d6059c2ec816d233a09ac3588f8d00aa16e4004806d03260dbc13f8bef020e055c5cb836d06f6439a083c26f148e082c08381c718f6210449b84f907aa0f6c1bd840f0579071e0e382b5062210620e3c7050e9a07941bd86250b3e071c81a4107820e0f6c1bd8c9a820f0f540bb8fa680db0ca423c919d02da46042ec85dd02ce40646b0853b0f6e004c37486b100ea52641358073064603b45f58cf126ca41940878107165601b2004c473094a00242088107088d11e600984ff0dd109c629d84b3235a12c212fc25f04e2178a222ca3718f510f61c984e5057d1086322864909650d261a48bac880b08d42028276883f19ec3408c7480db448c7ab88fd225e01b42138b3888332fc45da441780261bba208c4a50941103e20787d487232cac1c843db87b630e2207c423084e3d92019c6910c7d000e01a8033000604ac74d4405a6ca477c15243ff805631fc22780ba821f1bbc0db8c7f00b6043c65543bd884e3d8a1d8cbb517e22eda144cf7d02ea3ac2005cf4f1fee002c82c41e985123cb20ddc4b5076106de1ac84c882bb3ebc0ba8ed88263431c0bb8f9c80270ca4009808b8c3e523c8ce83fd03260654222892b0a6e2fea009c01301161b940d184c718c5022e00986c90e762eb2009c32924d21a2400986e5010e022c09883690326057435886b5068e12d417d892b08e6460445e932f269206dc2f087b71165057668781e9125504c6045898b0651022e00986e50d6e1acc357813106d21b641948689010e0c6c0ae8e2f04420bec3e0808a8263004c35b83290d12021c372813103220c6c0ae82211f3a43247a18d6102262dc40d184271a11)) (q (ReplayFast.packedGroup 6 0x82633e820e813746fc00880e90b1d0026004809a80b31a0c40c4009801237d428f854100b205b4104800c841f181451f420992561ba2101c05b154d080680a8189030a3c7a0fecab1241a2a620f3c60701864c4c96c41a18d920682050c0a10b3625c2004c0090137026c2a041d980b627ea0e1c05b13f100260048541075a1ba209cc01314ed01be37486c90e950026037851f0a82070c02c816d0012003442c8011001a11cc00384e90dd224ac344929724d2022ca73813503261b8c1d588e90b9e15b47a681d903fa34bc0f38a93056218a43fb87f50fca1be496c8139273631da0fec1d91c524f2c9cb858883ef062c46e41dd869a0c0a0ecc73b126d02a60b281c50b3602a20e8c31b05da05940e2859b057a3e9a0e2c73b1541059639d8aa4826704cc0b28d2e81cb23a496c88250f96189c96d80e4838727fc2a041af8d1611f44278bee82fb05f454592091485009e058902700ea009a0d6c359135d06864bc881d230632fc05741658c4a16120afc0850b09034e069882f029b1be44bc40d394d6483453740af8c0e030c8fc40a981a6021405481490e762a9a054c82510461f2c3e486290c162964527882d14a1021e0b6801880df13a4054854102da01bc05786e90d9249a404340af8a82002400388590dd21a2494b808b14e224242e7933a81271c4c9128c7480df05b428f800d0126165405784e900de241430389c3029a43dc05f414d80de270c4d885e9017e209441187cb0f924d344d993e70f9a26dc41688f282731cec6ac41378dd2150208cd205269903d6535844f14d102fe5d886670cba27e2057cc7b13ba28b44fb875d1409009e80c80af01620a9401380be81cb0f8c5288a4d0eba2962069cc7b155e2b1c551875d1519030e33d8683156102a62a08059013502864ba896b12ca25a43ae897681371ba4049c6c90e7626d2043c73b132a27244fb888713f501662a081990dd21b2420040578dd2021c16b80570efa13849d18a1080af004416b80070dd2138427180591422471436a93a30b5e015c9eb40878dd21b2404381710636138c04980810441024e05793cb047207c430b861905e1021e37483510472138c1998171053216bc0f882f10bfa02ac36a862100b2158c57282768103016c1a4406f946628d450589e30eba27f202ec8871331016600884e126b5015e2af828a809f016c4fe400b80160164525404380b62aa2001c057000500e625d852080671b9463f403181a60282012c4730712100a008c5dd0ca6139c008802507620144026864d0ca615242a587990fa6039449f8935127224ec2cc93d2804b00441d88051009e013432686530a961e6401285330a6e03940d740258bae004402585dd00a21124329864d0f320ec402685490a96009429a80e5127e24e449d890f0b320eba012c0110ca619343cc806500d2136c2a04011812600c400880250c9a175c2ee86550072017425a8b77008600cc1828087029a0b1437782c100de1b8a02ec05d0071010e0498081008600c400880251b9e318c7998c311c99024e018801104060204021802501361adc049409b8de2024ea268ccb18c502060218031004a0e046e787ba806300c401c86b7096a024c96380808073510c01c40938086510c0128dcf035a393401294430086373c0d694570061010e00880250c9a194c164926507ce473a018c03100860206a21801102ca177c2e882790499010e00880250bae510c01c864d0dd61b8c02182fd19f1010e32685d70dc600c42e885df04ee349201cc011004a00e414d8e851d0e39fc29381ac806324bc008c0250062024c00880811c96010c25a8b77121a26a425a890d0a92152c0198bdf1b9e0f54726401180220e3c32685d70bba194c2a58cc5070233046e783e918c6026c6a0839b095e11046008d3307663422018c5df0ba2510c040809304f200c41264093a88602040498031096a010e02e80428127510c049865501020c1c6f4845f1c99024e04094430086009404985710061024e04086550616022407a408180861adc02ec0250de1010ea2180250072106448f8da28073154c74285291ce900ce25a81fc806319542a4854f00ba0772012c0310a6e39440198031004a0e0429b85330a3e2e2410185ef289a37d41c080110072152c054944f029a33f402180e51ba235940d08e10804b00c401985371ca214dc012808104fa3c4a040c2011e25009672893b9004a4b4c7894033806214cc29b8092806300442a4854b006214d40408033023233140618e86823314d4728808d1e25030e73a8db50a4a10241ec4033810200c429a891f0065020604080310a6a3942040c0310a6a0204046815f1e250206a3d85350a9e02041358f128103526429a854b0a92175c2d7813700220e3c6e480a90c9a232427481d918f619ec2a585490b5e004401c838f0c9a194c32a8647048e12d46f28ba11d0e337c702814b041202040fb894b0eda0792049c011071e32dc4d280818a92152c49b838a80bb11e4183403189fe00c2019c5490a9616bc6d14031806637d42a08033041e024c2a7854d1c96377423a81030062020402e81c3141e39c4741842d1b89017632685d70caa4e3c183803d023100ce0618093041e00cc32a813916ee01745bb86550c8e087c6ec41399abe4e4a02ec30517d500ce329864d09661b0405482670a3e) (q (ReplayFast.packedGroup 6 0x29ec0508df5017f01041af93271dd101ee0538029001214dc27480bf03322a9c55981fd00f62a6a05fc537089613a41fe819915222a9c5598ac71596030c23884bf0c0e17ac8ee80bf157e1e9c5138a5b0f4218aa05fd2c7277a2922053c0291909024e97780a280f712fc287917680b337d4051402f81d6028a014c029001214dc274802f00b24d5c4e2827701a6258a02cc07700f620748c1847308965084144841f00b205b4120405994ee2554049402f8052002429b84e900b211cc05f80a717d63584009935701a6497409c814d0962108425987ef07ca524c3458469078a039c03a802f29464a72053d35709d235849e7849d008202a4412881d0f3a1dcc3e59183027a21640b6841f069a029c395835904cd029e2258607014e024c1588353036e046c0c8810e827b4d5c23980d324ba4c9c1698a79096212cc1f2868b078a29dc1db85e914d63e2c0be411b896209840cb40bf80b200a4004853709d2358405f81df002611cca10844b083e29dc30380a729b60ac41a98230817f11cca108463083e02fc53b816d1822227c63940bf88e6508422585e90c0e02fc0b692d9104a20743e591830c56024c1588353036e234403640bf88e6508405f92d9103a460c2088092817f181c2f484732842112c0b780bf0cba2ec4412881d0f96460c315809305620d4c7c5811b25ca259a08dc2b10962028421c843723ea0bfa05fc607089629e40508df524ba010403c80a7264e0cdc19f949f146e428c97281b8814312c421c80a280b331fc01480090a6e13a405f935700b2004c08d4059a6ae02845d888250f9617a4225811b10b2307c31387290b2a31346158c3d15fa01642c685611b15046e0698a7c817f11cc22584e9284202fa069c0eb24ba028a05fcc2b1906016640b8c788053002429b844b09d200a403b80bf01a601ec482881d230601644ee8a0512e627dc63d94e3241a2b1425f899b13d2286c88a816d07fa1e9c1a6405980ee01ec40e918310461f2441287cb120a181c8fd862b06a60ac408d816d00b2270410a89b682370dd44b589690de625d2069c029138902fe014807709d202be4e280af00f6241415240af940a27dc1af86830cce2f3a014c51f09d20444150802901a613a4004851f02220a84014853714ee358427080af06360bb45f58286815f147c08884d525b220748c180af06a617a42258607104a1f2c31582b110461f240f381a108c6030c09b8f8b0d1a0bfc11e90a303da162c472827f0cba046c6968163061e1a5c24b80bf1479046e6af803e8053147c08880090a6e04f4150851f0222002429b846108c613a46b084e109aa028c08d802925de07740e68a7683bb0a5c9938040839b023c0e683fd279e03f403c8173026e077434682fb1f160a940a442fba64e0a8c3a2895d0b2104f69ab813c82372fac08d9327052d05362f4844b0b2a4bec0a687f4857b214405142a18a3e044414fc19914f90a5e24e82971a5904f6075813d014503ae07592bc852f063c774428993c628bc51988171451004600893d684bf004412f427b802252ea137c01110090936008935a844300446a6420180220a820fcc011117903be00880ee83ef004418441dd80224caa0ebc01129cd053e008814e8123004404841d1802241920e2c0111c69057e00892f282bb00448eb413780221dba099c011052d048e00882fa8243004414f411f8022047a072c0110cb1032e2f492fa817f181c55a40a9a6fe4b6463d40a18cba199c6ad400b8c0e18346c6400989d200241c7800b026e1b24a49854103b201dc03d88250f3a016c6bd80a080bb0174511405993ee27bc4e4860700b102864ea89f7085e2792040c0a112e901ee35580bf25d101de2f485f513b901be12689dc80af19ec4e0400b8012147c09b9493252e044409b85410012524c28f84e909c61384a7e80cb00160edc1d1807700f60fbc9e592bd24ba2d94496826f00ae0c2c1a58d6311ba34bc110815d12a6075c1444057869a0774099806e8017004400481370a82138c270812129264a5c27494fd0196015c97586c909aa02a400583510246057c12f86210102080c0378165038a17a42cd80e482bf1504040815e82474a0c95e86210f52048a040c31b0a820204132415f83a201ba005d493252e135418d92eb09c653f4916833d250607e40af8e2900164a0c26a831b02c605bc15e415f863608840fb82ec81530044a4994fd01964a5c97581710d921dbc16b8f8b0daa52640af93d70bca18042b4828b272e15bc06491f5033202a20afc325245a07dc162815f0e55048636c83891076159c33b40cb8022524c94b86c91bea09ec0908d5f279e1dbc0b8807b00f201cc34386d70daa0e8c06485b71f1600bc2d881f523ea0e2c9eb85e50152233c065820104ca1a4422240a9815201ba1c5c30300150e2600886d715710e0656f8584864707c4555430b876e3d441d34133a9320edc1d1807700fa0fbc166813285ff021419142c180820cfc18d82ed050d0af6a1a830283ef07dc31a412380ee0ea2090c1212952048a152c81d06be0bfa13ec3fd20fd09ee1db84cd279d09de4e0867b1366184c40c826b82da26ba120c41b135e227c1204267a44a47e43098c3483fb2b2c552871503f9085625f86f3061e0852126c9c7110e264202ec05d181d09064d994211379083e303871f25b1) (ReplayFast.packedGroup 6 0x91c6b081411d8d05160d980170326500c4b341158366051485d8125001e1eec0d994791f360554059817f0a520a748558d611d8e00c420d842b0a0614248528a0b262e2c8a018d48b00621c6c1238725068e0b8408a41b3a17642cc293810682ab003c10541018a4e318c8bf8c4080fb004c4c7403783660be200bc07d04963e6c01b8101216605540bf800f032606547f590bb1e82125c29380d5002e2404855872d1ac21cf419a81a8823f1c3c083c00f0f750236a63909e80fb00dc1878966806f1dc401b40798a5242ea01bd07b00f200dc85d4079866a02348464037a0f63b1c06d821b205a00dc03a807d00f2200482a8047044642f40fd817f020e0404859410782a60f8429381da820301f403c800f09bd017625484a3023d003e01e805d1fd6147c08390b30a6642ec8558189039a04040e58f41084e06dc25390a507a2003c3e38516839706440ef4101839a041c859805d1fd637d47cd814b0a6642ac07181892176147c0d4873d0f1e072c26884a7214a108c0ce810103e6427a0e6c4910397041c85981b780ba05166278fea820f01747f5804d0976002202ec51f024a00f40c4805d215614cc85d90b3092e041c004804b02b22194006829d2119041e01e805d215614cc85990bb092e00240ac884c80bb017422594790a81017607181450312147c7cd805d066a03f60d48b990e7901767cd80fd2166406485d80e3028a062428f8f41084e01740d482ad0e79017685d810709364294248844b0a3e423402e833321320ddc9e59499067e366c83d405d801a0edc02e9486820f42ec0c4851f0ff61cdc3bf90191e82109c28b40fd889612ec2a040ad870602b201ed0b7036e041c0f781cb0296079c0838161039a03f40c4803d129e3fac08a87230e7e06a46b481ec807b001c24882f71fd600f425184a92132240c07241ef9abe3e6a0f3d0b7216614ac0f341ed81c6035485580151e81079e29e87ba839b0b840e5c31b020f03f40c4896312ce41ec0a880fd216e06240ca81931e823fac85d80d5039a1cf439690bb055a04bc20d842b0922125c85281cb216503f685b810702f24234763808d01fa079c3eb896683cf041c85b908d011a004c00381791d8e40647a08967066642ec291800d230246742e98d610d7e42ac29f8427198e31820c4d2a902fe42ec0c4818b1e82426408192e5011e1e340b941df8c72406419a41dd828a052c7f586391f3507362918280836f148c85d41b5836a3d2c872842521c106d60da8f4508463d1a0dac427191501c60388ff0834b0c6479141a1906620c43e587c90c4e150c349417d8936124c80b4169a51200040b1c0090a7901be2cd85971975010e0378043211a4dec9e781ee82b30134951414d86aa324c12c41478bda0ae403dc75f0f9601ea09ec6051371046e3728992821f0ae457440f986222b8a06cc1b50422086467240d38cba19eca6d40c3801214ea05fd1970df2222412c40af8a8a167c2e640818b36323a03bc1a500ed01ee34781bf074901de0db8b5c801f0364212800e80e3126424b90e080df297415b8ac880bb12ac15f861b29f100a6004802900b3000453b4029801235a46b68533097613a402c82d300ba29dc4b192d914f2208c3e48253048a165401482cd28f20b0202eca77034229f202cd34309d2028ca3c901903ba01dc057402f86be44dc0c29004805351e4555400989fe0022005d1850e250026004800b0052016429b8993262e13a4037807b00e2263c4e189bf11d200bc02e407b801214dc005802900b2147c006868914e252d2037c9930896147c944811100e2263c4e1865d00de18444df4071946231ec4e788871339016629b899306d20b8c3708169116e33b4673815926f6259a017c2b70b362442014c059001200a429b800b262e01c4495802f010225ca038c10302e601c49ab925c80e34c5c230861f251201c2017c0090a6e002c014805909c2138c1db9317125600bc230861f230e1b8403880a3078e194433c8173040203f42f289b7014e0d2c1a6826d14221584145830f1382270c32e946110461f2437989f50d2901660048537001600a49208059057a258a02cc4d524ba4b9ca5a937b0f1900a603d80090a6e002c98b84e900520edc2c18058814f03e416f839c80b34a5c6b09357279e497401780a714dd00a692080eb262e112c9ab925d014629ec014805914ed028613c8380805300a463d407b801214dc005931708c2187c23192890dc23584492807100f602841b383b702e631641e380fd014f1274696849b028d0286a3580a314f501ee30f9317251201c43708925089613a41c280a102e603f40538a7700f629d2053cd61093a061469640a1a5121b84492931708960c94920946b01460164395407b902e29a202cc65d0bd2251c5d888250f962c0c313402994b2251c1ca400b801600a44e1400b80b2147c0888029001214dc005801310b2321420f844b09d24d5c6b0816d279e30a4625926f187601047748d27069a064c41984b10f3a1dcc1d59493052232049998d8119d231f2005c0590026147c08880290012112c42c816d18523214005841f00f6536493783ab23f220cc3b98c8118fa082463b407b990a320463e8c770bd6166c60a92fb24da53743f940598052270c0148a7b00f6002429b8029014e02846b080eb00b202fa050c5371ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x19e00c827280cb006442a406380321eba028c0190e85013600c8846809700641214043803220e2011c01900fd008601087ba803b1a8400e40218346258a00fc4fb14d9007653d801d0d921cec536401d8bd24a2469a931714de135453c84e914ea19743f386ab0dba20943b98208803320fc021801900461b941054019803a028441f821900422194009804b00a2007c15f890f127a010c03180670a3e00641a08365059607743ee401d8086012c028801f057e008410c883f009a00744308013010e028200ec01f00a2012c0638173003a06340b9801d12b61eec0ac815e803b008400f806500a2012c034850f003a029c3dd80b509ba0e6205ac021032d029e41f80130086012c028801f057e008402680878a3e00640438341014d007690688330f46012c028804d003e143c0d2883f0026010c15f802100c60074033815f0a3e0064043834107320d9424c80ab059602d40dd810f0281057e010806500d21eec26e815e82e7012c028801f057e008410c806500c6019c03488730be6007c10c8051009621b40438399097e218a043c0210fd9010e0258051003e0afc0108219107e0194031806700d223640b9808702222194430887110e6010c906882f0df22ec43338862810f20fc010821902e6012c028801f057e0194031806700d21ed40d9808710ca24ec009801903e607144ac81cb1f160b2c0f78c9a8367012c028801f057e232a043c8d9004200043da8219003e01440438867076606cc8a8844f10bd06ce00f80510096072424b81e6810f20fc01081730096014400f82bf010d05ce0d1883e82bf007c028804b009a114c0db81a482b3147c0258051003e0afc01082011282140c48c402180a2013425882190042056443081b3003e20fc028804b10c6031c42f853509f205520acc01f072500863e080208047014400f804b057e085a010c04b0366013441f83b902b2014400f82bf00260194010802300ce01a4190847311960e8c25c80c70ca21a2c29a86e9060e0a2c2db8dc70d6a46ca050c20b107d007e00f821a808708640fe401fa9920f6c41f801f003a089c0b9833306760864435835300c60144025806700d202ac234885f11c218c4153815f008617ac1dc886308b6219c16580a109f6077a113c51f107e018c034816d001a05642398533233611a210dc85d0433066441f4217818e232a10ac14f060d080621487ba83fb20fc27d886283e70da400c41ef9252222c15988a683db0adc69441c586ce1b9c2d981c483cf0ef48a641df8cce1a8a0eec2b7114107369f487f30d9d072e49e859b127d0726028804b009a40242138f1c836f0c7c8a841b380ca01a426f8158832f24f425e89268283014402581412141063602d893283131824986410982120b740b94155881e203a0a2c67b28321c4a0a0cf3d084a429a08fc2b3130d046e11d8b9080df01bc60740c5856e263a01cc039215a148c857408b8d6a155a013c08b25961a1c08f80b3023605049888027138231d457c82b90c0a08a46138edb0ffe4c2a013c61f011649a41b592cb0d0e047c00080b32622050434f811b0cf205142f680c518a626f426180271846027c27982e8828b187c045836b25961a1c08f80b32622050434f867915ea03142f58ae8828302cc045836b028a05049888154828b27040a28c1282ab25ec57381458c76004a0a0c11f01164b2c343816d29b24f9c60783ab08960ae40a2411b811602cc08d87ba8117022c00989bf0116004c0b681408117047c05981550dca022c3dd81a3136226d44c789b7138217ac22b84eb0cfe11c49339221137607243fb4155814a4c5c94491a1022226d44de89b7138225ec25f88c2823f047c19489be829b004c4df41458b3608243dc85ba8283263c4d789c12466267a08ac3872665041e009899e8167187c08a8107016631840d189be820f02cc28f80fb822226fa059c0b313264b2c19586f08167187c07d810701661b240a040b3856e02ca0a0c217014a4a24088898e816717a434f860b045a0d540a091e90c6618dc0a6825901661de43e587d924420fdc8fe4141845a182c34f8825103a1d9c3e591ab0ad648842bb80b30896110a083c107023e04444e1413b800e1ebc072412ba112149c842411f8c3e0456045923681f703ec083c51f0b5903ee0b686c9180e1cec9448111135d037e00989ae818b11543f287f7018a037c59682250861037e2a386050b3611543f187e5063a1fdc1fb8b10817317ac22b829528c9023620480de8107067c3dd4079a442263a02ec35f182d00f6162800e8063089c0a34017802209ba00ac0fb00ba04ea007c11f002e42cc007801505de3d0200ac0791d8e005c85980150312003c0188feb2686040c0ad882121761244852842b29161c6c3c38313011900c603c8ec70106005c859803d28f23e6c06d8155002a07740c4800f01ee00c4248812b0e661c7405c841b265e2312018c3f109ae4b8c393841b106a259c199803080f305540c48015001e3584855807912d9005e0078101217500560d981070e1e04547a08017002a05844b38115032a3d0208ac11502823fac0c986d2828342ec08a81b328f23e6c06a800f106a058426f83cd07ce06348524115822a12440d994791f36052c0aa80d5016605fc85d81451fd6065c3fd82f70e5e1cb417087110e7a06a429481ab2156) (ReplayFast.packedGroup 6 0x1be428680cb112e16544f9856103fa268a005c153105e1be444b800b1301015e03c805713f101e602a89c480af07cc44b4055805201542808159262e26f44d98029136a015c518859b0cc218242f5934d073e1fdc50487e50f921a24239848880af0804014805509d214040ac931713660fe44da805700f218243338817015e165444b86110e5220944c7898925720d9c2fe8561069605ca057c9b3136a17ac08c889680f3287450f88171431015e2a8866d02c5015602a8029146201544d9820100ae01e427b8897104a1e74217838f015e1b240e140afa2d61dec9ab8001279e538203cc05513f1015e02a80291366015c4f884f1042e16fc0b6898f110e272202bc4f70cce318c43f82170b7e263a02ac9b5005226cc100805700aa11941964055936600a402b82010d92015440b873b0ef64c5c0008b211405015602a877b14120004590405789ee13bc3dd80550ef64c5c0678a0880ab1b240ec402993660804014803d00ae2fb423287bb00aa499c4da405593762fb43dd83f90c1219c42fd843509d21eac3bc87cf060201e48bf85310a1626dc4b19269131e45fca7b87f70d322fa423b805480f327bc0cf81f912c605b41679269139209644c74057807a2fb401e802913660fe430482010bd611943dd8057143a10d427487ab0f9e067c4b1816d13f2273c8d28a0724d2263c15b80b9120e388c5db81150589015e3dd80570f3a19d44fc40578f761f3c4fc85eb234a19d40cf8a070f3e258c34487fd148a01e201ec0291366182410085eb007a28cc05787bb03be27e402b8a1d0cea1e5c3cf91830ffa1b441bc818880af1eec4fc84eb07f218243d5883300ae48f2057c9f909fe10d450e854514661a741fc86090bd60e5c0578413013203640a98989106617fc3e587d90c5608943f440ef81b22622057c1ef0f2d00f601489b3040200f427f80ef038210d405783f90bd626bc06c815310661e743e584150a1a387c04c8af3056206ea077c1c10cf618242f584e9086a077400380d902a620cc41887cb28be1f243138e1f29ee269c57989450562263c8c485ff26ce187425d80ef0169077627480af086a182406c81531132089a057c435015e1b1c06c83591ae62bca057c007015d070602791b5043100f601481dd0f7626cc01e89f3098a288201ed267102227f44a487f2805326cc10080290d621aec01e84650f76086c0e088fb13f1086e3dd82850b3900f65f680291366080401e81c18ce2070410cca210eca27f20e0c671000e03640a980af106626bc3e583430a1a2bca057c3591ae627cc23f89a6807b00a43388a3302a620cc3e581c0805300a427f80290d6e13a44d9820108ca1eec73b8e73007a27140a98509033e086c419403d8f761adc05240299366080401484651382182401e82850b021eea01ec03d0dde1afc97c85ff144226341e982b9071e086201ec6c901b2054c377883322d6517c0574029938226cc3048201005200f4364822d032e08c6154899e845b03644bd40af8d7e4be42ff8af2807b0fe430485eb009e1afc97c85ff12f61a7c11480ae805308b402786bf0bfe08c44e8897d005200f2118c04f25f20d04118823b17da288211dc701133d08c635f85ff12f508b606c897b13b226ba113c9cd13b22bca057c0af1375086e1fc86090bd61e743d187cb0fb2105494f82490311086620390272155085e0cf89628403113c4d941fda7da07ce40e81efa306054e0f7832502a607cc34089bd02da258c98d8673136507ce30381f323f1054e303890502a647e20f7c9af06b21c4c4e041df98c614244f5415386be09ac4b140d99382002e2f682b90cf6002c0a9894d06ba07bc4c7400b8b3e26ec0fe85950cf617b415c860723ee06fc00581ad23f220cc3af8251045226ba005c1fd0b36167c2ca867b0572091c36489bb137a077c8fb92c503ca0844005880906a625544c780d91cf24c020fec1fd035a034c4e141fd9386034c0f9c16d12a907be2fb89c3135e17b415c867b129a0d4c31d85ed057219ec3f887f70f9253bc4cf404f8dca013a0f3c66306b20c442fc41e593820c444cf41df8682057c0eec6ef236907362cf82b90bce1d240df8305061e0df43c187cb17fe47620e5c34105ae1f0a0e4c6610cc6197c5ee41c5a71a00220e0c9bb137e27044d8850d136500a64c98029182a2fb45418963033e272a0dbc09f150100a660981c1036e12440e28c05132600a469a41c58f76264c0db8491098653fc2838a66838306dc0e0841b0922188436d8687181e0ecc8ae83c916462e7c9d19192838306dc288899314cd06de95d8c08807b0ae401e405182e201420d9c199002629ca0d2c60905a905ce3e5879d0bd61054315809905624d9a08ac68926663d4408a9493074212e45d991f282a7181c0e640e18cbe19ec1ac82d106220fd43b58997100605cc0a98781101a07041be94ef01c216940f24197800e0d14363937509fe1bba05fc5e9110e02fc3fa852d2441063632e91ed100d05ce16883590b920b9a0b4c31b26a6500a0b1c9450aa9057e1a083f3236a056629b85350169050615b800e821302943dd40198032042209dc0190275037600c8162818700640b440b58032030a014c0190051002600c800880db006403640a780320372050c0190909025600c88e4810f006404a407f803222ba034c0191095)) (q (ReplayFast.packedGroup 6 0x6e00d82c882af00f44f44151a33a1acc036414b889a1eea09fc12518d504de33f859b04120a4c34983ab02fa078424c8578824b04fc0a589bb18ba04dc638815118de05b40928c0d001a221c9348b5282a304dc5f68c708287000406e4137828604dc09fca73033226ea09bc14b18ba04dc40e87f313760ca4303813f1a022bcc46b82b9242a16546368b2d18d24dc461994d1184104fe09f8c6e8297068c4dd4143836626ea09fd1eb0cba31b209bc607230604fc09b8a72827f0d7c98d92250b9630cc634867318a104de0b68c0d06b21c4c636412589f6310a03ec15f00f9002600491808107020c010411f843e225208dc59f030504664e280d9137d045e1a68028822b06b44e24105a3924bda080c137076e04ea07fcd9709f60d2207bc0f703761ba401440f7930603dc07386d70051039e4c186db037603dc37881591a220da40738103230204fa076c03b137d039e4c186db037603dc11c86f102b2095c6b8836906a648b43b48279064a03b40a780b510a2040418180e712de087407f40e78b2a492c073872a82030c0c4b140ed8db61bc40ac81bf00c203b207ec9311e16061442940f78fa24c92076c9bb138626d42ac89b0802f138c00b40e381d22f6a06ac4fd0839033e9c58152818b031406782db0f75033e29f80c59ac200b45f5809d818a1b0c1a0809d01aa03b40cc8a86813b0314067851f000e1afc2e986c30682038c04e80d5018a001c35f882b03322b2204ec0d5018a033c28f80070d7e174c36183411b8e02745859181001a30741b18a8c813b001c35f85d3230203540628dc725f202745799477074e4b2458b409d8d860d04067851f018a003406a92f903322aec2a28229018a027c3618341019e147c006835901aa001c35f85e50b9e371c97c8199155e0cbc5518a9709f20e5c12a809d1dd5035606a80c51b8e03dc3618341019e51dc97c83a7000e1afc2e9918101fa181c06a80c50bca371c57992c916322c04a4e859f0cbe0d640d091fa81fb001c35f8dc701fa20ac57e40fd81aa03146e380f7857206dc00794990b624f3c53240ed8d860d0406280cf0a3e00340038ad90d7d035606280cf0a3e001c35f85d30d860d0406a80e3a302003206ac0c5033229a2062cdc7137e03544bf80d9018a278a06ac0c5137e371c97c89c502a60364419898915e611644c040cf800e1afc2e99181017302e43dd40c5800e20ac35f40bd931e031408f40b98aea0a3416d40ad869e00a203cc27502350076013801c80e30494038406183c6343a02bc5330011014e37283fe8093007c53d403b801626c201bc0db1e0d00a601b91150052149c88e4029806e005453f8049006e445400a8fff00523edc07b80610076015c5fe403b8092018401b9115002a3ffc0148fb701ee120c88d807900a600ea03cc01500af015ca334061806e445401483dd02ae443a029c00922fd01260248029006e014c88a8fb7090601e2029c0151ffe00a47db80f70286045c390872d0259012601b801514fd00de00a8fff00523edc0a180530a3e035402480fd00c200dc8844061805244740ab910f0082035400a8fff1f6e103408a40378052010403083e7006e098c076804d019e40f201bc061001e07fc106820520b6447c01b903c80c3012402980d50a3e00547ff80291f6e050c01a804500c23d4c05681570082443c05c911d0e0e109c38d9263017a0adc714908c815b012402980d50a3e00547ff80291f6e03dc0a18035008a06a40ed873d01721cb488787fb0a66447488d849b103e4424a49910280c3012402980d50a3e00547ff80291f6e03dc0a180610172443c2998157223a446c0d4881f0e7a440c39687fb0922126c056910881730f441eb910922060e0ca2340618092014c06a851f002a3ffc0148fb7028600d402281db00af00a480c804080a7014c88787bb0a524472029c02902ae0b2424883f100523edc00a8fff09be0584865804911760bda024c0151ffe061488e4029a23a00a428f85290a4e443c14d9114805351e40244015802a447402985290a46149c887911b222a056c014405380a6445400a8c4e80a712ec024c0dd0f75005688e8015222a149c024401582b6005488e80490a52353c88740498f7600562488053002a443c2a080e3094e442402483d101723edc01a814b00ae01843c4810080af00542a084d102b607ec0118057002a49e42a0405781723edc0a580150a82129c884910f092205fc02b8041032603b4369405780a6447402b873d0f1e04060ce948d22060dfca2340b9802a1504254814e802b037406a851f24f2056c0808491002a02e2080d3cf02ad00560ad81510296432c00a8fb6817305fc029911d03521cf43a8851680a702e408280528173037405c405380a6040420d911d094e442421580eb1ea5040605c80dd268602e420d911d03223d4c213842b221e44241f283c301ba14cca3b40538172106c88e910f0a82108c02940b98f76040488e85290a4e443c05c91148203447408c81012229046620d911d094e4424211842b221e119c7a94105820a06447a940d581b603547708115a0323d4a082d11d083610ac029c053221101e603c911a819f081c86540cb8d16136a05cc3f1124102be0c884d480f300243dd405781c60412014c3f127b9002e01489c31366080403c80570016054c419882f0f96) (ReplayFast.packedGroup 6 0x3aac3a7859529324d7409f402382b2306c330860723020fdc2398c0307ea0d645d481450b8601fc025859b02521a2c584400588e64f2425885830169000e06e94790006015c6b0919d005a00ea001c0dd09a2005429f84ff09c6000c80c8e292932022405580a30c5e51e49cb8005038e00a2002c07509224e5c03c8a47256a01cc05380f3030e21f40dc8733006a011448b87090afe4a9c1b6400380da00ec00a806f004605b40b5817f0a7e138c27f80dd28f2134c268851f0026001424e8a3b00822d94248834d00f24ad403980a7046e000c227842710823de2001ca3b0a2e1f143e387310f26000c01f845c80f34ccc0ea816906de0b0a039d2b5014e16ba01fca3b1556158473d92b5148e07a41938d52804701b4037816d0a7e138c06e947909a613440ca80ed00e6030409980231556003c111803e80e73ba4a5a807680db01bc0b6816b02ce14fc27f84e901ba51e4059806d010a004c039819500f102164f089c5019e270a03cc0771dd101ce003843d05b2122a037c06f0ce64a2429f84e309fe0374a3c80150a3e12440398079010a09f44718f6d06b60dcc0f880d6810b023c23981210776129421f8087027602441a58bc680f3023c2398673008201e409083bb094a10fc19b813b012202b4555823503e24bba03cc27d11c63db4191407388362d9415f80a32926258c51d849d02f6145c1eb87c50f8e1cc43c9827108b901be29f84e309fe037426984d1002a00eca3c84730082018404d808f257a4a0c555861703e2187406580110f52040405640619476028c07a4015802a01c40ac806080a3113c61e4015802a46740768015032646042ec933b0322025c2e9816d28ee467409a8473002601fc3459329095a02d46b08df500ce014475185af08160d6403740519bea014461e4015826a11cc27484ff02b2015c0b5816d09c606440c98009296a4a04994810d01da004c09d838d256a031c61e8c3b0c0e30b43338015069a03942b0803f119901c68ce927911024972030d27901b901666808106809716542cf8561027d0006364805b0096301c03080590d92016c02581590dca29dc5368c4b0bd20d5c32e91e9103a46ac9be8bad000230fc0038a1480031b2402d806100b229dc3728c4b14da19748958b4d0c42124400085e923d220740ac88250ee601c43df80730c9e1b8c33f91ab10461f243e5807924960a8c4da80d5030101e65368a770b2a4ebc2e3856480e719742f491e910461f244128773188a166c09b8ba30b5e43ac5764071a336139c616807f100e1a1c62240618d92294a02cc6c900b63124025851f00b249a400680610dca02cc364805b188e07646168c45031a30fa02cc0610d92016c3728c47188a312c02c8b4c80c31b2402d804b180e1b24372805b0c321a1c14c836b1896311c4468b4c80b30adc09e404b82da012a028ceab01a210ac485404b810a01c403081590dca012c1768a7700a2262c0f28001016a03ac07f818080a301840ac9222809701840ac922300c23e2c0428071061e0c940ac898b012a012c162872b000202d4225895102ca0b1446780790a22285a025c09500c20564a3b805102de012c4c58f8b0c420abc03981eb293e016429d409582b2018419280cc810b01840ac80948103004c0f240738c4247d2038c07317d60184038808502b202040bf8265012b262c26a408180c202140b6815912c6096c098947b072101c6038806102b205b4911928280e34e9c057806105324e9c04280730dca540404a80b50896056c0388d371a7234f469d8bd90c0a0202038c0711fe23fd42498fee812b4e9c0008c46810b0c6c039c06102b23e2c0b680bd00e602140648094810b01847c5815906c20b144b1808504d20bd41414085a72e02c2039c06102b2488c0ac832500c205b405e807305ae0c14066896328ee0cdc14c8f8b131601441e581bd010a02d4963821305762fcc1b040cd9316488c075853b00021caa05ec06100e605b416b8159017a03241459223209e4af2064c08f272e488c06440bd80e605b416b806102b202f4973837a817b3e2c1328095131651dc028819d067a0bd467f92c7045e02c204ac23d0c4215bc155407380c205b404a815900e6176c2f091fe80e73e2c16291d505e60bf4066807304b602f4836818b20ed01ce80c80b104ca01cc92e40cd858a258c1b082b4812b01847c5823d0c4252b40e781d30532188455e81f518bd021629c8001036a2a5a030c3690dae056419980cd12c60184042831b05da2fac098408586720ccc1b380e7042a05cc05a93ef26f60254531406182b20d4c1b486d7019a258c1b3833906660c9404280f7272e02c40ae806081ef085405a844b02c90216162831b05da41ac042872a819b0ccc1b4836706a6062408f88131eda0b9407b80bd0199047e199836906ce047c0a792e724f249743be80b526f607946b080f70305053e1998367033a039c132877d03c9047e19c833306d20d9c0a78639016a35840ce80e701ee09949f7937b14c6079404ac11f0129067616280bd119d06260c483030c72497443780608313204c4288061029e02d20b2c6c900b61b9410181651546293c32e860b03d9060e05e906a82fb016c60d417385ae0cfc10a80f71ac202d2073c36706364e5c8aa833f2796039a0b1d38d038a14f20adc3e527a9039600382eb01c9))) (q (q (ReplayFast.packedGroup 6 0x4aba01dc013046100de06f80338006008a016c003258500ae1628140801b278c06c897e800700040068c7f001a013c015851f000600340008a7d001a0664027402b801a016c000804f00560d040098199155100ae006802d00b605640008435006600ac680843305ae0d4c6a58c1b039a2c6a015c001001a016c0198159086a00b46a58be10392167c3808b1b0bfe08e422d8b290056014c0df81a480670034019402d94a600360068c7b005a03bc0068385006b147c00281108063002c4ef402d801a27040ac800d1b8e004c1c2400d82b200340168dc7027226fa016c02d15ee00360ac8031086a00b4006803506b21c4c57988d70cf6010c3b182cf03622bb201ac00d02b200c421a8dc70bfe0d6409f94050b3e455c0f38235166500360ac8031086a00346e385ff0d8e00d4363864b0bfe10d411c937306a6455c09f40358cb626bc009803503322a1201ac67b280a179c2cf8b47046a455c1af80350e8e0c44082400d82b200c421a802d15e6003401b8ae7280a0d945664037801a00b4009897a801b05640188435005a2bcc006803f008100360ac8031086a00b4579859f11ae19ec01f87131a8620cc418810f2516072c93a8b008007000c0064031806e056435a88ff1a0200b44bd803b006100de01b8013008a011c02c847f1369011e8948045806e004c358802d02b201144ec897a808b037c01bc037263e29dc0228a5f0332267a022c607055100d61ac8034806f1ac4016815913b200da021caf30083350c07c83ce807f0d7c51c403792f600c60cc8a38805b00b4018857c805b00b460880318572181c33d815900620d4c1af803f006e04fc380865f0082046a01bc03f00620d741af8037047a01f4525403f8062000401f40418866020452f4037806e2054018835d06be0d4c123867b000200fc0af80d900260bb45258a5f0cc653bca55859514ea47dc1088040807f0d7c28f8cbf000a003408a403780620d7c2f682b90c0e000428f875f0f9618a42ca859f027e47dc0df824f007e32fc01b80d88083187462f8aac807f057c06c8013013e29a2018c5ed0572181c016867b02b200043898d43129a20cc41b813f0b2a16ac2d4875f0dfe10d48fb8031028e06fc1be88850456093c1888315007e057c0408a5f0332079201fc09901b62e9c46382fd0e0e0364751871b033205d40bc8371032a02dc787402d82b20d64114803f0c0e0ae43898d43106604fc0168434807f26fc53b83250077147c01bc005001900d61af8a60805b17b403d40258dd20004378401f94fa009400f8962804b181c1698a790cba17a43558825104620743e587c923061c4c1a985f729c632fc2ca859b14ea292c0b8816f035e29bc53683770de5008e27f809c803303144b140158006050a002c0030032001400a8057233a35840b39357137e04740164009868e00a2002c0190a6e14e48ce9477000a01c400480190a6e358429c919d28ee00140c98003137e37d47514009803214e429b919d28ee00140c9819102da11cc0818065001217642f08001022a01dc00984b70556527c0cb86e88033005400c800100061ba44df8c7f0026065c05a8159230211cc03f868b2932000c61289bf07ee4674a3c802515ee3aac47b890b0e56108c1ac86411a45006600a800308e614fc27484ff00320b8c93494b518fa2d5c1a989bf002602a4003881d03ae46ac16791ef1821006629f84ff09d20054001816d18f631fc63e867b061a2d5c9f38c37024e304200aca770007008c26984d10006174c8c0805702b213fc01a801528f217542e985cf0ce6250c02f844103e216bc04783fb094a0bc42ad80a103a202b40b68018802b000c2e9918100ae008c00a8035006e51e426984d10b9e056427f85d50076010401f804305e2157c2ad855d008a48e4163404588e6032c053824d069d010e33b85af047e01cc59f80cb0b26004c1df8018807f023c0b58060806f526404480ab0bfa185a01ac0030ba646042e78159006a526412f8028806b000c2e9802328f2460426984d100ae05642e780150a3e124401a803f0836250c02f803711ea038c5bf90131d6a401c7ee81fb046e011c67d808c807f000c2e9802328f246042e7815900ae13fc00a803b0082088401f8d7900c100fe6bc92be806f173c20d894300be11b407488f5009a07ec5238037025a04bc7eb818f1f7d00de02287330e6e1dfc01f916f006e09748a4403f830a145a01ac0030ba6008ca3c918102b2015c00a851f09222aac0c3887d18ce00ec480818508362c92011c0030ba60022001c0150922000c0008159233a51dc00294790a7200ec011803502fa13e4626403582b2000428f803500a202ea01ac8f7201a459c7e490191202229428c4023800605648ce801528ee001401d91810a7251e425d8097004600d401f804300ce29b40318a6a80cf060480c8d071d55018e22788f722ce3f2480c8515022605540128a5e808719ec8ce81670026001c0318067167e010c55b8124808716bc616893716a100fe0ac800109fa13e46258c2d089e23dc80c9499007e065c0098a6c807f05dc07e40358046000c0ac919d002a51dc002803b0a7251e48c0919d189230e427c844f1f9223dc0899019176e00940aa4023984e00540018159233a306ca3b8005007646041f694790976198460c802302da010c5348515076a) (ReplayFast.packedGroup 5 0x25ec27d8aec8023004c5788011000a2bba008c00300222bf42488af715f6005c51c803f0a26083a00bc013022225ea008c01315e2000400b92410021005e0098af100020032009c01700062bec00c800315fa004c00d8ae715f6052440e91832356114200dc00300262b9c00d8aef08e62bf457d850915d6466c33984e906622bd2009c01302da28e200dc4910035005e0018af715f6005c009801c80372bf45778aed00062bec18b8af6802f2bac00b800312f6006c0bf8afb0bd243bc41384d900424bd41808af88043000c57d816d017e2b9a00dc00315f6006627a897a802f28e4009c19b12f5004657b802b1599003600181168013000c1a580288007000c0d1800c8007003400880170d920024001846511be004c28486a4802f00340d1800d00221b240048003002e1424232814b0d49005e00489e880270044364800902ae274a008c00d0346271400489bf00aa26c2004c0130006006435d86b70d7a002401683fd00224cbc1649349003619cc01087b1002e137c0918161094a4c9c22481f712cd008600182c90976180c31191b718f631cc47183ab12460f043f080931575004600980030f76006435b8009034e22b4008843b24ba028c0104011802600641fe80090d7a004400187bb0d6e00b41b88027033e32fa013d12d0a4e44da004c003005a00240838019068a1eec0d1811912f50066014802d0031008e65f835700b9006600186ee8027004c8ce80030dde02e2009d19d0006466c91187bb0592192401380130b020d9c4ec8333058a214426a803906060d82009d19b08f634d48ce800305921eec30f808b04dd002601182e107fa000c016801900261eec0188c0b02da002401981510572043c01789b680674f9ca6c83e507fa302c00187bb068e00240a888ad24a6135c0954031805a0b8400c8013131e05b44e28153105e465ca3289ae805f26342358980805b009c00c402380320b840a640198006020a006c7bb00072fb401980230032000c27f809d001a058c27f80030215003600c800309fe02744b189bf001a467491d853d03564d0c017400d8016003200cc00309fe027400c80c5133d0066001802d09fe17fc35f8649233600dc3628343007a00ec0188199003100f6001802d09fe17fc35f8649233600dc27f80030bfe1b141a18c7b007711fc06289ae806f17fc3628343013a031460d89a313e6211442489f9135e00f4070403389fe000c06289c48047000c01184ff013a004c4e2402382da000c01186150c2600cc00984ff2476267c06f898f0fb601a435c827b13d611fc4f240238006008c01b803b0026000c27f923b13be31ec3ed803d0c92)) (q (ReplayFast.packedGroup 4 0x1f245368325002e29bc53c8003009620b2007c01d064a004c0118a7d001e29bc34194db0005006600c8962803b004c333865d1549003612383250019006e0b68083002b0054001cc4714ee1cac00e801b09da147c33386a7103a46ac017800327c62d5a017c72b18fe007400d84ed0cce1a9c40e91ab23060d6422886fd244a14146398c550ce630da00dca7701f60014509400f800a003c19286c9003e1caa007c7bb001e20bc37c93b314d9003e3dd86c9197e489437e8a6b0ce629d2005c29f1389001e01589af1382003c00587bb0b4e271400d80072576264c4db8963136614441db9317079648d44de401b80161eec00d85a7138a030c4df401b938226bc007c3590065001e00587bb005e000498b8031131e0034014801b000e52dc00782b7137d00c64c789af0ff204fa017c9c5135e263c14789c0801726fc00580250149002e2f4800d135e02fc4c7800b06b2034c06784f1184d002e28f89e3005e002c9bb83fd0f4e208c51087c9006228a433989b701e228ca019c0d3137d0036012800c8063165c45192050cd5000e00185be805f000c035402580060092016c00318b100ae00189c2804f000c63240218006321200ec00318f9006e001834a8033000c02440158002005200bc68900024f62009c00314f500460018afb0022) (q (ReplayFast.packedGroup 3 0xac003801b138a001400480010ddd00160088028800300140128000800b00d40b680068003000c006800100160084009800f0a260014016400f80020034010835f001e00a2009c00b0056068c013400b8052002c0098011800e03640fe8011133d004e0cc800080230cfc008400b801a002a007d327226d003600a8003004a0422004c01b000d00060008a670036004c00f80028003003400e83250026297c1688001004629f411982d30c850006192800114de1a2401293d88003003452f801300064fb441187c90002003c3dd4001801a0c940008008801f462c53c400d8106004c00e800d0022003c00c86a71046) (ReplayFast.packedGroup 0 0x6000410540038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30501 : (runProg 6 (evenMask 217) (s30501,get4 s30501 0) p30501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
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
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h102 h106 h109 h111 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u80 := (R u16 Z758 16)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s30501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,Z7259,(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R Z4870 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5416 u124 124),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6379,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z175,(R Z4150 u106 106),(R Z7645 u30 30),Z175⟩,⟨Z1130,(R Z4969 u106 106),Z1130,Z1130⟩,⟨Z2147,(R (R (R Z5506 u27 27) u91 91) u124 124),Z2147,Z2147⟩,⟨(R u57 Z3010 57),Z6694,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4486 u102 102),(R Z7744 u30 30),(R u65 Z422 65)⟩,⟨Z1334,(R Z5105 u106 106),Z1334,Z1334⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R Z5704 u102 102) u120 120),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3341,(R Z6878 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z710 16),(R (R Z4758 u78 78) u106 106),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u1 Z1663 1),(R Z5264 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z5855,Z2645,Z2645⟩,⟨Z3614,Z7048,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7292 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z4893 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1981,(R (R (R Z5448 u27 27) u91 91) u102 102),Z1981,Z1981⟩,⟨(R u117 Z2847 117),Z6462,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z249,Z4220,(R Z7670 u111 111),Z249⟩,⟨Z1169,(R Z5016 u106 106),Z1169,Z1169⟩,⟨Z2217,(R Z5539 u124 124),Z2217,Z2217⟩,⟨Z3158,(R Z6738 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4566 u106 106),(R Z7773 u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5174 u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2455,Z5742,Z2455,Z2455⟩,⟨Z3412,Z6913,Z3412,Z3412⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R Z4787 u78 78) u102 102),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1741,(R Z5309 u120 120),Z1741,Z1741⟩,⟨Z2678,Z5982,Z2678,Z2678⟩,⟨Z3682,Z7120,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3994 u78 78),Z7535,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z4915,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2024 u111 111),(R (R (R Z5466 u27 27) u91 91) u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2928 57),(R Z6538 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z315,(R Z4302 u124 124),(R Z7689 u30 30),Z315⟩,⟨Z1209,(R Z5048 u124 124),Z1209,Z1209⟩,⟨Z2246,(R Z5582 u120 120),Z2246,Z2246⟩,⟨(R Z3206 u125 125),Z6820,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z546,Z4620,(R Z7805 u111 111),Z546⟩,⟨Z1533,Z5202,Z1533,Z1533⟩,⟨(R (R Z2505 u80 80) u111 111),(R Z5769 u106 106),(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3471,(R Z6981 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z879,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),Z879,Z879⟩,⟨Z1808,(R Z5330 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2725 53),Z6077,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,Z7148,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4080,(R Z7620 u111 111),(R u4 Z158 4)⟩,⟨Z1113,Z4938,Z1113,Z1113⟩,⟨Z2061,(R (R (R Z5490 u27 27) u91 91) u120 120),Z2061,Z2061⟩,⟨(R u57 Z2949 57),(R Z6626 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4362 u27 27) u91 91),(R Z7715 u111 111),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1288,Z5072,Z1288,Z1288⟩,⟨(R u109 (R u77 Z2328 77) 109),(R Z5679 u102 102),(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨(R (R Z3261 u111 111) u125 125),(R (R Z6847 u30 30) u64 64),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z592 68),Z4730,Z7833,(R u68 Z592 68)⟩,⟨Z1568,(R Z5225 u106 106),Z1568,Z1568⟩,⟨Z2600,(R Z5804 u124 124),Z2600,Z2600⟩,⟨Z3533,(R Z7015 u64 64),Z3533,Z3533⟩⟩,⟨⟨Z917,(R (R Z4847 u78 78) u102 102),Z917,Z917⟩,⟨(R u4 Z1838 4),(R Z5381 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z6158 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3784,(R Z7228 u30 30),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3841,Z7272,(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R Z4874 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,(R (R Z5422 u27 27) u91 91),Z1937,Z1937⟩,⟨(R u53 Z2809 53),(R Z6410 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4174 u120 120),(R (R Z7649 u30 30) u111 111),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1137,(R Z4996 u102 102),Z1137,Z1137⟩,⟨Z2157,(R (R Z5522 u102 102) u106 106),Z2157,Z2157⟩,⟨(R u121 Z3037 121),Z6713,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4506 u102 102),(R (R Z7753 u30 30) u64 64),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1338,(R Z5133 u102 102),Z1338,Z1338⟩,⟨Z2409,(R Z5710 u106 106),Z2409,Z2409⟩,⟨Z3355,(R Z6883 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z714 16),(R (R Z4765 u78 78) u124 124),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u65 Z1698 65),(R Z5272 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z5860 u124 124),Z2658,Z2658⟩,⟨Z3633,Z7084,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,Z7506,(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R Z4897 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1992,(R (R (R Z5452 u27 27) u91 91) u102 102),Z1992,Z1992⟩,⟨(R Z2881 u64 64),Z6478,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4242 u124 124),Z7676,(R Z275 u78 78)⟩,⟨Z1178,(R Z5020 u106 106),Z1178,Z1178⟩,⟨Z2225,(R (R Z5548 u106 106) u124 124),Z2225,Z2225⟩,⟨(R (R Z3182 u30 30) u64 64),Z6742,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4578 u106 106) u124 124),Z7787,(R Z514 u27 27)⟩,⟨(R Z1469 u30 30),Z5182,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u16 Z2463 16),Z5746,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3418,Z6953,Z3418,Z3418⟩⟩,⟨⟨(R u16 Z780 16),(R Z4794 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5315 u27 27) u91 91) u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2683,Z6002,Z2683,Z2683⟩,⟨Z3690,(R Z7127 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4011 u78 78) u106 106),(R (R Z7565 u64 64) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1079,Z4919,Z1079,Z1079⟩,⟨(R Z2029 u111 111),(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2933 121),(R Z6550 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z329,(R (R Z4326 u27 27) u91 91),(R (R Z7694 u30 30) u111 111),Z329⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5053 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2258,(R Z5657 u102 102),Z2258,Z2258⟩,⟨Z3211,(R Z6829 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z555 4),Z4674,(R (R Z7816 u64 64) u111 111),(R u4 Z555 4)⟩,⟨(R Z1548 u96 96),(R (R (R Z5210 u27 27) u91 91) u102 102),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5777 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3489,Z6988,Z3489,Z3489⟩⟩,⟨⟨Z888,(R (R Z4816 u78 78) u106 106),Z888,Z888⟩,⟨Z1816,(R Z5337 u124 124),Z1816,Z1816⟩,⟨(R u53 Z2732 53),Z6102,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3756,Z7159,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4106 u120 120),(R Z7632 u64 64),(R u68 Z163 68)⟩,⟨Z1117,(R (R (R Z4954 u27 27) u91 91) u102 102),Z1117,Z1117⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5494 u27 27) u91 91),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z2953 57),Z6646,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4368 u27 27) u91 91),(R Z7722 u64 64),(R u68 Z366 68)⟩,⟨(R Z1311 u30 30),(R (R (R Z5090 u27 27) u91 91) u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2348,(R Z5691 u102 102),Z2348,Z2348⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z6855 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4741 u78 78) u106 106),Z7838,(R u77 Z639 77)⟩,⟨Z1595,(R Z5232 u124 124),Z1595,Z1595⟩,⟨Z2605,(R (R Z5811 u120 120) u124 124),Z2605,Z2605⟩,⟨Z3550,Z7023,Z3550,Z3550⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z4855 u78 78) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1854 68),Z5397,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R Z6194 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3800,Z7236,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,Z7281,(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R (R Z4885 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1946,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1946,Z1946⟩,⟨(R u53 Z2819 53),Z6430,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4192,Z7655,(R u65 Z213 65)⟩,⟨Z1153,(R Z5000 u102 102),Z1153,Z1153⟩,⟨Z2189,(R (R Z5529 u102 102) u124 124),Z2189,Z2189⟩,⟨Z3072,Z6724,Z3072,Z3072⟩⟩,⟨⟨Z453,Z4526,(R Z7759 u30 30),Z453⟩,⟨(R u32 Z1407 32),Z5141,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2419,Z5719,Z2419,Z2419⟩,⟨Z3373,(R Z6898 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4772 u78 78) u102 102),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1720,(R Z5281 u120 120),Z1720,Z1720⟩,⟨Z2662,(R Z5866 u124 124),Z2662,Z2662⟩,⟨Z3645,(R Z7108 u30 30),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,Z7513,(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R (R Z4901 u78 78) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2001,(R (R Z5457 u27 27) u91 91),Z2001,Z2001⟩,⟨(R u57 Z2914 57),Z6498,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4258,Z7680,(R (R Z280 u78 78) u102 102)⟩,⟨Z1182,(R Z5026 u124 124),Z1182,Z1182⟩,⟨(R Z2237 u111 111),(R Z5556 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3197,(R Z6754 u30 30),Z3197,Z3197⟩⟩,⟨⟨Z523,(R Z4586 u106 106),Z7792,Z523⟩,⟨Z1474,(R Z5191 u124 124),Z1474,Z1474⟩,⟨(R Z2475 u64 64),(R Z5751 u124 124),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3425,Z6967,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1776,(R (R Z5320 u27 27) u91 91),Z1776,Z1776⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6018 u111 111),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3707,(R Z7133 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4029 u78 78),Z7574,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1098 u30 30),Z4928,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2034,(R (R Z5475 u27 27) u91 91),Z2034,Z2034⟩,⟨(R u121 Z2938 121),(R (R Z6566 u30 30) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,(R (R Z4346 u27 27) u91 91),(R Z7702 u111 111),Z334⟩,⟨(R u57 Z1242 57),(R Z5061 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2273,(R Z5662 u102 102),Z2273,Z2273⟩,⟨(R Z3235 u64 64),Z6837,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4694 u120 120),(R Z7820 u111 111),(R u16 (R u4 Z563 4) 16)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5215 u27 27) u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2560,(R Z5782 u106 106),Z2560,Z2560⟩,⟨Z3498,(R (R Z6998 u30 30) u111 111),Z3498,Z3498⟩⟩,⟨⟨Z901,(R Z4825 u78 78),Z901,Z901⟩,⟨(R u4 Z1825 4),(R (R Z5360 u102 102) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z6126,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3762,(R Z7167 u111 111),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4116,Z7637,(R u68 Z167 68)⟩,⟨Z1122,(R (R Z4959 u27 27) u91 91),Z1122,Z1122⟩,⟨(R u57 Z2086 57),(R (R Z5498 u27 27) u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2977 121),Z6666,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4384 u106 106),(R Z7727 u111 111),(R u68 Z379 68)⟩,⟨Z1319,(R (R Z5095 u27 27) u91 91),Z1319,Z1319⟩,⟨Z2362,(R (R Z5695 u102 102) u124 124),Z2362,Z2362⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z6863,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R Z4746 u78 78),(R Z7842 u64 64),(R u109 (R u77 Z645 77) 109)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5251 u102 102),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2609,Z5838,Z2609,Z2609⟩,⟨Z3585,(R Z7031 u111 111),Z3585,Z3585⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4861 u78 78) u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),Z5403,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),(R Z6222 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3823,Z7243,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7286 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z4889 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1950,(R (R (R Z5443 u27 27) u91 91) u102 102),Z1950,Z1950⟩,⟨(R u117 Z2843 117),(R Z6454 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,(R Z4206 u102 102),(R Z7659 u64 64),Z228⟩,⟨Z1160,(R Z5009 u124 124),Z1160,Z1160⟩,⟨Z2198,Z5533,Z2198,Z2198⟩,⟨(R Z3078 u64 64),(R Z6728 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z464,Z4552,(R Z7764 u30 30),Z464⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5154 u106 106) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2424 u45 45),Z5732,(R Z2424 u45 45),(R Z2424 u45 45)⟩,⟨Z3384,Z6906,Z3384,Z3384⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z4779 u78 78),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1734,(R Z5299 u120 120),Z1734,Z1734⟩,⟨Z2668,Z5954,Z2668,Z2668⟩,⟨Z3672,(R Z7115 u111 111),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3978 u78 78),Z7520,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4906 u27 27) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2010,(R (R (R Z5461 u27 27) u91 91) u124 124),Z2010,Z2010⟩,⟨(R u57 Z2920 57),Z6518,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z303,Z4286,(R Z7685 u111 111),Z303⟩,⟨(R u32 Z1197 32),Z5042,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2241 u111 111),(R Z5573 u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3202,Z6800,Z3202,Z3202⟩⟩,⟨⟨Z541,Z4600,(R Z7796 u64 64),Z541⟩,⟨(R u77 Z1485 77),Z5197,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2497,(R (R Z5757 u106 106) u120 120),Z2497,Z2497⟩,⟨Z3452,Z6976,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,(R (R Z5325 u27 27) u91 91),Z1799,Z1799⟩,⟨(R (R Z2718 u120 120) u124 124),Z6054,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3716,Z7139,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4046 u78 78),(R Z7588 u30 30),(R u4 Z154 4)⟩,⟨Z1104,(R Z4934 u124 124),Z1104,Z1104⟩,⟨Z2046,(R (R Z5479 u27 27) u91 91),Z2046,Z2046⟩,⟨(R (R u121 Z2945 121) u125 125),Z6610,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4356 u27 27) u91 91) u120 120),Z7708,(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5066,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z5670 u102 102) u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3246,(R Z6843 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z580 68),(R Z4718 u120 120),(R Z7827 u111 111),(R u68 Z580 68)⟩,⟨(R u32 Z1557 32),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2585,(R (R Z5786 u106 106) u124 124),Z2585,Z2585⟩,⟨Z3521,(R Z7008 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z913,(R (R Z4842 u78 78) u102 102),Z913,Z913⟩,⟨(R u4 Z1833 4),(R Z5373 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z6142,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3778,(R Z7172 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4124,Z7641,(R u68 Z171 68)⟩,⟨Z1126,(R (R (R Z4963 u27 27) u91 91) u124 124),Z1126,Z1126⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5502 u27 27) u91 91),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2999,Z6674,Z2999,Z2999⟩⟩,⟨⟨(R Z410 u13 13),(R Z4410 u124 124),(R Z7732 u64 64),(R Z410 u13 13)⟩,⟨Z1329,(R (R (R Z5099 u27 27) u91 91) u124 124),Z1329,Z1329⟩,⟨Z2366,(R (R Z5699 u102 102) u124 124),Z2366,Z2366⟩,⟨Z3331,(R Z6871 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u16 Z667 16),(R Z4750 u78 78),(R Z7848 u64 64),(R u16 Z667 16)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5257 u102 102),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2623,(R Z5850 u124 124),Z2623,Z2623⟩,⟨Z3594,(R Z7036 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5408 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),(R Z6362 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3829,(R Z7250 u30 30),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,Z7263,(R u1 Z5 1)⟩,⟨(R u4 Z980 4),(R Z4871 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R (R Z5419 u27 27) u91 91) u102 102),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2806,Z6394,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z176 1),Z4162,(R Z7646 u30 30),(R u1 Z176 1)⟩,⟨Z1132,Z4972,Z1132,Z1132⟩,⟨Z2149,(R (R (R Z5507 u27 27) u91 91) u124 124),Z2149,Z2149⟩,⟨(R u57 Z3011 57),(R Z6702 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4490 u102 102),(R (R Z7747 u30 30) u64 64),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1335,Z5108,Z1335,Z1335⟩,⟨Z2406,(R (R Z5705 u102 102) u124 124),Z2406,Z2406⟩,⟨Z3351,Z6879,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z711 16),(R Z4761 u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u65 Z1689 65),(R Z5265 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z5856,Z2647,Z2647⟩,⟨Z3617,Z7049,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,Z7495,(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R Z4894 u78 78) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1982,(R (R (R Z5449 u27 27) u91 91) u102 102),Z1982,Z1982⟩,⟨(R u117 Z2848 117),Z6469,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z250,Z4234,Z7671,Z250⟩,⟨Z1172,(R (R Z5017 u106 106) u120 120),Z1172,Z1172⟩,⟨Z2219,Z5541,Z2219,Z2219⟩,⟨(R Z3179 u64 64),Z6739,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4567 u106 106),Z7783,(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5176,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u16 Z2458 16),(R Z5743 u120 120),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3413,(R Z6914 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R Z4789 u78 78) u106 106),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5310 u124 124),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2679,Z5986,Z2679,Z2679⟩,⟨Z3684,Z7123,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4007 u78 78),Z7540,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z4916,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2025 u111 111),(R (R (R Z5467 u27 27) u91 91) u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2929 57),(R Z6542 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z322,(R Z4303 u124 124),(R Z7691 u30 30),Z322⟩,⟨(R Z1229 u96 96),Z5049,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2248,(R Z5585 u124 124),Z2248,Z2248⟩,⟨(R Z3207 u125 125),Z6823,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u4 Z548 4),Z4651,Z7806,(R u4 Z548 4)⟩,⟨Z1535,(R Z5204 u120 120),Z1535,Z1535⟩,⟨(R Z2506 u80 80),(R Z5774 u106 106),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3472,(R Z6982 u30 30),Z3472,Z3472⟩⟩,⟨⟨Z882,(R (R (R Z4811 u27 27) u78 78) u91 91),Z882,Z882⟩,⟨Z1813,Z5331,Z1813,Z1813⟩,⟨(R u53 Z2726 53),Z6078,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3750,(R Z7151 u64 64),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4084 u106 106),(R Z7622 u64 64),(R u68 Z160 68)⟩,⟨Z1114,Z4945,Z1114,Z1114⟩,⟨Z2065,(R (R (R Z5491 u27 27) u91 91) u124 124),Z2065,Z2065⟩,⟨(R u57 Z2950 57),Z6630,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4363 u27 27) u91 91),Z7719,(R u16 (R u4 Z352 4) 16)⟩,⟨Z1302,(R (R Z5073 u27 27) u91 91),Z1302,Z1302⟩,⟨(R u109 (R u77 Z2330 77) 109),(R Z5687 u102 102),(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨(R (R Z3263 u111 111) u125 125),Z6850,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R Z595 u80 80),(R (R (R Z4736 u27 27) u78 78) u91 91),(R Z7834 u111 111),(R Z595 u80 80)⟩,⟨Z1569,Z5226,Z1569,Z1569⟩,⟨Z2601,(R Z5807 u120 120),Z2601,Z2601⟩,⟨Z3534,Z7017,Z3534,Z3534⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4848 u78 78) u102 102),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),Z5384,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6162,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3786,Z7229,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7275 u111 111),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z4875 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1939,(R (R Z5424 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u53 Z2810 53),Z6418,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4176 u120 120),(R Z7650 u30 30),(R u65 Z207 65)⟩,⟨Z1143,(R Z4997 u102 102),Z1143,Z1143⟩,⟨Z2159,(R Z5525 u102 102),Z2159,Z2159⟩,⟨(R u121 Z3039 121),Z6719,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4510 u102 102),(R Z7754 u30 30),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1339,(R (R Z5134 u102 102) u120 120),Z1339,Z1339⟩,⟨Z2410,(R (R Z5714 u106 106) u124 124),Z2410,Z2410⟩,⟨Z3357,Z6884,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z715 16),(R Z4766 u78 78),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u65 Z1700 65),(R (R Z5273 u106 106) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z5861 u124 124),Z2659,Z2659⟩,⟨Z3635,Z7086,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,Z7510,(R u65 Z31 65)⟩,⟨(R u53 Z1033 53),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1995,(R (R (R Z5453 u27 27) u91 91) u102 102),Z1995,Z1995⟩,⟨(R Z2883 u64 64),Z6486,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4246,(R Z7677 u64 64),(R (R Z276 u78 78) u102 102)⟩,⟨Z1179,Z5022,Z1179,Z1179⟩,⟨Z2230,(R Z5550 u106 106),Z2230,Z2230⟩,⟨(R Z3183 u30 30),(R Z6745 u111 111),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z515,(R (R Z4579 u106 106) u124 124),Z7789,Z515⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R Z5187 u120 120) u124 124),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R u16 Z2467 16),(R (R Z5747 u120 120) u124 124),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3420,(R Z6958 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z811,(R (R Z4796 u78 78) u124 124),Z811,Z811⟩,⟨Z1765,(R (R Z5316 u27 27) u91 91),Z1765,Z1765⟩,⟨Z2684,Z6006,Z2684,Z2684⟩,⟨Z3691,(R Z7128 u30 30),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4015 u78 78),(R Z7566 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R (R Z4922 u27 27) u91 91),Z1082,Z1082⟩,⟨Z2030,(R (R (R Z5471 u27 27) u91 91) u106 106),Z2030,Z2030⟩,⟨(R u121 Z2934 121),(R (R Z6558 u30 30) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z330,(R (R Z4328 u27 27) u91 91),(R (R Z7696 u30 30) u64 64),Z330⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5054 u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2264,(R Z5658 u102 102),Z2264,Z2264⟩,⟨(R Z3232 u64 64),Z6830,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4679 u120 120),(R Z7817 u64 64),(R u16 (R u4 Z557 4) 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5211 u27 27) u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5778 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3491,(R Z6989 u111 111),Z3491,Z3491⟩⟩,⟨⟨Z895,(R Z4819 u78 78),Z895,Z895⟩,⟨Z1817,(R (R Z5353 u102 102) u106 106),Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z6114,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3757,Z7161,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4108 u120 120),(R Z7633 u30 30),(R u68 Z164 68)⟩,⟨Z1119,(R (R Z4955 u27 27) u91 91),Z1119,Z1119⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R (R Z5495 u27 27) u91 91) u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u57 Z2954 57),(R Z6650 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4376 u102 102),Z7723,(R u68 Z367 68)⟩,⟨Z1315,(R (R Z5091 u27 27) u91 91),Z1315,Z1315⟩,⟨Z2359,(R Z5692 u102 102),Z2359,Z2359⟩,⟨(R (R Z3313 u96 96) u124 124),Z6859,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z4742 u78 78),(R Z7839 u64 64),(R u109 (R u77 Z640 77) 109)⟩,⟨Z1599,(R Z5247 u102 102),Z1599,Z1599⟩,⟨Z2606,(R Z5812 u120 120),Z2606,Z2606⟩,⟨Z3563,(R Z7026 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z944,(R (R Z4856 u78 78) u124 124),Z944,Z944⟩,⟨(R u68 Z1857 68),Z5398,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z6202,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3801,(R Z7237 u64 64),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7282 u64 64),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R Z4886 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1947,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1947,Z1947⟩,⟨(R u53 Z2820 53),Z6442,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4193 u27 27) u91 91),Z7656,(R u65 Z214 65)⟩,⟨Z1154,(R Z5002 u106 106),Z1154,Z1154⟩,⟨Z2194,(R Z5530 u102 102),Z2194,Z2194⟩,⟨(R Z3073 u64 64),Z6725,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z459,(R Z4538 u120 120),(R (R Z7760 u30 30) u111 111),Z459⟩,⟨(R u32 Z1412 32),(R Z5145 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2420,Z5720,Z2420,Z2420⟩,⟨Z3375,(R Z6900 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u77 Z743 77),(R Z4773 u78 78),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1723,(R Z5282 u124 124),Z1723,Z1723⟩,⟨Z2665,(R Z5867 u124 124),Z2665,Z2665⟩,⟨Z3647,Z7109,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,Z7514,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1044,(R (R Z4902 u78 78) u124 124),Z1044,Z1044⟩,⟨Z2004,(R (R Z5458 u27 27) u91 91),Z2004,Z2004⟩,⟨(R u57 Z2916 57),Z6502,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z281,(R Z4266 u102 102),(R Z7681 u64 64),Z281⟩,⟨(R u32 Z1184 32),Z5027,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2238 u111 111),Z5558,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3198,Z6760,Z3198,Z3198⟩⟩,⟨⟨Z526,(R Z4588 u106 106),(R Z7793 u64 64),Z526⟩,⟨(R u77 Z1476 77),(R (R Z5193 u27 27) u91 91),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2491,(R Z5754 u106 106),Z2491,Z2491⟩,⟨Z3427,(R Z6970 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R (R Z5322 u27 27) u91 91),Z1782,Z1782⟩,⟨(R Z2715 u120 120),Z6022,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3710,(R (R Z7134 u30 30) u111 111),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4031 u78 78),Z7576,(R u4 Z145 4)⟩,⟨(R Z1100 u30 30),Z4931,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2038,(R (R Z5476 u27 27) u91 91),Z2038,Z2038⟩,⟨(R u121 Z2942 121),Z6570,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4349 u27 27) u91 91),Z7703,(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),Z5062,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2275,(R (R Z5665 u102 102) u106 106),Z2275,Z2275⟩,⟨Z3237,(R Z6838 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4709 u120 120) u124 124),(R Z7822 u64 64),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1553,(R (R Z5216 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2576,(R (R (R Z5783 u106 106) u120 120) u124 124),Z2576,Z2576⟩,⟨Z3501,(R (R Z7000 u30 30) u64 64),Z3501,Z3501⟩⟩,⟨⟨Z905,(R (R Z4838 u78 78) u102 102),Z905,Z905⟩,⟨(R u4 Z1827 4),(R Z5362 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R Z6130 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3763,Z7168,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4118,Z7638,(R u68 Z168 68)⟩,⟨Z1123,(R (R Z4960 u27 27) u91 91),Z1123,Z1123⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R (R Z5499 u27 27) u91 91) u120 120),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2979 121),(R Z6669 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z384 u80 80),Z4396,Z7728,(R Z384 u80 80)⟩,⟨Z1325,(R (R Z5096 u27 27) u91 91),Z1325,Z1325⟩,⟨Z2363,(R Z5696 u102 102),Z2363,Z2363⟩,⟨Z3317,Z6865,Z3317,Z3317⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z4747 u78 78) u120 120),(R Z7843 u111 111),(R (R u77 Z646 77) u78 78)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5254 u102 102) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2610,(R Z5839 u120 120),Z2610,Z2610⟩,⟨Z3589,(R Z7033 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z966,(R (R Z4862 u78 78) u106 106),Z966,Z966⟩,⟨(R u68 Z1863 68),(R Z5404 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R Z6230 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3826,Z7244,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R Z7287 u111 111),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z4890 u78 78) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1977,(R (R (R (R Z5444 u27 27) u91 91) u102 102) u106 106),Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z6457,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z238,(R Z4208 u102 102),Z7661,Z238⟩,⟨Z1161,Z5010,Z1161,Z1161⟩,⟨Z2207,Z5535,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6731,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4553 u106 106),(R (R Z7765 u30 30) u64 64),(R Z487 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5156 u106 106),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2425 u45 45),(R Z5735 u124 124),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3385,(R Z6907 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z762 16),(R (R Z4780 u78 78) u120 120),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1735,Z5302,Z1735,Z1735⟩,⟨Z2671,Z5958,Z2671,Z2671⟩,⟨Z3674,(R Z7117 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3982 u78 78),(R Z7521 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4911 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2013,(R (R Z5462 u27 27) u91 91),Z2013,Z2013⟩,⟨(R u57 Z2921 57),Z6526,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z304,Z4288,(R (R Z7686 u64 64) u111 111),Z304⟩,⟨(R u32 Z1200 32),(R Z5043 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2242,(R Z5574 u124 124),Z2242,Z2242⟩,⟨Z3203,Z6812,Z3203,Z3203⟩⟩,⟨⟨(R Z543 u91 91),Z4604,Z7797,(R Z543 u91 91)⟩,⟨(R u77 Z1487 77),(R Z5198 u106 106),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2502 u80 80) u111 111),(R (R Z5758 u106 106) u124 124),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3456,Z6978,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,(R (R Z5326 u27 27) u91 91),Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R Z6062 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3719,Z7141,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4062 u27 27) u91 91),(R (R Z7596 u30 30) u64 64),(R u4 Z155 4)⟩,⟨Z1107,Z4935,Z1107,Z1107⟩,⟨Z2047,(R (R Z5480 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2946,Z6614,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R (R Z4357 u27 27) u91 91) u124 124),Z7712,(R u16 (R u4 Z345 4) 16)⟩,⟨(R u121 Z1271 121),(R Z5069 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5671 u102 102) u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z6844 u30 30),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4720 u120 120),Z7828,(R u68 Z581 68)⟩,⟨(R u32 Z1561 32),(R (R Z5220 u27 27) u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2597,(R (R Z5787 u106 106) u124 124),Z2597,Z2597⟩,⟨Z3527,Z7009,Z3527,Z3527⟩⟩,⟨⟨Z914,(R (R Z4843 u78 78) u102 102),Z914,Z914⟩,⟨(R u4 Z1834 4),(R Z5375 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),Z6146,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3780,(R Z7224 u111 111),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4126,(R Z7642 u64 64),(R u68 Z172 68)⟩,⟨Z1127,(R (R Z4964 u27 27) u91 91),Z1127,Z1127⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z3000 57),(R Z6678 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R Z7735 u30 30),(R u65 Z415 65)⟩,⟨Z1330,(R (R Z5100 u27 27) u91 91),Z1330,Z1330⟩,⟨Z2367,(R Z5700 u102 102),Z2367,Z2367⟩,⟨Z3333,(R Z6873 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z670,(R (R (R Z4753 u27 27) u78 78) u91 91),(R (R Z7850 u64 64) u111 111),Z670⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5258 u106 106),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2634,Z5852,Z2634,Z2634⟩,⟨Z3595,Z7042,Z3595,Z3595⟩⟩,⟨⟨Z970,(R (R Z4866 u78 78) u106 106),Z970,Z970⟩,⟨(R u117 Z1909 117),(R Z5409 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),Z6366,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3830,(R Z7252 u30 30),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R Z7264 u64 64),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R (R Z4872 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1928,(R (R Z5420 u27 27) u91 91),Z1928,Z1928⟩,⟨(R u53 Z2807 53),(R Z6398 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4164,(R Z7647 u30 30),(R u1 Z181 1)⟩,⟨Z1134,Z4973,Z1134,Z1134⟩,⟨Z2151,(R (R Z5508 u27 27) u91 91),Z2151,Z2151⟩,⟨(R u57 Z3013 57),(R (R Z6706 u64 64) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4498 u102 102) u120 120),(R Z7749 u30 30),(R u65 Z427 65)⟩,⟨Z1336,(R Z5112 u124 124),Z1336,Z1336⟩,⟨Z2407,(R (R Z5706 u102 102) u124 124),Z2407,Z2407⟩,⟨Z3352,(R Z6880 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z712 16),(R Z4762 u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u65 Z1692 65),Z5267,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,(R Z5858 u120 120),Z2648,Z2648⟩,⟨Z3619,(R Z7050 u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3877,Z7501,(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4895 u78 78) u124 124),Z1023,Z1023⟩,⟨Z1984,(R (R (R (R Z5450 u27 27) u91 91) u102 102) u120 120),Z1984,Z1984⟩,⟨Z2878,Z6470,Z2878,Z2878⟩⟩,⟨⟨Z251,(R Z4238 u120 120),(R Z7672 u64 64),Z251⟩,⟨Z1176,(R (R Z5018 u106 106) u124 124),Z1176,Z1176⟩,⟨Z2223,(R Z5545 u106 106),Z2223,Z2223⟩,⟨(R (R Z3180 u30 30) u64 64),Z6740,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4574 u106 106) u120 120),(R Z7784 u111 111),Z493⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨Z2459,(R Z5744 u124 124),Z2459,Z2459⟩,⟨Z3415,Z6915,Z3415,Z3415⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4792 u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R Z1762 u106 106),(R Z5311 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,(R Z5990 u30 30),Z2680,Z2680⟩,⟨Z3686,Z7124,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4009 u78 78) u106 106),(R Z7556 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,(R Z4917 u120 120),Z1070,Z1070⟩,⟨(R Z2027 u111 111),(R (R (R Z5468 u27 27) u91 91) u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2930 121),(R Z6546 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z327,(R (R Z4314 u27 27) u91 91),(R Z7692 u30 30),Z327⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5051 u120 120) u124 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2254,(R Z5654 u102 102),Z2254,Z2254⟩,⟨(R Z3208 u125 125),Z6825,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4652,(R Z7807 u64 64),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1544,(R Z5205 u124 124),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5775 u106 106) u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3475,Z6985,Z3475,Z3475⟩⟩,⟨⟨Z885,(R (R (R Z4812 u27 27) u78 78) u91 91),Z885,Z885⟩,⟨Z1814,Z5334,Z1814,Z1814⟩,⟨(R u53 Z2728 53),Z6094,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3753,Z7154,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4088,(R Z7626 u64 64),(R u68 Z161 68)⟩,⟨Z1115,Z4950,Z1115,Z1115⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z5492 u27 27) u91 91),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u57 Z2951 57),Z6634,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4366 u27 27) u91 91),(R Z7720 u111 111),(R u4 Z353 4)⟩,⟨Z1308,Z5087,Z1308,Z1308⟩,⟨(R u109 (R u77 Z2339 77) 109),(R (R Z5689 u102 102) u120 120),(R u109 (R u77 Z2339 77) 109),(R u109 (R u77 Z2339 77) 109)⟩,⟨Z3293,Z6852,Z3293,Z3293⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4739 u78 78) u102 102),(R Z7836 u64 64),(R u77 Z637 77)⟩,⟨Z1593,Z5229,Z1593,Z1593⟩,⟨Z2602,(R Z5808 u124 124),Z2602,Z2602⟩,⟨Z3536,Z7018,Z3536,Z3536⟩⟩,⟨⟨Z940,(R (R Z4849 u78 78) u106 106),Z940,Z940⟩,⟨(R u68 Z1851 68),(R Z5386 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R Z6166 u64 64),Z2753,Z2753⟩,⟨Z3787,Z7234,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,Z7279,(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R Z4883 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1942,(R (R Z5425 u27 27) u91 91),Z1942,Z1942⟩,⟨(R u53 Z2817 53),Z6422,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4178 u124 124),(R (R Z7651 u30 30) u64 64),(R u65 Z208 65)⟩,⟨Z1146,(R (R Z4998 u102 102) u120 120),Z1146,Z1146⟩,⟨Z2161,(R Z5526 u102 102),Z2161,Z2161⟩,⟨(R (R Z3050 u91 91) u124 124),Z6722,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z440,(R Z4514 u106 106),(R (R Z7756 u30 30) u111 111),Z440⟩,⟨Z1340,(R (R Z5135 u102 102) u124 124),Z1340,Z1340⟩,⟨Z2411,(R Z5716 u106 106),Z2411,Z2411⟩,⟨Z3359,Z6895,Z3359,Z3359⟩⟩,⟨⟨Z723,(R Z4767 u78 78),Z723,Z723⟩,⟨Z1706,(R (R Z5274 u106 106) u124 124),Z1706,Z1706⟩,⟨Z2660,(R Z5864 u120 120),Z2660,Z2660⟩,⟨Z3637,Z7087,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R Z7511 u64 64),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z4899 u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1998,(R (R (R Z5454 u27 27) u91 91) u106 106),Z1998,Z1998⟩,⟨(R Z2884 u64 64),(R Z6490 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z277 u102 102),Z4250,Z7678,(R Z277 u102 102)⟩,⟨Z1180,Z5024,Z1180,Z1180⟩,⟨Z2235,Z5553,Z2235,Z2235⟩,⟨(R (R Z3184 u30 30) u64 64),Z6746,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4582 u106 106),(R Z7790 u64 64),(R Z517 u27 27)⟩,⟨(R (R Z1471 u13 13) u30 30),(R Z5188 u120 120),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨(R u16 Z2469 16),(R Z5748 u120 120),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3422,(R Z6961 u30 30),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R Z4798 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1771,Z1771⟩,⟨Z2691,Z6010,Z2691,Z2691⟩,⟨Z3692,(R Z7131 u30 30),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4016 u78 78),Z7567,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z4925 u102 102),Z1088,Z1088⟩,⟨Z2032,(R (R (R Z5472 u27 27) u91 91) u106 106),Z2032,Z2032⟩,⟨(R u121 Z2936 121),(R Z6562 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z332,(R (R (R Z4330 u27 27) u91 91) u106 106),Z7700,Z332⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5058 u27 27) u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2266,(R (R Z5660 u102 102) u124 124),Z2266,Z2266⟩,⟨(R Z3233 u64 64),Z6833,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4682 u124 124),Z7818,(R u4 Z560 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5212 u27 27) u91 91) u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5779 u106 106) u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,(R Z6991 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z897,(R Z4820 u78 78),Z897,Z897⟩,⟨Z1818,(R Z5354 u102 102),Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z6118,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3758,(R Z7162 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4112 u124 124),Z7634,(R u68 Z165 68)⟩,⟨Z1120,(R (R (R Z4956 u27 27) u91 91) u106 106),Z1120,Z1120⟩,⟨(R Z2081 u120 120),(R (R (R Z5496 u27 27) u91 91) u124 124),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2955 57),Z6654,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4380,(R Z7724 u111 111),(R u68 Z372 68)⟩,⟨Z1316,(R (R (R Z5092 u27 27) u91 91) u106 106),Z1316,Z1316⟩,⟨Z2360,(R Z5693 u102 102),Z2360,Z2360⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z6860 u111 111),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R Z4744 u78 78),(R Z7840 u111 111),(R u109 (R u77 Z641 77) 109)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5248 u102 102) u106 106),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2607,(R Z5814 u124 124),Z2607,Z2607⟩,⟨Z3566,(R Z7028 u111 111),Z3566,Z3566⟩⟩,⟨⟨Z950,(R Z4857 u78 78),Z950,Z950⟩,⟨(R u68 Z1859 68),(R Z5399 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),Z6206,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3803,(R Z7238 u30 30),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z7284 u111 111),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z4887 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1948,(R (R Z5429 u27 27) u91 91),Z1948,Z1948⟩,⟨(R u53 Z2821 53),(R Z6446 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4194 u27 27) u91 91),(R Z7657 u111 111),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1157,Z5003,Z1157,Z1157⟩,⟨Z2195,(R Z5531 u102 102),Z2195,Z2195⟩,⟨(R Z3074 u64 64),Z6726,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z461,Z4546,(R (R Z7762 u30 30) u64 64),Z461⟩,⟨(R u32 Z1413 32),Z5147,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2421,(R Z5722 u124 124),Z2421,Z2421⟩,⟨Z3378,Z6904,Z3378,Z3378⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z4774 u78 78) u106 106),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1726,Z5284,Z1726,Z1726⟩,⟨Z2666,(R (R Z5869 u120 120) u124 124),Z2666,Z2666⟩,⟨Z3651,Z7112,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,Z7516,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4903 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2007,(R (R Z5459 u27 27) u91 91),Z2007,Z2007⟩,⟨(R u57 Z2917 57),Z6513,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z301,(R Z4274 u106 106),(R Z7682 u111 111),Z301⟩,⟨Z1186,Z5040,Z1186,Z1186⟩,⟨Z2239,Z5566,Z2239,Z2239⟩,⟨Z3199,(R Z6763 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z532,Z4596,(R Z7794 u111 111),Z532⟩,⟨(R u77 Z1479 77),Z5194,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2492,(R Z5755 u106 106),Z2492,Z2492⟩,⟨Z3428,(R Z6972 u30 30),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,(R (R (R Z5323 u27 27) u91 91) u120 120),Z1787,Z1787⟩,⟨(R Z2716 u124 124),(R Z6026 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3712,(R Z7135 u30 30),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4034 u78 78) u120 120),(R Z7577 u64 64),(R u4 Z147 4)⟩,⟨(R Z1101 u30 30),Z4932,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2040,(R (R (R Z5477 u27 27) u91 91) u120 120),Z2040,Z2040⟩,⟨(R u121 Z2943 121),Z6602,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4351 u27 27) u91 91),(R Z7704 u64 64),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u57 Z1254 57),(R Z5063 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5666 u102 102) u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3242,(R Z6839 u30 30),Z3242,Z3242⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4711 u120 120) u124 124),(R Z7824 u111 111),(R u4 Z566 4)⟩,⟨(R u32 Z1555 32),(R (R Z5217 u27 27) u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2581,(R (R Z5784 u106 106) u120 120),Z2581,Z2581⟩,⟨Z3503,Z7001,Z3503,Z3503⟩⟩,⟨⟨Z908,(R (R (R Z4839 u78 78) u102 102) u106 106),Z908,Z908⟩,⟨(R u4 Z1828 4),(R Z5370 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z6134,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3775,(R Z7169 u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4120,Z7639,(R u68 Z169 68)⟩,⟨Z1124,(R (R Z4961 u27 27) u91 91),Z1124,Z1124⟩,⟨(R u121 Z2123 121),(R (R (R Z5500 u27 27) u91 91) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),(R Z6670 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z387,Z4398,(R Z7729 u64 64),Z387⟩,⟨Z1326,(R (R Z5097 u27 27) u91 91),Z1326,Z1326⟩,⟨Z2364,(R Z5697 u102 102),Z2364,Z2364⟩,⟨Z3319,(R Z6868 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4748 u78 78) u124 124),(R Z7845 u64 64),(R u16 Z663 16)⟩,⟨(R u32 Z1611 32),(R (R Z5255 u102 102) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2611,(R Z5843 u120 120),Z2611,Z2611⟩,⟨Z3591,(R Z7034 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4863 u78 78) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1864 68),(R Z5405 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),Z6350,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3827,(R Z7245 u111 111),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R Z7290 u111 111),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R Z4891 u78 78) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1978,(R (R (R Z5445 u27 27) u91 91) u102 102),Z1978,Z1978⟩,⟨(R u117 Z2845 117),Z6458,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z244,Z4210,Z7665,Z244⟩,⟨Z1163,(R Z5012 u106 106),Z1163,Z1163⟩,⟨Z2210,Z5536,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6736,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4555 u106 106),(R (R (R Z7767 u30 30) u64 64) u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5161 u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2426,Z5736,Z2426,Z2426⟩,⟨Z3386,Z6910,Z3386,Z3386⟩⟩,⟨⟨(R u16 Z767 16),(R (R Z4781 u78 78) u124 124),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨Z1736,(R (R Z5307 u120 120) u124 124),Z1736,Z1736⟩,⟨Z2672,Z5974,Z2672,Z2672⟩,⟨Z3675,(R Z7118 u30 30),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7530 u30 30) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z4912,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2016,(R (R Z5463 u27 27) u91 91),Z2016,Z2016⟩,⟨(R u57 Z2922 57),(R Z6530 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z306,Z4290,(R Z7687 u64 64),Z306⟩,⟨(R u32 Z1202 32),(R Z5044 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2243,Z5576,Z2243,Z2243⟩,⟨Z3204,Z6818,Z3204,Z3204⟩⟩,⟨⟨(R Z544 u91 91),(R Z4608 u120 120),(R Z7800 u111 111),(R Z544 u91 91)⟩,⟨(R Z1495 u125 125),Z5199,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2503 u80 80) u111 111),(R Z5759 u106 106),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,⟨Z3469,(R Z6979 u111 111),Z3469,Z3469⟩⟩,⟨⟨Z859,(R (R (R Z4808 u27 27) u78 78) u91 91),Z859,Z859⟩,⟨Z1803,(R Z5328 u102 102),Z1803,Z1803⟩,⟨(R u53 Z2722 53),Z6070,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3725,Z7143,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4064 u27 27) u91 91),Z7601,(R u4 Z156 4)⟩,⟨Z1108,Z4936,Z1108,Z1108⟩,⟨Z2052,(R (R Z5488 u27 27) u91 91),Z2052,Z2052⟩,⟨(R u57 Z2947 57),(R Z6618 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4358 u27 27) u91 91) u124 124),Z7713,(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z5070 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2293 u124 124),(R (R Z5677 u102 102) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3259 u125 125),(R (R Z6845 u30 30) u111 111),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4722 u124 124),(R (R Z7831 u64 64) u111 111),(R u68 Z586 68)⟩,⟨(R u32 Z1562 32),(R (R Z5221 u27 27) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2598,Z5802,Z2598,Z2598⟩,⟨Z3530,Z7010,Z3530,Z3530⟩⟩,⟨⟨Z915,(R (R (R Z4845 u78 78) u102 102) u120 120),Z915,Z915⟩,⟨(R u4 Z1836 4),(R Z5376 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),Z6150,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3782,(R Z7226 u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4130 u27 27) u91 91),(R Z7643 u30 30),(R u68 Z173 68)⟩,⟨Z1128,(R (R Z4965 u27 27) u91 91),Z1128,Z1128⟩,⟨Z2138,(R (R (R Z5504 u27 27) u91 91) u120 120),Z2138,Z2138⟩,⟨(R u57 Z3001 57),Z6682,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R Z4470 u102 102),(R Z7736 u30 30),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1331,(R (R Z5101 u27 27) u91 91),Z1331,Z1331⟩,⟨Z2368,(R (R (R Z5702 u102 102) u120 120) u124 124),Z2368,Z2368⟩,⟨Z3337,Z6874,Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R Z4754 u78 78),(R Z7851 u64 64),(R (R Z677 u13 13) u30 30)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5259,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2635,(R Z5853 u120 120),Z2635,Z2635⟩,⟨Z3596,(R Z7043 u30 30),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4867 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5412 u120 120) u124 124),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2786 117),Z6370,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3831,(R (R Z7254 u30 30) u111 111),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3839,(R Z7271 u64 64),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),(R (R Z4873 u78 78) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1935,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1935,Z1935⟩,⟨(R u53 Z2808 53),Z6406,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4166,(R Z7648 u30 30),(R u65 Z202 65)⟩,⟨Z1135,(R Z4975 u120 120),Z1135,Z1135⟩,⟨Z2154,(R Z5521 u102 102),Z2154,Z2154⟩,⟨(R u121 Z3036 121),(R Z6710 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4502 u102 102) u124 124),(R (R Z7751 u30 30) u111 111),(R u65 Z428 65)⟩,⟨Z1337,(R Z5131 u102 102),Z1337,Z1337⟩,⟨Z2408,(R Z5708 u106 106),Z2408,Z2408⟩,⟨Z3353,(R (R Z6882 u64 64) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z713 16),(R (R Z4764 u78 78) u120 120),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u65 Z1694 65),(R Z5268 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,(R Z5859 u120 120),Z2649,Z2649⟩,⟨Z3620,(R Z7052 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R Z7502 u30 30),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R Z4896 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1986,(R (R (R (R Z5451 u27 27) u91 91) u102 102) u124 124),Z1986,Z1986⟩,⟨(R Z2880 u64 64),Z6471,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z254,(R Z4240 u120 120),(R Z7675 u111 111),Z254⟩,⟨Z1177,(R Z5019 u106 106),Z1177,Z1177⟩,⟨Z2224,(R (R Z5547 u106 106) u120 120),Z2224,Z2224⟩,⟨(R (R Z3181 u30 30) u64 64),Z6741,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z497,(R (R Z4576 u106 106) u120 120),(R Z7786 u64 64),Z497⟩,⟨Z1458,(R Z5179 u120 120),Z1458,Z1458⟩,⟨(R u16 Z2461 16),Z5745,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3417,(R Z6916 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4793 u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5313 u27 27) u91 91),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2681,Z5998,Z2681,Z2681⟩,⟨Z3689,Z7126,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4010 u78 78) u106 106),(R Z7560 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R Z4918 u124 124),Z1076,Z1076⟩,⟨(R Z2028 u111 111),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2932 121),(R Z6549 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z328,(R (R Z4315 u27 27) u91 91),(R Z7693 u30 30),Z328⟩,⟨(R Z1231 u120 120),(R Z5052 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2256,(R Z5656 u102 102),Z2256,Z2256⟩,⟨(R Z3209 u125 125),(R Z6828 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u4 Z554 4),Z4670,(R Z7814 u64 64),(R u4 Z554 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5208 u27 27) u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5776 u106 106) u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,Z6986,Z3488,Z3488⟩⟩,⟨⟨Z887,(R (R Z4814 u78 78) u102 102),Z887,Z887⟩,⟨Z1815,Z5335,Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z6098 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3754,(R Z7157 u64 64),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4104,(R (R Z7631 u64 64) u111 111),(R u68 Z162 68)⟩,⟨Z1116,(R (R Z4952 u27 27) u91 91),Z1116,Z1116⟩,⟨(R Z2078 u102 102),(R (R Z5493 u27 27) u91 91),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2952 57),(R Z6642 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4367 u27 27) u91 91),Z7721,(R u68 Z361 68)⟩,⟨(R Z1310 u30 30),(R (R Z5088 u27 27) u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z5690 u102 102) u124 124),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z6853 u111 111),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R Z4740 u78 78),(R Z7837 u111 111),(R u109 (R u77 Z638 77) 109)⟩,⟨Z1594,(R Z5231 u120 120),Z1594,Z1594⟩,⟨Z2603,Z5809,Z2603,Z2603⟩,⟨Z3540,(R Z7021 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R Z941 u27 27),(R Z4852 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1853 68),Z5389,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),Z6182,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3789,(R Z7235 u111 111),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R Z7280 u111 111),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R Z4884 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1945,(R (R Z5426 u27 27) u91 91),Z1945,Z1945⟩,⟨(R u53 Z2818 53),Z6425,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4182,Z7654,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1151,(R (R Z4999 u102 102) u124 124),Z1151,Z1151⟩,⟨Z2162,(R (R Z5528 u102 102) u120 120),Z2162,Z2162⟩,⟨Z3060,Z6723,Z3060,Z3060⟩⟩,⟨⟨Z447,Z4520,(R (R Z7758 u30 30) u64 64),Z447⟩,⟨Z1394,(R Z5137 u102 102),Z1394,Z1394⟩,⟨Z2418,Z5718,Z2418,Z2418⟩,⟨Z3372,Z6897,Z3372,Z3372⟩⟩,⟨⟨Z724,(R (R (R Z4769 u27 27) u78 78) u91 91),Z724,Z724⟩,⟨Z1712,(R Z5276 u106 106),Z1712,Z1712⟩,⟨Z2661,(R Z5865 u120 120),Z2661,Z2661⟩,⟨Z3642,Z7107,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R Z7512 u30 30),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R (R Z4900 u78 78) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2000,(R (R Z5455 u27 27) u91 91),Z2000,Z2000⟩,⟨(R Z2885 u64 64),(R Z6494 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4254 u27 27) u91 91),(R Z7679 u111 111),(R (R Z279 u78 78) u102 102)⟩,⟨Z1181,(R Z5025 u120 120),Z1181,Z1181⟩,⟨(R Z2236 u111 111),(R Z5555 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3196,(R Z6747 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R Z518 u27 27),(R Z4583 u106 106),(R Z7791 u111 111),(R Z518 u27 27)⟩,⟨(R Z1473 u13 13),(R Z5189 u120 120),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u16 Z2472 16),(R Z5750 u124 124),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3424,Z6965,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,(R (R Z5318 u27 27) u91 91),Z1773,Z1773⟩,⟨(R (R Z2713 u120 120) u124 124),Z6014,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3696,(R Z7132 u30 30),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4026 u78 78),(R Z7568 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1097 u30 30),(R Z4927 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2033,(R (R Z5474 u27 27) u91 91),Z2033,Z2033⟩,⟨(R u121 Z2937 121),(R (R Z6565 u30 30) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z333,(R (R Z4334 u27 27) u91 91),Z7701,Z333⟩,⟨Z1235,Z5059,Z1235,Z1235⟩,⟨Z2267,(R Z5661 u102 102),Z2267,Z2267⟩,⟨(R Z3234 u64 64),Z6835,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4683 u124 124),Z7819,(R u4 Z561 4)⟩,⟨(R Z1551 u78 78),(R (R Z5213 u27 27) u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5780 u106 106) u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3496,(R Z6992 u30 30),Z3496,Z3496⟩⟩,⟨⟨Z899,(R (R Z4823 u78 78) u124 124),Z899,Z899⟩,⟨(R u4 Z1822 4),(R Z5356 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6122,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3761,Z7163,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4114,Z7635,(R u68 Z166 68)⟩,⟨Z1121,(R (R Z4957 u27 27) u91 91),Z1121,Z1121⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5497 u27 27) u91 91),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u57 Z2956 57),(R Z6662 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4382 u106 106),(R Z7726 u64 64),(R u68 Z373 68)⟩,⟨Z1317,(R (R Z5093 u27 27) u91 91),Z1317,Z1317⟩,⟨Z2361,(R (R Z5694 u102 102) u120 120),Z2361,Z2361⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z6862 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z4745 u78 78),(R (R Z7841 u64 64) u111 111),(R u109 (R u77 Z644 77) 109)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5249 u102 102),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2608,(R Z5815 u124 124),Z2608,Z2608⟩,⟨Z3568,(R Z7030 u64 64),Z3568,Z3568⟩⟩,⟨⟨Z956,(R (R Z4859 u78 78) u106 106),Z956,Z956⟩,⟨(R u68 Z1860 68),Z5401,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z6214,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3806,Z7241,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,Z7285,(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z4888 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1949,(R (R Z5430 u27 27) u91 91),Z1949,Z1949⟩,⟨(R u53 Z2822 53),Z6450,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4195 u27 27) u91 91),Z7658,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1158,(R Z5008 u120 120),Z1158,Z1158⟩,⟨Z2196,(R Z5532 u106 106),Z2196,Z2196⟩,⟨(R Z3075 u64 64),Z6727,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z462,Z4550,(R (R Z7763 u30 30) u111 111),Z462⟩,⟨(R Z1418 u27 27),(R (R Z5153 u106 106) u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2423 u45 45),Z5723,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3382,Z6905,Z3382,Z3382⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z4777 u78 78),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1729,(R Z5294 u120 120),Z1729,Z1729⟩,⟨Z2667,(R (R Z5870 u120 120) u124 124),Z2667,Z2667⟩,⟨Z3671,Z7114,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3886,Z7518,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z4904,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2009,(R (R (R Z5460 u27 27) u91 91) u120 120),Z2009,Z2009⟩,⟨(R u57 Z2918 57),Z6514,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z302,(R Z4275 u106 106),(R Z7684 u64 64),Z302⟩,⟨(R u32 Z1191 32),Z5041,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2240 u111 111),Z5572,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3200,Z6795,Z3200,Z3200⟩⟩,⟨⟨(R Z540 u91 91),Z4599,(R (R Z7795 u64 64) u111 111),(R Z540 u91 91)⟩,⟨(R u77 Z1481 77),(R Z5196 u102 102),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2494,(R Z5756 u106 106),Z2494,Z2494⟩,⟨Z3430,Z6973,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1789,Z1789⟩,⟨(R (R Z2717 u120 120) u124 124),Z6030,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3713,(R (R Z7136 u30 30) u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4038 u78 78) u124 124),Z7586,(R u4 Z149 4)⟩,⟨(R Z1102 u30 30),(R Z4933 u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2044,(R (R (R Z5478 u27 27) u91 91) u124 124),Z2044,Z2044⟩,⟨(R u121 Z2944 121),Z6606,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4354 u27 27) u91 91) u120 120),Z7707,(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5064,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2290 u106 106),(R (R (R Z5669 u102 102) u106 106) u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3244,(R Z6842 u30 30),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z574 68),(R Z4714 u120 120),(R Z7826 u64 64),(R u68 Z574 68)⟩,⟨(R u32 Z1556 32),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2582,(R (R Z5785 u106 106) u120 120),Z2582,Z2582⟩,⟨Z3505,Z7005,Z3505,Z3505⟩⟩,⟨⟨Z911,(R (R Z4840 u78 78) u102 102),Z911,Z911⟩,⟨(R u4 Z1831 4),Z5372,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z6138,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3776,(R (R Z7171 u64 64) u111 111),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4122,(R Z7640 u111 111),(R u68 Z170 68)⟩,⟨Z1125,(R (R (R Z4962 u27 27) u91 91) u120 120),Z1125,Z1125⟩,⟨(R u121 Z2125 121),(R (R Z5501 u27 27) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6671 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4406 u120 120),(R (R Z7731 u64 64) u111 111),(R u1 Z389 1)⟩,⟨Z1328,(R (R (R Z5098 u27 27) u91 91) u120 120),Z1328,Z1328⟩,⟨Z2365,(R (R Z5698 u102 102) u120 120),Z2365,Z2365⟩,⟨Z3321,Z6870,Z3321,Z3321⟩⟩,⟨⟨(R u16 Z665 16),(R Z4749 u78 78),(R (R Z7847 u64 64) u111 111),(R u16 Z665 16)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5256 u102 102),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2613,(R (R Z5847 u120 120) u124 124),Z2613,Z2613⟩,⟨Z3593,(R (R Z7035 u64 64) u111 111),Z3593,Z3593⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4864 u78 78) u106 106) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1871,Z5407,Z1871,Z1871⟩,⟨(R u53 Z2762 53),Z6354,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3828,(R Z7248 u30 30),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R (R Z7291 u64 64) u111 111),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z4892 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1979,(R (R (R Z5447 u27 27) u91 91) u102 102),Z1979,Z1979⟩,⟨(R u117 Z2846 117),Z6459,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z248,(R Z4214 u106 106),(R Z7666 u64 64),Z248⟩,⟨Z1165,(R Z5014 u106 106),Z1165,Z1165⟩,⟨Z2213,(R Z5538 u120 120),Z2213,Z2213⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6737,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4562 u106 106),(R (R Z7768 u30 30) u64 64),(R Z490 u106 106)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5164,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2454,Z5737,Z2454,Z2454⟩,⟨Z3405,Z6912,Z3405,Z3405⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1738,(R Z5308 u120 120),Z1738,Z1738⟩,⟨Z2677,Z5978,Z2677,Z2677⟩,⟨Z3677,Z7119,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z3992 u27 27) u78 78) u91 91),Z7533,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z4914,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2022,(R (R (R Z5464 u27 27) u91 91) u106 106),Z2022,Z2022⟩,⟨(R u57 Z2927 57),(R Z6534 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z310,(R Z4298 u120 120),(R Z7688 u30 30),Z310⟩,⟨Z1205,Z5045,Z1205,Z1205⟩,⟨Z2245,(R (R Z5581 u120 120) u124 124),Z2245,Z2245⟩,⟨(R Z3205 u125 125),(R Z6819 u30 30),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4612 u124 124),Z7801,(R Z545 u91 91)⟩,⟨Z1531,Z5201,Z1531,Z1531⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z5760 u106 106),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3470,Z6980,Z3470,Z3470⟩⟩,⟨⟨Z864,(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),Z864,Z864⟩,⟨Z1805,Z5329,Z1805,Z1805⟩,⟨(R u53 Z2724 53),Z6074,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,(R Z7144 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4076 u102 102),(R Z7615 u111 111),(R u4 Z157 4)⟩,⟨Z1110,(R (R Z4937 u27 27) u91 91),Z1110,Z1110⟩,⟨Z2055,(R (R Z5489 u27 27) u91 91),Z2055,Z2055⟩,⟨(R u57 Z2948 57),Z6622,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4361 u27 27) u91 91),Z7714,(R u4 Z347 4)⟩,⟨(R Z1282 u91 91),Z5071,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5678 u102 102),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z6846 u30 30),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4728 u124 124),(R Z7832 u64 64),(R u68 Z587 68)⟩,⟨(R u32 Z1563 32),(R Z5223 u102 102),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2599,(R Z5803 u120 120),Z2599,Z2599⟩,⟨Z3531,(R Z7013 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z916,(R (R (R Z4846 u78 78) u102 102) u124 124),Z916,Z916⟩,⟨(R u4 Z1837 4),(R (R Z5379 u106 106) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),Z6154,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3783,Z7227,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4142 u102 102),(R Z7644 u30 30),(R u68 Z174 68)⟩,⟨Z1129,(R Z4967 u102 102),Z1129,Z1129⟩,⟨Z2140,(R (R (R Z5505 u27 27) u91 91) u120 120),Z2140,Z2140⟩,⟨(R u57 Z3002 57),(R Z6686 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4474 u102 102) u106 106),(R (R Z7740 u30 30) u64 64),(R u65 Z421 65)⟩,⟨Z1333,(R Z5103 u102 102),Z1333,Z1333⟩,⟨(R u109 Z2377 109),(R (R Z5703 u102 102) u120 120),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3339,(R Z6877 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z705,(R (R Z4756 u78 78) u102 102),(R (R Z7852 u64 64) u111 111),Z705⟩,⟨Z1659,Z5263,Z1659,Z1659⟩,⟨Z2639,(R Z5854 u124 124),Z2639,Z2639⟩,⟨Z3613,Z7047,Z3613,Z3613⟩⟩,⟨⟨(R u4 Z976 4),(R Z4869 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),(R Z5414 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),Z6377,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3832,(R (R Z7256 u30 30) u64 64),Z3832,Z3832⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30501 ok30501)
